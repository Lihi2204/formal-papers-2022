module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.SequentialPath

/-!
# Single Path-or-Cycle Element Formulation for $k$-FDPC

Formalizes the single path-or-cycle element constraints in
Section 3.1 of Dias, Williams, Mumey, and Tomescu (`arXiv:2209.00042v4`), repairing the sequential
constraint with `- c v` and the vertex out-degree bound `≤ 1`:

1. **Predicate (`SatisfiesPathCycleElement`)**: binary edge and cycle-start indicators `x`, `c`,
   out-degree bound `≤ 1`, internal flow conservation, `- c v` sequential ordering, and mutual
   exclusion `∑_v x_{sv} + ∑_v c_v ≤ 1`.
2. **Exact path and cycle witnesses**: `satisfiesPathCycleElement_of_isPath_exact` and
   `satisfiesPathCycleElement_of_isCycle`.
3. **Characterization theorem (`satisfiesPathCycleElement_iff_zero_or_isPath_or_isCycle`)**: `x`
   is feasible for `SatisfiesPathCycleElement` if and only if `x` is zero, a simple `s`–`t` path,
   or a simple directed cycle.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.1,
  – (lines 298–338).
-/

public section

namespace Papers.arxiv_2209_00042

open Finset Relation TauCeti

section Helpers

private lemma isBinary_int_iff (z : ℤ) :
    Optimization.IsBinary (z : ℝ) ↔ z = 0 ∨ z = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact .inl (Int.cast_eq_zero.mp h)
    · exact .inr (by exact_mod_cast h)
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

private lemma isCycle_length_pos {V : Type*} {Q : V → V → Type*} {a : V}
    {c : ArrowWalk Q a a} (hc : c.IsCycle) : 0 < c.length :=
  ((ArrowWalk.isCycle_def c).mp hc).1

private lemma isCycle_tail_nodup {V : Type*} {Q : V → V → Type*} {a : V}
    {c : ArrowWalk Q a a} (hc : c.IsCycle) : c.vertices.tail.Nodup :=
  ((ArrowWalk.isCycle_def c).mp hc).2

private lemma mem_vertices_tail_of_length_pos {V : Type*} {Q : V → V → Type*} {a : V}
    {c : ArrowWalk Q a a} (hc : 0 < c.length) {v : V} (hv : v ∈ c.vertices) :
    v ∈ c.vertices.tail := by
  cases c with
  | nil => simp at hc
  | @cons u _ q e =>
    change ArrowWalk Q a u at q
    change Q u a at e
    have hhead : q.vertices.head? = some a := @Quiver.Path.vertices_head? V ⟨Q⟩ a u q
    have hq_eq : q.vertices = a :: q.vertices.tail := List.eq_cons_of_mem_head? hhead
    have hc_vert : (q.cons e).vertices = a :: (q.vertices.tail ++ [a]) := by
      conv_lhs => rw [ArrowWalk.vertices_cons, List.concat_eq_append, hq_eq, List.cons_append]
    have hc_tail : (q.cons e).vertices.tail = q.vertices.tail ++ [a] := by
      rw [hc_vert, List.tail_cons]
    rw [hc_tail]
    rw [hc_vert, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact hv'

private lemma mem_vertices_dropLast_of_length_pos {V : Type*} {Q : V → V → Type*} {a : V}
    {c : ArrowWalk Q a a} (hc : 0 < c.length) {v : V} (hv : v ∈ c.vertices) :
    v ∈ c.vertices.dropLast := by
  cases c with
  | nil => simp at hc
  | @cons u _ q e =>
    change ArrowWalk Q a u at q
    change Q u a at e
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · exact hv
    · rw [hv]; exact @Quiver.Path.start_mem_vertices V ⟨Q⟩ a u q

private lemma isPath_of_isCycle_cons {V : Type*} {Q : V → V → Type*} {a u : V}
    {q : ArrowWalk Q a u} {e : Q u a} (hc : (q.cons e).IsCycle) : q.IsPath := by
  have hhead : q.vertices.head? = some a := @Quiver.Path.vertices_head? V ⟨Q⟩ a u q
  have hq_eq : q.vertices = a :: q.vertices.tail := List.eq_cons_of_mem_head? hhead
  have htail_nodup : (q.vertices.tail ++ [a]).Nodup := by
    have h2 := isCycle_tail_nodup hc
    rw [ArrowWalk.vertices_cons, List.concat_eq_append] at h2
    have h2' : (a :: (q.vertices.tail ++ [a])).tail.Nodup := by
      rwa [← List.cons_append, ← hq_eq]
    rwa [List.tail_cons] at h2'
  rw [List.nodup_append] at htail_nodup
  rw [ArrowWalk.isPath_def]
  nth_rw 1 [hq_eq]
  rw [List.nodup_cons]
  refine ⟨fun ha ↦ htail_nodup.2.2 a ha a (List.mem_singleton_self _) rfl, htail_nodup.1⟩

private lemma notMem_vertices_terminals_of_isCycle {V : Type*} [Fintype V]
    (N : FlowNetwork V) {a : V} {c : ArrowWalk N.digraph.AdjHom a a} (hc : c.IsCycle) :
    N.source ∉ c.vertices ∧ N.sink ∉ c.vertices := by
  constructor
  · intro hsrc
    have htail : N.source ∈ c.vertices.tail :=
      mem_vertices_tail_of_length_pos (isCycle_length_pos hc) hsrc
    rw [← ArrowWalk.map_target_arrows, List.mem_map] at htail
    obtain ⟨⟨u, v, e⟩, _, hv⟩ := htail
    dsimp only at hv
    subst hv
    exact N.isSource_source u e.down
  · intro hsnk
    have hdrop : N.sink ∈ c.vertices.dropLast :=
      mem_vertices_dropLast_of_length_pos (isCycle_length_pos hc) hsnk
    rw [← map_fst_arrows_eq_dropLast, List.mem_map] at hdrop
    obtain ⟨⟨u, v, e⟩, _, hu⟩ := hdrop
    dsimp only at hu
    subst hu
    exact N.isSink_sink v e.down

private lemma arrowSum_list_sum {V : Type*} {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (L : List (Assignment Q ℤ)) (S T : Finset V) :
    arrowSum L.sum S T = (L.map fun f ↦ arrowSum f S T).sum := by
  induction L with
  | nil => simp [arrowSum_zero]
  | cons f L ih => simp [List.sum_cons, List.map_cons, arrowSum_add, ih]

private lemma arrowSum_singleton_univ {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (f : Assignment Q ℤ) (u : V) :
    arrowSum f {u} Finset.univ = ∑ v : V, ∑ e : Q u v, f e := by
  rw [arrowSum_def, Finset.sum_singleton]

end Helpers

section PathCycleElement

/-- Repaired single path-or-cycle element formulation combining vertex out-degree bound `≤ 1`,
internal flow conservation, `- c v` in the sequential inequality, and mutual exclusion between
`s`-outflow and cycle-start indicators. -/
def SatisfiesPathCycleElement {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) : Prop :=
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
  (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
  (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x e) ≤ 1) ∧
  (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
  (∀ v : V, 1 ≤ d v) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
  (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1

/-- Definitional equality for `SatisfiesPathCycleElement`. -/
theorem satisfiesPathCycleElement_def {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) :
    SatisfiesPathCycleElement N x c d =
      ((∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
       (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
       (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x e) ≤ 1) ∧
       (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
       (∀ v : V, 1 ≤ d v) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
       (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1) := by rfl

/-- Characterization of `SatisfiesPathCycleElement`. -/
theorem satisfiesPathCycleElement_iff {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) :
    SatisfiesPathCycleElement N x c d ↔
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
      (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
      (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x e) ≤ 1) ∧
      (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
      (∀ v : V, 1 ≤ d v) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1 := by rfl

private lemma satisfiesPathCycleElement_of_zero {V : Type*} [Fintype V] (N : FlowNetwork V) :
    SatisfiesPathCycleElement N 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [satisfiesPathCycleElement_iff]
  refine ⟨fun _ _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun v _ _ ↦ excessAt_zero v, fun _ ↦ le_rfl, fun u v e ↦ ?_, by simp⟩
  have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge ⟨⟨u, v, e⟩⟩
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨N.source, N.sink, hst⟩
  change (1 : ℤ) ≥ 1 + 1 + ((Fintype.card V : ℤ) - 1) * (0 - 1 - 0)
  omega

/-- Any simple directed `s`–`t` path `p` (when `s ≠ t`) satisfies `SatisfiesPathCycleElement` with
exact coupling sum `1` and non-empty edge guard. -/
theorem satisfiesPathCycleElement_of_isPath_exact {V : Type*} [Fintype V]
    {N : FlowNetwork V} (hst : N.source ≠ N.sink) (x : Assignment N.digraph.AdjHom ℤ)
    (p : ArrowWalk N.digraph.AdjHom N.source N.sink) (hp : p.IsPath)
    (hx : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment p 1 e) :
    ∃ c d : V → ℤ, SatisfiesPathCycleElement N x c d ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) = 1 ∧
      (∑ a : Σ u v : V, N.digraph.AdjHom u v, x a.2.2) ≥ ∑ v : V, c v := by
  classical
  obtain ⟨d, hd⟩ := satisfiesSequentialPath_of_isPath hst x p hp hx
  rw [satisfiesSequentialPath_iff] at hd
  obtain ⟨hx_bin, hbal, hd_pos, hseq⟩ := hd
  have hx_eq : x = walkAssignment p 1 := by ext u v e; exact hx e
  have hnodup_drop := (List.dropLast_sublist p.vertices).nodup ((ArrowWalk.isPath_def p).mp hp)
  have hsrc_mem_drop : N.source ∈ p.vertices.dropLast := by
    have harr_ne : p.arrows ≠ [] := p.arrows_ne_nil hst
    have hdrop_ne : p.vertices.dropLast ≠ [] := by
      intro h
      have h1 := map_fst_arrows_eq_dropLast p
      rw [h, List.map_eq_nil_iff] at h1
      exact harr_ne h1
    have hdrop_eq : p.vertices.dropLast ++ [N.sink] = p.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨N.digraph.AdjHom⟩ N.source N.sink p
    have hhead_p : p.vertices.head? = some N.source :=
      @Quiver.Path.vertices_head? V ⟨N.digraph.AdjHom⟩ N.source N.sink p
    have hhead_drop : p.vertices.dropLast.head? = some N.source := by
      rw [← hdrop_eq, List.head?_append_of_ne_nil _ hdrop_ne] at hhead_p
      exact hhead_p
    exact List.mem_of_head? hhead_drop
  have hsum_src : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) = 1 := by
    rw [hx_eq, sum_out_walkAssignment, mul_one]
    have hcnt : p.vertices.dropLast.count N.source =
        if N.source ∈ p.vertices.dropLast then 1 else 0 := hnodup_drop.count
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsrc_mem_drop h)] at hcnt
    omega
  have hx_nn : ∀ a : Σ u v : V, N.digraph.AdjHom u v, 0 ≤ x a.2.2 := fun ⟨u, v, e⟩ ↦ by
    rw [hx e]
    exact (walkAssignment_nonneg p (by omega : (0 : ℤ) ≤ 1)) u v e
  refine ⟨fun _ ↦ 0, d, ?_, by simp [hsum_src], ?_⟩
  · rw [satisfiesPathCycleElement_iff]
    refine ⟨hx_bin, fun _ ↦ by simp, fun u ↦ ?_,
      fun v hvs hvt ↦ ?_, hd_pos, fun u v e ↦ ?_, by simp [hsum_src]⟩
    · rw [hx_eq, sum_out_walkAssignment, mul_one]
      have hcnt : p.vertices.dropLast.count u =
          if u ∈ p.vertices.dropLast then 1 else 0 := hnodup_drop.count
      split_ifs at hcnt <;> omega
    · rw [hbal v, ite_eq_right_iff.mpr (fun h ↦ absurd h hvs),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvt), add_zero]
    · simp [hseq e]
  · simp only [Finset.sum_const_zero]
    exact Finset.sum_nonneg fun a _ ↦ hx_nn a

private lemma satisfiesPathCycleElement_of_isCycle_cons {V : Type*} [Fintype V]
    (N : FlowNetwork V) (x : Assignment N.digraph.AdjHom ℤ) {a u : V}
    (q : ArrowWalk N.digraph.AdjHom a u) (e : N.digraph.AdjHom u a)
    (hc : (q.cons e).IsCycle)
    (hx : ∀ ⦃v₁ v₂ : V⦄ (e' : N.digraph.AdjHom v₁ v₂), x e' = walkAssignment (q.cons e) 1 e') :
    ∃ c d : V → ℤ, SatisfiesPathCycleElement N x c d ∧
      (∑ v : V, ∑ e' : N.digraph.AdjHom N.source v, x e') + (∑ v : V, c v) = 1 := by
  classical
  have hq_path : q.IsPath := isPath_of_isCycle_cons hc
  have hterm : N.source ∉ (q.cons e).vertices ∧ N.sink ∉ (q.cons e).vertices :=
    notMem_vertices_terminals_of_isCycle N hc
  have hq_vert_sub : q.vertices ⊆ (q.cons e).vertices := by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append]
    exact List.subset_append_left _ _
  have hsrc_not : N.source ∉ q.vertices := fun h ↦ hterm.1 (hq_vert_sub h)
  have hsnk_not : N.sink ∉ q.vertices := fun h ↦ hterm.2 (hq_vert_sub h)
  have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge ⟨⟨u, a, e⟩⟩
  have hq_len_le : q.vertices.length ≤ Fintype.card V - 2 := by
    have hsub : q.vertices.toFinset ⊆ Finset.univ \ {N.source, N.sink} := by
      intro v hv
      rw [List.mem_toFinset] at hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hsrc_not (h ▸ hv), fun h ↦ hsnk_not (h ▸ hv)⟩
    have hcard_sdiff : (Finset.univ \ ({N.source, N.sink} : Finset V)).card =
        Fintype.card V - 2 := by
      rw [Finset.card_sdiff]
      have hsub2 : ({N.source, N.sink} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.inter_eq_left.mpr hsub2, Finset.card_pair hst, Finset.card_univ]
    calc
      q.vertices.length = q.vertices.toFinset.card :=
        (List.toFinset_card_of_nodup ((ArrowWalk.isPath_def q).mp hq_path)).symm
      _ ≤ (Finset.univ \ ({N.source, N.sink} : Finset V)).card := Finset.card_le_card hsub
      _ = Fintype.card V - 2 := hcard_sdiff
  have ha_mem : a ∈ q.vertices := @Quiver.Path.start_mem_vertices V ⟨N.digraph.AdjHom⟩ a u q
  have hcard3 : 3 ≤ Fintype.card V := by
    have hq_pos : 1 ≤ q.vertices.length := List.length_pos_of_mem ha_mem
    omega
  let c : V → ℤ := fun v ↦ if v = a then 1 else 0
  let d : V → ℤ := fun v ↦ if v ∈ q.vertices then (q.vertices.idxOf v : ℤ) + 1 else 1
  have hx_eq : x = walkAssignment (q.cons e) 1 := by ext v₁ v₂ e'; exact hx e'
  have hsum_c : (∑ v : V, c v) = 1 := by simp [c]
  have hsum_out_src : (∑ v : V, ∑ e' : N.digraph.AdjHom N.source v, x e') = 0 := by
    rw [hx_eq, sum_out_walkAssignment, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_concat, List.count_eq_zero.mpr hsrc_not]
    simp
  refine ⟨c, d, ?_, by rw [hsum_out_src, hsum_c, zero_add]⟩
  rw [satisfiesPathCycleElement_iff]
  refine ⟨fun v₁ v₂ e' ↦ ?_, fun v ↦ ?_, fun w ↦ ?_, fun v _ _ ↦ ?_, fun v ↦ ?_,
    fun v₁ v₂ e' ↦ ?_, ?_⟩
  · rw [hx e', isBinary_int_iff]
    by_cases he' : (⟨v₁, v₂, e'⟩ : Σ x₁ x₂ : V, N.digraph.AdjHom x₁ x₂) ∈ (q.cons e).arrows
    · right; exact walkAssignment_eq_of_mem hc.nodup_arrows 1 he'
    · left; exact walkAssignment_eq_zero_of_notMem (q.cons e) 1 he'
  · dsimp only [c]
    split_ifs <;> simp
  · rw [hx_eq, sum_out_walkAssignment, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_concat, mul_one]
    have hcnt : q.vertices.count w = if w ∈ q.vertices then 1 else 0 :=
      ((ArrowWalk.isPath_def q).mp hq_path).count
    split_ifs at hcnt <;> omega
  · rw [hx_eq]
    exact (isCirculation_iff _).mp (isCirculation_walkAssignment (q.cons e) 1) v
  · dsimp only [d]; split_ifs <;> omega
  · have hdv_ge : 1 ≤ d v₂ := by dsimp only [d]; split_ifs <;> omega
    have hdu_le : d v₁ ≤ (Fintype.card V : ℤ) - 2 := by
      dsimp only [d]
      split_ifs with hv₁
      · have hidx : q.vertices.idxOf v₁ < q.vertices.length :=
          List.idxOf_lt_length_iff.mpr hv₁
        omega
      · omega
    have hn1_pos : (0 : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
    have hcv₂_nn : 0 ≤ c v₂ := by dsimp only [c]; split_ifs <;> omega
    by_cases he' : (⟨v₁, v₂, e'⟩ : Σ x₁ x₂ : V, N.digraph.AdjHom x₁ x₂) ∈ (q.cons e).arrows
    · have hxe' : x e' = 1 := by
        rw [hx_eq]
        exact walkAssignment_eq_of_mem hc.nodup_arrows 1 he'
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he'
      rcases he' with heq | heq
      · obtain ⟨hv₁q, hv₂q, hlt⟩ := isPath_idxOf_lt_of_mem_arrows q hq_path heq
        have hdv₁ : d v₁ = (q.vertices.idxOf v₁ : ℤ) + 1 := by dsimp only [d]; simp [hv₁q]
        have hdv₂ : d v₂ = (q.vertices.idxOf v₂ : ℤ) + 1 := by dsimp only [d]; simp [hv₂q]
        have hmul : ((Fintype.card V : ℤ) - 1) * (x e' - 1 - c v₂) ≤ 0 := by
          rw [hxe', sub_self, zero_sub]
          exact mul_nonpos_of_nonneg_of_nonpos hn1_pos (by omega)
        omega
      · obtain ⟨rfl, he''⟩ := Sigma.mk.inj_iff.mp heq
        have hv₂ : v₂ = a := (Sigma.mk.inj_iff.mp (eq_of_heq he'')).1
        have hcv₂ : c v₂ = 1 := by rw [hv₂]; simp [c]
        rw [hxe', hcv₂]
        nlinarith
    · have hxe' : x e' = 0 := by
        rw [hx_eq]
        exact walkAssignment_eq_zero_of_notMem (q.cons e) 1 he'
      have hle_neg1 : x e' - 1 - c v₂ ≤ -1 := by omega
      have hmul : ((Fintype.card V : ℤ) - 1) * (x e' - 1 - c v₂) ≤
          ((Fintype.card V : ℤ) - 1) * (-1) :=
        mul_le_mul_of_nonneg_left hle_neg1 hn1_pos
      omega
  · rw [hsum_out_src, hsum_c]
    omega

/-- Any simple directed cycle `cyc` satisfies `SatisfiesPathCycleElement` with exact coupling
sum `1`. -/
theorem satisfiesPathCycleElement_of_isCycle {V : Type*} [Fintype V]
    (N : FlowNetwork V) (x : Assignment N.digraph.AdjHom ℤ) {a : V}
    (cyc : ArrowWalk N.digraph.AdjHom a a) (hc : cyc.IsCycle)
    (hx : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment cyc 1 e) :
    ∃ c d : V → ℤ, SatisfiesPathCycleElement N x c d ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) = 1 := by
  cases cyc with
  | nil => exact absurd (isCycle_length_pos hc) (by simp)
  | @cons u _ q e =>
    change ArrowWalk N.digraph.AdjHom a u at q
    change N.digraph.AdjHom u a at e
    exact satisfiesPathCycleElement_of_isCycle_cons N x q e hc hx

/-- Equivalence between `SatisfiesPathCycleElement` and `x` representing zero, a simple `s`–`t`
path, or a simple directed cycle. -/
theorem satisfiesPathCycleElement_iff_zero_or_isPath_or_isCycle {V : Type*} [Fintype V]
    (N : FlowNetwork V) (x : Assignment N.digraph.AdjHom ℤ) :
    (∃ c d : V → ℤ, SatisfiesPathCycleElement N x c d) ↔
      x = 0 ∨
      (∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink, p.IsPath ∧
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment p 1 e) ∨
      (∃ a : V, ∃ cyc : ArrowWalk N.digraph.AdjHom a a, cyc.IsCycle ∧
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment cyc 1 e) := by
  classical
  constructor
  · rintro ⟨c, d, hpce⟩
    rw [satisfiesPathCycleElement_iff] at hpce
    obtain ⟨hx_bin, hc_bin, hout, hcon, hd_pos, hseq, htot⟩ := hpce
    have hx01 : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = 0 ∨ x e = 1 :=
      fun _ _ e ↦ (isBinary_int_iff (x e)).mp (hx_bin e)
    have hc01 : ∀ v : V, c v = 0 ∨ c v = 1 := fun v ↦ (isBinary_int_iff (c v)).mp (hc_bin v)
    have hx_nonneg : 0 ≤ x := fun _ _ e ↦ by
      change (0 : ℤ) ≤ x e; rcases hx01 e with h | h <;> omega
    have hc_nonneg : ∀ v : V, 0 ≤ c v := fun v ↦ by rcases hc01 v with h | h <;> omega
    have hsrc_sum_nn : 0 ≤ ∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hx_nonneg _ _ e
    have hc_sum_nn : 0 ≤ ∑ v : V, c v := Finset.sum_nonneg fun v _ ↦ hc_nonneg v
    have hsrc_in_zero : (∑ u : V, ∑ e : N.digraph.AdjHom u N.source, x e) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ absurd e.down (N.isSource_source u)
    have hexc_src : excessAt x N.source = -(∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) := by
      rw [excessAt_def, hsrc_in_zero, zero_sub]
    by_cases hsrc_one : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) = 1
    · right; left
      have hc_sum_zero : (∑ v : V, c v) = 0 := by omega
      have hc_zero : ∀ v : V, c v = 0 := fun v ↦ by
        have hle : c v ≤ ∑ w : V, c w :=
          Finset.single_le_sum (f := c) (fun w _ ↦ hc_nonneg w) (Finset.mem_univ v)
        have := hc_nonneg v
        omega
      have hne_edge : Nonempty (Σ u v : V, N.digraph.AdjHom u v) := by
        by_contra hemp
        have hzero : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦
            False.elim (hemp ⟨⟨N.source, v, e⟩⟩)
        omega
      have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge hne_edge
      have hexc_snk : excessAt x N.sink = 1 := by
        have hsum0 := sum_excessAt x
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ N.source)] at hsum0
        have hsnk_mem : N.sink ∈ Finset.univ.erase N.source :=
          Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hsnk_mem] at hsum0
        have hrest0 : ∑ v ∈ (Finset.univ.erase N.source).erase N.sink, excessAt x v = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hv
          exact hcon v hv.2.1 hv.1
        rw [hrest0, add_zero, hexc_src, hsrc_one] at hsum0
        omega
      have hseq_path : SatisfiesSequentialPath N x d := by
        rw [satisfiesSequentialPath_iff]
        refine ⟨hx_bin, fun v ↦ ?_, hd_pos, fun u v e ↦ ?_⟩
        · by_cases hvs : v = N.source
          · subst hvs; simp [hexc_src, hsrc_one, hst]
          · by_cases hvt : v = N.sink
            · subst hvt; simp [hexc_snk, Ne.symm hst]
            · simp [hcon v hvs hvt, hvs, hvt]
        · have hs := hseq e; rw [hc_zero v, sub_zero] at hs; exact hs
      exact (satisfiesSequentialPath_iff_isPath hst x).mp ⟨d, hseq_path⟩
    · have hsrc_sum_zero : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) = 0 := by omega
      have hcirc : IsCirculation x := by
        rw [isCirculation_iff]
        have hsum0 := sum_excessAt x
        have hexc_src0 : excessAt x N.source = 0 := by rw [hexc_src, hsrc_sum_zero, neg_zero]
        by_cases hst : N.source = N.sink
        · intro v
          by_cases hvs : v = N.source
          · exact hvs ▸ hexc_src0
          · exact hcon v hvs (hst ▸ hvs)
        · have hexc_snk0 : excessAt x N.sink = 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ N.source)] at hsum0
            have hsnk_mem : N.sink ∈ Finset.univ.erase N.source :=
              Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hsnk_mem] at hsum0
            have hrest0 : ∑ v ∈ (Finset.univ.erase N.source).erase N.sink, excessAt x v = 0 := by
              refine Finset.sum_eq_zero fun v hv ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hv
              exact hcon v hv.2.1 hv.1
            rw [hrest0, add_zero, hexc_src0, zero_add] at hsum0
            exact hsum0
          intro v
          by_cases hvs : v = N.source
          · exact hvs ▸ hexc_src0
          · by_cases hvt : v = N.sink
            · exact hvt ▸ hexc_snk0
            · exact hcon v hvs hvt
      obtain ⟨P, _, _, _⟩ :=
        exists_pathCycleDecomposition (f := x) ⊤ hx_nonneg fun _ _ _ ↦ AddSubgroup.mem_top _
      have hpaths_nil : P.paths = [] := P.paths_eq_nil hcirc
      have hca : P.cycleAssignment = x := by
        have hpa : P.pathAssignment = 0 := by
          rw [PathCycleDecomposition.pathAssignment_def, hpaths_nil]; simp
        have htot := P.pathAssignment_add_cycleAssignment
        rwa [hpa, zero_add] at htot
      cases hc_list : P.cycles with
      | nil =>
        left
        rw [← hca, PathCycleDecomposition.cycleAssignment_def, hc_list]; simp
      | cons cyc₀ rest =>
        right; right
        have hcyc₀_mem : cyc₀ ∈ P.cycles := hc_list ▸ List.mem_cons_self
        have hc₀_walk := P.isCycle_walk cyc₀ hcyc₀_mem
        have hcyc_hits : ∀ cyc ∈ P.cycles, ∃ v ∈ cyc.walk.vertices.tail, c v = 1 := by
          intro cyc hcyc
          by_contra hno
          push Not at hno
          have hmono := d_add_length_le_of_pos_arrows x c d
            (fun u v e hxe hcv ↦ by
              have hs := hseq e; rw [hxe, hcv, sub_zero, sub_self, mul_zero, add_zero] at hs
              exact hs)
            cyc.walk
            (fun arr harr ↦ by
              have hpos := P.pos_of_mem_arrows_of_mem_cycles hcyc harr
              rcases hx01 arr.2.2 with h0 | h1 <;> omega)
            (fun arr harr ↦ by
              have hmem : arr.2.1 ∈ cyc.walk.vertices.tail := by
                rw [← ArrowWalk.map_target_arrows, List.mem_map]
                exact ⟨arr, harr, rfl⟩
              rcases hc01 arr.2.1 with h0 | h1
              · exact h0
              · exact absurd h1 (hno arr.2.1 hmem))
          have hlen_pos := isCycle_length_pos (P.isCycle_walk cyc hcyc)
          omega
        obtain ⟨v₀, _, hcv₀⟩ := hcyc_hits cyc₀ hcyc₀_mem
        have hc_sum1 : (∑ v : V, c v) = 1 := by
          have hle : c v₀ ≤ ∑ v : V, c v :=
            Finset.single_le_sum (f := c) (fun v _ ↦ hc_nonneg v) (Finset.mem_univ v₀)
          omega
        have hc_other0 : ∀ v : V, v ≠ v₀ → c v = 0 := by
          intro v hne
          have hpair : c v + c v₀ ≤ ∑ w : V, c w := by
            rw [← Finset.sum_pair hne]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun w _ _ ↦ hc_nonneg w
          have := hc_nonneg v
          omega
        have hv₀_mem_all : ∀ cyc ∈ P.cycles, v₀ ∈ cyc.walk.vertices.tail := by
          intro cyc hcyc
          obtain ⟨v, hv, hcv⟩ := hcyc_hits cyc hcyc
          by_contra hnot
          have hne : v ≠ v₀ := fun h ↦ hnot (h ▸ hv)
          have h0 := hc_other0 v hne
          omega
        have hcyc_out : ∀ cyc ∈ P.cycles,
            arrowSum cyc.assignment {v₀} Finset.univ =
              (cyc.walk.vertices.tail.count v₀ : ℤ) * cyc.weight := by
          intro cyc _
          have hexc0 : excessAt cyc.assignment v₀ = 0 := by
            rw [WeightedClosedWalk.assignment_def]
            exact (isCirculation_iff _).mp (isCirculation_walkAssignment cyc.walk cyc.weight) v₀
          rw [excessAt_eq_arrowSum_sub] at hexc0
          have heq : arrowSum cyc.assignment {v₀} Finset.univ =
              arrowSum cyc.assignment Finset.univ {v₀} := by omega
          rw [heq, WeightedClosedWalk.assignment_def, arrowSum_walkAssignment_univ_singleton,
            nsmul_eq_mul]
        have hcyc_ge1 : ∀ cyc ∈ P.cycles,
            1 ≤ arrowSum cyc.assignment {v₀} Finset.univ := by
          intro cyc hcyc
          rw [hcyc_out cyc hcyc]
          have hcnt : 1 ≤ cyc.walk.vertices.tail.count v₀ :=
            List.count_pos_iff.mpr (hv₀_mem_all cyc hcyc)
          have hwt : 1 ≤ cyc.weight := P.weight_pos_of_mem_cycles cyc hcyc
          nlinarith
        have hsum_out_v₀ : arrowSum x {v₀} Finset.univ ≤ 1 := by
          rw [arrowSum_singleton_univ]; exact hout v₀
        have hsum_cycles : arrowSum x {v₀} Finset.univ =
            (P.cycles.map fun cyc ↦ arrowSum cyc.assignment {v₀} Finset.univ).sum := by
          conv_lhs => rw [← hca, PathCycleDecomposition.cycleAssignment_def, arrowSum_list_sum]
          rw [List.map_map]; rfl
        rw [hsum_cycles, hc_list] at hsum_out_v₀
        cases hrest : rest with
        | cons cyc₁ rest' =>
          have h1 := hcyc_ge1 cyc₀ hcyc₀_mem
          have h2 := hcyc_ge1 cyc₁ (hc_list ▸ hrest ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hnn : 0 ≤ (rest'.map fun cyc ↦ arrowSum cyc.assignment {v₀} Finset.univ).sum := by
            refine List.sum_nonneg fun z hz ↦ ?_
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hz
            have hc'_mem : c' ∈ P.cycles :=
              hc_list ▸ hrest ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')
            exact le_trans (by omega) (hcyc_ge1 c' hc'_mem)
          rw [hrest] at hsum_out_v₀
          simp only [List.map_cons, List.sum_cons] at hsum_out_v₀
          omega
        | nil =>
          have hcnt_eq : cyc₀.walk.vertices.tail.count v₀ =
              if v₀ ∈ cyc₀.walk.vertices.tail then 1 else 0 := (isCycle_tail_nodup hc₀_walk).count
          have hcnt1 : cyc₀.walk.vertices.tail.count v₀ = 1 := by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hv₀_mem_all cyc₀ hcyc₀_mem) h)] at hcnt_eq
            exact hcnt_eq
          have hwt1 : cyc₀.weight = 1 := by
            have h3 := hcyc_out cyc₀ hcyc₀_mem
            rw [hcnt1, Nat.cast_one, one_mul] at h3
            rw [hrest] at hsum_out_v₀
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              at hsum_out_v₀
            rw [h3] at hsum_out_v₀
            have hwt := P.weight_pos_of_mem_cycles cyc₀ hcyc₀_mem
            omega
          refine ⟨cyc₀.base, cyc₀.walk, hc₀_walk, fun u v e ↦ ?_⟩
          rw [← hca, PathCycleDecomposition.cycleAssignment_def, hc_list, hrest]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [WeightedClosedWalk.assignment_def, hwt1]
  · rintro (rfl | ⟨p, hp, hx⟩ | ⟨a, cyc, hc, hx⟩)
    · exact ⟨fun _ ↦ 0, fun _ ↦ 1, satisfiesPathCycleElement_of_zero N⟩
    · by_cases hlen : p.length = 0
      · have hzero : x = 0 := by
          ext u v e
          rw [hx e]
          have hemp : p.arrows = [] := ArrowWalk.arrows_eq_nil_iff.mpr hlen
          exact walkAssignment_eq_zero_of_notMem p 1 (by simp [hemp])
        subst hzero
        exact ⟨fun _ ↦ 0, fun _ ↦ 1, satisfiesPathCycleElement_of_zero N⟩
      · have hne_edge : Nonempty (Σ u v : V, N.digraph.AdjHom u v) := by
          have harr : p.arrows ≠ [] := fun h ↦ hlen (ArrowWalk.arrows_eq_nil_iff.mp h)
          obtain ⟨arr, _⟩ := List.exists_mem_of_ne_nil p.arrows harr
          exact ⟨arr⟩
        have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge hne_edge
        obtain ⟨c, d, hpce, _, _⟩ := satisfiesPathCycleElement_of_isPath_exact hst x p hp hx
        exact ⟨c, d, hpce⟩
    · obtain ⟨c, d, hpce, _⟩ := satisfiesPathCycleElement_of_isCycle N x cyc hc hx
      exact ⟨c, d, hpce⟩

end PathCycleElement

end Papers.arxiv_2209_00042

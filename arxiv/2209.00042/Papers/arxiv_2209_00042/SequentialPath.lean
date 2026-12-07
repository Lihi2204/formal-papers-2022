module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.Network

/-!
# Taccari Sequential Path Formulation for Directed $s$–$t$ Paths

Formalizes the Miller–Tucker–Zemlin / Taccari sequential formulation for simple directed $s$–$t$
paths in Section 3.1 of Dias, Williams, Mumey, and Tomescu
(`arXiv:2209.00042v4`), together with arrow-walk vertex-position and out-degree sum helpers used in
`PathCycleElement`:

1. **Arrow-walk and pseudo-distance helpers**: `d_add_length_le_of_pos_arrows`,
   `sum_out_walkAssignment`, `isPath_idxOf_lt_of_mem_arrows`, and `map_fst_arrows_eq_dropLast`.
2. **Taccari sequential formulation (`SatisfiesSequentialPath`)**: equivalence
   `satisfiesSequentialPath_iff_isPath` between feasible binary unit $s$–$t$ flows with
   pseudo-distance ordering `d` and simple $s$–$t$ paths `ArrowWalk.IsPath`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.1,
   (lines 308–315).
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

/-- Along any walk whose arrows all have `x e = 1` and target `c v = 0`, pseudo-distances `d`
increase by at least the walk length. -/
theorem d_add_length_le_of_pos_arrows {V : Type*} {D : Digraph V}
    (x : Assignment D.AdjHom ℤ) (c d : V → ℤ)
    (hstep : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), x e = 1 → c v = 0 → d u + 1 ≤ d v) :
    ∀ {a b : V} (q : ArrowWalk D.AdjHom a b),
      (∀ arr ∈ q.arrows, x arr.2.2 = 1) →
      (∀ arr ∈ q.arrows, c arr.2.1 = 0) →
      d a + (q.length : ℤ) ≤ d b
  | _, _, .nil _, _, _ => by simp
  | _, _, .cons q e, hx, hc => by
    rw [ArrowWalk.arrows_cons] at hx hc
    have hq := d_add_length_le_of_pos_arrows x c d hstep q
      (fun arr harr ↦ hx arr (List.mem_append_left _ harr))
      (fun arr harr ↦ hc arr (List.mem_append_left _ harr))
    have he_x : x e = 1 := hx ⟨_, _, e⟩ (List.mem_append_right _ (List.mem_singleton_self _))
    have he_c : c _ = 0 := hc ⟨_, _, e⟩ (List.mem_append_right _ (List.mem_singleton_self _))
    have hs := hstep e he_x he_c
    change d _ + ((q.length + 1 : ℕ) : ℤ) ≤ d _
    omega

/-- Total outgoing `walkAssignment p q` value from vertex `u` equals `q` times the number of times
`u` appears among the non-final vertices `p.vertices.dropLast`. -/
theorem sum_out_walkAssignment {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {s : V} :
    ∀ {t : V} (p : ArrowWalk D.AdjHom s t) (q : ℤ) (u : V),
      (∑ v : V, ∑ e : D.AdjHom u v, walkAssignment p q e) =
        (p.vertices.dropLast.count u : ℤ) * q := by
  intro t p q u
  induction p with
  | nil => simp [walkAssignment_nil]
  | @cons y z r e ih =>
    change ArrowWalk D.AdjHom s y at r
    change D.AdjHom y z at e
    rw [walkAssignment_cons]
    have hsum : (∑ v : V, ∑ e' : D.AdjHom u v,
          (walkAssignment r q + Assignment.single e q) e') =
        (∑ v : V, ∑ e' : D.AdjHom u v, walkAssignment r q e') +
          (∑ v : V, ∑ e' : D.AdjHom u v, Assignment.single e q e') := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hsum, ih, sum_sum_single_out]
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    have hdrop : r.vertices.dropLast ++ [y] = r.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ s y r
    have hcnt : r.vertices.count u =
        r.vertices.dropLast.count u + (if u = y then 1 else 0) := by
      conv_lhs => rw [← hdrop, List.count_append]
      by_cases huy : u = y <;> simp [huy, Ne.symm]
    rw [hcnt]
    by_cases huy : u = y <;> simp [huy, add_mul]

/-- In any simple directed path `p`, every traversed arrow `(u, v)` has both endpoints in
`p.vertices` with `p.vertices.idxOf u < p.vertices.idxOf v`. -/
theorem isPath_idxOf_lt_of_mem_arrows {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {s t : V} (p : ArrowWalk Q s t) :
    p.IsPath →
      ∀ {u v : V} {e : Q u v}, (⟨u, v, e⟩ : Σ a b : V, Q a b) ∈ p.arrows →
        u ∈ p.vertices ∧ v ∈ p.vertices ∧ p.vertices.idxOf u < p.vertices.idxOf v := by
  induction p with
  | nil => intro _ u v e he; simp at he
  | @cons y z q e₀ ih =>
    change ArrowWalk Q s y at q
    change Q y z at e₀
    intro hp u v e he
    have hq_path : q.IsPath := hp.of_cons
    have hz_not : z ∉ q.vertices := hp.target_notMem_vertices_of_cons
    have hvert : (q.cons e₀).vertices = q.vertices ++ [z] := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · obtain ⟨huq, hvq, hlt⟩ := ih hq_path he
      rw [hvert]
      refine ⟨List.mem_append_left _ huq, List.mem_append_left _ hvq, ?_⟩
      rwa [List.idxOf_append_of_mem huq, List.idxOf_append_of_mem hvq]
    · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.mp he
      obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he')
      have hyq : u ∈ q.vertices := @Quiver.Path.end_mem_vertices V ⟨Q⟩ s u q
      rw [hvert]
      refine ⟨List.mem_append_left _ hyq, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [List.idxOf_append_of_mem hyq, List.idxOf_append_of_notMem hz_not,
        List.idxOf_cons_self, add_zero]
      exact List.idxOf_lt_length_iff.mpr hyq

/-- The sources of the arrows traversed by a walk `p` form `p.vertices.dropLast`. -/
theorem map_fst_arrows_eq_dropLast {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : ArrowWalk Q s t) : p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons y z q e ih =>
    change ArrowWalk Q s y at q
    change Q y z at e
    rw [ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih,
      ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    dsimp only
    exact @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s y q

end Helpers

section SequentialPath

/-- Taccari sequential path formulation: `x` is a binary edge selection satisfying unit `s`–`t`
flow conservation, and `d` is a positive integer vertex ordering strictly increasing along every
selected edge. -/
def SatisfiesSequentialPath {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (d : V → ℤ) : Prop :=
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
  (∀ v : V, excessAt x v =
    @ite ℤ (v = N.source) (Classical.propDecidable _) (-1) 0 +
      @ite ℤ (v = N.sink) (Classical.propDecidable _) 1 0) ∧
  (∀ v : V, 1 ≤ d v) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1))

/-- Definitional equality for `SatisfiesSequentialPath`. -/
theorem satisfiesSequentialPath_def {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (d : V → ℤ) :
    SatisfiesSequentialPath N x d =
      ((∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
       (∀ v : V, excessAt x v =
         @ite ℤ (v = N.source) (Classical.propDecidable _) (-1) 0 +
           @ite ℤ (v = N.sink) (Classical.propDecidable _) 1 0) ∧
       (∀ v : V, 1 ≤ d v) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1))) := by rfl

/-- Characterization of `SatisfiesSequentialPath`. -/
theorem satisfiesSequentialPath_iff {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (d : V → ℤ) :
    SatisfiesSequentialPath N x d ↔
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
      (∀ v : V, excessAt x v =
        @ite ℤ (v = N.source) (Classical.propDecidable _) (-1) 0 +
          @ite ℤ (v = N.sink) (Classical.propDecidable _) 1 0) ∧
      (∀ v : V, 1 ≤ d v) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1)) := by rfl

/-- Any simple directed `s`–`t` path `p` (when `s ≠ t`) admits a pseudo-distance assignment `d`
satisfying `SatisfiesSequentialPath`. -/
theorem satisfiesSequentialPath_of_isPath {V : Type*} [Fintype V] {N : FlowNetwork V}
    (hst : N.source ≠ N.sink) (x : Assignment N.digraph.AdjHom ℤ)
    (p : ArrowWalk N.digraph.AdjHom N.source N.sink) (hp : p.IsPath)
    (hx : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment p 1 e) :
    ∃ d : V → ℤ, SatisfiesSequentialPath N x d := by
  classical
  let d : V → ℤ := fun v ↦ if v ∈ p.vertices then (p.vertices.idxOf v : ℤ) + 1 else 1
  refine ⟨d, ?_⟩
  rw [satisfiesSequentialPath_iff]
  have hx_eq : x = walkAssignment p 1 := by ext u v e; exact hx e
  refine ⟨fun u v e ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun u v e ↦ ?_⟩
  · rw [hx e, isBinary_int_iff]
    by_cases he : (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ p.arrows
    · right; exact walkAssignment_eq_of_mem hp.nodup_arrows 1 he
    · left; exact walkAssignment_eq_zero_of_notMem p 1 he
  · rw [hx_eq, excessAt_walkAssignment]
    split_ifs <;> omega
  · dsimp only [d]; split_ifs <;> omega
  · by_cases he : (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ p.arrows
    · have hxe : x e = 1 := by rw [hx e]; exact walkAssignment_eq_of_mem hp.nodup_arrows 1 he
      obtain ⟨hu, hv, hlt⟩ := isPath_idxOf_lt_of_mem_arrows p hp he
      have hdu : d u = (p.vertices.idxOf u : ℤ) + 1 := by dsimp only [d]; simp [hu]
      have hdv : d v = (p.vertices.idxOf v : ℤ) + 1 := by dsimp only [d]; simp [hv]
      rw [hxe, sub_self, mul_zero, add_zero, hdu, hdv]
      omega
    · have hxe : x e = 0 := by rw [hx e]; exact walkAssignment_eq_zero_of_notMem p 1 he
      have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨N.source, N.sink, hst⟩
      have hdu_le : d u ≤ (Fintype.card V : ℤ) - 1 := by
        dsimp only [d]
        split_ifs with hu
        · have hlen_le : p.vertices.length ≤ Fintype.card V :=
            List.Nodup.length_le_card ((ArrowWalk.isPath_def p).mp hp)
          have hne_snk : u ≠ N.sink := fun h ↦ N.isSink_sink v (h ▸ e.down)
          have hdrop_eq : p.vertices.dropLast ++ [N.sink] = p.vertices :=
            @Quiver.Path.dropLast_append_end_eq V ⟨N.digraph.AdjHom⟩ N.source N.sink p
          have hu_drop : u ∈ p.vertices.dropLast := by
            rw [← hdrop_eq, List.mem_append, List.mem_singleton] at hu
            exact hu.resolve_right hne_snk
          have hidx_lt : p.vertices.idxOf u < p.vertices.dropLast.length := by
            conv_lhs => rw [← hdrop_eq, List.idxOf_append_of_mem hu_drop]
            exact List.idxOf_lt_length_iff.mpr hu_drop
          have hdrop_len : p.vertices.dropLast.length + 1 = p.vertices.length := by
            have h := congrArg List.length hdrop_eq
            rw [List.length_append, List.length_singleton] at h
            exact h
          omega
        · omega
      have hdv_ge : 1 ≤ d v := by dsimp only [d]; split_ifs <;> omega
      rw [hxe]
      simp only [zero_sub, mul_neg, mul_one]
      omega

/-- Equivalence between Taccari's sequential path formulation and simple `s`–`t` paths. -/
theorem satisfiesSequentialPath_iff_isPath {V : Type*} [Fintype V] {N : FlowNetwork V}
    (hst : N.source ≠ N.sink) (x : Assignment N.digraph.AdjHom ℤ) :
    (∃ d : V → ℤ, SatisfiesSequentialPath N x d) ↔
      ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink, p.IsPath ∧
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = walkAssignment p 1 e := by
  classical
  constructor
  · rintro ⟨d, hseq⟩
    rw [satisfiesSequentialPath_iff] at hseq
    obtain ⟨hx_bin, hbal, _, hstep⟩ := hseq
    have hx01 : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e = 0 ∨ x e = 1 :=
      fun _ _ e ↦ (isBinary_int_iff (x e)).mp (hx_bin e)
    have hx_nonneg : 0 ≤ x := fun _ _ e ↦ by
      change (0 : ℤ) ≤ x e; rcases hx01 e with h | h <;> omega
    have hx_le : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x e ≤ 1 :=
      fun _ _ e ↦ by rcases hx01 e with h | h <;> omega
    obtain ⟨P, _, _, _⟩ :=
      exists_pathCycleDecomposition (f := x) ⊤ hx_nonneg fun _ _ _ ↦ AddSubgroup.mem_top _
    have hcyc_nil : P.cycles = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro c hc
      have hmono := d_add_length_le_of_pos_arrows x (fun _ ↦ 0) d
        (fun u v e hxe _ ↦ by
          have hs := hstep e; rw [hxe, sub_self, mul_zero, add_zero] at hs; exact hs)
        c.walk
        (fun arr harr ↦ by
          have hpos := P.pos_of_mem_arrows_of_mem_cycles hc harr
          rcases hx01 arr.2.2 with h0 | h1 <;> omega)
        (fun _ _ ↦ rfl)
      have hlen_pos := isCycle_length_pos (P.isCycle_walk c hc)
      omega
    have hpa : P.pathAssignment = x := by
      have hca : P.cycleAssignment = 0 := by
        rw [PathCycleDecomposition.cycleAssignment_def, hcyc_nil]; simp
      have htot := P.pathAssignment_add_cycleAssignment
      rwa [hca, add_zero] at htot
    have hps : ∀ p ∈ P.paths, p.source = N.source ∧ p.target = N.sink := by
      intro p hp
      have hs_neg := P.excessAt_source_neg p hp
      have ht_pos := P.excessAt_target_pos p hp
      rw [hbal p.source] at hs_neg
      rw [hbal p.target] at ht_pos
      constructor <;> split_ifs at * <;> omega
    have hex_s := P.excessAt_eq_sum_sub_sum N.source
    rw [hbal N.source] at hex_s
    simp only [hst, ite_true, ite_false, add_zero] at hex_s
    have hf1 : P.paths.filter (fun p ↦ p.target = N.source) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp heq
      exact hst ((hps p hp).2 ▸ (decide_eq_true_eq.mp heq).symm)
    have hf2 : P.paths.filter (fun p ↦ p.source = N.source) = P.paths := by
      rw [List.filter_eq_self]
      intro p hp
      exact decide_eq_true (hps p hp).1
    rw [hf1, hf2, List.map_nil, List.sum_nil, zero_sub] at hex_s
    have hp_w : ∀ p ∈ P.paths, p.weight = 1 :=
      fun p hp ↦ P.weight_eq_one_of_mem_paths hx_le hp
    have hpaths_single : ∃ p₀ : WeightedWalk N.digraph.AdjHom ℤ,
        P.paths = [p₀] ∧ p₀.weight = 1 := by
      cases hp : P.paths with
      | nil => simp [hp] at hex_s
      | cons p₀ rest =>
        have hp₀_w : p₀.weight = 1 := hp_w p₀ (hp ▸ List.mem_cons_self)
        cases rest with
        | nil => exact ⟨p₀, rfl, hp₀_w⟩
        | cons p₁ rest' =>
          have hp₁_w : p₁.weight = 1 :=
            hp_w p₁ (hp ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hrest_nn : 0 ≤ (rest'.map WeightedWalk.weight).sum := by
            refine List.sum_nonneg fun z hz ↦ ?_
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
            exact (P.weight_pos_of_mem_paths q
              (hp ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))).le
          rw [hp] at hex_s
          simp only [List.map_cons, List.sum_cons] at hex_s
          omega
    obtain ⟨p₀, hp₀_eq, hp₀_w⟩ := hpaths_single
    have hp₀_mem : p₀ ∈ P.paths := hp₀_eq ▸ List.mem_cons_self
    obtain ⟨hsrc, hdst⟩ := hps p₀ hp₀_mem
    have hp₀_path := P.isPath_walk p₀ hp₀_mem
    rcases p₀ with ⟨ps, pt, pw, pwt⟩
    dsimp only at hsrc hdst hp₀_w hp₀_path
    subst hsrc hdst hp₀_w
    refine ⟨pw, hp₀_path, fun u v e ↦ ?_⟩
    rw [← hpa, PathCycleDecomposition.pathAssignment_def, hp₀_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [WeightedWalk.assignment_def]
  · rintro ⟨p, hp, hx⟩
    exact satisfiesSequentialPath_of_isPath hst x p hp hx

end SequentialPath

end Papers.arxiv_2209_00042

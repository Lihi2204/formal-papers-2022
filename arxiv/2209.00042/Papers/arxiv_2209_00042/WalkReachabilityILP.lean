module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.WalkReachabilityLin

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Repaired Walk-Reachability ILP Models 3 and 4

Formalizes the repaired ILP formulations of Appendices C and D of Dias, Williams, Mumey, and
Tomescu (`arXiv:2209.00042v4`):

1. **Repaired Model 3**: `SatisfiesRepairedModPW` and
   `hasFDT_iff_exists_repairedModPW`, characterizing `k`-FDT (including the empty-edge case).
2. **Repaired Model 4**: `SatisfiesRepairedModPWII` and
   `hasFDW_iff_exists_repairedModPWII`, characterizing `k`-FDW via power-of-two weight
   linearization (including the empty-edge case).
3. **Shared decomposition and bounding helpers** used in `WalkReachabilityExactK`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Appendices C–D
  (lines 849–913).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section Helpers

private lemma int_cast_isBinary_iff (y : ℤ) :
    Optimization.IsBinary (y : ℝ) ↔ y = 0 ∨ y = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Int.cast_eq_zero.mp h)
    · exact Or.inr (by exact_mod_cast h)
  · rintro (rfl | rfl) <;> simp

private lemma list_sum_map_filter_eq {α : Type*} (L : List α) (p : α → Bool) (f : α → ℤ)
    (hz : ∀ a ∈ L, p a = false → f a = 0) :
    ((L.filter p).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun b hb ↦ hz b (List.mem_cons_of_mem a hb)
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih']
      rw [hz a List.mem_cons_self hp, zero_add]
    · simp [hp, List.map_cons, List.sum_cons, ih']

private lemma flowDecomposition_of_zero_or_walk {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) (k : ℕ) (P : ArrowWalk N.digraph.AdjHom N.source N.sink → Prop)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (hw_pos : ∀ i : Fin k, 0 < w i)
    (hwalk : ∀ i : Fin k, x i = 0 ∨
      ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
        P p ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2)
    (hsum : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i) :
    ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ j : Fin m,
      ∃ (h1 : (D.walks j).1 = N.source) (h2 : (D.walks j).2.1 = N.sink),
        P (h1 ▸ h2 ▸ (D.walks j).2.2) := by
  classical
  let L : List (Fin k) := (List.finRange k).filter fun i ↦ decide (x i ≠ 0)
  have hm : L.length ≤ k := (List.length_filter_le _ _).trans (List.length_finRange.le)
  have hne : ∀ i ∈ L, x i ≠ 0 := fun i hi ↦ by simpa [L] using (List.mem_filter.mp hi).2
  have hcomp : ∀ j : Fin L.length,
      ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
        P p ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x L[j.1] a.2.2 := by
    intro j
    rcases hwalk L[j.1] with hx0 | hp
    · exact absurd hx0 (hne _ (List.getElem_mem j.isLt))
    · exact hp
  let walks : Fin L.length → Σ a b : V, ArrowWalk N.digraph.AdjHom a b :=
    fun j ↦ ⟨N.source, N.sink, (hcomp j).choose⟩
  let weights : Fin L.length → ℕ := fun j ↦ (w L[j.1]).toNat
  have hw_nat_pos : ∀ j : Fin L.length, 0 < weights j := fun j ↦ by
    have := hw_pos L[j.1]; dsimp only [weights]; omega
  have hsum_eq : (∑ j : Fin L.length, walkAssignment (walks j).2.2 (weights j : ℤ)) =
      N.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, N.intFlow_apply, hsum e]
    have hterm : ∀ j : Fin L.length,
        walkAssignment (walks j).2.2 (weights j : ℤ) e = (x L[j.1] e : ℤ) * w L[j.1] := by
      intro j; dsimp only [walks, weights]
      rw [walkAssignment_eq_count', Int.toNat_of_nonneg (hw_pos L[j.1]).le,
        (hcomp j).choose_spec.2 ⟨u, v, e⟩]
      ring
    simp only [hterm]
    rw [← list_sum_map_eq_sum_fin L (fun i ↦ (x i e : ℤ) * w i),
      list_sum_map_filter_eq (List.finRange k) (fun i ↦ decide (x i ≠ 0))
        (fun i ↦ (x i e : ℤ) * w i) (fun i _ hi ↦ by
          have hxi : x i = 0 := not_ne_iff.mp (of_decide_eq_false hi)
          simp [hxi]),
      list_sum_map_eq_sum_fin (List.finRange k) (fun i ↦ (x i e : ℤ) * w i)]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast List.length_finRange j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨Fin.cast List.length_finRange.symm i, Finset.mem_univ _, by ext; rfl⟩)
      (fun j _ ↦ by simp)
  exact ⟨L.length, hm, ⟨walks, weights, hw_nat_pos, hsum_eq⟩,
    fun j ↦ ⟨rfl, rfl, (hcomp j).choose_spec.1⟩⟩

private lemma sum_decomp_pad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) {m k : ℕ} (hm : m ≤ k) (D : FlowDecomposition N m)
    {u v : V} (e : N.digraph.AdjHom u v) :
    (∑ i : Fin k,
      ((if h : i.1 < m then (D.walks ⟨i.1, h⟩).2.2.arrows.count ⟨u, v, e⟩ else 0 : ℕ) : ℤ) *
        (if h : i.1 < m then (D.weights ⟨i.1, h⟩ : ℤ) else 1)) = (N.flow e : ℤ) := by
  have hDe := congrFun (congrFun (congrFun D.sum_eq u) v) e
  rw [assignment_fin_sum_apply] at hDe
  rw [← N.intFlow_apply, ← hDe]
  let fsum : ℕ → ℤ := fun n ↦
    if h : n < m then
      ((D.walks ⟨n, h⟩).2.2.arrows.count ⟨u, v, e⟩ : ℤ) * (D.weights ⟨n, h⟩ : ℤ)
    else 0
  have hLHS : (∑ i : Fin k,
      ((if h : i.1 < m then (D.walks ⟨i.1, h⟩).2.2.arrows.count ⟨u, v, e⟩ else 0 : ℕ) : ℤ) *
        (if h : i.1 < m then (D.weights ⟨i.1, h⟩ : ℤ) else 1)) =
      ∑ n ∈ Finset.range k, fsum n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [fsum]
    split_ifs <;> simp
  have hRHS : (∑ i : Fin m, walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e) =
      ∑ n ∈ Finset.range m, fsum n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [fsum]
    simp only [Fin.isLt, ↓reduceDIte, walkAssignment_eq_count']
    ring
  rw [hLHS, hRHS]
  refine (Finset.sum_subset (Finset.range_mono hm) fun n _ hn_not ↦ ?_).symm
  rw [Finset.mem_range] at hn_not
  simp [fsum, hn_not]

private lemma empty_edge_hasFDT {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hEmpty : IsEmpty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) : HasFDT N k := by
  refine ⟨0, Nat.zero_le k, ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩,
    fun i ↦ Fin.elim0 i⟩
  ext u v e
  exact False.elim (hEmpty.false ⟨u, v, e⟩)

private lemma empty_edge_hasFDW {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hEmpty : IsEmpty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) : HasFDW N k :=
  hasFDW_of_hasFDT (empty_edge_hasFDT N hEmpty k)

private lemma empty_edge_repairedWalkReachLin {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) (hEmpty : IsEmpty (Σ u v : V, N.digraph.AdjHom u v)) (M_in : ℤ) :
    SatisfiesRepairedWalkReachLin N.digraph N.source N.sink M_in 0
      (fun v ↦ if v = N.source then 1 else 0) 0 0 := by
  have : Nonempty V := ⟨N.source⟩
  rw [satisfiesRepairedWalkReachLin_iff]
  refine ⟨by simp, fun v _ _ ↦ by simp [excessAt_def], by simp,
    fun v ↦ by split_ifs <;> [exact Fintype.card_pos; exact Nat.zero_le _],
    fun v hv ↦ by simp [hv],
    fun _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
    fun _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
    fun v _ ↦ by simp, fun v _ ↦ by simp, fun v _ ↦ by simp,
    fun _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩)⟩

/-- Any component weight `w i` satisfying `SatisfiesProdLin N.maxEdgeFlow` and
`∑ i, pi i e = N.flow e` on a flow network with at least one edge is bounded above by
`N.maxEdgeFlow`. -/
lemma le_maxEdgeFlow_of_prodLin {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v))
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (hpi_nn : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e)
    (hprod : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e))
    (hsum : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (∑ i : Fin k, pi i e) = (N.flow e : ℤ))
    (i : Fin k) : w i ≤ (N.maxEdgeFlow : ℤ) := by
  obtain ⟨u₀, v₀, e₀⟩ := hedge
  have hsat := (satisfiesProdLin_iff _ _ _ _).mp (hprod i e₀)
  rcases hsat with ⟨hxbin, h1, h2, h3⟩
  have hpi_le : pi i e₀ ≤ (N.flow e₀ : ℤ) := by
    rw [← hsum e₀]
    exact Finset.single_le_sum (fun j _ ↦ hpi_nn j e₀) (Finset.mem_univ i)
  have hflow_le : (N.flow e₀ : ℤ) ≤ N.maxEdgeFlow := Int.ofNat_le.mpr (N.le_maxEdgeFlow e₀)
  have hpi0 := hpi_nn i e₀
  rcases (int_cast_isBinary_iff (x i e₀ : ℤ)).mp hxbin with hx0 | hx1
  · rw [hx0] at h1 h3
    omega
  · rw [hx1] at h3
    omega

/-- A directed walk traversing every arrow at most once is a trail. -/
lemma isTrail_of_count_le_one {V : Type*} [DecidableEq V] {D : Digraph V} {s t : V}
    {p : ArrowWalk D.AdjHom s t}
    (hle : ∀ a : Σ u v : V, D.AdjHom u v, p.arrows.count a ≤ 1) : IsTrail p := by
  rw [isTrail_iff, List.nodup_iff_count_le_one]
  intro a
  exact hle a

/-- If every edge multiplicity in `x` is at most `1`, the incoming `x`-sum at any vertex `v` is at
most the total edge count `|E|`. -/
lemma sum_in_le_card_edges_of_le_one {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (x : Assignment D.AdjHom ℕ)
    (hle : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), x e ≤ 1) (v : V) :
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      (Fintype.card (Σ a b : V, D.AdjHom a b) : ℤ) := by
  have hle1 : (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      ∑ u : V, ∑ _e : D.AdjHom u v, (1 : ℤ) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun e _ ↦ Int.ofNat_le.mpr (hle e)
  have hle2 : (∑ u : V, ∑ _e : D.AdjHom u v, (1 : ℤ)) ≤
      ∑ a : V, ∑ b : V, ∑ _e : D.AdjHom a b, (1 : ℤ) :=
    Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (f := fun b : V ↦ ∑ _e : D.AdjHom a b, (1 : ℤ))
        (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one) (Finset.mem_univ v)
  have hcard : (∑ a : V, ∑ b : V, ∑ _e : D.AdjHom a b, (1 : ℤ)) =
      (Fintype.card (Σ a b : V, D.AdjHom a b) : ℤ) := by
    simp [Fintype.card_sigma]
  exact hle1.trans (hle2.trans hcard.le)

/-- If `x` is edgewise bounded by `N.flow`, the incoming `x`-sum at any vertex `v` is at most
`N.totalEdgeFlow`. -/
lemma sum_in_le_totalEdgeFlow {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℕ)
    (hx : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x e : ℤ) ≤ (N.flow e : ℤ)) (v : V) :
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x e : ℤ)) ≤ (N.totalEdgeFlow : ℤ) := by
  have h1 : (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x e : ℤ)) ≤
      ∑ u : V, ∑ e : N.digraph.AdjHom u v, (N.flow e : ℤ) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun e _ ↦ hx e
  have h2 : (∑ u : V, ∑ e : N.digraph.AdjHom u v, (N.flow e : ℤ)) ≤
      ∑ a : V, ∑ b : V, ∑ e : N.digraph.AdjHom a b, (N.flow e : ℤ) :=
    Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (f := fun b : V ↦ ∑ e : N.digraph.AdjHom a b, (N.flow e : ℤ))
        (fun b _ ↦ Finset.sum_nonneg fun e _ ↦ Int.natCast_nonneg _) (Finset.mem_univ v)
  have htot : (N.totalEdgeFlow : ℤ) =
      ∑ a : V, ∑ b : V, ∑ e : N.digraph.AdjHom a b, (N.flow e : ℤ) := by
    rw [N.totalEdgeFlow_def]
    push_cast
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sigma]
  exact h1.trans (h2.trans htot.symm.le)

end Helpers

section RepairedModels

/-- Repaired Model 3 ( with binary `x_{uvi}`) for `k`-Flow Decomposition into
Trails (`k`-FDT): combines binary `x i e ≤ 1`, `SatisfiesRepairedWalkReachLin` with `M_in = |E|`,
positive weights `w i > 0`, and `SatisfiesProdLin` with `M = maxEdgeFlow`. -/
def SatisfiesRepairedModPW {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
  (∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
    (Fintype.card (Σ u v : V, N.digraph.AdjHom u v) : ℤ) (x i) (d i) (y i) (phi i)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (∑ i : Fin k, pi i e) = (N.flow e : ℤ))

/-- Definitional equality for `SatisfiesRepairedModPW`. -/
theorem satisfiesRepairedModPW_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesRepairedModPW N k x w d y pi phi =
      ((∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
        (∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
          (Fintype.card (Σ u v : V, N.digraph.AdjHom u v) : ℤ) (x i) (d i) (y i) (phi i)) ∧
        (∀ i : Fin k, 0 < w i) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (∑ i : Fin k, pi i e) = (N.flow e : ℤ))) := by rfl

/-- Biconditional characterization for `SatisfiesRepairedModPW`. -/
theorem satisfiesRepairedModPW_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesRepairedModPW N k x w d y pi phi ↔
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
      (∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
        (Fintype.card (Σ u v : V, N.digraph.AdjHom u v) : ℤ) (x i) (d i) (y i) (phi i)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (∑ i : Fin k, pi i e) = (N.flow e : ℤ)) := by rfl

/-- Correctness of repaired Model 3: `N` admits a `k`-FDT if and only if
`SatisfiesRepairedModPW N k` is feasible. -/
theorem hasFDT_iff_exists_repairedModPW {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    HasFDT N k ↔ ∃ x w d y pi phi, SatisfiesRepairedModPW N k x w d y pi phi := by
  classical
  constructor
  · rintro ⟨m, hm, D, hD⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · let x : Fin k → Assignment N.digraph.AdjHom ℕ := fun i ⦃u v⦄ e ↦
        if h : i.1 < m then (D.walks ⟨i.1, h⟩).2.2.arrows.count ⟨u, v, e⟩ else 0
      let w : Fin k → ℤ := fun i ↦
        if h : i.1 < m then (D.weights ⟨i.1, h⟩ : ℤ) else 1
      let pi : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ⦃u v⦄ e ↦ (x i e : ℤ) * w i
      have hst := N.source_ne_sink_of_nonempty_edge hedge
      have hwalk_st : ∀ i : Fin k, (hi : i.1 < m) →
          ∃ pw : ArrowWalk N.digraph.AdjHom N.source N.sink,
            ∀ arr, pw.arrows.count arr = (D.walks ⟨i.1, hi⟩).2.2.arrows.count arr := by
        intro i hi
        rcases hD ⟨i.1, hi⟩ with ⟨hsrc, hdst, _⟩
        rcases hwk : D.walks ⟨i.1, hi⟩ with ⟨a, b, pw⟩
        rw [hwk] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
        exact ⟨pw, fun _ ↦ rfl⟩
      have hx_le1 : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1 := by
        intro i u v e; dsimp only [x]; split_ifs with hi
        · exact List.nodup_iff_count_le_one.mp ((isTrail_iff _).mp (hD ⟨i.1, hi⟩).2.2) ⟨u, v, e⟩
        · exact Nat.zero_le 1
      have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ by
        dsimp only [w]; split_ifs with hi
        · exact Int.natCast_pos.mpr (D.weights_pos ⟨i.1, hi⟩)
        · exact one_pos
      have hpi_nn : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e :=
        fun i u v e ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos i).le
      have hsum_pi : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (∑ i : Fin k, pi i e) = (N.flow e : ℤ) := fun u v e ↦ sum_decomp_pad_eq N hm D e
      have hprod : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e) := by
        intro i u v e
        have hw_le : w i ≤ (N.maxEdgeFlow : ℤ) := by
          dsimp only [w]
          split_ifs with hi
          · obtain ⟨pw, hpw⟩ := hwalk_st i hi
            obtain ⟨⟨u₀, v₀, e₀⟩, he₀⟩ := List.exists_mem_of_ne_nil _ (pw.arrows_ne_nil hst)
            have hcnt1 : 1 ≤ ((D.walks ⟨i.1, hi⟩).2.2.arrows.count ⟨u₀, v₀, e₀⟩ : ℤ) := by
              rw [← hpw ⟨u₀, v₀, e₀⟩]; exact Int.ofNat_le.mpr (List.count_pos_iff.mpr he₀)
            have hle_pi : (D.weights ⟨i.1, hi⟩ : ℤ) ≤ pi i e₀ := by
              dsimp only [pi, x, w]; simp only [hi, ↓reduceDIte]
              exact le_mul_of_one_le_left (Int.natCast_nonneg _) hcnt1
            have hpi_le_flow : pi i e₀ ≤ (N.flow e₀ : ℤ) := by
              rw [← hsum_pi e₀]
              exact Finset.single_le_sum (fun j _ ↦ hpi_nn j e₀) (Finset.mem_univ _)
            exact hle_pi.trans (hpi_le_flow.trans (Int.ofNat_le.mpr (N.le_maxEdgeFlow e₀)))
          · exact Int.ofNat_le.mpr (N.maxEdgeFlow_pos_of_nonempty ⟨⟨u, v, e⟩⟩)
        have hxbin : Optimization.IsBinary ((x i e : ℤ) : ℝ) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hx_le1 i e) with h | h <;> simp [h]
        exact (satisfiesProdLin_iff_eq_mul (hpi_nn i e) (hw_pos i).le hw_le).mpr ⟨hxbin, rfl⟩
      have hMin : (0 : ℤ) < Fintype.card (Σ u v : V, N.digraph.AdjHom u v) :=
        Int.natCast_pos.mpr Fintype.card_pos
      have hreach_i : ∀ i : Fin k, ∃ d y phi,
          SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
            (Fintype.card (Σ u v : V, N.digraph.AdjHom u v) : ℤ) (x i) d y phi := by
        intro i
        rw [satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ hMin (x i)
          (sum_in_le_card_edges_of_le_one (x i) (hx_le1 i)),
          satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink]
        by_cases hi : i.1 < m
        · right
          obtain ⟨pw, hpw⟩ := hwalk_st i hi
          exact ⟨pw, fun ⟨u, v, e⟩ ↦ by rw [hpw]; simp only [x, hi, ↓reduceDIte]⟩
        · left; ext u v e; simp [x, hi]
      refine ⟨x, w, fun i ↦ (hreach_i i).choose, fun i ↦ (hreach_i i).choose_spec.choose, pi,
        fun i ↦ (hreach_i i).choose_spec.choose_spec.choose, ?_⟩
      rw [satisfiesRepairedModPW_iff]
      exact ⟨hx_le1, fun i ↦ (hreach_i i).choose_spec.choose_spec.choose_spec, hw_pos, hpi_nn,
        hprod, hsum_pi⟩
    · have hEmpty : IsEmpty (Σ u v : V, N.digraph.AdjHom u v) := not_nonempty_iff.mp hedge
      refine ⟨0, fun _ ↦ 1, fun _ v ↦ if v = N.source then 1 else 0, 0, 0, 0, ?_⟩
      rw [satisfiesRepairedModPW_iff]
      exact ⟨fun _ _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
        fun _ ↦ empty_edge_repairedWalkReachLin N hEmpty _, fun _ ↦ one_pos,
        fun _ _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
        fun _ _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
        fun _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩)⟩
  · rintro ⟨x, w, d, y, pi, phi, hsat⟩
    rw [satisfiesRepairedModPW_iff] at hsat
    rcases hsat with ⟨hx_le1, hreach, hw_pos, hpi_nn, hprod, hsum_pi⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · have hw_le : ∀ i : Fin k, w i ≤ (N.maxEdgeFlow : ℤ) :=
        le_maxEdgeFlow_of_prodLin N k hedge x w pi hpi_nn hprod hsum_pi
      have hpi_eq : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          pi i e = (x i e : ℤ) * w i := fun i u v e ↦
        ((satisfiesProdLin_iff_eq_mul (hpi_nn i e) (hw_pos i).le (hw_le i)).mp (hprod i e)).2
      have hMin : (0 : ℤ) < Fintype.card (Σ u v : V, N.digraph.AdjHom u v) :=
        Int.natCast_pos.mpr Fintype.card_pos
      have hst := N.source_ne_sink_of_nonempty_edge hedge
      have hwalk : ∀ i : Fin k, x i = 0 ∨
          ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
            IsTrail p ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2 := by
        intro i
        have hraw : ∃ d' y', SatisfiesWalkReachRaw N.digraph N.source N.sink (x i) d' y' :=
          (satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ hMin (x i)
            (sum_in_le_card_edges_of_le_one (x i) (hx_le1 i))).mp ⟨d i, y i, phi i, hreach i⟩
        rcases (satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink
          (x i)).mp hraw with hx0 | ⟨p, hp⟩
        · exact Or.inl hx0
        · exact Or.inr ⟨p, isTrail_of_count_le_one fun a ↦ (hp a).symm ▸ hx_le1 i a.2.2, hp⟩
      have hsum_x : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i := fun u v e ↦ by
        rw [← hsum_pi e]; exact Finset.sum_congr rfl fun i _ ↦ hpi_eq i e
      obtain ⟨m, hm, D, hD⟩ :=
        flowDecomposition_of_zero_or_walk N k IsTrail x w hw_pos hwalk hsum_x
      refine ⟨m, hm, D, fun j ↦ ?_⟩
      have hj := hD j; rcases hwk : D.walks j with ⟨a, b, pw⟩; rw [hwk] at hj
      rcases hj with ⟨h1, h2, htr⟩; dsimp only at h1 h2 htr; subst h1 h2
      exact ⟨rfl, rfl, by simpa using htr⟩
    · exact empty_edge_hasFDT N (not_nonempty_iff.mp hedge) k

/-- Repaired Model 4 ( with power-of-two product linearization) for `k`-Flow
Decomposition into Walks (`k`-FDW): combines `SatisfiesRepairedWalkReachLin` with
`M_in = totalEdgeFlow`, binary bit decomposition of `w i ≤ maxEdgeFlow`, and `SatisfiesProdLin`
with `M = f_{uv}` for each bit product `zeta i j * x i e`. -/
def SatisfiesRepairedModPWII {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
    (N.totalEdgeFlow : ℤ) (x i) (d i) (y i) (phi i)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k,
    w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    Optimization.IsBinary ((zeta i j : ℤ) : ℝ)) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    (N.flow e : ℤ) =
      ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * varphi i j e)

/-- Definitional equality for `SatisfiesRepairedModPWII`. -/
theorem satisfiesRepairedModPWII_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesRepairedModPWII N k x w d y zeta varphi phi =
      ((∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
          (N.totalEdgeFlow : ℤ) (x i) (d i) (y i) (phi i)) ∧
        (∀ i : Fin k, 0 < w i) ∧
        (∀ i : Fin k,
          w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          Optimization.IsBinary ((zeta i j : ℤ) : ℝ)) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
            SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) =
            ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
              (2 : ℤ) ^ j.1 * varphi i j e)) := by rfl

/-- Biconditional characterization for `SatisfiesRepairedModPWII`. -/
theorem satisfiesRepairedModPWII_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesRepairedModPWII N k x w d y zeta varphi phi ↔
      (∀ i : Fin k, SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
        (N.totalEdgeFlow : ℤ) (x i) (d i) (y i) (phi i)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k,
        w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        Optimization.IsBinary ((zeta i j : ℤ) : ℝ)) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) =
          ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
            (2 : ℤ) ^ j.1 * varphi i j e) := by rfl

/-- Correctness of repaired Model 4: `N` admits a `k`-FDW if and only if
`SatisfiesRepairedModPWII N k` is feasible. -/
theorem hasFDW_iff_exists_repairedModPWII {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    HasFDW N k ↔
      ∃ x w d y zeta varphi phi, SatisfiesRepairedModPWII N k x w d y zeta varphi phi := by
  classical
  constructor
  · rintro ⟨m, hm, D, hD⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · obtain ⟨u₀, v₀, e₀⟩ := hedge
      have hst := N.source_ne_sink_of_nonempty_edge ⟨⟨u₀, v₀, e₀⟩⟩
      let x : Fin k → Assignment N.digraph.AdjHom ℕ := fun i ⦃u v⦄ e ↦
        if h : i.1 < m then (D.walks ⟨i.1, h⟩).2.2.arrows.count ⟨u, v, e⟩ else 0
      let w : Fin k → ℤ := fun i ↦
        if h : i.1 < m then (D.weights ⟨i.1, h⟩ : ℤ) else 1
      have hwalk_st : ∀ i : Fin k, (hi : i.1 < m) →
          ∃ pw : ArrowWalk N.digraph.AdjHom N.source N.sink,
            ∀ arr, pw.arrows.count arr = (D.walks ⟨i.1, hi⟩).2.2.arrows.count arr := by
        intro i hi
        rcases hD ⟨i.1, hi⟩ with ⟨hsrc, hdst⟩
        rcases hwk : D.walks ⟨i.1, hi⟩ with ⟨a, b, pw⟩
        rw [hwk] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
        exact ⟨pw, fun _ ↦ rfl⟩
      have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ by
        dsimp only [w]; split_ifs with hi
        · exact Int.natCast_pos.mpr (D.weights_pos ⟨i.1, hi⟩)
        · exact one_pos
      have hsum_xw : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i :=
        fun u v e ↦ (sum_decomp_pad_eq N hm D e).symm
      have hw_bit : ∀ i : Fin k,
          ∃ b : Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ,
            (∀ j, Optimization.IsBinary (b j : ℝ)) ∧
            w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * b j := by
        intro i
        have hw_le : w i ≤ (N.maxEdgeFlow : ℤ) := by
          dsimp only [w]; split_ifs with hi
          · obtain ⟨pw, hpw⟩ := hwalk_st i hi
            obtain ⟨⟨a, b, e₁⟩, he₁⟩ := List.exists_mem_of_ne_nil _ (pw.arrows_ne_nil hst)
            have hcnt1 : 1 ≤ ((D.walks ⟨i.1, hi⟩).2.2.arrows.count ⟨a, b, e₁⟩ : ℤ) := by
              rw [← hpw ⟨a, b, e₁⟩]; exact Int.ofNat_le.mpr (List.count_pos_iff.mpr he₁)
            have hle_mul : (D.weights ⟨i.1, hi⟩ : ℤ) ≤ (x i e₁ : ℤ) * w i := by
              dsimp only [x, w]; simp only [hi, ↓reduceDIte]
              exact le_mul_of_one_le_left (Int.natCast_nonneg _) hcnt1
            have hle_sum : (x i e₁ : ℤ) * w i ≤ (N.flow e₁ : ℤ) := by
              rw [hsum_xw e₁]
              exact Finset.single_le_sum
                (fun l _ ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos l).le) (Finset.mem_univ _)
            exact hle_mul.trans (hle_sum.trans (Int.ofNat_le.mpr (N.le_maxEdgeFlow e₁)))
          · exact Int.ofNat_le.mpr (N.maxEdgeFlow_pos_of_nonempty ⟨⟨u₀, v₀, e₀⟩⟩)
        obtain ⟨b, _, hb_bin, hb_eq, _⟩ := (exists_pow2_prod_linearization (w i) 1
          (N.maxEdgeFlow : ℤ) 1 (w i) (hw_pos i).le hw_le zero_le_one le_rfl).mpr
          (mul_one _).symm
        exact ⟨b, hb_bin, hb_eq⟩
      let zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ := fun i ↦ (hw_bit i).choose
      let varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ :=
        fun i j ⦃u v⦄ e ↦ zeta i j * (x i e : ℤ)
      have hzeta_bin : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          Optimization.IsBinary ((zeta i j : ℤ) : ℝ) := fun i ↦ (hw_bit i).choose_spec.1
      have hw_eq : ∀ i : Fin k,
          w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j :=
        fun i ↦ (hw_bit i).choose_spec.2
      have hx_le_flow : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (x i e : ℤ) ≤ (N.flow e : ℤ) := fun i u v e ↦
        (le_mul_of_one_le_right (Int.natCast_nonneg _) (hw_pos i)).trans
          ((Finset.single_le_sum (f := fun l ↦ (x l e : ℤ) * w l)
            (fun l _ ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos l).le)
            (Finset.mem_univ i)).trans (hsum_xw e).symm.le)
      have hvarphi_nn : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e := fun i j u v e ↦ by
        have hznn : 0 ≤ zeta i j := by
          rcases (int_cast_isBinary_iff (zeta i j)).mp (hzeta_bin i j) with h0 | h1 <;> omega
        exact mul_nonneg hznn (Int.natCast_nonneg _)
      have hvarphi_prod : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
            SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e) :=
        fun i j u v e ↦ (satisfiesProdLin_iff_eq_mul (hvarphi_nn i j e) (Int.natCast_nonneg _)
          (hx_le_flow i e)).mpr ⟨hzeta_bin i j, rfl⟩
      have hflow_sum : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) =
            ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
              (2 : ℤ) ^ j.1 * varphi i j e := fun u v e ↦ by
        rw [hsum_xw e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm (x i e : ℤ) (w i), hw_eq i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [varphi]; ring
      have htot_pos : (0 : ℤ) < N.totalEdgeFlow :=
        Int.natCast_pos.mpr (lt_of_lt_of_le (N.flow_pos e₀) (N.le_totalEdgeFlow e₀))
      have hreach_i : ∀ i : Fin k, ∃ d y phi,
          SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
            (N.totalEdgeFlow : ℤ) (x i) d y phi := by
        intro i
        rw [satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ htot_pos (x i)
          (sum_in_le_totalEdgeFlow N (x i) (hx_le_flow i)),
          satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink]
        by_cases hi : i.1 < m
        · right
          obtain ⟨pw, hpw⟩ := hwalk_st i hi
          exact ⟨pw, fun ⟨u, v, e⟩ ↦ by rw [hpw]; simp only [x, hi, ↓reduceDIte]⟩
        · left; ext u v e; simp [x, hi]
      refine ⟨x, w, fun i ↦ (hreach_i i).choose, fun i ↦ (hreach_i i).choose_spec.choose,
        zeta, varphi, fun i ↦ (hreach_i i).choose_spec.choose_spec.choose, ?_⟩
      rw [satisfiesRepairedModPWII_iff]
      exact ⟨fun i ↦ (hreach_i i).choose_spec.choose_spec.choose_spec, hw_pos, hw_eq,
        hzeta_bin, hvarphi_nn, hvarphi_prod, hflow_sum⟩
    · have hEmpty : IsEmpty (Σ u v : V, N.digraph.AdjHom u v) := not_nonempty_iff.mp hedge
      refine ⟨0, fun _ ↦ 1, fun _ v ↦ if v = N.source then 1 else 0, 0,
        fun _ j ↦ if j.1 = 0 then 1 else 0, 0, 0, ?_⟩
      rw [satisfiesRepairedModPWII_iff]
      exact ⟨fun _ ↦ empty_edge_repairedWalkReachLin N hEmpty _, fun _ ↦ one_pos,
        fun _ ↦ by rw [Fin.sum_univ_succ]; simp, fun _ _ ↦ by split_ifs <;> simp,
        fun _ _ _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
        fun _ _ _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩),
        fun _ _ e ↦ False.elim (hEmpty.false ⟨_, _, e⟩)⟩
  · rintro ⟨x, w, d, y, zeta, varphi, phi, hsat⟩
    rw [satisfiesRepairedModPWII_iff] at hsat
    rcases hsat with ⟨hreach, hw_pos, hw_eq, _, hvarphi_nn, hvarphi_prod, hflow_sum⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · obtain ⟨u₀, v₀, e₀⟩ := hedge
      have hx_le_flow : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (x i e : ℤ) ≤ (N.flow e : ℤ) := by
        intro i u v e
        let j0 : Fin (Nat.log 2 N.maxEdgeFlow + 1) := ⟨0, Nat.succ_pos _⟩
        rcases (satisfiesProdLin_iff _ _ _ _).mp (hvarphi_prod i j0 e) with ⟨hzbin, h1, _, h3⟩
        have hvp0 := hvarphi_nn i j0 e
        rcases (int_cast_isBinary_iff (zeta i j0)).mp hzbin with hz0 | hz1
        · rw [hz0] at h1 h3; omega
        · rw [hz1] at h1 h3; omega
      have hvarphi_eq : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), varphi i j e = zeta i j * (x i e : ℤ) :=
        fun i j u v e ↦ ((satisfiesProdLin_iff_eq_mul (hvarphi_nn i j e) (Int.natCast_nonneg _)
          (hx_le_flow i e)).mp (hvarphi_prod i j e)).2
      have hsum_x : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i := fun u v e ↦ by
        rw [hflow_sum e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm (x i e : ℤ) (w i), hw_eq i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hvarphi_eq i j e]; ring
      have htot_pos : (0 : ℤ) < N.totalEdgeFlow :=
        Int.natCast_pos.mpr (lt_of_lt_of_le (N.flow_pos e₀) (N.le_totalEdgeFlow e₀))
      have hst := N.source_ne_sink_of_nonempty_edge ⟨⟨u₀, v₀, e₀⟩⟩
      have hwalk : ∀ i : Fin k, x i = 0 ∨
          ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
            True ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2 := by
        intro i
        have hraw : ∃ d' y', SatisfiesWalkReachRaw N.digraph N.source N.sink (x i) d' y' :=
          (satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ htot_pos (x i)
            (sum_in_le_totalEdgeFlow N (x i) (hx_le_flow i))).mp ⟨d i, y i, phi i, hreach i⟩
        rcases (satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink
          (x i)).mp hraw with hx0 | ⟨p, hp⟩
        · exact Or.inl hx0
        · exact Or.inr ⟨p, trivial, hp⟩
      obtain ⟨m, hm, D, hD⟩ :=
        flowDecomposition_of_zero_or_walk N k (fun _ ↦ True) x w hw_pos hwalk hsum_x
      exact ⟨m, hm, D, fun j ↦ ⟨(hD j).1, (hD j).2.1⟩⟩
    · exact empty_edge_hasFDW N (not_nonempty_iff.mp hedge) k

end RepairedModels

end Papers.arxiv_2209_00042

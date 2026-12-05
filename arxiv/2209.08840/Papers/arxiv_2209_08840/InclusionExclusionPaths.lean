module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2209_08840.RepeatingNodeWalks

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Inclusion-Exclusion and Recursive Path Matrices

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
Sections 3.2–3.3 of Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`).

## Main declarations

- **Inclusion-exclusion**:
  `Papers.arxiv_2209_08840.repeatUnionMatrix`, `Papers.arxiv_2209_08840.repeatUnionMatrix_def`,
  `Papers.arxiv_2209_08840.repeatUnionMatrix_apply`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_def`,
  `Papers.arxiv_2209_08840.mem_repeatInterWalkFinset_iff`,
  `Papers.arxiv_2209_08840.repeatInterMatrix`, `Papers.arxiv_2209_08840.repeatInterMatrix_def`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_apply`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_eq_inf'`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_empty`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_singleton`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_empty`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_singleton`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_subset_of_subset`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_eq_zero_of_subset`,
  `Papers.arxiv_2209_08840.repeatUnionMatrix_eq_sum_powerset`,
  `Papers.arxiv_2209_08840.repeatUnionMatrix_eq_sum_powersetCard`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion`,
  `Papers.arxiv_2209_08840.walk_getVert_ne_succ`,
  `Papers.arxiv_2209_08840.disjoint_repeatWalkFinset_adj_col`,
  `Papers.arxiv_2209_08840.repeatWalkFinset_inter_succ_eq_empty`.
- **Recursive solution**:
  `Papers.arxiv_2209_08840.recursiveExcessMatrix`,
  `Papers.arxiv_2209_08840.recursiveExcessMatrix_def`,
  `Papers.arxiv_2209_08840.recursiveExcessMatrix_apply`,
  `Papers.arxiv_2209_08840.pathMatrix_add_repeatUnion_eq_mul_adjMatrix`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_mul_sub_recursiveExcess`,
  `Papers.arxiv_2209_08840.pathMatrix_mul_adjMatrix_apply`,
  `Papers.arxiv_2209_08840.pathMatrix_succ_apply_eq_mul_sub_recursiveExcess`,
  `Papers.arxiv_2209_08840.pathMatrix_succ_apply_eq_sum_neighborFinset`,
  `Papers.arxiv_2209_08840.pathMatrix_succ_apply_eq_sum_filter`.
- **Walk-splitting helpers**:
  `Papers.arxiv_2209_08840.card_finsetWalkLength_symm`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_eq_empty_of_adj`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_eq_zero_of_adj`,
  `Papers.arxiv_2209_08840.card_repeatInterWalkFinset_four_split`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_mul_adjMatrix`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_pair_head_tail`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_pair_triple_cross`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_pair_shared_mid`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_pair_disjoint_sub`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 3.2–3.3:
- ,  (repaired):
  `repeatUnionMatrix`, `repeatInterWalkFinset`, `repeatInterMatrix`,
  `repeatUnionMatrix_eq_sum_powerset`, `repeatUnionMatrix_eq_sum_powersetCard`,
  `pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion`,
  `disjoint_repeatWalkFinset_adj_col`, `repeatWalkFinset_inter_succ_eq_empty`,
  `repeatInterMatrix_eq_zero_of_adj`.
- , ,
  ,  (repaired):
  `recursiveExcessMatrix`, `pathMatrix_add_repeatUnion_eq_mul_adjMatrix`,
  `pathMatrix_eq_mul_sub_recursiveExcess`, `pathMatrix_mul_adjMatrix_apply`,
  `pathMatrix_succ_apply_eq_mul_sub_recursiveExcess`,
  `pathMatrix_succ_apply_eq_sum_neighborFinset`, `pathMatrix_succ_apply_eq_sum_filter`,
  `repeatInterMatrix_mul_adjMatrix`, `repeatInterMatrix_pair_head_tail`,
  `repeatInterMatrix_pair_triple_cross`, `repeatInterMatrix_pair_shared_mid`,
  `repeatInterMatrix_pair_disjoint_sub`.

## Formalization Notes

-  (Section 3.2): upper order written `k` instead of
  `k * (k - 1) / 2` (false at `k = 5` on `pathGraph 6`, giving `0 ≠ -1`); repaired with
  `Finset.Icc 1 (k * (k - 1) / 2)`.
- : display before  omits
  `· A` on the second right-hand term;  omits `n_k ∈ N_j` and
  `n_0 ≠ j`; line 235 writes `(F_k)_{ij}` for `(F_{k+1})_{ij}`.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Inclusion-Exclusion Formula for Repeating-Node Walks -/

section InclusionExclusion

/-- Matrix counting length-`k` walks revisiting at least one vertex at a pair in
`repeatPairs k`. -/
def repeatUnionMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) : Matrix V V R :=
  walkSetMatrix G R fun u v ↦ (repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v

/-- Definitional unfolding of `repeatUnionMatrix`. -/
theorem repeatUnionMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) :
    repeatUnionMatrix G R k =
      walkSetMatrix G R
        fun u v ↦ (repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v := by
  simp only [repeatUnionMatrix]

/-- Entrywise evaluation of `repeatUnionMatrix`. -/
@[simp, grind =]
theorem repeatUnionMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (u v : V) :
    repeatUnionMatrix G R k u v =
      (((repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v).card : R) := by
  rw [repeatUnionMatrix_def, walkSetMatrix_apply]

/-- Finset of length-`k` walks from `u` to `v` repeating vertices at all pairs in `S`. -/
def repeatInterWalkFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (S : Finset (ℕ × ℕ)) (u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | ∀ p ∈ S, w.getVert p.1 = w.getVert p.2}

/-- Definitional unfolding of `repeatInterWalkFinset`. -/
theorem repeatInterWalkFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (S : Finset (ℕ × ℕ)) (u v : V) :
    repeatInterWalkFinset G k S u v =
      {w ∈ G.finsetWalkLength k u v | ∀ p ∈ S, w.getVert p.1 = w.getVert p.2} := by
  simp only [repeatInterWalkFinset]

/-- Membership characterization for `repeatInterWalkFinset`. -/
@[simp, grind =]
theorem mem_repeatInterWalkFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {S : Finset (ℕ × ℕ)} {u v : V} {w : G.Walk u v} :
    w ∈ repeatInterWalkFinset G k S u v ↔
      w.length = k ∧ ∀ p ∈ S, w.getVert p.1 = w.getVert p.2 := by
  simp [repeatInterWalkFinset_def, mem_finsetWalkLength_iff]

/-- Matrix counting length-`k` walks repeating vertices at all index pairs in `S`. -/
def repeatInterMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (S : Finset (ℕ × ℕ)) : Matrix V V R :=
  walkSetMatrix G R (repeatInterWalkFinset G k S)

/-- Definitional unfolding of `repeatInterMatrix`. -/
theorem repeatInterMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (S : Finset (ℕ × ℕ)) :
    repeatInterMatrix G R k S = walkSetMatrix G R (repeatInterWalkFinset G k S) := by
  simp only [repeatInterMatrix]

/-- Entrywise evaluation of `repeatInterMatrix`. -/
@[simp, grind =]
theorem repeatInterMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (S : Finset (ℕ × ℕ)) (u v : V) :
    repeatInterMatrix G R k S u v = ((repeatInterWalkFinset G k S u v).card : R) := by
  rw [repeatInterMatrix_def, walkSetMatrix_apply]

/-- For nonempty `S`, `repeatInterWalkFinset` agrees with the indexed infimum. -/
theorem repeatInterWalkFinset_eq_inf' {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) (u v : V) :
    S.inf' hS (fun p ↦ repeatWalkFinset G k p.1 p.2 u v) = repeatInterWalkFinset G k S u v := by
  ext w; simp only [Finset.mem_inf', mem_repeatWalkFinset_iff, mem_repeatInterWalkFinset_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨hl, hw⟩ p hp ↦ ⟨hl, hw p hp⟩⟩
  obtain ⟨p₀, hp₀⟩ := hS; exact ⟨(hw p₀ hp₀).1, fun p hp ↦ (hw p hp).2⟩

/-- On `∅`, `repeatInterWalkFinset` is all walks of length `k`. -/
@[simp]
theorem repeatInterWalkFinset_empty {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    repeatInterWalkFinset G k ∅ u v = G.finsetWalkLength k u v := by
  ext w; simp [mem_repeatInterWalkFinset_iff, mem_finsetWalkLength_iff]

/-- On `{p}`, `repeatInterWalkFinset` is `repeatWalkFinset`. -/
@[simp]
theorem repeatInterWalkFinset_singleton {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (p : ℕ × ℕ) (u v : V) :
    repeatInterWalkFinset G k {p} u v = repeatWalkFinset G k p.1 p.2 u v := by
  ext w; simp [mem_repeatInterWalkFinset_iff, mem_repeatWalkFinset_iff]

/-- On `∅`, `repeatInterMatrix` is `G.adjMatrix R ^ k`. -/
@[simp]
theorem repeatInterMatrix_empty {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    repeatInterMatrix G R k ∅ = G.adjMatrix R ^ k := by
  rw [repeatInterMatrix_def, ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow]
  congr 1; ext u v w; rw [repeatInterWalkFinset_empty]

/-- On `{p}`, `repeatInterMatrix` is `repeatWalkMatrix`. -/
@[simp]
theorem repeatInterMatrix_singleton {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (p : ℕ × ℕ) :
    repeatInterMatrix G R k {p} = repeatWalkMatrix G R k p.1 p.2 := by
  rw [repeatInterMatrix_def, repeatWalkMatrix_def]
  congr 1; ext u v w; rw [repeatInterWalkFinset_singleton]

/-- Antitonicity of `repeatInterWalkFinset` in the pair set `S`. -/
theorem repeatInterWalkFinset_subset_of_subset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {S T : Finset (ℕ × ℕ)} (hST : T ⊆ S)
    (u v : V) :
    repeatInterWalkFinset G k S u v ⊆ repeatInterWalkFinset G k T u v := fun _ hw ↦
  (mem_repeatInterWalkFinset_iff G).mpr ⟨((mem_repeatInterWalkFinset_iff G).mp hw).1,
    fun p hp ↦ ((mem_repeatInterWalkFinset_iff G).mp hw).2 p (hST hp)⟩

/-- If `T ⊆ S` and `repeatInterWalkFinset G k T u v = ∅` for all `u` and `v`, then
`repeatInterMatrix G R k S = 0`. -/
theorem repeatInterMatrix_eq_zero_of_subset {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k : ℕ}
    {S T : Finset (ℕ × ℕ)} (hST : T ⊆ S)
    (hT : ∀ u v : V, repeatInterWalkFinset G k T u v = ∅) :
    repeatInterMatrix G R k S = 0 := by
  ext u v; rw [repeatInterMatrix_apply, Matrix.zero_apply]
  have hS : repeatInterWalkFinset G k S u v = ∅ :=
    Finset.subset_empty.mp ((repeatInterWalkFinset_subset_of_subset G hST u v).trans (hT u v).le)
  simp [hS]

/-- Inclusion-exclusion expansion of `repeatUnionMatrix G R k` over nonempty subsets of
`repeatPairs k`. -/
theorem repeatUnionMatrix_eq_sum_powerset {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    repeatUnionMatrix G R k =
      ∑ S ∈ (repeatPairs k).powerset with S.Nonempty,
        (-1 : R) ^ (S.card - 1) • repeatInterMatrix G R k S := by
  ext u v; rw [repeatUnionMatrix_apply, Matrix.sum_apply]
  have hinc := Finset.inclusion_exclusion_sum_biUnion (repeatPairs k)
    (fun p ↦ repeatWalkFinset G k p.1 p.2 u v) (fun _ ↦ (1 : R))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hinc; rw [hinc]
  conv_rhs =>
    rw [← Finset.sum_attach ((repeatPairs k).powerset.filter (·.Nonempty))
      (fun S ↦ ((-1 : R) ^ (S.card - 1) • repeatInterMatrix G R k S) u v)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpos : 1 ≤ t.1.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp t.2).2
  have hcard_eq : t.1.card + 1 = (t.1.card - 1) + 2 := by omega
  rw [repeatInterWalkFinset_eq_inf' G (Finset.mem_filter.mp t.2).2, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, hcard_eq, pow_add, neg_one_sq, mul_one, Matrix.smul_apply,
    smul_eq_mul, repeatInterMatrix_apply]

/-- Inclusion-exclusion expansion of `repeatUnionMatrix G R k` grouped by intersection order
`m ∈ Finset.Icc 1 (k * (k - 1) / 2)`. -/
theorem repeatUnionMatrix_eq_sum_powersetCard {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    repeatUnionMatrix G R k =
      ∑ m ∈ Finset.Icc 1 (k * (k - 1) / 2), (-1 : R) ^ (m - 1) •
        ∑ S ∈ (repeatPairs k).powersetCard m, repeatInterMatrix G R k S := by
  rw [repeatUnionMatrix_eq_sum_powerset]
  have hmaps : ∀ S ∈ (repeatPairs k).powerset.filter (·.Nonempty),
      S.card ∈ Finset.Icc 1 (k * (k - 1) / 2) := fun S hS ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset] at hS; rw [Finset.mem_Icc, ← card_repeatPairs k]
    exact ⟨Finset.Nonempty.card_pos hS.2, Finset.card_le_card hS.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm; rw [Finset.smul_sum]
  have hfilt : ((repeatPairs k).powerset.filter (·.Nonempty)).filter (fun S ↦ S.card = m) =
      (repeatPairs k).powersetCard m := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, Finset.card_pos.mp (hc ▸ hm.1)⟩, hc⟩⟩
  rw [hfilt]; exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- Inclusion-exclusion formula for the length-`k` path matrix `pathMatrix G R k`. -/
theorem pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    pathMatrix G R k = G.adjMatrix R ^ k -
      ∑ m ∈ Finset.Icc 1 (k * (k - 1) / 2), (-1 : R) ^ (m - 1) •
        ∑ S ∈ (repeatPairs k).powersetCard m, repeatInterMatrix G R k S := by
  rw [pathMatrix_eq_adjMatrix_pow_sub_repeatUnion, ← repeatUnionMatrix_def,
    repeatUnionMatrix_eq_sum_powersetCard]

/-- Consecutive vertices along a walk in a simple graph are distinct. -/
theorem walk_getVert_ne_succ {V : Type*} {G : SimpleGraph V} {u v : V} {k a : ℕ}
    (w : G.Walk u v) (hlen : w.length = k) (ha : a + 1 ≤ k) :
    w.getVert a ≠ w.getVert (a + 1) :=
  G.ne_of_adj (w.adj_getVert_succ (hlen ▸ Nat.lt_of_succ_le ha))

/-- Two repeating-node walk sets `(i, j)` and `(i, j + 1)` with `j + 1 ≤ k` are disjoint
(in particular for consecutive columns from `(i, j) ∈ repeatPairs k`). -/
theorem disjoint_repeatWalkFinset_adj_col {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k i j : ℕ} (hj : j + 1 ≤ k) (u v : V) :
    Disjoint (repeatWalkFinset G k i j u v) (repeatWalkFinset G k i (j + 1) u v) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2; rw [mem_repeatWalkFinset_iff] at hw1 hw2
  exact walk_getVert_ne_succ w hw1.1 hj (hw1.2.symm.trans hw2.2)

/-- Intersection of `repeatWalkFinset G k i j u v` and `repeatWalkFinset G k i (j + 1) u v` is
empty when `j + 1 ≤ k`. -/
theorem repeatWalkFinset_inter_succ_eq_empty {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k i j : ℕ} (hj : j + 1 ≤ k) (u v : V) :
    repeatWalkFinset G k i j u v ∩ repeatWalkFinset G k i (j + 1) u v = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_repeatWalkFinset_adj_col G hj u v)

end InclusionExclusion

/-! ### 2. Recursive Solution for the Path Matrix -/

section RecursiveSolution

/-- Excess matrix `F_k` subtracting one-step extensions of length-`(k - 1)` repeating walks from
all length-`k` repeating walks. -/
def recursiveExcessMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] (k : ℕ) : Matrix V V R :=
  repeatUnionMatrix G R k - repeatUnionMatrix G R (k - 1) * G.adjMatrix R

/-- Definitional unfolding of `recursiveExcessMatrix`. -/
theorem recursiveExcessMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    recursiveExcessMatrix G R k =
      repeatUnionMatrix G R k - repeatUnionMatrix G R (k - 1) * G.adjMatrix R := by
  simp only [recursiveExcessMatrix]

/-- Entrywise evaluation of `recursiveExcessMatrix`. -/
@[simp, grind =]
theorem recursiveExcessMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) (u v : V) :
    recursiveExcessMatrix G R k u v =
      repeatUnionMatrix G R k u v - (repeatUnionMatrix G R (k - 1) * G.adjMatrix R) u v := by
  rw [recursiveExcessMatrix_def, Matrix.sub_apply]

/-- For `1 ≤ k`, `P_k + M(∪ W[k]) = (P_{k-1} + M(∪ W[k-1])) * A`. -/
theorem pathMatrix_add_repeatUnion_eq_mul_adjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k + repeatUnionMatrix G R k =
      (pathMatrix G R (k - 1) + repeatUnionMatrix G R (k - 1)) * G.adjMatrix R := by
  have hk_sum : pathMatrix G R k + repeatUnionMatrix G R k = G.adjMatrix R ^ k := by
    rw [pathMatrix_eq_adjMatrix_pow_sub_repeatUnion, ← repeatUnionMatrix_def, sub_add_cancel]
  have hprev_sum :
      pathMatrix G R (k - 1) + repeatUnionMatrix G R (k - 1) = G.adjMatrix R ^ (k - 1) := by
    rw [pathMatrix_eq_adjMatrix_pow_sub_repeatUnion, ← repeatUnionMatrix_def, sub_add_cancel]
  rw [hk_sum, hprev_sum, ← pow_succ, Nat.sub_add_cancel hk]

/-- Recursive equation `P_k = P_{k-1} * A - F_k` for `1 ≤ k`. -/
theorem pathMatrix_eq_mul_sub_recursiveExcess {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k = pathMatrix G R (k - 1) * G.adjMatrix R - recursiveExcessMatrix G R k := by
  have hrec := pathMatrix_add_repeatUnion_eq_mul_adjMatrix G R hk
  rw [add_mul] at hrec; rw [recursiveExcessMatrix_def, eq_sub_iff_add_eq]
  calc
    pathMatrix G R k + (repeatUnionMatrix G R k - repeatUnionMatrix G R (k - 1) * G.adjMatrix R)
        = (pathMatrix G R k + repeatUnionMatrix G R k) -
          repeatUnionMatrix G R (k - 1) * G.adjMatrix R := by abel
    _ = pathMatrix G R (k - 1) * G.adjMatrix R := by rw [hrec, add_sub_cancel_right]

/-- Entry `(i, j)` of `pathMatrix G R k * G.adjMatrix R` sums `pathMatrix G R k i m` over
neighbors `m ∈ G.neighborFinset j`. -/
theorem pathMatrix_mul_adjMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NonAssocSemiring R] (k : ℕ) (i j : V) :
    (pathMatrix G R k * G.adjMatrix R) i j = ∑ m ∈ G.neighborFinset j, pathMatrix G R k i m := by
  simp only [Matrix.mul_apply, adjMatrix_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1; ext m; simp [mem_neighborFinset, adj_comm]

/-- Entrywise recursive expansion
`(P_{k+1})_{ij} = (∑ m, (P_k)_{im} * A_{mj}) - (F_{k+1})_{ij}` (Section 3.3, line 235,
repaired with `F_{k+1}` in place of `F_k`). -/
theorem pathMatrix_succ_apply_eq_mul_sub_recursiveExcess {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) (i j : V) :
    pathMatrix G R (k + 1) i j =
      (∑ m : V, pathMatrix G R k i m * G.adjMatrix R m j) -
        recursiveExcessMatrix G R (k + 1) i j := by
  have h := congrFun
    (congrFun (pathMatrix_eq_mul_sub_recursiveExcess G R (by omega : 1 ≤ k + 1)) i) j
  simpa [Matrix.sub_apply, Matrix.mul_apply] using h

private lemma walk_not_nil_of_length_eq_succ {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    {w : G.Walk u v} (hlen : w.length = k + 1) : ¬w.Nil := fun hnil ↦ by
  rw [hnil.length_eq_zero] at hlen; omega

/-- Entrywise expansion of `pathMatrix G ℕ (k + 1) i j` by extending length-`k` paths to a
neighbor `m ∈ G.neighborFinset j` not yet traversed. -/
theorem pathMatrix_succ_apply_eq_sum_neighborFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    pathMatrix G ℕ (k + 1) i j =
      ∑ m ∈ G.neighborFinset j, ∑ p ∈ pathFinset G k i m, if j ∉ p.support then 1 else 0 := by
  rw [pathMatrix_apply, Nat.cast_id]
  let S := (G.neighborFinset j).sigma fun m ↦ (pathFinset G k i m).filter fun p ↦ j ∉ p.support
  have hcardS : S.card =
      ∑ m ∈ G.neighborFinset j, ∑ p ∈ pathFinset G k i m, if j ∉ p.support then 1 else 0 := by
    simp only [S, Finset.card_sigma, Finset.card_filter]
  rw [← hcardS]
  refine (Finset.card_bij (fun (s : (m : V) × G.Walk i m) hs ↦
    s.2.concat ((mem_neighborFinset G j s.1).mp (Finset.mem_sigma.mp hs).1).symm)
    ?_ ?_ ?_).symm
  · rintro ⟨m, p⟩ hm
    simp only [Finset.mem_sigma, mem_neighborFinset, Finset.mem_filter,
      mem_pathFinset_iff] at hm
    rw [mem_pathFinset_iff, Walk.length_concat, hm.2.1.2]
    exact ⟨hm.2.1.1.concat hm.2.2 _, rfl⟩
  · rintro ⟨m₁, p₁⟩ _ ⟨m₂, p₂⟩ _ heq; dsimp only at heq
    obtain ⟨hm, hcopy⟩ := Walk.concat_inj heq
    subst hm; simp only [Walk.copy_rfl_rfl] at hcopy; rw [hcopy]
  · intro q hq; rw [mem_pathFinset_iff] at hq
    have hadj := q.adj_penultimate (walk_not_nil_of_length_eq_succ hq.2)
    have hnotmem : j ∉ q.dropLast.support := fun hmem ↦ by
      have hnodup := hq.1.support_nodup
      rw [← q.concat_dropLast hadj, Walk.support_concat, List.nodup_append] at hnodup
      exact hnodup.2.2 j hmem j (by simp) rfl
    refine ⟨⟨q.penultimate, q.dropLast⟩, ?_, q.concat_dropLast hadj⟩
    simp only [Finset.mem_sigma, mem_neighborFinset, Finset.mem_filter, mem_pathFinset_iff]
    exact ⟨hadj.symm, ⟨hq.1.dropLast, by rw [Walk.length_dropLast, hq.2]; simp⟩, hnotmem⟩

private lemma not_mem_support_iff_endpoints {V : Type*} {G : SimpleGraph V} {k : ℕ} {i m j : V}
    {p : G.Walk i m} (hlen : p.length = k) :
    j ∉ p.support ↔ i ≠ j ∧ ∀ r ∈ Finset.Ico 1 (k + 1), p.getVert r ≠ j := by
  constructor
  · intro hnot; exact ⟨fun heq ↦ hnot (heq ▸ p.start_mem_support),
      fun r _ heq ↦ hnot (heq ▸ Walk.getVert_mem_support p r)⟩
  · rintro ⟨hne, hall⟩ hmem
    obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem; rw [hlen] at hr_le
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact hne (by simpa using hr_eq)
    · exact hall r (Finset.mem_Ico.mpr ⟨hr_pos, Nat.lt_succ_of_le hr_le⟩) hr_eq

/-- Repaired vertex-condition sum for `pathMatrix G ℕ (k + 1) i j`. -/
theorem pathMatrix_succ_apply_eq_sum_filter {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    pathMatrix G ℕ (k + 1) i j = ∑ m : V, ∑ p ∈ pathFinset G k i m,
      if G.Adj m j ∧ i ≠ j ∧ (∀ r ∈ Finset.Ico (1 : ℕ) (k + (1 : ℕ)), p.getVert r ≠ j)
      then 1 else 0 := by
  rw [pathMatrix_succ_apply_eq_sum_neighborFinset]
  have hfilt : G.neighborFinset j = (Finset.univ : Finset V).filter (fun m ↦ G.Adj m j) := by
    ext m; simp [mem_neighborFinset, adj_comm]
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hadj : G.Adj m j
  · simp only [hadj, true_and]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_pathFinset_iff] at hp; simp only [not_mem_support_iff_endpoints hp.2]
  · simp [hadj]

end RecursiveSolution

/-! ### 3. Walk-Splitting Helpers for Multi-Intersection Matrices -/

section WalkSplittingHelpers

private lemma append_inj_of_length_eq {V : Type*} {G : SimpleGraph V} {u z v : V}
    {p₁ p₂ : G.Walk u z} {q₁ q₂ : G.Walk z v}
    (happ : p₁.append q₁ = p₂.append q₂) (hlen : p₁.length = p₂.length) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdarts := congrArg Walk.darts happ; simp only [Walk.darts_append] at hdarts
  obtain ⟨hp, hq⟩ := List.append_inj hdarts (by simpa using hlen)
  exact ⟨Walk.darts_injective hp, Walk.darts_injective hq⟩

private lemma getVert_append_of_length {V : Type*} {G : SimpleGraph V} {u x v : V}
    (p : G.Walk u x) (q : G.Walk x v) {i : ℕ} (hi : p.length = i) :
    (p.append q).getVert i = x := by
  simp [Walk.getVert_append', ← hi]

private lemma walk_split_four_gen {V : Type*} {G : SimpleGraph V} {u v : V} {k a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hck : c ≤ k) (w : G.Walk u v) (hlen : w.length = k) :
    ∃ (w₁ : G.Walk u (w.getVert a)) (w₂ : G.Walk (w.getVert a) (w.getVert b))
      (w₃ : G.Walk (w.getVert b) (w.getVert c)) (w₄ : G.Walk (w.getVert c) v),
      w₁.length = a ∧ w₂.length = b - a ∧ w₃.length = c - b ∧ w₄.length = k - c ∧
        w₁.append (w₂.append (w₃.append w₄)) = w := by
  let w₁ := w.take a
  let w₂ := ((w.drop a).take (b - a)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hab])
  let r := ((w.drop a).drop (b - a)).copy (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hab]) rfl
  have hl1 : w₁.length = a := by simp [w₁, hlen, Nat.min_eq_left (hab.trans (hbc.trans hck))]
  have hl2 : w₂.length = b - a := by
    simp [w₂, hlen, Nat.min_eq_left (Nat.sub_le_sub_right (hbc.trans hck) a)]
  have hlr : r.length = k - b := by simp only [r, Walk.length_copy, Walk.drop_length, hlen]; omega
  have happ : w₁.append (w₂.append r) = w := by
    simp only [w₁, w₂, r, Walk.append_copy_copy, Walk.copy_rfl_rfl, Walk.append_take_drop_eq]
  have hc_sub : r.getVert (c - b) = w.getVert c := by
    have hg : (w₁.append (w₂.append r)).getVert c = w.getVert c := by rw [happ]
    rw [← hg, Walk.append_assoc, Walk.getVert_append]
    have hlen12 : (w₁.append w₂).length = b := by rw [Walk.length_append, hl1, hl2]; omega
    split_ifs with hlt <;> [omega; rw [hlen12]]
  refine ⟨w₁, w₂, (r.take (c - b)).copy rfl hc_sub, (r.drop (c - b)).copy hc_sub rfl,
    hl1, hl2, by simp [hlr, Nat.min_eq_left (Nat.sub_le_sub_right hck b)],
    by simp only [Walk.length_copy, Walk.drop_length, hlr]; omega, ?_⟩
  simp only [Walk.append_copy_copy, Walk.copy_rfl_rfl, Walk.append_take_drop_eq, happ]

private lemma getVert_four_append {V : Type*} {G : SimpleGraph V} {u x y z v : V}
    {a b c k : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hck : c ≤ k)
    (w₁ : G.Walk u x) (w₂ : G.Walk x y) (w₃ : G.Walk y z) (w₄ : G.Walk z v)
    (hl1 : w₁.length = a) (hl2 : w₂.length = b - a) (hl3 : w₃.length = c - b)
    (hl4 : w₄.length = k - c) :
    let w := w₁.append (w₂.append (w₃.append w₄))
    w.length = k ∧ w.getVert a = x ∧ w.getVert b = y ∧ w.getVert c = z ∧ w.getVert k = v := by
  intro w
  have hlen : w.length = k := by simp only [w, Walk.length_append, hl1, hl2, hl3, hl4]; omega
  refine ⟨hlen, getVert_append_of_length w₁ _ hl1, ?_, ?_, by rw [← hlen, Walk.getVert_length]⟩
  · rw [show w = (w₁.append w₂).append (w₃.append w₄) by simp [w, Walk.append_assoc]]
    exact getVert_append_of_length _ _ (by rw [Walk.length_append, hl1, hl2]; omega)
  · rw [show w = ((w₁.append w₂).append w₃).append w₄ by simp [w, Walk.append_assoc]]
    exact getVert_append_of_length _ _
      (by rw [Walk.length_append, Walk.length_append, hl1, hl2, hl3]; omega)

/-- Reversing walks gives a bijection between `G.finsetWalkLength m u v` and
`G.finsetWalkLength m v u`. -/
theorem card_finsetWalkLength_symm {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : ℕ) (u v : V) :
    (G.finsetWalkLength m u v).card = (G.finsetWalkLength m v u).card :=
  Finset.card_bij (fun w _ ↦ w.reverse)
    (fun w hw ↦ mem_finsetWalkLength_iff.mpr (by simpa using mem_finsetWalkLength_iff.mp hw))
    (fun _ _ _ _ heq ↦ by simpa using congrArg Walk.reverse heq)
    (fun w hw ↦ ⟨w.reverse, mem_finsetWalkLength_iff.mpr
      (by simpa using mem_finsetWalkLength_iff.mp hw), Walk.reverse_reverse w⟩)

/-- If every walk in `repeatInterWalkFinset G k S u v` visits the same vertex at consecutive
positions `a` and `a + 1` with `a + 1 ≤ k`, then `repeatInterWalkFinset G k S u v = ∅`. -/
theorem repeatInterWalkFinset_eq_empty_of_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k a : ℕ} (ha : a + 1 ≤ k) {S : Finset (ℕ × ℕ)}
    (hstep : ∀ {u v : V} (w : G.Walk u v),
      w ∈ repeatInterWalkFinset G k S u v → w.getVert a = w.getVert (a + 1)) (u v : V) :
    repeatInterWalkFinset G k S u v = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    walk_getVert_ne_succ w ((mem_repeatInterWalkFinset_iff G).mp hw).1 ha (hstep w hw)

/-- If every walk in `repeatInterWalkFinset G k S u v` visits the same vertex at consecutive
positions `a` and `a + 1` with `a + 1 ≤ k`, then `repeatInterMatrix G R k S = 0`. -/
theorem repeatInterMatrix_eq_zero_of_adj {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k a : ℕ}
    (ha : a + 1 ≤ k) {S : Finset (ℕ × ℕ)}
    (hstep : ∀ {u v : V} (w : G.Walk u v),
      w ∈ repeatInterWalkFinset G k S u v → w.getVert a = w.getVert (a + 1)) :
    repeatInterMatrix G R k S = 0 := by
  ext u v; simp [repeatInterWalkFinset_eq_empty_of_adj G ha hstep u v]

/-- Four-segment walk-splitting cardinality formula for `repeatInterWalkFinset G k S u v` at
cut points `0 ≤ a ≤ b ≤ c ≤ k` whenever the repeat conditions of `S` depend only on
`w.getVert a`, `w.getVert b`, and `w.getVert c`. -/
theorem card_repeatInterWalkFinset_four_split {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hck : c ≤ k) (S : Finset (ℕ × ℕ)) (u v : V) (P : V → V → V → Prop)
    [∀ x y z, Decidable (P x y z)]
    (hspec : ∀ (w : G.Walk u v), w.length = k →
      ((∀ p ∈ S, w.getVert p.1 = w.getVert p.2) ↔
        P (w.getVert a) (w.getVert b) (w.getVert c))) :
    (repeatInterWalkFinset G k S u v).card =
      ∑ x : V, ∑ y : V, ∑ z : V,
        if P x y z then
          (G.finsetWalkLength a u x).card * (G.finsetWalkLength (b - a) x y).card *
            (G.finsetWalkLength (c - b) y z).card * (G.finsetWalkLength (k - c) z v).card
        else 0 := by
  let T : Finset (Σ t : V × V × V,
      G.Walk u t.1 × G.Walk t.1 t.2.1 × G.Walk t.2.1 t.2.2 × G.Walk t.2.2 v) :=
    ((Finset.univ : Finset (V × V × V)).filter fun t ↦ P t.1 t.2.1 t.2.2).sigma fun t ↦
      G.finsetWalkLength a u t.1 ×ˢ (G.finsetWalkLength (b - a) t.1 t.2.1 ×ˢ
        (G.finsetWalkLength (c - b) t.2.1 t.2.2 ×ˢ G.finsetWalkLength (k - c) t.2.2 v))
  have hcardT : T.card = ∑ x : V, ∑ y : V, ∑ z : V, if P x y z then
      (G.finsetWalkLength a u x).card * (G.finsetWalkLength (b - a) x y).card *
        (G.finsetWalkLength (c - b) y z).card * (G.finsetWalkLength (k - c) z v).card
      else 0 := by
    simp only [T, Finset.card_sigma, Finset.card_product, Finset.sum_filter,
      Fintype.sum_prod_type, mul_assoc]
  rw [← hcardT]
  refine (Finset.card_bij
    (fun s _ ↦ s.2.1.append (s.2.2.1.append (s.2.2.2.1.append s.2.2.2.2))) ?_ ?_ ?_).symm
  · rintro ⟨⟨x, y, z⟩, w₁, w₂, w₃, w₄⟩ hs
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, mem_finsetWalkLength_iff] at hs
    obtain ⟨hP, hl1, hl2, hl3, hl4⟩ := hs
    obtain ⟨hlen, ha, hb, hc, _⟩ := getVert_four_append hab hbc hck w₁ w₂ w₃ w₄ hl1 hl2 hl3 hl4
    exact (mem_repeatInterWalkFinset_iff G).mpr ⟨hlen, (hspec _ hlen).mpr (by simpa [ha, hb, hc])⟩
  · rintro ⟨⟨x₁, y₁, z₁⟩, w₁, w₂, w₃, w₄⟩ hs₁ ⟨⟨x₂, y₂, z₂⟩, w₁', w₂', w₃', w₄'⟩ hs₂ happ
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, mem_finsetWalkLength_iff] at hs₁ hs₂
    have hx : x₁ = x₂ := by
      have hg := congrArg (Walk.getVert · a) happ
      rwa [getVert_append_of_length w₁ _ hs₁.2.1, getVert_append_of_length w₁' _ hs₂.2.1] at hg
    subst hx; obtain ⟨rfl, happ2⟩ := append_inj_of_length_eq happ (hs₁.2.1.trans hs₂.2.1.symm)
    have hy : y₁ = y₂ := by
      have hg := congrArg (Walk.getVert · (b - a)) happ2
      rwa [getVert_append_of_length w₂ _ hs₁.2.2.1,
        getVert_append_of_length w₂' _ hs₂.2.2.1] at hg
    subst hy; obtain ⟨rfl, happ3⟩ := append_inj_of_length_eq happ2 (hs₁.2.2.1.trans hs₂.2.2.1.symm)
    have hz : z₁ = z₂ := by
      have hg := congrArg (Walk.getVert · (c - b)) happ3
      rwa [getVert_append_of_length w₃ _ hs₁.2.2.2.1,
        getVert_append_of_length w₃' _ hs₂.2.2.2.1] at hg
    subst hz
    obtain ⟨rfl, rfl⟩ := append_inj_of_length_eq happ3 (hs₁.2.2.2.1.trans hs₂.2.2.2.1.symm)
    rfl
  · intro w hw; rw [mem_repeatInterWalkFinset_iff] at hw
    obtain ⟨w₁, w₂, w₃, w₄, hl1, hl2, hl3, hl4, happ⟩ := walk_split_four_gen hab hbc hck w hw.1
    refine ⟨⟨⟨w.getVert a, w.getVert b, w.getVert c⟩, w₁, w₂, w₃, w₄⟩, ?_, happ⟩
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, mem_finsetWalkLength_iff]
    exact ⟨(hspec w hw.1).mp hw.2, hl1, hl2, hl3, hl4⟩

/-- For `1 ≤ k`, if every index pair `p ∈ S` satisfies `p.1 ≤ k - 1` and `p.2 ≤ k - 1`, then
`repeatInterMatrix G R k S = repeatInterMatrix G R (k - 1) S * G.adjMatrix R`. -/
theorem repeatInterMatrix_mul_adjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 ≤ k - 1 ∧ p.2 ≤ k - 1) :
    repeatInterMatrix G R k S = repeatInterMatrix G R (k - 1) S * G.adjMatrix R := by
  ext u v; rw [repeatInterMatrix_apply, Matrix.mul_apply]
  let T := (G.neighborFinset v).sigma fun m ↦ repeatInterWalkFinset G (k - 1) S u m
  have hget : ∀ {m : V} (w' : G.Walk u m) (hadj : G.Adj m v),
      w'.length = k - 1 → ∀ r ≤ k - 1, (w'.concat hadj).getVert r = w'.getVert r :=
    fun w' _ hlen r hr ↦ by rw [Walk.concat_eq_append, Walk.getVert_append']; simp [hlen ▸ hr]
  have hcard : (repeatInterWalkFinset G k S u v).card = T.card := by
    refine (Finset.card_bij (fun (s : (m : V) × G.Walk u m) hs ↦
      s.2.concat ((mem_neighborFinset G v s.1).mp (Finset.mem_sigma.mp hs).1).symm)
      ?_ ?_ ?_).symm
    · rintro ⟨m, w'⟩ hm
      simp only [Finset.mem_sigma, mem_neighborFinset, mem_repeatInterWalkFinset_iff] at hm
      rw [mem_repeatInterWalkFinset_iff, Walk.length_concat, hm.2.1, Nat.sub_add_cancel hk]
      exact ⟨rfl, fun p hp ↦ by
        rw [hget w' _ hm.2.1 p.1 (hS p hp).1, hget w' _ hm.2.1 p.2 (hS p hp).2]
        exact hm.2.2 p hp⟩
    · rintro ⟨m₁, w₁⟩ _ ⟨m₂, w₂⟩ _ heq; dsimp only at heq
      obtain ⟨hm, hcopy⟩ := Walk.concat_inj heq
      subst hm; simp only [Walk.copy_rfl_rfl] at hcopy; rw [hcopy]
    · intro w hw; rw [mem_repeatInterWalkFinset_iff] at hw
      have hlen_s : w.length = (k - 1) + 1 := by omega
      have hadj := w.adj_penultimate (walk_not_nil_of_length_eq_succ hlen_s)
      refine ⟨⟨w.penultimate, w.dropLast⟩, ?_, w.concat_dropLast hadj⟩
      simp only [Finset.mem_sigma, mem_neighborFinset, mem_repeatInterWalkFinset_iff]
      refine ⟨hadj.symm, by rw [Walk.length_dropLast, hw.1], fun p hp ↦ ?_⟩
      have hdl : w.dropLast.length = k - 1 := by rw [Walk.length_dropLast, hw.1]
      have hc1 := congrArg (Walk.getVert · p.1) (w.concat_dropLast hadj)
      have hc2 := congrArg (Walk.getVert · p.2) (w.concat_dropLast hadj)
      rw [hget w.dropLast hadj hdl p.1 (hS p hp).1] at hc1
      rw [hget w.dropLast hadj hdl p.2 (hS p hp).2] at hc2
      rw [hc1, hc2]; exact hw.2 p hp
  rw [hcard]; simp only [T, Finset.card_sigma, Nat.cast_sum]
  have hfilt : G.neighborFinset v = (Finset.univ : Finset V).filter (fun m ↦ G.Adj m v) := by
    ext m; simp [mem_neighborFinset, adj_comm]
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hadj : G.Adj m v <;> simp [repeatInterMatrix_apply, adjMatrix_apply, hadj]

/-- Matrix factorization of `repeatInterMatrix G R k {(i₁, k), (i₂, j₂)}` for
`i₁ ≤ i₂`, `i₂ ≤ j₂`, and `j₂ ≤ k` as
`A ^ i₁ * (1 ⊙ (A ^ (i₂ - i₁) * (1 ⊙ A ^ (j₂ - i₂)) * A ^ (k - j₂)))`. -/
theorem repeatInterMatrix_pair_head_tail {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k i₁ i₂ j₂ : ℕ}
    (h12 : i₁ ≤ i₂) (h2j : i₂ ≤ j₂) (hjk : j₂ ≤ k) :
    repeatInterMatrix G R k {(i₁, k), (i₂, j₂)} =
      G.adjMatrix R ^ i₁ *
        (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
          G.adjMatrix R ^ (k - j₂))) := by
  ext u v
  rw [repeatInterMatrix_apply, card_repeatInterWalkFinset_four_split G h12 h2j hjk _ u v
    (fun x y z ↦ x = v ∧ y = z) (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [← hw, Walk.getVert_length])]
  rw [Finset.sum_eq_single v (fun x _ hxv ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun z _ ↦ by simp [hxv]) (by simp)]
  simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.cast_sum]
  rw [Matrix.one_hadamard, Matrix.mul_diagonal, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.one_hadamard]
  simp_rw [Matrix.mul_diagonal, Matrix.diag_apply]
  simp only [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply,
    Nat.cast_mul, Finset.mul_sum, mul_assoc]

/-- Matrix factorization of `repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}` for
`i₁ ≤ i₂`, `i₂ ≤ j₁`, and `j₁ ≤ k` as
`A ^ i₁ * (A ^ (i₂ - i₁) ⊙ A ^ (j₁ - i₂) ⊙ A ^ (k - j₁))`. -/
theorem repeatInterMatrix_pair_triple_cross {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k i₁ i₂ j₁ : ℕ}
    (h12 : i₁ ≤ i₂) (h2j : i₂ ≤ j₁) (hjk : j₁ ≤ k) :
    repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} =
      G.adjMatrix R ^ i₁ *
        ((G.adjMatrix R ^ (i₂ - i₁)) ⊙ (G.adjMatrix R ^ (j₁ - i₂)) ⊙
          (G.adjMatrix R ^ (k - j₁))) := by
  ext u v
  rw [repeatInterMatrix_apply, card_repeatInterWalkFinset_four_split G h12 h2j hjk _ u v
    (fun x y z ↦ x = z ∧ y = v) (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [← hw, Walk.getVert_length])]
  simp only [ite_and, Nat.cast_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single v (fun y _ hyv ↦ Finset.sum_eq_zero fun z _ ↦ by
      split_ifs <;> simp_all) (by simp),
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx.symm]) (by simp)]
  simp only [↓reduceIte, Nat.cast_mul, card_finsetWalkLength_symm G (j₁ - i₂) v x]
  simp [Matrix.hadamard_apply, ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow,
    walkSetMatrix_apply, mul_assoc]

/-- Matrix factorization of `repeatInterMatrix G R k S` as
`A ^ i₁ * (1 ⊙ A ^ (m - i₁)) * (1 ⊙ A ^ (k - m))` when `i₁ ≤ m`, `m ≤ k`, and the repeat
conditions of `S` on length-`k` walks are equivalent to `getVert i₁ = getVert m = getVert k`. -/
theorem repeatInterMatrix_pair_shared_mid {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k i₁ m : ℕ}
    (h1m : i₁ ≤ m) (hmk : m ≤ k) {S : Finset (ℕ × ℕ)}
    (hspec : ∀ {u v : V} (w : G.Walk u v), w.length = k →
      ((∀ p ∈ S, w.getVert p.1 = w.getVert p.2) ↔
        w.getVert i₁ = w.getVert m ∧ w.getVert m = w.getVert k)) :
    repeatInterMatrix G R k S =
      G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (m - i₁))) * (1 ⊙ (G.adjMatrix R ^ (k - m))) := by
  ext u v
  rw [repeatInterMatrix_apply, card_repeatInterWalkFinset_four_split G h1m hmk le_rfl S u v
    (fun x y z ↦ x = y ∧ y = z) (fun w hw ↦ by
      simpa [← hw, Walk.getVert_length] using hspec w hw)]
  simp only [Nat.sub_self]
  have hlen0 : ∀ z : V, (G.finsetWalkLength 0 z v).card = if z = v then 1 else 0 := fun z ↦ by
    by_cases hzv : z = v
    · subst hzv; simp [show G.finsetWalkLength 0 z z = {Walk.nil} by
        ext w; simp [mem_finsetWalkLength_iff, Walk.length_eq_zero_iff]]
    · simp [hzv, Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hzv (Walk.eq_of_length_eq_zero (mem_finsetWalkLength_iff.mp hw))]
  simp_rw [hlen0]
  rw [Finset.sum_eq_single v (fun x _ hxv ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun z _ ↦ by
        split_ifs with h1 h2
        · exact (hxv (h1.1.trans (h1.2.trans h2))).elim
        all_goals simp) (by simp),
    Finset.sum_eq_single v (fun y _ hyv ↦ Finset.sum_eq_zero fun z _ ↦ by
      split_ifs with h1 h2
      · exact (hyv (h1.2.trans h2)).elim
      all_goals simp) (by simp),
    Finset.sum_eq_single v (fun z _ hzv ↦ by
      by_cases h2 : z = v
      · exact (hzv h2).elim
      · simp [h2]) (by simp)]
  simp only [and_self, ↓reduceIte, mul_one, Matrix.one_hadamard]
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp only [Matrix.diag_apply, ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow,
    walkSetMatrix_apply, Nat.cast_mul, mul_assoc]

/-- Matrix factorization of `repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}` for
`i₁ ≤ j₁`, `j₁ ≤ i₂`, and `i₂ ≤ k` as
`A ^ i₁ * (1 ⊙ A ^ (j₁ - i₁)) * A ^ (i₂ - j₁) * (1 ⊙ A ^ (k - i₂))`. -/
theorem repeatInterMatrix_pair_disjoint_sub {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k i₁ j₁ i₂ : ℕ}
    (h1j : i₁ ≤ j₁) (hj2 : j₁ ≤ i₂) (h2k : i₂ ≤ k) :
    repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} =
      G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
        G.adjMatrix R ^ (i₂ - j₁) * (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  ext u v
  rw [repeatInterMatrix_apply, card_repeatInterWalkFinset_four_split G h1j hj2 h2k _ u v
    (fun x y z ↦ x = y ∧ z = v) (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [← hw, Walk.getVert_length])]
  simp only [ite_and]
  have hcol : ∀ x : V, (∑ y : V, ∑ z : V, if x = y then if z = v then
      (G.finsetWalkLength i₁ u x).card * (G.finsetWalkLength (j₁ - i₁) x y).card *
        (G.finsetWalkLength (i₂ - j₁) y z).card * (G.finsetWalkLength (k - i₂) z v).card
      else 0 else 0) =
      (G.finsetWalkLength i₁ u x).card * (G.finsetWalkLength (j₁ - i₁) x x).card *
        (G.finsetWalkLength (i₂ - j₁) x v).card * (G.finsetWalkLength (k - i₂) v v).card :=
    fun x ↦ by
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ Finset.sum_eq_zero fun z _ ↦ by
          simp [hyx.symm]) (by simp)]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single v (fun z _ hzv ↦ by simp [hzv]) (by simp)]
      simp only [↓reduceIte]
  simp_rw [hcol, Nat.cast_sum, Nat.cast_mul]
  rw [Matrix.one_hadamard, Matrix.one_hadamard, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diag_apply,
    ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply,
    Finset.sum_mul, mul_assoc]

end WalkSplittingHelpers

end Papers.arxiv_2209_08840

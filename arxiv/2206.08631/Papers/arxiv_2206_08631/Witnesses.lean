module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.NPCompleteness
public import Papers.arxiv_2206_08631.PQTree
import Mathlib.Data.Fintype.Order

/-!
# Concrete Non-Degenerate Witnesses for Main Results

This module provides explicit, non-degenerate joint-hypothesis witnesses exercising every headline
theorem and computational model of Alexander Dobler and Martin Nöllenburg, "On Computing Optimal
Linear Diagrams" (`arXiv:2206.08631`):

1. **Theorem 1 (`NPCompleteness`)**: explicit `(2, 3)`-matrix YES-instance (`6 × 4`, from `K₄`)
   and `(2, 3)`-matrix NO-instance (`24 × 16`, from `cubicNoGraph`) of
   `ConsecutiveBlockMinimization23`.
2. **Lemma 1 & Weighted Model (`TourModel`, Sections 4.1 & 4.3)**: concrete `3 × 4` binary matrix
   `witnessMatrix34` with non-uniform weights `![3, 2, 5]`, verifying both the unweighted and
   weighted `2 * cons1` TSP tour-length identities and strict improvement under column permutation.
3. **Lemma 2 (`TourModel`, Section 4.2)**: concrete joint-hypothesis instantiation of
   `two_priority_rows_optimal` on `witnessMatrix34` with priority rows `0` and `1`.
4. **Theorem 2 (`PQTree`, Section 4.4)**: concrete `3 × 4` binary matrix paired with a mixed
   P-node / Q-node PQ-tree `witnessPQTree` of degree `3`, verifying validity, coverage, membership
   in `Π(T)`, exact minimum `cons1 = 3`, and explicit `TimeM ℕ` bound.

## Main definitions

- `witnessMatrix34`: concrete `3 × 4` binary matrix with non-trivial consecutive-ones structure.
- `witnessWeights3`: concrete non-uniform row weights `![3, 2, 5]`.
- `witnessPQTree`: mixed P-node / Q-node PQ-tree on `Fin 4` of maximum degree `3`.

## Main results

- `witness_cbm23_yes`, `witness_cbm23_no`: non-degenerate YES and NO `(2, 3)`-matrix witnesses for
  Theorem 1 (`ConsecutiveBlockMinimization23`).
- `witness_lemma1_tourLength`, `witness_weighted_tourLength`: concrete Lemma 1 and weighted-model
  evaluations on `witnessMatrix34`.
- `witness_lemma2_two_priority_rows`: joint-hypothesis instantiation of Lemma 2 / Section 4.2.
- `witness_theorem2_pqTree`: full joint-hypothesis instantiation of Theorem 2 (`theorem_pqTree`).
-/

public section

namespace Papers.arxiv_2206_08631

open PQTree

/-! ### 1. Theorem 1 (`ConsecutiveBlockMinimization23`) YES and NO `(2, 3)`-matrix witnesses -/

/-- Concrete `6 × 4` `(2, 3)`-matrix YES-instance of `ConsecutiveBlockMinimization23` produced from
the complete 3-regular graph `K₄` (`k4Graph`). -/
theorem witness_cbm23_yes :
    (cubicGraphToCBM23 k4Graph).IsTwoThreeMatrix ∧
    (cubicGraphToCBM23 k4Graph).rows.length = 6 ∧
    (cubicGraphToCBM23 k4Graph).numCols = 4 ∧
    cubicGraphToCBM23 k4Graph ∈ ConsecutiveBlockMinimization23 := by
  have hmem : cubicGraphToCBM23 k4Graph ∈ ConsecutiveBlockMinimization23 :=
    (cubicGraphToCBM23_mem_iff k4Graph).1.2 k4Graph_mem_CubicHamPath
  refine ⟨hmem.1, by decide, by decide, hmem⟩

/-- Concrete `24 × 16` `(2, 3)`-matrix NO-instance of `ConsecutiveBlockMinimization23` produced from
the 16-vertex 3-regular non-traceable graph `cubicNoGraph`. -/
theorem witness_cbm23_no :
    (cubicGraphToCBM23 cubicNoGraph).IsTwoThreeMatrix ∧
    (cubicGraphToCBM23 cubicNoGraph).rows.length = 24 ∧
    (cubicGraphToCBM23 cubicNoGraph).numCols = 16 ∧
    cubicGraphToCBM23 cubicNoGraph ∉ ConsecutiveBlockMinimization23 := by
  have h23 : (cubicGraphToCBM23 cubicNoGraph).IsTwoThreeMatrix :=
    (isTwoThreeBool_eq_true_iff _).1 (by decide)
  have hnot : cubicGraphToCBM23 cubicNoGraph ∉ ConsecutiveBlockMinimization23 := fun h ↦
    cubicNoGraph_notMem_CubicHamPath ((cubicGraphToCBM23_mem_iff cubicNoGraph).1.1 h)
  exact ⟨h23, by decide, by decide, hnot⟩

/-! ### 2. Lemma 1 and Weighted Model witnesses (`3 × 4` matrix) -/

/-- Concrete `3 × 4` binary matrix with rows `[1, 0, 1, 0]`, `[0, 1, 0, 1]`, `[1, 1, 0, 1]`.
Under the identity ordering every row has `2` blocks (`cons1 = 6`), while ordering the columns as
`(2, 0, 1, 3)` achieves the global minimum `cons1 = 3`. -/
@[expose] def witnessMatrix34 : BinaryMatrix 3 4 :=
  fun i j ↦
    match i.val, j.val with
    | 0, 0 => true  | 0, 2 => true
    | 1, 1 => true  | 1, 3 => true
    | 2, 0 => true  | 2, 1 => true  | 2, 3 => true
    | _, _ => false

/-- Concrete non-uniform row weight vector `![3, 2, 5]` for Section 4.3 witnesses. -/
@[expose] def witnessWeights3 : Fin 3 → ℕ :=
  fun i ↦
    match i.val with
    | 0 => 3
    | 1 => 2
    | _ => 5

/-- Concrete Lemma 1 witness: `witnessMatrix34` has `cons1 = 6` under `π = 1`, Hamming tour length
`12 = 2 * 6`, and strictly improves to `cons1 = 4` under `Equiv.swap 1 2`. -/
theorem witness_lemma1_tourLength :
    cons1Matrix witnessMatrix34 = 6 ∧
    tourLength (colHammingDist (appendZeroCol witnessMatrix34)) (embedTour 1) = 12 ∧
    cons1Matrix (permuteCols witnessMatrix34 (Equiv.swap 1 2)) = 4 := by
  have hc1 : cons1Matrix witnessMatrix34 = 6 := by decide
  have ht : tourLength (colHammingDist (appendZeroCol witnessMatrix34)) (embedTour 1) = 12 := by
    rw [tourLength_hamming_eq_two_mul_cons1, extractPerm_embedTour, permuteCols_one, hc1]
  have hc2 : cons1Matrix (permuteCols witnessMatrix34 (Equiv.swap 1 2)) = 4 := by decide
  exact ⟨hc1, ht, hc2⟩

/-- Concrete Section 4.3 weighted-model witness on `witnessMatrix34` with weights `![3, 2, 5]`:
weighted block count is `20` and weighted Hamming tour length is `40 = 2 * 20`. -/
theorem witness_weighted_tourLength :
    weightedCons1 witnessMatrix34 witnessWeights3 = 20 ∧
    tourLength (weightedHammingDist (appendZeroCol witnessMatrix34) witnessWeights3)
      (embedTour 1) = 40 := by
  have hw : weightedCons1 witnessMatrix34 witnessWeights3 = 20 := by decide
  have ht : tourLength (weightedHammingDist (appendZeroCol witnessMatrix34) witnessWeights3)
      (embedTour 1) = 40 := by
    rw [tourLength_weightedHamming_eq_two_mul_weightedCons1, extractPerm_embedTour,
      permuteCols_one, hw]
  exact ⟨hw, ht⟩

/-! ### 3. Lemma 2 (`two_priority_rows_optimal`) concrete witness -/

/-- Concrete Section 4.2 / Lemma 2 witness on `witnessMatrix34` with priority rows `0` and `1`:
an optimal tour `T` under `priorityDist` exists and yields a permutation with `cons1 = 1` on both
priority rows while minimizing total `cons1`. -/
theorem witness_lemma2_two_priority_rows :
    ∃ T : Equiv.Perm (Fin 5),
      cons1Row (permuteCols witnessMatrix34 (extractPerm T) 0) = 1 ∧
      cons1Row (permuteCols witnessMatrix34 (extractPerm T) 1) = 1 ∧
      ∀ π' : Equiv.Perm (Fin 4),
        cons1Row (permuteCols witnessMatrix34 π' 0) = 1 →
        cons1Row (permuteCols witnessMatrix34 π' 1) = 1 →
        cons1Matrix (permuteCols witnessMatrix34 (extractPerm T)) ≤
          cons1Matrix (permuteCols witnessMatrix34 π') := by
  let C : Fin 2 → Finset (Fin 4) :=
    fun k ↦ Finset.univ.filter fun j ↦ witnessMatrix34 (if k = 0 then (0 : Fin 3) else 1) j = true
  obtain ⟨T, hmin⟩ := Finite.exists_min (fun T' : Equiv.Perm (Fin 5) ↦
    tourLength (priorityDist witnessMatrix34 C) T')
  exact ⟨T, two_priority_rows_optimal witnessMatrix34 0 1 ⟨0, rfl⟩ ⟨1, rfl⟩ T hmin⟩

/-! ### 4. Theorem 2 (`PQTree` / `theorem_pqTree`) concrete mixed P/Q-tree witness -/

/-- Concrete mixed P-node / Q-node PQ-tree on `Fin 4`:
`P(Q(0, 1), 2, 3)` has depth `2`, maximum degree `3`, and restricts columns `0` and `1` to be
adjacent in either order while freely ordering `{0, 1}`, `2`, and `3`. -/
@[expose] def witnessPQTree : PQTree (Fin 4) :=
  .pNode [.qNode [.leaf 0, .leaf 1], .leaf 2, .leaf 3]

/-- `witnessPQTree` is valid, covers `Fin 4`, and has maximum degree `3`. -/
theorem witnessPQTree_valid_and_cov :
    witnessPQTree.Valid ∧
    (∀ x : Fin 4, x ∈ witnessPQTree.leavesList) ∧
    witnessPQTree.maxDegree = 3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold witnessPQTree
    rw [proper_pNode_iff]
    refine ⟨by decide, fun c hc ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [proper_qNode_iff]
      refine ⟨by decide, fun c' hc' ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl <;> trivial
    · trivial
    · trivial
  · decide
  · intro x; fin_cases x <;> decide
  · rfl

/-- Explicit column permutation `(2, 0, 1, 3)` belonging to `witnessPQTree.perms` and achieving
`cons1Matrix = 3` on `witnessMatrix34`. -/
private def witnessOptPerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv := by decide
  right_inv := by decide

private theorem witnessOptPerm_mem_perms :
    (List.finRange 4).map witnessOptPerm ∈ witnessPQTree.perms := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let ls : Fin 3 → List (Fin 4) := fun i ↦
    match i.val with
    | 0 => [0, 1]
    | 1 => [2]
    | _ => [3]
  have hmem : MemPerms witnessPQTree ((List.finRange 3).flatMap fun i ↦ ls (σ i)) := by
    unfold witnessPQTree
    refine MemPerms.pNode [.qNode [.leaf 0, .leaf 1], .leaf 2, .leaf 3] σ ls fun i ↦ ?_
    fin_cases i
    · change MemPerms (.qNode [.leaf 0, .leaf 1]) [0, 1]
      have hq : ([0, 1] : List (Fin 4)) = (List.finRange 2).flatMap (fun j : Fin 2 ↦
          match j.val with | 0 => [(0 : Fin 4)] | _ => [1]) := rfl
      rw [hq]
      refine MemPerms.qNode_fwd [.leaf 0, .leaf 1] _ fun j ↦ ?_
      fin_cases j
      · exact MemPerms.leaf 0
      · exact MemPerms.leaf 1
    · exact MemPerms.leaf 2
    · exact MemPerms.leaf 3
  have heq : (List.finRange 4).map witnessOptPerm =
      (List.finRange 3).flatMap fun i ↦ ls (σ i) := by
    decide
  rw [heq]
  exact hmem

/-- Concrete Theorem 2 (`theorem_pqTree`) witness on `witnessMatrix34` and `witnessPQTree`:
the `TimeM ℕ` algorithm returns a valid permutation `π ∈ Π(witnessPQTree)` achieving the exact
minimum `cons1Matrix (permuteCols witnessMatrix34 π) = 3` within
`1040 * max (3 * 4 ^ 2) (2 ^ 3 * 4 ^ 3)` steps. -/
theorem witness_theorem2_pqTree :
    let hV := witnessPQTree_valid_and_cov.1
    let hC := witnessPQTree_valid_and_cov.2.1
    let res := pqTreeMinCons1M witnessMatrix34 witnessPQTree hV hC
    (List.finRange 4).map res.ret ∈ witnessPQTree.perms ∧
    cons1Matrix (permuteCols witnessMatrix34 res.ret) = 3 ∧
    res.time ≤ 1040 * max (3 * 4 ^ 2) (2 ^ 3 * 4 ^ 3) := by
  intro hV hC res
  have hmem := pqTreeMinCons1M_memPerms witnessMatrix34 witnessPQTree hV hC
  have hopt := pqTreeMinCons1M_optimal witnessMatrix34 witnessPQTree hV hC
    witnessOptPerm witnessOptPerm_mem_perms
  have htime := pqTreeMinCons1M_time_le witnessMatrix34 witnessPQTree hV hC
  have hopt_val : cons1Matrix (permuteCols witnessMatrix34 witnessOptPerm) = 3 := by decide
  have hlb : 3 ≤ cons1Matrix (permuteCols witnessMatrix34 res.ret) := by
    have h0 : 0 < cons1Row (permuteCols witnessMatrix34 res.ret 0) :=
      (cons1Row_pos_iff _).2 ⟨res.ret.symm 0, by simp [witnessMatrix34]⟩
    have h1 : 0 < cons1Row (permuteCols witnessMatrix34 res.ret 1) :=
      (cons1Row_pos_iff _).2 ⟨res.ret.symm 1, by simp [witnessMatrix34]⟩
    have h2 : 0 < cons1Row (permuteCols witnessMatrix34 res.ret 2) :=
      (cons1Row_pos_iff _).2 ⟨res.ret.symm 0, by simp [witnessMatrix34]⟩
    have hsum : cons1Matrix (permuteCols witnessMatrix34 res.ret) =
        cons1Row (permuteCols witnessMatrix34 res.ret 0) +
        cons1Row (permuteCols witnessMatrix34 res.ret 1) +
        cons1Row (permuteCols witnessMatrix34 res.ret 2) := by
      rw [cons1Matrix_eq_sum, Fin.sum_univ_three]
    omega
  refine ⟨hmem, by dsimp only [res] at hlb ⊢; omega, ?_⟩
  rw [witnessPQTree_valid_and_cov.2.2] at htime
  exact htime

end Papers.arxiv_2206_08631

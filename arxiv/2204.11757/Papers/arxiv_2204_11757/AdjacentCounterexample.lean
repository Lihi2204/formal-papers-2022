module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757 (v1),
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11757.Defs
import Papers.arxiv_2204_11757.SpectralLift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent-Pair Counterexample to Literal Theorem 1 (`arXiv:2204.11757v1`)

This module constructs a 5-vertex loopless, connected, positive integer-weighted graph
`adjCounterexampleGraph` whose merged vertices `0` and `1` are adjacent (`w(0, 1) = 1 > 0`) and
have equal degrees `d_0 = d_1 = 16`, with `‖w_0/d_0 - w_1/d_1‖_1 = 1/4` and exact spectral shift
`‖Λ - Λ̂‖_∞ ≥ (1 + √65) / 32 > 1/4`, disproving literal Theorem 1 (`main.tex:113-116`) even when
restricted to edge merges.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2204_11757

/-! ### 3. Adjacent-Pair Counterexample (`5` Vertices, Integer Weights, `w(0, 1) = 1 > 0`) -/

section AdjacentCounterexample

/-- A 5-vertex loopless, symmetric, positive integer-weighted connected graph with adjacent hubs
`0` and `1`: `w(0, 1) = 1`, `w(0, 2) = w(1, 2) = 14`, `w(0, 3) = w(1, 4) = 1`, equal hub degrees
`d_0 = d_1 = 16`, `‖w_0/d_0 - w_1/d_1‖_1 = 1/4`, and `‖Λ - Λ̂‖_∞ = (1 + √65)/32 > 1/4`. -/
@[nolint defsWithUnderscore]
def adjCounterexampleGraph : SymmetricWeightGraph (Fin 5) where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => 1
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 14
    | 0, 3 | 3, 0 | 1, 4 | 4, 1 => 1
    | _, _ => 0
  weight_nonneg u v := by fin_cases u <;> fin_cases v <;> norm_num
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl

/-- Edge-weight evaluation formula for `adjCounterexampleGraph`. -/
theorem adjCounterexampleGraph_weight (u v : Fin 5) :
    adjCounterexampleGraph.weight u v =
      match u.val, v.val with
      | 0, 1 | 1, 0 => 1
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 14
      | 0, 3 | 3, 0 | 1, 4 | 4, 1 => 1
      | _, _ => 0 := by
  fin_cases u <;> fin_cases v <;> rfl

/-- `adjCounterexampleGraph` is connected. -/
theorem adjCounterexampleGraph_connected : adjCounterexampleGraph.Connected := by
  have h01 : adjCounterexampleGraph.supportGraph.Adj 0 1 :=
    (SymmetricWeightGraph.supportGraph_adj _ _ _).mpr
      ⟨by decide, by norm_num [adjCounterexampleGraph]⟩
  have h02 : adjCounterexampleGraph.supportGraph.Adj 0 2 :=
    (SymmetricWeightGraph.supportGraph_adj _ _ _).mpr
      ⟨by decide, by norm_num [adjCounterexampleGraph]⟩
  have h03 : adjCounterexampleGraph.supportGraph.Adj 0 3 :=
    (SymmetricWeightGraph.supportGraph_adj _ _ _).mpr
      ⟨by decide, by norm_num [adjCounterexampleGraph]⟩
  have h14 : adjCounterexampleGraph.supportGraph.Adj 1 4 :=
    (SymmetricWeightGraph.supportGraph_adj _ _ _).mpr
      ⟨by decide, by norm_num [adjCounterexampleGraph]⟩
  have hreach0 : ∀ v : Fin 5, adjCounterexampleGraph.supportGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h01.reachable.trans h14.reachable
  exact (SymmetricWeightGraph.connected_iff _).mpr
    ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Exact weighted degrees in `adjCounterexampleGraph`: `d = (16, 16, 28, 1, 1)`. -/
private lemma adjCounterexampleGraph_weightedDegree (v : Fin 5) :
    adjCounterexampleGraph.weightedDegree v =
      match v.val with | 0 => 16 | 1 => 16 | 2 => 28 | 3 => 1 | 4 => 1 | _ => 0 := by
  rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fin.sum_univ_five]
  fin_cases v <;> norm_num [adjCounterexampleGraph]

/-- `adjCounterexampleGraph` has strictly positive degrees. -/
theorem adjCounterexampleGraph_hasPosDegrees : adjCounterexampleGraph.HasPosDegrees :=
  (SymmetricWeightGraph.hasPosDegrees_iff _).mpr fun v ↦ by
    rw [adjCounterexampleGraph_weightedDegree]
    fin_cases v <;> norm_num

/-- Exact `ℓ_1` discrepancy of adjacent vertices `0` and `1` in `adjCounterexampleGraph`
is `1/4`. -/
theorem adjCounterexampleGraph_normAdjL1Dist :
    adjCounterexampleGraph.normAdjL1Dist 0 1 = 1 / 4 := by
  rw [SymmetricWeightGraph.normAdjL1Dist_eq_sum, Fin.sum_univ_five]
  simp only [SymmetricWeightGraph.normAdjVec_apply, adjCounterexampleGraph_weightedDegree]
  norm_num [adjCounterexampleGraph]

/-- Orthonormal `5 × 4` matrix for the rank-4 factorization of
`adjCounterexampleGraph.normAdjMatrix`. -/
private noncomputable def adjQ4 : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / Real.sqrt 2
    | 1, 0 => 1 / Real.sqrt 2
    | 2, 1 => Real.sqrt (14 / 15)
    | 3, 1 => 1 / Real.sqrt 30
    | 4, 1 => 1 / Real.sqrt 30
    | 0, 2 => 1 / Real.sqrt 2
    | 1, 2 => -(1 / Real.sqrt 2)
    | 3, 3 => 1 / Real.sqrt 2
    | 4, 3 => -(1 / Real.sqrt 2)
    | _, _ => 0

/-- Core `4 × 4` symmetric matrix for `adjCounterexampleGraph.normAdjMatrix`. -/
private noncomputable def adjA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 16
    | 0, 1 => Real.sqrt 15 / 4
    | 1, 0 => Real.sqrt 15 / 4
    | 2, 2 => -(1 / 16)
    | 2, 3 => 1 / 4
    | 3, 2 => 1 / 4
    | _, _ => 0

private lemma adjQ4_transpose_mul : adjQ4ᵀ * adjQ4 = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h30 : (Real.sqrt 30)⁻¹ * (Real.sqrt 30)⁻¹ = 1 / 30 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1415 : Real.sqrt 14 / Real.sqrt 15 * (Real.sqrt 14 / Real.sqrt 15) = 14 / 15 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [adjQ4, h2, h30, h1415] <;> norm_num

private noncomputable def adjQA4 : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / (16 * Real.sqrt 2)
    | 0, 1 => Real.sqrt 15 / (4 * Real.sqrt 2)
    | 0, 2 => -(1 / (16 * Real.sqrt 2))
    | 0, 3 => 1 / (4 * Real.sqrt 2)
    | 1, 0 => 1 / (16 * Real.sqrt 2)
    | 1, 1 => Real.sqrt 15 / (4 * Real.sqrt 2)
    | 1, 2 => 1 / (16 * Real.sqrt 2)
    | 1, 3 => -(1 / (4 * Real.sqrt 2))
    | 2, 0 => Real.sqrt 14 / 4
    | 3, 0 => 1 / (4 * Real.sqrt 2)
    | 3, 2 => 1 / (4 * Real.sqrt 2)
    | 4, 0 => 1 / (4 * Real.sqrt 2)
    | 4, 2 => -(1 / (4 * Real.sqrt 2))
    | _, _ => 0

private lemma adjQ4_mul_adjA4 : adjQ4 * adjA4 = adjQA4 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq30 : Real.sqrt 30 = Real.sqrt 2 * Real.sqrt 15 := by
    rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq1415 : Real.sqrt (14 / 15) = Real.sqrt 14 / Real.sqrt 15 :=
    Real.sqrt_div (by norm_num) _
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [adjQ4, adjA4, adjQA4, hsq30, hsq1415] <;>
    field_simp [hs2, hs15]

private lemma adjCounterexampleGraph_normAdjMatrix_eq :
    adjCounterexampleGraph.normAdjMatrix = adjQ4 * adjA4 * adjQ4ᵀ := by
  rw [adjQ4_mul_adjA4]
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq14 : Real.sqrt 14 = Real.sqrt 2 * Real.sqrt 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq30 : Real.sqrt 30 = Real.sqrt 2 * Real.sqrt 15 := by
    rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq1415 : Real.sqrt (14 / 15) = Real.sqrt 2 * Real.sqrt 7 / Real.sqrt 15 := by
    rw [Real.sqrt_div (by norm_num), hsq14]
  ext i j
  rw [SymmetricWeightGraph.normAdjMatrix_apply, adjCounterexampleGraph_weightedDegree,
    adjCounterexampleGraph_weightedDegree, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [adjCounterexampleGraph, adjQA4, adjQ4, hs16, hsq14, hsq28, hsq30, hsq1415] <;>
    field_simp [hs2, hs7, hs15] <;>
    ring_nf <;>
    simp [hsq2, hsq7] <;>
    norm_num

/-- Orthonormal `5 × 2` matrix for `M(adjCounterexampleGraph.liftPair 0 1)`. -/
private noncomputable def adjQ2 : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ adjQ4 i ⟨j.val, by omega⟩

private noncomputable def adjA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 16
    | 0, 1 => Real.sqrt 15 / 4
    | 1, 0 => Real.sqrt 15 / 4
    | _, _ => 0

private lemma adjQ2_transpose_mul : adjQ2ᵀ * adjQ2 = 1 := by
  have h4 := adjQ4_transpose_mul
  ext i j
  have hij := congr_fun (congr_fun h4 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simpa [adjQ2, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij

private lemma adjCounterexampleGraph_liftPair_weight (i j : Fin 5) :
    (adjCounterexampleGraph.liftPair 0 1).weight i j =
      match i.val, j.val with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => 1 / 2
      | 0, 2 | 1, 2 | 2, 0 | 2, 1 => 14
      | 0, 3 | 1, 3 | 3, 0 | 3, 1 | 0, 4 | 1, 4 | 4, 0 | 4, 1 => 1 / 2
      | _, _ => 0 := by
  let π := SymmetricWeightGraph.pairMergeProj (V := Fin 5) 0 1
  have hfib0 : SymmetricWeightGraph.fiber π (π 0) = {0, 1} := by
    ext z; fin_cases z <;> simp [SymmetricWeightGraph.mem_fiber, π,
      SymmetricWeightGraph.pairMergeProj_eq_iff]
  have hfib1 : SymmetricWeightGraph.fiber π (π 1) = {0, 1} := by
    ext z; fin_cases z <;> simp [SymmetricWeightGraph.mem_fiber, π,
      SymmetricWeightGraph.pairMergeProj_eq_iff]
  have hfib2 : SymmetricWeightGraph.fiber π (π 2) = {2} := by
    ext z; fin_cases z <;> simp [SymmetricWeightGraph.mem_fiber, π,
      SymmetricWeightGraph.pairMergeProj_eq_iff]
  have hfib3 : SymmetricWeightGraph.fiber π (π 3) = {3} := by
    ext z; fin_cases z <;> simp [SymmetricWeightGraph.mem_fiber, π,
      SymmetricWeightGraph.pairMergeProj_eq_iff]
  have hfib4 : SymmetricWeightGraph.fiber π (π 4) = {4} := by
    ext z; fin_cases z <;> simp [SymmetricWeightGraph.mem_fiber, π,
      SymmetricWeightGraph.pairMergeProj_eq_iff]
  rw [SymmetricWeightGraph.liftPair_eq, SymmetricWeightGraph.lift_weight,
    SymmetricWeightGraph.coarsen_weight]
  change (∑ a ∈ SymmetricWeightGraph.fiber π (π i), ∑ b ∈ SymmetricWeightGraph.fiber π (π j),
      adjCounterexampleGraph.weight a b) /
      (((SymmetricWeightGraph.fiber π (π i)).card : ℝ) *
        ((SymmetricWeightGraph.fiber π (π j)).card : ℝ)) = _
  fin_cases i <;> fin_cases j <;>
    simp [hfib0, hfib1, hfib2, hfib3, hfib4, adjCounterexampleGraph] <;>
    norm_num

private lemma adjCounterexampleGraph_liftPair_weightedDegree (v : Fin 5) :
    (adjCounterexampleGraph.liftPair 0 1).weightedDegree v =
      adjCounterexampleGraph.weightedDegree v := by
  rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fin.sum_univ_five,
    adjCounterexampleGraph_weightedDegree]
  fin_cases v <;> norm_num [adjCounterexampleGraph_liftPair_weight]

private noncomputable def adjQA2 : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 0 => 1 / (16 * Real.sqrt 2)
    | 0, 1 | 1, 1 => Real.sqrt 15 / (4 * Real.sqrt 2)
    | 2, 0 => Real.sqrt 14 / 4
    | 3, 0 | 4, 0 => 1 / (4 * Real.sqrt 2)
    | _, _ => 0

private lemma adjQ2_mul_adjA2 : adjQ2 * adjA2 = adjQA2 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq30 : Real.sqrt 30 = Real.sqrt 2 * Real.sqrt 15 := by
    rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq1415 : Real.sqrt (14 / 15) = Real.sqrt 14 / Real.sqrt 15 :=
    Real.sqrt_div (by norm_num) _
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [adjQ2, adjQ4, adjA2, adjQA2, hsq30, hsq1415] <;>
    field_simp [hs2, hs15]

private lemma adjCounterexampleGraph_liftPair_normAdjMatrix_eq :
    (adjCounterexampleGraph.liftPair 0 1).normAdjMatrix = adjQ2 * adjA2 * adjQ2ᵀ := by
  rw [adjQ2_mul_adjA2]
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq14 : Real.sqrt 14 = Real.sqrt 2 * Real.sqrt 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq30 : Real.sqrt 30 = Real.sqrt 2 * Real.sqrt 15 := by
    rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq1415 : Real.sqrt (14 / 15) = Real.sqrt 2 * Real.sqrt 7 / Real.sqrt 15 := by
    rw [Real.sqrt_div (by norm_num), hsq14]
  ext i j
  rw [SymmetricWeightGraph.normAdjMatrix_apply, adjCounterexampleGraph_liftPair_weightedDegree,
    adjCounterexampleGraph_liftPair_weightedDegree, adjCounterexampleGraph_weightedDegree,
    adjCounterexampleGraph_weightedDegree, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [adjCounterexampleGraph_liftPair_weight, adjQA2, adjQ2, adjQ4, hs16, hsq14, hsq28, hsq30,
      hsq1415] <;>
    field_simp [hs2, hs7, hs15] <;>
    ring_nf <;>
    simp [hsq2, hsq7] <;>
    norm_num

/-- **Adjacent-pair disproof of literal Theorem 1 (`main.tex:113-116`)**:
even when the merged vertices `0` and `1` are **adjacent** (`w(0, 1) = 1 > 0`) in a 5-vertex
loopless connected integer-weighted graph with equal hub degrees `d_0 = d_1 = 16`, we have
`‖w_0/d_0 - w_1/d_1‖_1 = 1/4`, yet `‖Λ - Λ̂‖_∞ ≥ (1 + √65) / 32 > 1/4`. -/
theorem theorem1_adjacent_counterexample :
    adjCounterexampleGraph.Connected ∧
    adjCounterexampleGraph.HasPosDegrees ∧
    adjCounterexampleGraph.supportGraph.Adj 0 1 ∧
    adjCounterexampleGraph.weightedDegree 0 = adjCounterexampleGraph.weightedDegree 1 ∧
    adjCounterexampleGraph.normAdjL1Dist 0 1 = 1 / 4 ∧
    (1 / 4 : ℝ) < SymmetricWeightGraph.spectralInfDist
      adjCounterexampleGraph (adjCounterexampleGraph.liftPair 0 1) := by
  refine ⟨adjCounterexampleGraph_connected, adjCounterexampleGraph_hasPosDegrees,
    (SymmetricWeightGraph.supportGraph_adj _ _ _).mpr
      ⟨by decide, by norm_num [adjCounterexampleGraph]⟩,
    by simp [adjCounterexampleGraph_weightedDegree],
    adjCounterexampleGraph_normAdjL1Dist, ?_⟩
  let dG : Fin 5 → ℝ := fun i ↦
    match i.val with
    | 0 => 0
    | 1 => 1 + (1 - Real.sqrt 65) / 32
    | 2 => 1
    | 3 => 1 + (1 + Real.sqrt 65) / 32
    | 4 => 31 / 16
    | _ => 0
  let dH : Fin 5 → ℝ := fun i ↦
    match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 31 / 16 | _ => 0
  have hs65_gt8 : (8 : ℝ) < Real.sqrt 65 := by
    have h : (8 : ℝ) ^ 2 < (Real.sqrt 65) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 65]
  have hs65_lt9 : Real.sqrt 65 < 9 := by
    have h : (Real.sqrt 65) ^ 2 < (9 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 65]
  have hmonoG : Monotone (dG ∘ finCongr (Fintype.card_fin 5)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Function.comp_apply, finCongr_apply, Fin.val_cast, dG]
    all_goals first | linarith | exact absurd hab (by decide)
  have hmonoH : Monotone (dH ∘ finCongr (Fintype.card_fin 5)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Function.comp_apply, finCongr_apply, Fin.val_cast, dH]
    all_goals first | linarith | exact absurd hab (by decide)
  have hcharG : adjCounterexampleGraph.normLaplacian.charpoly = (Matrix.diagonal dG).charpoly := by
    rw [SymmetricWeightGraph.normLaplacian_eq_one_sub adjCounterexampleGraph_hasPosDegrees,
      adjCounterexampleGraph_normAdjMatrix_eq, charpoly_one_sub_conj_isometry adjQ4_transpose_mul]
    have hcard : Fintype.card (Fin 5) - Fintype.card (Fin 4) = 1 := by simp
    rw [hcard, pow_one]
    have hblk := charpoly_fin_four_twoBlocks
      (15 / 16 : ℝ) (-(Real.sqrt 15 / 4)) (-(Real.sqrt 15 / 4)) 1
      (17 / 16 : ℝ) (-(1 / 4)) (-(1 / 4)) 1
    dsimp only at hblk
    have h1A : (1 - adjA4 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.of fun i j ↦
          match i.val, j.val with
          | 0, 0 => 15 / 16 | 0, 1 => -(Real.sqrt 15 / 4)
          | 1, 0 => -(Real.sqrt 15 / 4) | 1, 1 => 1
          | 2, 2 => 17 / 16 | 2, 3 => -(1 / 4)
          | 3, 2 => -(1 / 4) | 3, 3 => 1
          | _, _ => 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adjA4] <;> norm_num
    have hchar1A : (1 - adjA4 : Matrix (Fin 4) (Fin 4) ℝ).charpoly =
        ((X - C (15 / 16 : ℝ)) * (X - C 1) -
          C (-(Real.sqrt 15 / 4) * -(Real.sqrt 15 / 4))) *
        ((X - C (17 / 16 : ℝ)) * (X - C 1) - C (-(1 / 4 : ℝ) * -(1 / 4))) := by
      refine (congrArg Matrix.charpoly ?_).trans hblk
      rw [h1A]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hchar1A, Matrix.charpoly_diagonal, Fin.prod_univ_five]
    have hsq15 : (-(Real.sqrt 15 / 4)) * (-(Real.sqrt 15 / 4)) = 15 / 16 := by
      have : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsq65 : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
    rw [hsq15]
    have hdG_eval : (X - C (dG 0)) * (X - C (dG 1)) * (X - C (dG 2)) * (X - C (dG 3)) *
        (X - C (dG 4)) =
        X * (X - (1 + C (1 / 32 : ℝ) * (1 - C (Real.sqrt 65)))) * (X - 1) *
          (X - (1 + C (1 / 32 : ℝ) * (1 + C (Real.sqrt 65)))) * (X - C (31 / 16 : ℝ)) := by
      have h1 : dG 1 = 1 + (1 / 32 : ℝ) * (1 - Real.sqrt 65) := by
        change 1 + (1 - Real.sqrt 65) / 32 = _; ring
      have h3 : dG 3 = 1 + (1 / 32 : ℝ) * (1 + Real.sqrt 65) := by
        change 1 + (1 + Real.sqrt 65) / 32 = _; ring
      have h0 : dG 0 = 0 := rfl
      have h2 : dG 2 = 1 := rfl
      have h4 : dG 4 = 31 / 16 := rfl
      rw [h0, h1, h2, h3, h4]
      simp only [map_zero, sub_zero, map_add, map_one, map_mul, map_sub]
    rw [hdG_eval]
    have hfac1 : (X - C (15 / 16 : ℝ)) * (X - C (1 : ℝ)) - C (15 / 16 : ℝ) =
        X * (X - C (31 / 16 : ℝ)) := by
      have hadd : C (15 / 16 : ℝ) + C (1 : ℝ) = C (31 / 16 : ℝ) := by
        rw [← map_add]; norm_num
      have hmul : C (15 / 16 : ℝ) * C (1 : ℝ) = C (15 / 16 : ℝ) := by
        rw [← map_mul]; norm_num
      linear_combination -X * hadd + hmul
    have hfac2 : (X - (1 + C (1 / 32 : ℝ) * (1 - C (Real.sqrt 65)))) *
        (X - (1 + C (1 / 32 : ℝ) * (1 + C (Real.sqrt 65)))) =
        (X - C (17 / 16 : ℝ)) * (X - C (1 : ℝ)) - C (-(1 / 4 : ℝ) * -(1 / 4)) := by
      have hsum : (1 : ℝ[X]) + C (1 / 32 : ℝ) * (1 - C (Real.sqrt 65)) +
          (1 + C (1 / 32 : ℝ) * (1 + C (Real.sqrt 65))) = C (17 / 16 : ℝ) + C (1 : ℝ) := by
        have h16 : (1 : ℝ[X]) + 1 + C (1 / 32 : ℝ) * 2 = C (17 / 16 : ℝ) + C (1 : ℝ) := by
          have h2 : (2 : ℝ[X]) = C (2 : ℝ) := (map_ofNat C 2).symm
          rw [h2, ← map_one (f := C), ← map_mul, ← map_add, ← map_add, ← map_add]
          congr 1; norm_num
        linear_combination h16
      have hprod : (1 + C (1 / 32 : ℝ) * (1 - C (Real.sqrt 65))) *
          (1 + C (1 / 32 : ℝ) * (1 + C (Real.sqrt 65))) =
          C (17 / 16 : ℝ) * C (1 : ℝ) - C (-(1 / 4 : ℝ) * -(1 / 4)) := by
        have hC65 : C (Real.sqrt 65) * C (Real.sqrt 65) = C 65 := by
          rw [← map_mul, hsq65]
        have hnum : (1 : ℝ[X]) + C (1 / 32 : ℝ) * 2 + C (1 / 32 : ℝ) ^ 2 * (1 - C 65) =
            C (17 / 16 : ℝ) * C (1 : ℝ) - C (-(1 / 4 : ℝ) * -(1 / 4)) := by
          have h2 : (2 : ℝ[X]) = C (2 : ℝ) := (map_ofNat C 2).symm
          rw [h2, ← map_one (f := C), ← map_pow, ← map_sub, ← map_mul, ← map_mul,
            ← map_add, ← map_add, ← map_mul, ← map_sub]
          congr 1; norm_num
        linear_combination -C (1 / 32 : ℝ) ^ 2 * hC65 + hnum
      linear_combination -X * hsum + hprod
    rw [hfac1, ← hfac2]
    ring
  have hcharH : (adjCounterexampleGraph.liftPair 0 1).normLaplacian.charpoly =
      (Matrix.diagonal dH).charpoly := by
    rw [SymmetricWeightGraph.normLaplacian_eq_one_sub
        (SymmetricWeightGraph.liftPair_hasPosDegrees adjCounterexampleGraph_hasPosDegrees),
      adjCounterexampleGraph_liftPair_normAdjMatrix_eq,
      charpoly_one_sub_conj_isometry adjQ2_transpose_mul]
    have hcard : Fintype.card (Fin 5) - Fintype.card (Fin 2) = 3 := by simp
    rw [hcard]
    have h2 : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = X * (X - C (31 / 16 : ℝ)) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      have h00 : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 0 0 = X - C (15 / 16 : ℝ) := by
        rw [Matrix.charmatrix_apply_eq]
        have : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 15 / 16 := by simp [adjA2]; norm_num
        rw [this]
      have h11 : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 1 1 = X - C (1 : ℝ) := by
        rw [Matrix.charmatrix_apply_eq]
        have : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp [adjA2]
        rw [this]
      have h01 : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 0 1 =
          C (Real.sqrt 15 / 4) := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
        have : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(Real.sqrt 15 / 4) := by simp [adjA2]
        rw [this, map_neg, neg_neg]
      have h10 : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 1 0 =
          C (Real.sqrt 15 / 4) := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
        have : (1 - adjA2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(Real.sqrt 15 / 4) := by simp [adjA2]
        rw [this, map_neg, neg_neg]
      have hC15 : C (Real.sqrt 15 / 4) * C (Real.sqrt 15 / 4) = C (15 / 16 : ℝ) := by
        rw [← map_mul]
        congr 1
        have : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hadd : C (15 / 16 : ℝ) + C (1 : ℝ) = C (31 / 16 : ℝ) := by
        rw [← map_add]; norm_num
      have hmul : C (15 / 16 : ℝ) * C (1 : ℝ) = C (15 / 16 : ℝ) := by
        rw [← map_mul]; norm_num
      rw [h00, h11, h01, h10, hC15]
      linear_combination -X * hadd + hmul
    rw [h2, Matrix.charpoly_diagonal, Fin.prod_univ_five]
    have hdH_eval : (X - C (dH 0)) * (X - C (dH 1)) * (X - C (dH 2)) * (X - C (dH 3)) *
        (X - C (dH 4)) =
        X * (X - 1) * (X - 1) * (X - 1) * (X - C (31 / 16 : ℝ)) := by
      have h0 : dH 0 = 0 := rfl
      have h1 : dH 1 = 1 := rfl
      have h2' : dH 2 = 1 := rfl
      have h3 : dH 3 = 1 := rfl
      have h4 : dH 4 = 31 / 16 := rfl
      rw [h0, h1, h2', h3, h4]
      simp only [map_zero, sub_zero, map_one]
    rw [hdH_eval]
    ring
  have hDG : (Matrix.diagonal dG).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  have hDH : (Matrix.diagonal dH).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  let i₃ : Fin (Fintype.card (Fin 5)) := ⟨3, by simp⟩
  have hle := SymmetricWeightGraph.abs_normLapEigenvalue_sub_le_spectralInfDist
    adjCounterexampleGraph (adjCounterexampleGraph.liftPair 0 1) i₃
  have heG : adjCounterexampleGraph.normLapEigenvalue i₃ = 1 + (1 + Real.sqrt 65) / 32 := by
    rw [SymmetricWeightGraph.normLapEigenvalue_apply,
      congr_fun (eigenvalues₀_eq_of_charpoly_eq _ hDG hcharG) i₃.rev]
    simpa [dG, i₃] using eigenvalues₀_diagonal_rev dG (finCongr (Fintype.card_fin 5)) hmonoG i₃
  have heH : (adjCounterexampleGraph.liftPair 0 1).normLapEigenvalue i₃ = 1 := by
    rw [SymmetricWeightGraph.normLapEigenvalue_apply,
      congr_fun (eigenvalues₀_eq_of_charpoly_eq _ hDH hcharH) i₃.rev]
    simpa [dH, i₃] using eigenvalues₀_diagonal_rev dH (finCongr (Fintype.card_fin 5)) hmonoH i₃
  rw [heG, heH] at hle
  have hdiff : |(1 + (1 + Real.sqrt 65) / 32) - 1| = (1 + Real.sqrt 65) / 32 := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  rw [hdiff] at hle
  linarith

end AdjacentCounterexample

end Papers.arxiv_2204_11757

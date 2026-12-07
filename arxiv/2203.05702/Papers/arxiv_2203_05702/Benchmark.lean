module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Mengyuan Wang, Mehran Mesbahi, Ufuk
   Topcu, "Vertiport Selection in Hybrid Air-Ground Transportation Networks via Mathematical
   Programs with Equilibrium Constraints", arXiv:2203.05702 (v2),
   https://arxiv.org/abs/2203.05702. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05702.VertiportSelection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Hybrid Air-Ground Benchmark and Sharpness Witnesses

This module constructs an explicit hybrid air-ground transportation network benchmark in Lean with
standard axioms to certify joint satisfiability of the standing network, demand, capacity-grid, and
ground-feasibility hypotheses, demonstrate strict MPEC/MILP superiority over the demand-weighted
Knapsack benchmark, establish strict ground-loading reduction under budget increase, and witness
the necessity of large Big-$M$ thresholds due to unbounded optimal vertiport delay rays.

## Main declarations

- `benchmarkNet`, `benchmarkDest`, `benchmarkS`, `benchmarkC`, `benchmarkF`, `benchmarkG`,
  `benchmarkK`, `benchmarkA`, `benchmarkProblem`, `benchmarkVertiportDest`,
  `benchmarkVertiportDest_match`, `benchmarkKnapsackWeight`: explicit 4-node, 3-vertiport,
  3-ground-link, 1-air-link hybrid benchmark instance with 3 destinations matching all
  candidate vertiport nodes.
- `hybrid_mpec_milp_knapsack_benchmark`: certifies all standing hypotheses jointly (including
  `IsVertiportDestMatch`), computes the budget `γ = 0` ground baseline (`300`), proves global
  MPEC optimality and MILP optimality at budget `γ = 2` with total loading `110`, ground loading
  `100`, and positive air flow `10`, proves demand-based Knapsack optimality at `benchmarkBKnap`
  (`knapsackObj = 2000`) with strictly worse total and ground loading (`300 > 110`, `300 > 100`),
  and proves strict ground-loading reduction.
- `benchmark_milp_infeasible_of_small_mu`: proves that at budget `γ = 0`, even though the MPEC is
  feasible, any MILP with `μ < 190` is strictly infeasible.
- `benchmark_mpec_unbounded_optimal_delay_ray`: constructs an explicit unbounded ray of global MPEC
  optimal solutions parametrized by `t ≥ 0`.

## Source correspondence

Supports Section IV-B (Big-$M$ sensitivity and unbounded multiplier rays) and Section V-B--C
(MPEC/MILP vs. demand-based Knapsack benchmark and ground-loading reduction) of
`arXiv:2203.05702v2`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2203_05702

section Benchmark

/-- 4-node, 3-vertiport, 3-ground-link, 1-air-link hybrid network for comparing MPEC, MILP, and
demand-based Knapsack vertiport selection:
- nodes `{0, 1, 2, 3}`, candidate vertiports at `{0, 1, 2}` (`Fin 3 → Fin 4`),
- ground links `(3, 1)`, `(0, 2)` (congested), `(0, 2)` (wide slower bypass),
- air link `(0, 2)` connecting candidate vertiports `0` and `2`. -/
def benchmarkNet : HybridNetwork 4 3 3 1 where
  vertiportNode := ![0, 1, 2]
  groundLink := ![(3, 1), (0, 2), (0, 2)]
  airLink := ![(0, 2)]

/-- Destination map assigning destinations `{0, 1, 2}` to nodes `{1, 2, 0}` so every candidate
vertiport node belongs to the destination set. -/
def benchmarkDest : Fin 3 → Fin 4 := ![1, 2, 0]

/-- Origin-destination demand matrix `S ∈ ℝ^{4 × 3}`: high uncongested demand `100` from node `3`
to destination `0` (node `1`), congested demand `10` from node `0` to destination `1` (node `2`),
and zero demand to destination `2` (node `0`). -/
def benchmarkS : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 10, 0; -100, 0, 0; 0, -10, 0; 100, 0, 0]

/-- Free travel-time vector `c ∈ ℝ^4`: ground links `[1, 5, 20]` and fast air link `[1]`. -/
def benchmarkC : Fin 4 → ℝ := ![1, 5, 20, 1]

/-- Link flow capacity vector `f ∈ ℝ^4`: uncongested ground link `200` on `3 → 1`, tight `5` and
wide `20` on `0 → 2`, and `10` on air link `0 → 2`. -/
def benchmarkF : Fin 4 → ℝ := ![200, 5, 20, 10]

/-- Ordered candidate vertiport capacity grid `G ∈ ℝ^{3 × 2}` with options `[10, 20]` per
vertiport. -/
def benchmarkG : Matrix (Fin 3) (Fin 2) ℝ :=
  !![10, 20; 10, 20; 10, 20]

/-- Vertiport cost matrix `K ∈ ℝ^{3 × 2}` costing `1` for capacity `10` and `2` for capacity `20`.
-/
def benchmarkK : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 2; 1, 2; 1, 2]

/-- Vacuous zero logical constraint matrix `A ∈ ℝ^{1 × (3 * 2)}` for unconstrained budget sweeps. -/
def benchmarkA : Matrix (Fin 1) (Fin (3 * 2)) ℝ := 0

/-- Benchmark vertiport selection problem parameterized by budget `γ` and cost weight `ω`. -/
noncomputable def benchmarkProblem (γ ω : ℝ) : VertiportProblem 4 3 4 3 2 1 where
  S := benchmarkS
  E := benchmarkNet.incidenceMatrix
  D := benchmarkNet.vertiportIncidenceMatrix
  c := benchmarkC
  f := benchmarkF
  G := benchmarkG
  K := benchmarkK
  A := benchmarkA
  b := 0
  γ := γ
  ω := ω

/-- Matching candidate vertiports `{0, 1, 2}` at nodes `{0, 1, 2}` to destinations `{2, 0, 1}`
so `benchmarkNet.vertiportNode k = benchmarkDest (benchmarkVertiportDest k)` for every `k`. -/
def benchmarkVertiportDest : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Exact Section V-B node-matching certificate `v(k) = s(d)` for `benchmarkNet`, `benchmarkDest`,
and `benchmarkVertiportDest`. -/
theorem benchmarkVertiportDest_match :
    IsVertiportDestMatch benchmarkNet.vertiportNode benchmarkDest benchmarkVertiportDest :=
  isVertiportDestMatch_iff.mpr fun k ↦ by fin_cases k <;> rfl

/-- Heuristic Knapsack value vector `w` induced by `vertiportDemandHeuristic` on `benchmarkS`. -/
def benchmarkKnapsackWeight : Fin 3 → ℝ :=
  vertiportDemandHeuristic benchmarkDest benchmarkVertiportDest benchmarkVertiportDest_match
    benchmarkS

/-- Ground-only zero selection matrix `B = 0`. -/
def benchBZero : Matrix (Fin 3) (Fin 2) ℝ := 0

/-- MPEC-optimal selection matrix `B` activating vertiports `0` and `2` at capacity `10` each. -/
def benchBMPEC : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 1, 0]

/-- Knapsack-optimal selection matrix `B` putting full capacity `20` at uncongested vertiport `1`.
-/
def benchBKnap : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 1; 0, 0]

/-- Ground-only equilibrium flow matrix `X` routing `10` units from `0 → 2` over ground links. -/
def benchXGround : Matrix (Fin 4) (Fin 3) ℝ := !![100, 0, 0; 0, 5, 0; 0, 5, 0; 0, 0, 0]

/-- Dual reduced-cost matrix `U` for the ground-only baseline equilibrium. -/
def benchUGround : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 1, 1; 20, 0, 20; 20, 0, 20; 20, 0, 20]

/-- Dual node-potential matrix `V` for the ground-only baseline equilibrium. -/
def benchVGround : Matrix (Fin 4) (Fin 3) ℝ := !![0, 20, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0]

/-- Dual link-congestion multiplier `p` for the ground-only baseline equilibrium. -/
def benchPGround : Fin 4 → ℝ := ![0, 15, 0, 0]

/-- Dual vertiport-delay multiplier `q` for the ground-only baseline equilibrium. -/
def benchQGround0 : Fin 3 → ℝ := ![19, 0, 0]

/-- MPEC-optimal equilibrium flow matrix `X` diverting all `10` units of `0 → 2` traffic onto air
link `3`. -/
def benchXMPEC : Matrix (Fin 4) (Fin 3) ℝ := !![100, 0, 0; 0, 0, 0; 0, 0, 0; 0, 10, 0]

/-- Dual reduced-cost matrix `U` at the budget `γ = 2` MPEC/MILP optimum. -/
def benchUMPEC : Matrix (Fin 4) (Fin 3) ℝ := !![0, 1, 1; 5, 4, 5; 20, 19, 20; 1, 0, 1]

/-- Dual node-potential matrix `V` at the budget `γ = 2` MPEC/MILP optimum. -/
def benchVMPEC : Matrix (Fin 4) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0]

/-- Dual link-congestion multiplier `p` at the budget `γ = 2` MPEC/MILP optimum. -/
def benchPMPEC : Fin 4 → ℝ := ![0, 0, 0, 0]

/-- Dual vertiport-delay multiplier `q` at the budget `γ = 2` MPEC/MILP optimum. -/
def benchQMPEC : Fin 3 → ℝ := ![0, 0, 0]

private lemma benchmarkNet_isWellFormed : IsWellFormedNetwork benchmarkNet := by
  rw [isWellFormedNetwork_iff]
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [benchmarkNet] at hab ⊢
  · fin_cases k <;> decide
  · fin_cases k; decide

private lemma benchmarkS_isDemand : IsDemandMatrix benchmarkDest benchmarkS := by
  rw [isDemandMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchmarkDest, benchmarkS] at hij ⊢
  · fin_cases j <;>
      norm_num [benchmarkDest, benchmarkS, Fin.sum_univ_four, Finset.sum_erase_eq_sub]

private lemma benchmarkG_isOrdered : IsOrderedCapacityGrid benchmarkG := by
  rw [isOrderedCapacityGrid_iff]
  refine ⟨fun i j ↦ ?_, fun i j₁ j₂ hlt ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [benchmarkG]
  · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> norm_num [benchmarkG]

private lemma benchmarkNet_E_eq :
    benchmarkNet.incidenceMatrix =
      !![(0 : ℝ), 1, 1, 1; -1, 0, 0, 0; 0, -1, -1, -1; 1, 0, 0, 0] := by
  have hk0 : (0 : Fin 4) = Fin.castAdd 1 (0 : Fin 3) := rfl
  have hk1 : (1 : Fin 4) = Fin.castAdd 1 (1 : Fin 3) := rfl
  have hk2 : (2 : Fin 4) = Fin.castAdd 1 (2 : Fin 3) := rfl
  have hk3 : (3 : Fin 4) = Fin.natAdd 3 (0 : Fin 1) := rfl
  have hl0 : benchmarkNet.linkEndpoints (0 : Fin 4) = (3, 1) := by
    rw [hk0, HybridNetwork.linkEndpoints_castAdd]; rfl
  have hl1 : benchmarkNet.linkEndpoints (1 : Fin 4) = (0, 2) := by
    rw [hk1, HybridNetwork.linkEndpoints_castAdd]; rfl
  have hl2 : benchmarkNet.linkEndpoints (2 : Fin 4) = (0, 2) := by
    rw [hk2, HybridNetwork.linkEndpoints_castAdd]; rfl
  have hl3 : benchmarkNet.linkEndpoints (3 : Fin 4) = (0, 2) := by
    rw [hk3, HybridNetwork.linkEndpoints_natAdd]; rfl
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [HybridNetwork.incidenceMatrix_apply, hl0, hl1, hl2, hl3]

private lemma benchmarkNet_D_eq :
    benchmarkNet.vertiportIncidenceMatrix =
      !![(0 : ℝ), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 1] := by
  have hk0 : (0 : Fin 4) = Fin.castAdd 1 (0 : Fin 3) := rfl
  have hk1 : (1 : Fin 4) = Fin.castAdd 1 (1 : Fin 3) := rfl
  have hk2 : (2 : Fin 4) = Fin.castAdd 1 (2 : Fin 3) := rfl
  have hk3 : (3 : Fin 4) = Fin.natAdd 3 (0 : Fin 1) := rfl
  ext i k
  fin_cases k
  · rw [show (⟨0, by omega⟩ : Fin 4) = Fin.castAdd 1 0 from hk0,
      vertiportIncidenceMatrix_ground_eq_zero]; fin_cases i <;> rfl
  · rw [show (⟨1, by omega⟩ : Fin 4) = Fin.castAdd 1 1 from hk1,
      vertiportIncidenceMatrix_ground_eq_zero]; fin_cases i <;> rfl
  · rw [show (⟨2, by omega⟩ : Fin 4) = Fin.castAdd 1 2 from hk2,
      vertiportIncidenceMatrix_ground_eq_zero]; fin_cases i <;> rfl
  · rw [show (⟨3, by omega⟩ : Fin 4) = Fin.natAdd 3 (0 : Fin 1) from hk3,
      vertiportIncidenceMatrix_air_apply benchmarkNet_isWellFormed]
    fin_cases i <;> simp [benchmarkNet]

private lemma benchmarkKnapsackWeight_eq : benchmarkKnapsackWeight = ![0, 100, 10] := by
  ext k
  fin_cases k <;>
    simp [benchmarkKnapsackWeight, vertiportDemandHeuristic_apply, totalDestinationDemand_apply,
      benchmarkDest, benchmarkVertiportDest, benchmarkS, Fin.sum_univ_four, Finset.sum_erase_eq_sub]

private lemma benchBZero_isDesign {γ ω : ℝ} (hγ : 0 ≤ γ) :
    IsDesignFeasible (benchmarkProblem γ ω) benchBZero := by
  rw [isDesignFeasible_iff, isSelectionMatrix_iff, isBinaryMatrix_iff, isBudgetFeasible_iff,
    isLogicalFeasible_iff]
  refine ⟨⟨fun i j ↦ Or.inl rfl, fun i ↦ by simp [benchBZero]⟩, by simpa [benchBZero], fun r ↦ ?_⟩
  simp [benchmarkProblem, benchmarkA, benchBZero]

private lemma benchBMPEC_isDesign {γ ω : ℝ} (hγ : 2 ≤ γ) :
    IsDesignFeasible (benchmarkProblem γ ω) benchBMPEC := by
  rw [isDesignFeasible_iff, isSelectionMatrix_iff, isBinaryMatrix_iff, isBudgetFeasible_iff,
    isLogicalFeasible_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_, fun r ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchBMPEC]
  · fin_cases i <;> simp [benchBMPEC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hc : selectionCost benchmarkK benchBMPEC = 2 := by
      norm_num [selectionCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, benchmarkK, benchBMPEC]
    change selectionCost benchmarkK benchBMPEC ≤ γ
    linarith
  · simp [benchmarkProblem, benchmarkA]

private lemma benchBKnap_isDesign {γ ω : ℝ} (hγ : 2 ≤ γ) :
    IsDesignFeasible (benchmarkProblem γ ω) benchBKnap := by
  rw [isDesignFeasible_iff, isSelectionMatrix_iff, isBinaryMatrix_iff, isBudgetFeasible_iff,
    isLogicalFeasible_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_, fun r ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchBKnap]
  · fin_cases i <;> simp [benchBKnap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hc : selectionCost benchmarkK benchBKnap = 2 := by
      norm_num [selectionCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, benchmarkK, benchBKnap]
    change selectionCost benchmarkK benchBKnap ≤ γ
    linarith
  · simp [benchmarkProblem, benchmarkA]

private lemma selectedCapacity_benchBMPEC :
    selectedCapacity benchmarkG benchBMPEC = ![10, 0, 10] := by
  ext i
  fin_cases i <;>
    norm_num [selectedCapacity_apply, benchmarkG, benchBMPEC, Fin.sum_univ_two]

private lemma selectedCapacity_benchBKnap :
    selectedCapacity benchmarkG benchBKnap = ![0, 20, 0] := by
  ext i
  fin_cases i <;>
    norm_num [selectedCapacity_apply, benchmarkG, benchBKnap, Fin.sum_univ_two]

private lemma benchGround_isPrimalFeasible (g : Fin 3 → ℝ) (hg : 0 ≤ g) :
    IsFlowLPFeasible benchmarkS benchmarkNet.incidenceMatrix
      benchmarkNet.vertiportIncidenceMatrix benchmarkF g benchXGround := by
  rw [isFlowLPFeasible_iff, benchmarkNet_E_eq, benchmarkNet_D_eq]
  refine ⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkS, benchXGround, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases k <;> fin_cases j <;> norm_num [benchXGround]
  · fin_cases k <;> norm_num [benchmarkF, benchXGround, linkTotalFlow_apply, Fin.sum_univ_three]
  · fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, linkTotalFlow_apply, benchXGround, Fin.sum_univ_four,
        Fin.sum_univ_three] using hg _

private lemma benchGround_isMPEC_of_g0 {γ ω : ℝ} {B : Matrix (Fin 3) (Fin 2) ℝ}
    (hDes : IsDesignFeasible (benchmarkProblem γ ω) B) (h0 : selectedCapacity benchmarkG B 0 = 0) :
    IsMPECFeasible (benchmarkProblem γ ω) (selectedCapacity benchmarkG B) B
      benchPGround benchQGround0 benchXGround benchUGround benchVGround := by
  have hg_nn : 0 ≤ selectedCapacity benchmarkG B :=
    selectedCapacity_nonneg (fun i j ↦ benchmarkG_isOrdered.to_isPositiveMatrix.nonneg i j)
      (isDesignFeasible_iff.mp hDes).1.isBinaryMatrix.nonneg
  rw [isMPECFeasible_iff, isPrimalDualFeasible_iff, isFlowDualFeasible_iff, isZeroDualityGap_iff]
  refine ⟨⟨benchGround_isPrimalFeasible _ hg_nn,
      ⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩⟩, ?_, rfl, hDes⟩
  · change Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
        benchmarkC benchPGround benchQGround0) 1 =
      benchmarkNet.incidenceMatrixᵀ * benchVGround + benchUGround
    rw [benchmarkNet_E_eq, benchmarkNet_D_eq]
    ext k j
    fin_cases k <;> fin_cases j <;>
      norm_num [benchmarkC, benchPGround, benchQGround0, benchVGround, benchUGround,
        equilibriumLinkTime_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  · fin_cases k <;> fin_cases j <;> norm_num [benchUGround]
  · fin_cases k <;> norm_num [benchPGround]
  · fin_cases i <;> norm_num [benchQGround0]
  · change flowPrimalObj benchmarkC benchXGround + benchmarkF ⬝ᵥ benchPGround +
        selectedCapacity benchmarkG B ⬝ᵥ benchQGround0 =
      (benchVGroundᵀ * benchmarkS).trace
    have hq_dot : selectedCapacity benchmarkG B ⬝ᵥ benchQGround0 = 0 := by
      rw [dotProduct, Fin.sum_univ_three, h0]
      norm_num [benchQGround0]
    rw [hq_dot]
    norm_num [flowPrimalObj_eq_sum, benchmarkC, benchXGround, benchmarkF,
      benchPGround, benchVGround, benchmarkS, dotProduct, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

private lemma benchMPEC_isMPEC {γ ω : ℝ} (hγ : 2 ≤ γ) :
    IsMPECFeasible (benchmarkProblem γ ω) (selectedCapacity benchmarkG benchBMPEC) benchBMPEC
      benchPMPEC benchQMPEC benchXMPEC benchUMPEC benchVMPEC := by
  rw [isMPECFeasible_iff, isPrimalDualFeasible_iff, isFlowLPFeasible_iff, isFlowDualFeasible_iff,
    isZeroDualityGap_iff]
  change (((benchmarkNet.incidenceMatrix * benchXMPEC = benchmarkS ∧
      (∀ k j, 0 ≤ benchXMPEC k j) ∧ linkTotalFlow benchXMPEC ≤ benchmarkF ∧
      benchmarkNet.vertiportIncidenceMatrix *ᵥ linkTotalFlow benchXMPEC ≤
        selectedCapacity benchmarkG benchBMPEC) ∧
    (Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
        benchmarkC benchPMPEC benchQMPEC) 1 =
      benchmarkNet.incidenceMatrixᵀ * benchVMPEC + benchUMPEC ∧
      (∀ k j, 0 ≤ benchUMPEC k j) ∧ 0 ≤ benchPMPEC ∧ 0 ≤ benchQMPEC)) ∧
    flowPrimalObj benchmarkC benchXMPEC + benchmarkF ⬝ᵥ benchPMPEC +
        selectedCapacity benchmarkG benchBMPEC ⬝ᵥ benchQMPEC =
      (benchVMPECᵀ * benchmarkS).trace ∧
    selectedCapacity benchmarkG benchBMPEC = selectedCapacity benchmarkG benchBMPEC ∧
    IsDesignFeasible (benchmarkProblem γ ω) benchBMPEC)
  rw [benchmarkNet_E_eq, benchmarkNet_D_eq, selectedCapacity_benchBMPEC]
  refine ⟨⟨⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩,
      ⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩⟩, ?_, rfl, benchBMPEC_isDesign hγ⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkS, benchXMPEC, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases k <;> fin_cases j <;> norm_num [benchXMPEC]
  · fin_cases k <;> norm_num [benchmarkF, benchXMPEC, linkTotalFlow_apply, Fin.sum_univ_three]
  · fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, linkTotalFlow_apply, benchXMPEC];
        rw [Fin.sum_univ_four]; norm_num [Fin.sum_univ_three])
  · ext k j
    fin_cases k <;> fin_cases j <;>
      norm_num [benchmarkC, benchPMPEC, benchQMPEC, benchVMPEC, benchUMPEC,
        equilibriumLinkTime_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  · fin_cases k <;> fin_cases j <;> norm_num [benchUMPEC]
  · fin_cases k <;> norm_num [benchPMPEC]
  · fin_cases i <;> norm_num [benchQMPEC]
  · norm_num [flowPrimalObj_eq_sum, benchmarkC, benchXMPEC, benchmarkF, benchPMPEC, benchQMPEC,
      benchVMPEC, benchmarkS, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]

private lemma benchMPEC_obj_lower_bound {γ ω : ℝ} (hω : 0 ≤ ω)
    {g : Fin 3 → ℝ} {B : Matrix (Fin 3) (Fin 2) ℝ} {p : Fin 4 → ℝ} {q : Fin 3 → ℝ}
    {X U : Matrix (Fin 4) (Fin 3) ℝ} {V : Matrix (Fin 4) (Fin 3) ℝ}
    (h : IsMPECFeasible (benchmarkProblem γ ω) g B p q X U V) :
    110 ≤ mpecObj (benchmarkProblem γ ω) B p q X := by
  have hMPEC := isMPECFeasible_iff.mp h
  have hPD := isPrimalDualFeasible_iff.mp hMPEC.1
  have hX := isFlowLPFeasible_iff.mp hPD.1
  have hD := isFlowDualFeasible_iff.mp hPD.2
  have hS10 : (benchmarkNet.incidenceMatrix * X) 1 0 = benchmarkS 1 0 :=
    congrFun (congrFun hX.1 1) 0
  have hS01 : (benchmarkNet.incidenceMatrix * X) 0 1 = benchmarkS 0 1 :=
    congrFun (congrFun hX.1 0) 1
  simp only [benchmarkNet_E_eq, benchmarkS, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply] at hS10 hS01
  norm_num at hS10 hS01
  have hX00 : X 0 0 = 100 := by linarith
  have hsum1 : X 1 1 + X 2 1 + X 3 1 = 10 := by linarith
  have hprimal : 110 ≤ flowPrimalObj benchmarkC X := by
    rw [flowPrimalObj_eq_sum, Fin.sum_univ_four]
    norm_num [Fin.sum_univ_three, benchmarkC]
    have h01 : 0 ≤ X 0 1 := hX.2.1 0 1
    have h02 : 0 ≤ X 0 2 := hX.2.1 0 2
    have h10 : 0 ≤ X 1 0 := hX.2.1 1 0
    have h12 : 0 ≤ X 1 2 := hX.2.1 1 2
    have h20 : 0 ≤ X 2 0 := hX.2.1 2 0
    have h22 : 0 ≤ X 2 2 := hX.2.1 2 2
    have h30 : 0 ≤ X 3 0 := hX.2.1 3 0
    have h32 : 0 ≤ X 3 2 := hX.2.1 3 2
    have h11 : 0 ≤ X 1 1 := hX.2.1 1 1
    have h21 : 0 ≤ X 2 1 := hX.2.1 2 1
    have h31 : 0 ≤ X 3 1 := hX.2.1 3 1
    linarith
  have hp_dot : 0 ≤ benchmarkF ⬝ᵥ p :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by fin_cases k <;> norm_num [benchmarkF]) (hD.2.2.1 k)
  have hB_des := isDesignFeasible_iff.mp hMPEC.2.2.2
  have hg_nn : 0 ≤ g := by
    rw [hMPEC.2.2.1]
    exact selectedCapacity_nonneg (fun i j ↦ benchmarkG_isOrdered.to_isPositiveMatrix.nonneg i j)
      hB_des.1.isBinaryMatrix.nonneg
  have hq_dot : 0 ≤ g ⬝ᵥ q := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nn i) (hD.2.2.2 i)
  have hK_nn : 0 ≤ selectionCost benchmarkK B :=
    selectionCost_nonneg (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchmarkK])
      hB_des.1.isBinaryMatrix.nonneg
  have hgap : flowPrimalObj benchmarkC X + benchmarkF ⬝ᵥ p + g ⬝ᵥ q =
      (Vᵀ * benchmarkS).trace := isZeroDualityGap_iff.mp hMPEC.2.1
  rw [h.mpecObj_eq_trace]
  change 110 ≤ (Vᵀ * benchmarkS).trace + ω * selectionCost benchmarkK B
  nlinarith

private lemma benchKnap_optimal_of_budget_two :
    IsKnapsackOptimal (benchmarkProblem 2 0) benchmarkKnapsackWeight
      (selectedCapacity benchmarkG benchBKnap) benchBKnap := by
  refine isKnapsackOptimal_iff.mpr ⟨isKnapsackFeasible_iff.mpr
    ⟨rfl, benchBKnap_isDesign (le_refl 2)⟩, fun g' B' h' ↦ ?_⟩
  obtain ⟨hg', hB'⟩ := isKnapsackFeasible_iff.mp h'
  rw [hg', knapsackObj_eq, knapsackObj_eq]
  change benchmarkKnapsackWeight ⬝ᵥ selectedCapacity benchmarkG B' ≤
    benchmarkKnapsackWeight ⬝ᵥ selectedCapacity benchmarkG benchBKnap
  rw [selectedCapacity_benchBKnap]
  have hB'_des := isDesignFeasible_iff.mp hB'
  have hB'_sel := hB'_des.1
  have hcost : selectionCost benchmarkK B' ≤ 2 := isBudgetFeasible_iff.mp hB'_des.2.1
  have hK_eq : selectionCost benchmarkK B' =
      (B' 0 0 + 2 * B' 0 1) + (B' 1 0 + 2 * B' 1 1) + (B' 2 0 + 2 * B' 2 1) := by
    norm_num [selectionCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, benchmarkK]
  have hG_eq : benchmarkKnapsackWeight ⬝ᵥ selectedCapacity benchmarkG B' =
      1000 * (B' 1 0 + 2 * B' 1 1) + 100 * (B' 2 0 + 2 * B' 2 1) := by
    norm_num [benchmarkKnapsackWeight_eq, dotProduct, Fin.sum_univ_three, selectedCapacity_apply,
      Fin.sum_univ_two, benchmarkG]
    ring
  have ha_nn : 0 ≤ B' 0 0 + 2 * B' 0 1 := by
    linarith [hB'_sel.isBinaryMatrix.nonneg 0 0, hB'_sel.isBinaryMatrix.nonneg 0 1]
  have hc_nn : 0 ≤ B' 2 0 + 2 * B' 2 1 := by
    linarith [hB'_sel.isBinaryMatrix.nonneg 2 0, hB'_sel.isBinaryMatrix.nonneg 2 1]
  have hRHS : benchmarkKnapsackWeight ⬝ᵥ ![0, 20, 0] = 2000 := by
    norm_num [benchmarkKnapsackWeight_eq, dotProduct, Fin.sum_univ_three]
  rw [hG_eq, hRHS]
  linarith [hK_eq]

/-- **Concrete hybrid air-ground benchmark theorem**: on `benchmarkNet` with ordered capacity grid
`benchmarkG`, demand matrix `benchmarkS`, destination map `benchmarkDest`, node-matching
certificate `benchmarkVertiportDest_match` (`v(k) = s(d)`), and destination-demand Knapsack
weight `benchmarkKnapsackWeight`:
1. All standing assumptions hold jointly (`IsWellFormedNetwork`, `IsDemandMatrix`,
   `IsVertiportDestMatch`, `IsOrderedCapacityGrid`, and ground-only `IsFeasibleBoundedFlowLP` at
   capacity `0`).
2. At budget `γ = 2` (`ω = 0`), `(benchBMPEC, benchXMPEC)` is MPEC-optimal with total and ground
   network loading `110` and `100` (and positive air flow `10` on air link `0 → 2`), and lifts to
   a MILP global optimum at `empiricalBigM`.
3. Under the same budget `γ = 2`, the demand-based Knapsack optimal choice `benchBKnap` puts all
   budget into uncongested vertiport `1` (`knapsackObj = 2000`), forcing all `0 → 2` traffic onto
   ground roads (`benchXGround`), yielding strictly worse total network loading (`300 > 110`) and
   strictly worse ground network loading (`300 > 100`) than MPEC/MILP.
4. Raising the budget from `γ = 0` to `γ = 2` strictly reduces MPEC ground network loading from
   `300` to `100`. -/
theorem hybrid_mpec_milp_knapsack_benchmark :
    IsWellFormedNetwork benchmarkNet ∧
      IsDemandMatrix benchmarkDest benchmarkS ∧
      IsVertiportDestMatch benchmarkNet.vertiportNode benchmarkDest benchmarkVertiportDest ∧
      IsOrderedCapacityGrid benchmarkG ∧
      IsFeasibleBoundedFlowLP benchmarkS benchmarkNet.incidenceMatrix
        benchmarkNet.vertiportIncidenceMatrix benchmarkC benchmarkF 0 ∧
      0 ≤ benchmarkKnapsackWeight ∧
      (IsMPECFeasible (benchmarkProblem 0 0) 0 benchBZero benchPGround benchQGround0
        benchXGround benchUGround benchVGround ∧
        groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
          benchXGround benchPGround benchQGround0 = 300) ∧
      (IsMPECOptimal (benchmarkProblem 2 0) (selectedCapacity benchmarkG benchBMPEC) benchBMPEC
          benchPMPEC benchQMPEC benchXMPEC benchUMPEC benchVMPEC ∧
        IsMILPOptimal (benchmarkProblem 2 0)
          (empiricalBigM (by decide) (by decide) benchmarkG 4)
          benchBMPEC benchPMPEC benchQMPEC
          (bilinearAuxMatrix benchmarkG benchQMPEC benchBMPEC)
          benchXMPEC benchUMPEC benchVMPEC ∧
        mpecObj (benchmarkProblem 2 0) benchBMPEC benchPMPEC benchQMPEC benchXMPEC = 110 ∧
        groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
          benchXMPEC benchPMPEC benchQMPEC = 100 ∧
        0 < benchXMPEC 3 1) ∧
      (IsKnapsackOptimal (benchmarkProblem 2 0) benchmarkKnapsackWeight
          (selectedCapacity benchmarkG benchBKnap) benchBKnap ∧
        IsMPECFeasible (benchmarkProblem 2 0) (selectedCapacity benchmarkG benchBKnap) benchBKnap
          benchPGround benchQGround0 benchXGround benchUGround benchVGround ∧
        groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
          benchXMPEC benchPMPEC benchQMPEC <
          groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
            benchXGround benchPGround benchQGround0 ∧
        mpecObj (benchmarkProblem 2 0) benchBMPEC benchPMPEC benchQMPEC benchXMPEC <
          mpecObj (benchmarkProblem 2 0) benchBKnap benchPGround benchQGround0 benchXGround) := by
  have hGround0 : IsFeasibleBoundedFlowLP benchmarkS benchmarkNet.incidenceMatrix
      benchmarkNet.vertiportIncidenceMatrix benchmarkC benchmarkF 0 :=
    isFeasibleBoundedFlowLP_iff_feasible.mpr
      ⟨benchXGround, benchGround_isPrimalFeasible 0 (le_refl 0)⟩
  have hMPEC0 : IsMPECFeasible (benchmarkProblem 0 0) 0 benchBZero benchPGround benchQGround0
      benchXGround benchUGround benchVGround := by
    have h := benchGround_isMPEC_of_g0 (benchBZero_isDesign (ω := 0) (le_refl 0))
      (congrFun (selectedCapacity_zero_right benchmarkG) 0)
    simpa [benchBZero, selectedCapacity_zero_right] using h
  have hmpec_obj :
      mpecObj (benchmarkProblem 2 0) benchBMPEC benchPMPEC benchQMPEC benchXMPEC = 110 := by
    rw [(benchMPEC_isMPEC (le_refl 2)).mpecObj_eq_trace]
    norm_num [benchmarkProblem, benchVMPEC, benchmarkS, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  have hMPEC2 : IsMPECOptimal (benchmarkProblem 2 0) (selectedCapacity benchmarkG benchBMPEC)
      benchBMPEC benchPMPEC benchQMPEC benchXMPEC benchUMPEC benchVMPEC :=
    isMPECOptimal_iff.mpr ⟨benchMPEC_isMPEC (le_refl 2), fun _ _ _ _ _ _ _ h' ↦
      hmpec_obj.symm ▸ benchMPEC_obj_lower_bound (le_refl 0) h'⟩
  have hMILP2 : IsMILPOptimal (benchmarkProblem 2 0)
      (empiricalBigM (by decide) (by decide) benchmarkG 4)
      benchBMPEC benchPMPEC benchQMPEC
      (bilinearAuxMatrix benchmarkG benchQMPEC benchBMPEC)
      benchXMPEC benchUMPEC benchVMPEC :=
    isMILPOptimal_of_isMPECOptimal_empiricalBigM (by decide) (by decide)
      benchmarkG_isOrdered (by norm_num) hMPEC2 fun i ↦ by
        fin_cases i <;> norm_num [benchQMPEC]
  have hKnapMPEC : IsMPECFeasible (benchmarkProblem 2 0) (selectedCapacity benchmarkG benchBKnap)
      benchBKnap benchPGround benchQGround0 benchXGround benchUGround benchVGround :=
    benchGround_isMPEC_of_g0 (benchBKnap_isDesign (le_refl 2))
      (by rw [selectedCapacity_benchBKnap]; rfl)
  have hgnd_ground : groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
      benchXGround benchPGround benchQGround0 = 300 := by
    rw [groundNetworkLoading_def, benchmarkNet_D_eq]
    norm_num [Fin.sum_univ_three, linkLoading_apply, benchmarkC, benchPGround, benchQGround0,
      benchXGround, linkTotalFlow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hgnd_mpec : groundNetworkLoading 3 1 benchmarkNet.vertiportIncidenceMatrix benchmarkC
      benchXMPEC benchPMPEC benchQMPEC = 100 := by
    rw [groundNetworkLoading_def, benchmarkNet_D_eq]
    norm_num [Fin.sum_univ_three, linkLoading_apply, benchmarkC, benchPMPEC, benchQMPEC,
      benchXMPEC, linkTotalFlow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hknap_obj :
      mpecObj (benchmarkProblem 2 0) benchBKnap benchPGround benchQGround0 benchXGround = 300 := by
    rw [hKnapMPEC.mpecObj_eq_trace]
    norm_num [benchmarkProblem, benchVGround, benchmarkS, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  refine ⟨benchmarkNet_isWellFormed, benchmarkS_isDemand, benchmarkVertiportDest_match,
    benchmarkG_isOrdered, hGround0,
    vertiportDemandHeuristic_nonneg benchmarkVertiportDest benchmarkVertiportDest_match
      benchmarkS_isDemand,
    ⟨hMPEC0, hgnd_ground⟩,
    ⟨hMPEC2, hMILP2, hmpec_obj, hgnd_mpec, by norm_num [benchXMPEC]⟩,
    ⟨benchKnap_optimal_of_budget_two, hKnapMPEC, by linarith, by linarith⟩⟩

private lemma bench_budget_zero_forces_B_zero {B : Matrix (Fin 3) (Fin 2) ℝ}
    (hB : IsDesignFeasible (benchmarkProblem 0 0) B) : B = 0 := by
  have hB' := isDesignFeasible_iff.mp hB
  ext i j
  have hsum0 : selectionCost benchmarkK B = 0 :=
    le_antisymm (isBudgetFeasible_iff.mp hB'.2.1)
      (selectionCost_nonneg
        (fun i' j' ↦ by fin_cases i' <;> fin_cases j' <;> norm_num [benchmarkK])
        hB'.1.isBinaryMatrix.nonneg)
  rw [selectionCost_eq_sum] at hsum0
  have hi : ∑ j' : Fin 2, benchmarkK i j' * B i j' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (by fin_cases i' <;> fin_cases j' <;> norm_num [benchmarkK])
        (hB'.1.isBinaryMatrix.nonneg i' j')).mp hsum0 i (Finset.mem_univ i)
  have hij : benchmarkK i j * B i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (by fin_cases i <;> fin_cases j' <;> norm_num [benchmarkK])
        (hB'.1.isBinaryMatrix.nonneg i j')).mp hi j (Finset.mem_univ j)
  have hKpos : 0 < benchmarkK i j := by fin_cases i <;> fin_cases j <;> norm_num [benchmarkK]
  exact (mul_eq_zero.mp hij).resolve_left hKpos.ne'

private lemma bench_ground_zero_obj_eq_300 {g : Fin 3 → ℝ} {B : Matrix (Fin 3) (Fin 2) ℝ}
    {p : Fin 4 → ℝ} {q : Fin 3 → ℝ} {X U V : Matrix (Fin 4) (Fin 3) ℝ}
    (h : IsMPECFeasible (benchmarkProblem 0 0) g B p q X U V) :
    mpecObj (benchmarkProblem 0 0) B p q X = 300 ∧ 19 ≤ q 0 + q 2 := by
  have hMPEC := isMPECFeasible_iff.mp h
  have hPD := isPrimalDualFeasible_iff.mp hMPEC.1
  have hX := isFlowLPFeasible_iff.mp hPD.1
  have hD := isFlowDualFeasible_iff.mp hPD.2
  have hGap := isZeroDualityGap_iff.mp hMPEC.2.1
  have hB0 : B = 0 := bench_budget_zero_forces_B_zero hMPEC.2.2.2
  have hg0 : g = 0 := by rw [hMPEC.2.2.1, hB0]; exact selectedCapacity_zero_right benchmarkG
  have hS01 : (benchmarkNet.incidenceMatrix * X) 0 1 = benchmarkS 0 1 :=
    congrFun (congrFun hX.1 0) 1
  have hS10 : (benchmarkNet.incidenceMatrix * X) 1 0 = benchmarkS 1 0 :=
    congrFun (congrFun hX.1 1) 0
  have hS11 : (benchmarkNet.incidenceMatrix * X) 1 1 = benchmarkS 1 1 :=
    congrFun (congrFun hX.1 1) 1
  have hS12 : (benchmarkNet.incidenceMatrix * X) 1 2 = benchmarkS 1 2 :=
    congrFun (congrFun hX.1 1) 2
  have hS20 : (benchmarkNet.incidenceMatrix * X) 2 0 = benchmarkS 2 0 :=
    congrFun (congrFun hX.1 2) 0
  have hS22 : (benchmarkNet.incidenceMatrix * X) 2 2 = benchmarkS 2 2 :=
    congrFun (congrFun hX.1 2) 2
  have hS31 : (benchmarkNet.incidenceMatrix * X) 3 1 = benchmarkS 3 1 :=
    congrFun (congrFun hX.1 3) 1
  have hD0 : (benchmarkNet.vertiportIncidenceMatrix *ᵥ linkTotalFlow X) 0 ≤ 0 := by
    have hD_0 := hX.2.2.2 0
    change (benchmarkNet.vertiportIncidenceMatrix *ᵥ linkTotalFlow X) 0 ≤ g 0 at hD_0
    rwa [hg0] at hD_0
  simp only [benchmarkNet_E_eq, benchmarkNet_D_eq, benchmarkS, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, linkTotalFlow_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.of_apply] at hS01 hS10 hS11 hS12 hS20 hS22 hS31 hD0
  rw [Fin.sum_univ_four] at hD0
  norm_num [Matrix.vecHead, Matrix.vecTail] at hS01 hS10 hS11 hS12 hS20 hS22 hS31 hD0
  have hX30_nn : 0 ≤ X 3 0 := hX.2.1 3 0
  have hX31_nn : 0 ≤ X 3 1 := hX.2.1 3 1
  have hX32_nn : 0 ≤ X 3 2 := hX.2.1 3 2
  have hX30_0 : X 3 0 = 0 := by linarith
  have hX31_0 : X 3 1 = 0 := by linarith
  have hX32_0 : X 3 2 = 0 := by linarith
  have hX00_eq : X 0 0 = 100 := by linarith
  have hX01_0 : X 0 1 = 0 := by linarith
  have hX02_0 : X 0 2 = 0 := by linarith
  have hX20_0 : X 2 0 = 0 := by linarith [hX.2.1 1 0, hX.2.1 2 0]
  have hX12_nn : 0 ≤ X 1 2 := hX.2.1 1 2
  have hX22_nn : 0 ≤ X 2 2 := hX.2.1 2 2
  have hX22_0 : X 2 2 = 0 := by linarith
  have hf1 : X 1 0 + X 1 1 + X 1 2 ≤ 5 := by
    have hf_1 := hX.2.2.1 1
    simpa [benchmarkProblem, benchmarkF, linkTotalFlow_apply, Fin.sum_univ_three] using hf_1
  have hX21_ge : 5 ≤ X 2 1 := by linarith [hX.2.1 1 0, hX.2.1 1 2]
  have hCS := (isComplementarySlack_iff_isZeroDualityGap hMPEC.1).mpr hMPEC.2.1
  have hU00_0 : U 0 0 = 0 :=
    (mul_eq_zero.mp (mul_eq_zero_of_trace_transpose_mul_eq_zero
      hX.2.1 hD.2.1 (isComplementarySlack_iff.mp hCS).1 0 0)).resolve_left (by linarith)
  have hU21_0 : U 2 1 = 0 :=
    (mul_eq_zero.mp (mul_eq_zero_of_trace_transpose_mul_eq_zero
      hX.2.1 hD.2.1 (isComplementarySlack_iff.mp hCS).1 2 1)).resolve_left (by linarith)
  have hlt0 : linkTotalFlow X 0 < benchmarkF 0 := by
    rw [linkTotalFlow_apply, Fin.sum_univ_three, hX00_eq, hX01_0, hX02_0]
    norm_num [benchmarkF]
  have hlt2 : linkTotalFlow X 2 < benchmarkF 2 := by
    rw [linkTotalFlow_apply, Fin.sum_univ_three, hX20_0, hX22_0]
    norm_num [benchmarkF]
    have hX11_nn : 0 ≤ X 1 1 := hX.2.1 1 1
    linarith
  have hlt3 : linkTotalFlow X 3 < benchmarkF 3 := by
    rw [linkTotalFlow_apply, Fin.sum_univ_three, hX30_0, hX31_0, hX32_0]
    norm_num [benchmarkF]
  have hp0_0 : p 0 = 0 :=
    (mul_eq_zero.mp (link_slack_mul_eq_zero_of_isComplementarySlack hMPEC.1 hCS 0)).resolve_right
      (sub_ne_zero.mpr hlt0.ne')
  have hp2_0 : p 2 = 0 :=
    (mul_eq_zero.mp (link_slack_mul_eq_zero_of_isComplementarySlack hMPEC.1 hCS 2)).resolve_right
      (sub_ne_zero.mpr hlt2.ne')
  have hp3_0 : p 3 = 0 :=
    (mul_eq_zero.mp (link_slack_mul_eq_zero_of_isComplementarySlack hMPEC.1 hCS 3)).resolve_right
      (sub_ne_zero.mpr hlt3.ne')
  have hstat00 : (Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
      benchmarkC p q) (1 : Fin 3 → ℝ)) 0 0 =
      (benchmarkNet.incidenceMatrixᵀ * V + U) 0 0 := congrFun (congrFun hD.1 0) 0
  have hstat21 : (Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
      benchmarkC p q) (1 : Fin 3 → ℝ)) 2 1 =
      (benchmarkNet.incidenceMatrixᵀ * V + U) 2 1 := congrFun (congrFun hD.1 2) 1
  have hstat31 : (Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
      benchmarkC p q) (1 : Fin 3 → ℝ)) 3 1 =
      (benchmarkNet.incidenceMatrixᵀ * V + U) 3 1 := congrFun (congrFun hD.1 3) 1
  simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, equilibriumLinkTime_apply,
    benchmarkNet_E_eq, benchmarkNet_D_eq, benchmarkC, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.of_apply] at hstat00 hstat21 hstat31
  norm_num at hstat00 hstat21 hstat31
  have hU31 : 0 ≤ U 3 1 := hD.2.1 3 1
  have hq_sum : 19 ≤ q 0 + q 2 := by linarith
  have hobj : mpecObj (benchmarkProblem 0 0) B p q X = 300 := by
    rw [h.mpecObj_eq_trace]
    norm_num [benchmarkProblem, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, benchmarkS, Fin.sum_univ_four, Fin.sum_univ_three]
    linarith
  exact ⟨hobj, hq_sum⟩

/-- **Small-`μ` MILP infeasibility witness**: even when the MPEC is feasible at budget `γ = 0`
(so no vertiport is selected, `B = 0`, `g = 0`), choosing the Big-$M$ scalar `μ` below `190` makes
the MILP strictly infeasible because blocking unused air link `0 → 2` forces `q 0 + q 2 ≥ 19`, so
`max_i (G_{i, 1} q_i) ≥ 20 * (19 / 2) = 190 > μ`. -/
theorem benchmark_milp_infeasible_of_small_mu {μ : ℝ} (hμ : μ < 190) :
    (∃ g B p q X U V, IsMPECFeasible (benchmarkProblem 0 0) g B p q X U V) ∧
      ¬ ∃ B p q Y X U V, IsMILPFeasible (benchmarkProblem 0 0) μ B p q Y X U V := by
  refine ⟨⟨0, benchBZero, benchPGround, benchQGround0, benchXGround, benchUGround,
    benchVGround, ?_⟩, ?_⟩
  · have h := benchGround_isMPEC_of_g0 (benchBZero_isDesign (ω := 0) (le_refl 0))
      (congrFun (selectedCapacity_zero_right benchmarkG) 0)
    simpa [benchBZero, selectedCapacity_zero_right] using h
  · rintro ⟨B, p, q, Y, X, U, V, hMILP⟩
    have hq_sum := (bench_ground_zero_obj_eq_300 hMILP.to_isMPECFeasible).2
    have hG01 : benchmarkG 0 1 = 20 := by norm_num [benchmarkG]
    have hG21 : benchmarkG 2 1 = 20 := by norm_num [benchmarkG]
    have hmu0 : 20 * q 0 ≤ μ := by simpa [benchmarkProblem, hG01] using hMILP.mul_le_mu 0 1
    have hmu2 : 20 * q 2 ≤ μ := by simpa [benchmarkProblem, hG21] using hMILP.mul_le_mu 2 1
    linarith

/-- **Unbounded MPEC-optimal delay ray witness**: at budget `γ = 0` (`benchBZero`, `g = 0`),
translating the unselected-vertiport dual multiplier `q 0` by any `t ≥ 0` while adding `t` to the
air-link slack `U 3 ·` forms an unbounded ray of global MPEC optimal solutions with constant
objective `300`. -/
theorem benchmark_mpec_unbounded_optimal_delay_ray (t : ℝ) (ht : 0 ≤ t) :
    IsMPECOptimal (benchmarkProblem 0 0) 0 benchBZero benchPGround
      (fun i ↦ benchQGround0 i + if i = 0 then t else 0)
      benchXGround
      (Matrix.of fun k j ↦ benchUGround k j + if k = 3 then t else 0)
      benchVGround := by
  let q' : Fin 3 → ℝ := fun i ↦ benchQGround0 i + if i = 0 then t else 0
  let U' : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of fun k j ↦ benchUGround k j + if k = 3 then t else 0
  have hMPEC : IsMPECFeasible (benchmarkProblem 0 0) 0 benchBZero benchPGround q'
      benchXGround U' benchVGround := by
    rw [isMPECFeasible_iff, isPrimalDualFeasible_iff, isFlowDualFeasible_iff, isZeroDualityGap_iff]
    refine ⟨⟨benchGround_isPrimalFeasible 0 (le_refl 0),
        ⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩⟩, ?_,
        (selectedCapacity_zero_right benchmarkG).symm, benchBZero_isDesign (le_refl 0)⟩
    · change Matrix.vecMulVec (equilibriumLinkTime benchmarkNet.vertiportIncidenceMatrix
          benchmarkC benchPGround q') 1 =
        benchmarkNet.incidenceMatrixᵀ * benchVGround + U'
      rw [benchmarkNet_E_eq, benchmarkNet_D_eq]
      ext k j
      fin_cases k <;> fin_cases j <;>
        norm_num [q', U', benchmarkC, benchPGround, benchQGround0, benchVGround, benchUGround,
          equilibriumLinkTime_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
      · ring
      · ring
      · ring
    · fin_cases k <;> fin_cases j <;> simp [U', benchUGround] <;> linarith
    · fin_cases k <;> norm_num [benchPGround]
    · fin_cases i <;> simp [q', benchQGround0]; linarith
    · change flowPrimalObj benchmarkC benchXGround + benchmarkF ⬝ᵥ benchPGround + 0 ⬝ᵥ q' =
        (benchVGroundᵀ * benchmarkS).trace
      norm_num [flowPrimalObj_eq_sum, benchmarkC, benchXGround, benchmarkF,
        benchPGround, q', benchVGround, benchmarkS, dotProduct, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  refine isMPECOptimal_iff.mpr ⟨hMPEC, fun g' B' p' q'' X' U'' V'' h' ↦ ?_⟩
  have hobj_l : mpecObj (benchmarkProblem 0 0) benchBZero benchPGround q' benchXGround = 300 :=
    (bench_ground_zero_obj_eq_300 hMPEC).1
  have hobj_r : mpecObj (benchmarkProblem 0 0) B' p' q'' X' = 300 :=
    (bench_ground_zero_obj_eq_300 h').1
  linarith

end Benchmark

end Papers.arxiv_2203_05702

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.Defs
import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adjoint-Based Adaptive Multi-Level Monte Carlo Refinement and Driver Guarantees

This module formalizes the multi-level Monte Carlo (MLMC) error estimation, optimal sample
allocation, adaptive mesh refinement, and adaptive MLMC driver routine in Jehanzeb Chaudhry and
Zachary Stevens, *Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations*
(`arXiv:2206.02905`, Sections 2 and 4), verified under standard Lean axioms.

## Main declarations

- Adjoint-estimated MLMC sample bias, empirical MSE, and two-level sample cost law:
  `Papers.arxiv_2206_02905.adjointEstimatedSampleBias`,
  `Papers.arxiv_2206_02905.adjointEstimatedSampleBias_eq_sampleBias`,
  `Papers.arxiv_2206_02905.adjointEstimatedSampleMSE`,
  `Papers.arxiv_2206_02905.adjointEstimatedSampleMSE_eq_sampleMSE`,
  `Papers.arxiv_2206_02905.mlmcSampleLevelCost`.
- Giles optimal sample allocation and unweighted ratio-sum counterexample:
  `Papers.arxiv_2206_02905.gilesOptimalSampleCount_variance_le`,
  `Papers.arxiv_2206_02905.gilesOptimalSampleCount_isAcceptableMSE`,
  `Papers.arxiv_2206_02905.ratioSampleCount_eq_gilesOptimalSampleCount_of_unit_cost`,
  `Papers.arxiv_2206_02905.mlmcRatioSampleCount_variance_gt_half_eps_counterexample`.
- Multi-sample Dual-Weighted-Residual (DWR) union refinement:
  `Papers.arxiv_2206_02905.dwrThresholdMarked`,
  `Papers.arxiv_2206_02905.dwrTwoSampleMarked`,
  `Papers.arxiv_2206_02905.dwrMultiSampleMarked`,
  `Papers.arxiv_2206_02905.le_tol_of_mem_sdiff_dwrMultiSampleMarked`,
  `Papers.arxiv_2206_02905.card_lt_of_dwrMultiSampleRefinement`.
- Meso-scale error accumulation, fixed-resource optimal allocation, and common refinement:
  `Papers.arxiv_2206_02905.mesoAccumulatedError`,
  `Papers.arxiv_2206_02905.mesoAccumulatedError_lt_sum_abs_of_exists_pos_neg`,
  `Papers.arxiv_2206_02905.mesoErrorConst`,
  `Papers.arxiv_2206_02905.mesoLagrangeConst`,
  `Papers.arxiv_2206_02905.mesoOptimalSteps`,
  `Papers.arxiv_2206_02905.sum_mesoOptimalSteps_eq`,
  `Papers.arxiv_2206_02905.mesoOptimalSteps_stationarity`,
  `Papers.arxiv_2206_02905.meso_total_error_minimization`,
  `Papers.arxiv_2206_02905.commonMesoSubintervals`,
  `Papers.arxiv_2206_02905.commonMesoStepSize_le`.
- Adaptive MLMC driver sample updates and convergence guarantees:
  `Papers.arxiv_2206_02905.adaptiveSampleUpdate`,
  `Papers.arxiv_2206_02905.adaptiveLevelSampleUpdate`,
  `Papers.arxiv_2206_02905.IsAdaptiveMLMCConverged`,
  `Papers.arxiv_2206_02905.adaptive_mlmc_driver_mse_le`,
  `Papers.arxiv_2206_02905.adaptive_mlmc_driver_isAcceptableMSE`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 2 (`\label{sec:MLMC}`,
  `\eqref{eq:bias}`, `\eqref{eq:MSE_est}`, `\eqref{eq:N_opt}`), and Section 5.2
  (`main.tex:618-620`):
  `adjointEstimatedSampleBias`, `adjointEstimatedSampleMSE`, `mlmcSampleLevelCost`,
  `gilesOptimalSampleCount_variance_le`,
  `mlmcRatioSampleCount_variance_gt_half_eps_counterexample`.
- `main.tex:410-417` (Section 4.1.1, Dual-Weighted-Residual Refinement):
  `dwrThresholdMarked`, `dwrTwoSampleMarked`, `dwrMultiSampleMarked`,
  `le_tol_of_mem_sdiff_dwrMultiSampleMarked`, `card_lt_of_dwrMultiSampleRefinement`.
- `main.tex:432-483` (Section 4.1.2, Meso-scale Refinement, `\eqref{eq:meso_errs}`,
  `\eqref{eq:N_criteria}`, Figure 2 `\label{fig:meso_example}`):
  `mesoAccumulatedError`, `mesoErrorConst`, `mesoLagrangeConst`, `mesoOptimalSteps`,
  `meso_total_error_minimization`, `commonMesoSubintervals`, `commonMesoStepSize_le`.
- `main.tex:486-532` (Section 4.2, Algorithm 1 `\label{alg:driver}`):
  `adaptiveSampleUpdate`, `adaptiveLevelSampleUpdate`, `IsAdaptiveMLMCConverged`,
  `adaptive_mlmc_driver_mse_le`, `adaptive_mlmc_driver_isAcceptableMSE`.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open Finset

/-! ### 1. Adjoint-Estimated MLMC Bias, MSE, Cost Law, and Giles Sample Allocation -/

section MLMCAllocation

/-- Adjoint-estimated empirical MLMC sample bias
`-(1 / N) ∑_{n=0}^{N-1} errDecomp(n)` matching `\eqref{eq:bias}` when `errDecomp(n)` estimates
`Q(w^{(n)}) - Q̂_{L-1}(w^{(n)}) = ∑_τ e_τ(w^{(n)})`. -/
noncomputable def adjointEstimatedSampleBias (N : ℕ) (errDecomp : ℕ → ℝ) : ℝ :=
  -(ProbabilityTheory.mcSampleMean N errDecomp)

lemma adjointEstimatedSampleBias_def (N : ℕ) (errDecomp : ℕ → ℝ) :
    adjointEstimatedSampleBias N errDecomp = -(ProbabilityTheory.mcSampleMean N errDecomp) := by
  rfl

@[simp, grind =]
lemma adjointEstimatedSampleBias_apply (N : ℕ) (errDecomp : ℕ → ℝ) :
    adjointEstimatedSampleBias N errDecomp = -(ProbabilityTheory.mcSampleMean N errDecomp) := by
  rfl

/-- When the adjoint error decomposition `errDecomp n` equals `qTrue n - qHat n` for all
`n < N`, `adjointEstimatedSampleBias N errDecomp` coincides with
`ProbabilityTheory.sampleBias N qHat qTrue`. -/
theorem adjointEstimatedSampleBias_eq_sampleBias {N : ℕ} {errDecomp qHat qTrue : ℕ → ℝ}
    (herr : ∀ n < N, errDecomp n = qTrue n - qHat n) :
    adjointEstimatedSampleBias N errDecomp = ProbabilityTheory.sampleBias N qHat qTrue := by
  rw [adjointEstimatedSampleBias_apply, ProbabilityTheory.mcSampleMean_apply,
    ProbabilityTheory.sampleBias_apply]
  have hsum : ∑ n ∈ range N, errDecomp n = -∑ n ∈ range N, (qHat n - qTrue n) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [herr n (mem_range.mp hn)]
    ring
  rw [hsum]
  ring

/-- Squaring `adjointEstimatedSampleBias` removes the sign convention difference between
`Q̂_{L-1} - Q` and `Q - Q̂_{L-1}`. -/
theorem adjointEstimatedSampleBias_sq_eq (N : ℕ) (errDecomp : ℕ → ℝ) :
    (adjointEstimatedSampleBias N errDecomp) ^ 2 =
      (ProbabilityTheory.mcSampleMean N errDecomp) ^ 2 := by
  rw [adjointEstimatedSampleBias_apply, neg_sq]

/-- Guarded empirical MLMC MSE estimator `\eqref{eq:MSE_est}` using the adjoint error
decomposition `errDecompTop` on level `L - 1` in place of uncomputable true QoI samples. -/
noncomputable def adjointEstimatedSampleMSE (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (errDecompTop : ℕ → ℝ) : ℝ :=
  if L = 0 then 0
  else (∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * ProbabilityTheory.mcSampleBesselVariance (N ℓ) (y ℓ)) +
    (adjointEstimatedSampleBias (N (L - 1)) errDecompTop) ^ 2

lemma adjointEstimatedSampleMSE_def (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (errDecompTop : ℕ → ℝ) :
    adjointEstimatedSampleMSE L N y errDecompTop =
      if L = 0 then 0
      else (∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * ProbabilityTheory.mcSampleBesselVariance (N ℓ) (y ℓ)) +
        (adjointEstimatedSampleBias (N (L - 1)) errDecompTop) ^ 2 := by
  rfl

@[simp, grind =]
lemma adjointEstimatedSampleMSE_zero (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (errDecompTop : ℕ → ℝ) :
    adjointEstimatedSampleMSE 0 N y errDecompTop = 0 := by
  rfl

@[simp, grind =]
lemma adjointEstimatedSampleMSE_succ (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (errDecompTop : ℕ → ℝ) :
    adjointEstimatedSampleMSE (L + 1) N y errDecompTop =
      (∑ ℓ ∈ range (L + 1),
        (N ℓ : ℝ)⁻¹ * ProbabilityTheory.mcSampleBesselVariance (N ℓ) (y ℓ)) +
        (adjointEstimatedSampleBias (N L) errDecompTop) ^ 2 := by
  rfl

/-- Exact agreement between `adjointEstimatedSampleMSE` and `ProbabilityTheory.sampleMSE` when the
top-level adjoint error decomposition equals `qTrueTop n - qHatTop n`. -/
theorem adjointEstimatedSampleMSE_eq_sampleMSE (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    {errDecompTop qHatTop qTrueTop : ℕ → ℝ}
    (herr : ∀ n < N (L - 1), errDecompTop n = qTrueTop n - qHatTop n) :
    adjointEstimatedSampleMSE L N y errDecompTop =
      ProbabilityTheory.sampleMSE L N y qHatTop qTrueTop := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · simp only [adjointEstimatedSampleMSE_def, ProbabilityTheory.sampleMSE_def, hL0, ↓reduceIte]
    rw [adjointEstimatedSampleBias_eq_sampleBias herr]

/-- Nonnegativity of `adjointEstimatedSampleMSE`. -/
theorem adjointEstimatedSampleMSE_nonneg (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (errDecompTop : ℕ → ℝ) :
    0 ≤ adjointEstimatedSampleMSE L N y errDecompTop := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · simp only [adjointEstimatedSampleMSE_def, hL0, ↓reduceIte]
    refine add_nonneg (sum_nonneg fun ℓ _ ↦ ?_) (sq_nonneg _)
    exact mul_nonneg (by positivity) (ProbabilityTheory.mcSampleBesselVariance_nonneg (N ℓ) (y ℓ))

/-- Relative cost per MLMC difference sample `Y_ℓ` (`main.tex:618-620`): `solverCost 0` at `ℓ = 0`,
and `solverCost ℓ + solverCost (ℓ - 1)` for `ℓ ≥ 1`. -/
def mlmcSampleLevelCost (solverCost : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then solverCost 0 else solverCost ℓ + solverCost (ℓ - 1)

lemma mlmcSampleLevelCost_def (solverCost : ℕ → ℝ) (ℓ : ℕ) :
    mlmcSampleLevelCost solverCost ℓ =
      if ℓ = 0 then solverCost 0 else solverCost ℓ + solverCost (ℓ - 1) := by
  rfl

@[simp, grind =]
lemma mlmcSampleLevelCost_zero (solverCost : ℕ → ℝ) :
    mlmcSampleLevelCost solverCost 0 = solverCost 0 := by
  rfl

@[simp, grind =]
lemma mlmcSampleLevelCost_succ (solverCost : ℕ → ℝ) (ℓ : ℕ) :
    mlmcSampleLevelCost solverCost (ℓ + 1) = solverCost (ℓ + 1) + solverCost ℓ := by
  rfl

/-- Strict positivity of `mlmcSampleLevelCost` when individual solver evaluations have positive
cost. -/
theorem mlmcSampleLevelCost_pos {solverCost : ℕ → ℝ} {ℓ : ℕ}
    (hcost : ∀ k ≤ ℓ, 0 < solverCost k) :
    0 < mlmcSampleLevelCost solverCost ℓ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · exact hcost 0 le_rfl
  · simp only [mlmcSampleLevelCost_def, hℓ0, ↓reduceIte]
    exact add_pos (hcost ℓ le_rfl) (hcost (ℓ - 1) (Nat.sub_le ℓ 1))

/-- Verification of the numerical illustration in `main.tex:620`: when `solverCost 0 = 1` and
`solverCost 1 = 2`, the level-`1` MLMC difference sample has relative cost `3`. -/
theorem mlmcSampleLevelCost_level_one_example {solverCost : ℕ → ℝ}
    (h0 : solverCost 0 = 1) (h1 : solverCost 1 = 2) :
    mlmcSampleLevelCost solverCost 1 = 3 := by
  rw [mlmcSampleLevelCost_succ, h0, h1]
  norm_num

/-- Discrete Giles optimal sample allocation `N_{ℓ,opt} = ⌈(2/ε) √(V_ℓ/C_ℓ) ∑_k √(V_k C_k)⌉₊`
guarantees total MLMC variance `≤ ε / 2`. -/
theorem gilesOptimalSampleCount_variance_le {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ) :
    ProbabilityTheory.mlmcTotalVariance L
      (fun ℓ ↦ (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ)) V ≤ ε / 2 :=
  ProbabilityTheory.mlmcTotalVariance_mlmcOptimalSampleCount_le hL hε hV hC

/-- When `B^2 < ε / 2`, the discrete Giles optimal sample allocation yields `ε`-acceptable MLMC
MSE. -/
theorem gilesOptimalSampleCount_isAcceptableMSE {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ)
    {B : ℝ} (hbias : B ^ 2 < ε / 2) :
    ProbabilityTheory.IsAcceptableMLMCMSE L
      (ProbabilityTheory.mlmcOptimalSampleCount L ε V C) V B ε :=
  ProbabilityTheory.isAcceptableMLMCMSE_mlmcOptimalSampleCount_of_bias_sq_lt hL hε hV hC hbias

/-- Unit-cost equivalence: when `C_k = 1` for all `k < L`, the unweighted ratio-sum formula
`\eqref{eq:N_opt}` coincides with Giles's discrete optimal sample count. -/
theorem ratioSampleCount_eq_gilesOptimalSampleCount_of_unit_cost {L : ℕ} (ε : ℝ) (V : ℕ → ℝ)
    {C : ℕ → ℝ} (hC : ∀ k < L, C k = 1) (ℓ : ℕ) :
    ProbabilityTheory.mlmcRatioSampleCount L ε V C ℓ =
      ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ :=
  ProbabilityTheory.mlmcRatioSampleCount_eq_mlmcOptimalSampleCount_of_unit_cost ε V hC ℓ

/-- Exact evaluation of the discrete ceiling unweighted ratio-sum formula `\eqref{eq:N_opt}`
at `L = 1`, `ε = 1`, `V_0 = 1`, `C_0 = 9`: `N_{0,ratio} = ⌈2/9⌉₊ = 1`, giving total variance `1`. -/
theorem mlmcTotalVariance_mlmcRatioSampleCount_counterexample_eq :
    ProbabilityTheory.mlmcTotalVariance 1
      (fun ℓ ↦ (ProbabilityTheory.mlmcRatioSampleCount 1 1 (fun _ ↦ 1) (fun _ ↦ 9) ℓ : ℝ))
      (fun _ ↦ 1) = 1 := by
  have hreal :
      ProbabilityTheory.mlmcRatioSampleReal 1 1 (fun _ ↦ 1) (fun _ ↦ 9) 0 = 2 / 9 := by
    simp only [ProbabilityTheory.mlmcRatioSampleReal_apply, sum_range_one]
    have h19 : (1 / 9 : ℝ) = (1 / 3) ^ 2 := by norm_num
    rw [h19, Real.sqrt_sq (by norm_num)]
    norm_num
  have hceil :
      ProbabilityTheory.mlmcRatioSampleCount 1 1 (fun _ ↦ 1) (fun _ ↦ 9) 0 = 1 := by
    rw [ProbabilityTheory.mlmcRatioSampleCount_apply, hreal]
    exact le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
  rw [ProbabilityTheory.mlmcTotalVariance_apply, sum_range_one, hceil]
  norm_num

/-- Non-unit-cost integer-ceiling counterexample to `\eqref{eq:N_opt}` (`main.tex:121`): at
`L = 1`, `ε = 1`, `V_0 = 1`, `C_0 = 9`, even after ceiling rounding, the unweighted ratio-sum
allocation yields total variance `1 > 1 / 2 = ε / 2`. -/
theorem mlmcRatioSampleCount_variance_gt_half_eps_counterexample :
    (1 : ℝ) / 2 <
      ProbabilityTheory.mlmcTotalVariance 1
        (fun ℓ ↦ (ProbabilityTheory.mlmcRatioSampleCount 1 1 (fun _ ↦ 1) (fun _ ↦ 9) ℓ : ℝ))
        (fun _ ↦ 1) := by
  rw [mlmcTotalVariance_mlmcRatioSampleCount_counterexample_eq]
  norm_num

end MLMCAllocation

/-! ### 2. Multi-Sample Dual-Weighted-Residual (DWR) Union Refinement -/

section DWRRefinement

/-- Single-sample threshold DWR marking (`main.tex:412`): elements `τ ∈ mesh` whose error
magnitude `|e τ|` exceeds `tol`. -/
noncomputable def dwrThresholdMarked {α : Type*} (mesh : Finset α) (e : α → ℝ) (tol : ℝ) :
    Finset α :=
  mesh.filter (fun τ ↦ tol < |e τ|)

lemma dwrThresholdMarked_def {α : Type*} (mesh : Finset α) (e : α → ℝ) (tol : ℝ) :
    dwrThresholdMarked mesh e tol = mesh.filter (fun τ ↦ tol < |e τ|) := by
  rfl

@[simp, grind =]
lemma mem_dwrThresholdMarked_iff {α : Type*} {mesh : Finset α} {e : α → ℝ} {tol : ℝ} {τ : α} :
    τ ∈ dwrThresholdMarked mesh e tol ↔ τ ∈ mesh ∧ tol < |e τ| := by
  simp [dwrThresholdMarked_def]

lemma dwrThresholdMarked_subset {α : Type*} (mesh : Finset α) (e : α → ℝ) (tol : ℝ) :
    dwrThresholdMarked mesh e tol ⊆ mesh :=
  filter_subset _ _

/-- Two-sample DWR union marking `𝒥 ∪ 𝒦` (`main.tex:416`). -/
def dwrTwoSampleMarked {α : Type*} [DecidableEq α] (J K : Finset α) : Finset α :=
  J ∪ K

lemma dwrTwoSampleMarked_def {α : Type*} [DecidableEq α] (J K : Finset α) :
    dwrTwoSampleMarked J K = J ∪ K := by
  rfl

@[simp, grind =]
lemma mem_dwrTwoSampleMarked_iff {α : Type*} [DecidableEq α] {J K : Finset α} {τ : α} :
    τ ∈ dwrTwoSampleMarked J K ↔ τ ∈ J ∨ τ ∈ K := by
  simp [dwrTwoSampleMarked_def]

/-- Multi-sample DWR union marking `⋃_{n=0}^{N-1} marked(n)` (`main.tex:414`). -/
def dwrMultiSampleMarked {α : Type*} [DecidableEq α] (N : ℕ) (marked : ℕ → Finset α) : Finset α :=
  (range N).biUnion marked

lemma dwrMultiSampleMarked_def {α : Type*} [DecidableEq α] (N : ℕ) (marked : ℕ → Finset α) :
    dwrMultiSampleMarked N marked = (range N).biUnion marked := by
  rfl

@[simp, grind =]
lemma mem_dwrMultiSampleMarked_iff {α : Type*} [DecidableEq α] {N : ℕ}
    {marked : ℕ → Finset α} {τ : α} :
    τ ∈ dwrMultiSampleMarked N marked ↔ ∃ n < N, τ ∈ marked n := by
  simp [dwrMultiSampleMarked_def]

/-- For `N = 2` samples, `dwrMultiSampleMarked` reduces to the two-sample union `𝒥 ∪ 𝒦`. -/
theorem dwrMultiSampleMarked_two_eq {α : Type*} [DecidableEq α] (marked : ℕ → Finset α) :
    dwrMultiSampleMarked 2 marked = dwrTwoSampleMarked (marked 0) (marked 1) := by
  ext τ
  simp only [mem_dwrMultiSampleMarked_iff, mem_dwrTwoSampleMarked_iff]
  constructor
  · rintro ⟨n, hn, hτ⟩
    interval_cases n
    · exact Or.inl hτ
    · exact Or.inr hτ
  · rintro (h0 | h1)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩

/-- If every per-sample marked set is contained in `mesh`, then their union is contained in
`mesh`. -/
theorem dwrMultiSampleMarked_subset {α : Type*} [DecidableEq α] {N : ℕ}
    {marked : ℕ → Finset α} {mesh : Finset α} (hsub : ∀ n < N, marked n ⊆ mesh) :
    dwrMultiSampleMarked N marked ⊆ mesh := by
  intro τ hτ
  obtain ⟨n, hn, hτn⟩ := mem_dwrMultiSampleMarked_iff.mp hτ
  exact hsub n hn hτn

/-- Any element left unrefined by multi-sample threshold DWR marking satisfies `|e n τ| ≤ tol`
uniformly across all `n < N`. -/
theorem le_tol_of_mem_sdiff_dwrMultiSampleMarked {α : Type*} [DecidableEq α] {N : ℕ}
    {mesh : Finset α} {e : ℕ → α → ℝ} {tol : ℝ} {τ : α}
    (hτ : τ ∈ mesh \ dwrMultiSampleMarked N (fun n ↦ dwrThresholdMarked mesh (e n) tol))
    {n : ℕ} (hn : n < N) :
    |e n τ| ≤ tol := by
  rw [mem_sdiff, mem_dwrMultiSampleMarked_iff] at hτ
  by_contra hlt
  push Not at hlt
  exact hτ.2 ⟨n, hn, mem_dwrThresholdMarked_iff.mpr ⟨hτ.1, hlt⟩⟩

/-- Conforming subdivision of a closure containing the multi-sample DWR union strictly increases
the mesh element count whenever at least one sample marks at least one element. -/
theorem card_lt_of_dwrMultiSampleRefinement {α : Type*} [DecidableEq α] {N : ℕ}
    {coarse fine closure newElems : Finset α} {marked : ℕ → Finset α}
    (hm : dwrMultiSampleMarked N marked ⊆ closure) (hc : closure ⊆ coarse)
    (hd : Disjoint coarse newElems) (hfine : fine = (coarse \ closure) ∪ newElems)
    (hcard : closure.card < newElems.card) {n : ℕ} (hn : n < N) (hne : (marked n).Nonempty) :
    coarse.card < fine.card := by
  have hstep := FiniteElement.isConformingRefinementStep_of_subdivision hm hc hd hfine hcard.le
    (fun _ ↦ hcard)
  obtain ⟨τ, hτ⟩ := hne
  have hunion : (dwrMultiSampleMarked N marked).Nonempty :=
    ⟨τ, mem_dwrMultiSampleMarked_iff.mpr ⟨n, hn, hτ⟩⟩
  exact hstep.card_lt_of_nonempty hunion

end DWRRefinement

/-! ### 3. Meso-Scale Refinement, Fixed-Resource Allocation, and Common Refinement -/

section MesoScaleRefinement

/-- Accumulated signed subinterval error `E_k = |∑_{i=0}^{k-1} e_i|` (`main.tex:437`). -/
def mesoAccumulatedError (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  |∑ i ∈ range k, e i|

lemma mesoAccumulatedError_def (e : ℕ → ℝ) (k : ℕ) :
    mesoAccumulatedError e k = |∑ i ∈ range k, e i| := by
  rfl

@[simp, grind =]
lemma mesoAccumulatedError_apply (e : ℕ → ℝ) (k : ℕ) :
    mesoAccumulatedError e k = |∑ i ∈ range k, e i| := by
  rfl

lemma mesoAccumulatedError_zero (e : ℕ → ℝ) :
    mesoAccumulatedError e 0 = 0 := by
  simp

/-- Triangle-inequality upper bound `E_k ≤ ∑_{i=0}^{k-1} |e_i|`. -/
theorem mesoAccumulatedError_le_sum_abs (e : ℕ → ℝ) (k : ℕ) :
    mesoAccumulatedError e k ≤ ∑ i ∈ range k, |e i| :=
  abs_sum_le_sum_abs e (range k)

/-- Strict error cancellation (`main.tex:433`): whenever both positive and negative subinterval
error contributions occur before index `k`, `E_k < ∑_{i=0}^{k-1} |e_i|`. -/
theorem mesoAccumulatedError_lt_sum_abs_of_exists_pos_neg {e : ℕ → ℝ} {k : ℕ}
    (hpos : ∃ iPos < k, 0 < e iPos) (hneg : ∃ iNeg < k, e iNeg < 0) :
    mesoAccumulatedError e k < ∑ i ∈ range k, |e i| := by
  obtain ⟨iPos, hiPos, hePos⟩ := hpos
  obtain ⟨iNeg, hiNeg, heNeg⟩ := hneg
  exact Finset.abs_sum_lt_sum_abs_of_exists_pos_neg
    ⟨iPos, mem_range.mpr hiPos, hePos⟩ ⟨iNeg, mem_range.mpr hiNeg, heNeg⟩

/-- Meso-region error constant `c_i = ℰ_i Ñ_i^q` inferred from `\eqref{eq:meso_errs}`. -/
noncomputable def mesoErrorConst (ℰ N_tilde : ℕ → ℝ) (q : ℝ) (i : ℕ) : ℝ :=
  ℰ i * (N_tilde i) ^ q

lemma mesoErrorConst_def (ℰ N_tilde : ℕ → ℝ) (q : ℝ) (i : ℕ) :
    mesoErrorConst ℰ N_tilde q i = ℰ i * (N_tilde i) ^ q := by
  rfl

@[simp, grind =]
lemma mesoErrorConst_apply (ℰ N_tilde : ℕ → ℝ) (q : ℝ) (i : ℕ) :
    mesoErrorConst ℰ N_tilde q i = ℰ i * (N_tilde i) ^ q := by
  rfl

/-- Lagrange multiplier constant `K = (N̂^{-1} ∑_{i=0}^{P-1} c_i^{1/(q+1)})^{q+1}` from
`main.tex:456`. -/
noncomputable def mesoLagrangeConst (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) : ℝ :=
  (N_hat⁻¹ * ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹)) ^ (q + 1)

lemma mesoLagrangeConst_def (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) :
    mesoLagrangeConst P c q N_hat =
      (N_hat⁻¹ * ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹)) ^ (q + 1) := by
  rfl

@[simp, grind =]
lemma mesoLagrangeConst_apply (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) :
    mesoLagrangeConst P c q N_hat =
      (N_hat⁻¹ * ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹)) ^ (q + 1) := by
  rfl

/-- Optimal meso-region subinterval count `N̂_i = (c_i / K)^{1/(q+1)}` from
`\eqref{eq:N_criteria}`. -/
noncomputable def mesoOptimalSteps (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) (i : ℕ) : ℝ :=
  (c i / mesoLagrangeConst P c q N_hat) ^ ((q + 1)⁻¹)

lemma mesoOptimalSteps_def (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) (i : ℕ) :
    mesoOptimalSteps P c q N_hat i = (c i / mesoLagrangeConst P c q N_hat) ^ ((q + 1)⁻¹) := by
  rfl

@[simp, grind =]
lemma mesoOptimalSteps_apply (P : ℕ) (c : ℕ → ℝ) (q N_hat : ℝ) (i : ℕ) :
    mesoOptimalSteps P c q N_hat i = (c i / mesoLagrangeConst P c q N_hat) ^ ((q + 1)⁻¹) := by
  rfl

private lemma sum_rpow_inv_pos {P : ℕ} (hP : 1 ≤ P) {c : ℕ → ℝ} (hc : ∀ i < P, 0 < c i) (q : ℝ) :
    0 < ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹) := by
  refine sum_pos (fun i hi ↦ ?_) (nonempty_range_iff.mpr (by omega))
  exact Real.rpow_pos_of_pos (hc i (mem_range.mp hi)) _

/-- Closed-form normalized representation of `mesoOptimalSteps`:
`N̂_i = N̂ * c_i^{1/(q+1)} / ∑_{j=0}^{P-1} c_j^{1/(q+1)}`. -/
theorem mesoOptimalSteps_eq_closed_form {P : ℕ} (hP : 1 ≤ P) {c : ℕ → ℝ}
    (hc : ∀ i < P, 0 < c i) {q N_hat : ℝ} (hq : 0 < q) (hN : 0 < N_hat) {i : ℕ} (hi : i < P) :
    mesoOptimalSteps P c q N_hat i =
      N_hat * (c i) ^ ((q + 1)⁻¹) / ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹) := by
  set S : ℝ := ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹)
  have hS : 0 < S := sum_rpow_inv_pos hP hc q
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have hbase_nonneg : 0 ≤ N_hat⁻¹ * S := mul_nonneg (inv_nonneg.mpr hN.le) hS.le
  rw [mesoOptimalSteps_apply, mesoLagrangeConst_apply]
  rw [Real.div_rpow (hc i hi).le (Real.rpow_nonneg hbase_nonneg _)]
  rw [← Real.rpow_mul hbase_nonneg, mul_inv_cancel₀ hq1_ne, Real.rpow_one]
  field_simp [hN.ne', hS.ne']

/-- Exact budget conservation `∑_{i=0}^{P-1} N̂_i = N̂` (`main.tex:452`). -/
theorem sum_mesoOptimalSteps_eq {P : ℕ} (hP : 1 ≤ P) {c : ℕ → ℝ}
    (hc : ∀ i < P, 0 < c i) {q N_hat : ℝ} (hq : 0 < q) (hN : 0 < N_hat) :
    ∑ i ∈ range P, mesoOptimalSteps P c q N_hat i = N_hat := by
  have hS_ne : (∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹)) ≠ 0 := (sum_rpow_inv_pos hP hc q).ne'
  have hterm : ∀ i ∈ range P,
      mesoOptimalSteps P c q N_hat i =
        (N_hat / ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹)) * (c i) ^ ((q + 1)⁻¹) := by
    intro i hi
    rw [mesoOptimalSteps_eq_closed_form hP hc hq hN (mem_range.mp hi)]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, div_mul_cancel₀ N_hat hS_ne]

/-- Stationarity criterion `c_i / N̂_i^{q+1} = K` (`\eqref{eq:N_criteria}`). -/
theorem mesoOptimalSteps_stationarity {P : ℕ} (hP : 1 ≤ P) {c : ℕ → ℝ}
    (hc : ∀ i < P, 0 < c i) {q N_hat : ℝ} (hq : 0 < q) (hN : 0 < N_hat) {i : ℕ} (hi : i < P) :
    c i / (mesoOptimalSteps P c q N_hat i) ^ (q + 1) = mesoLagrangeConst P c q N_hat := by
  have hS : 0 < ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹) := sum_rpow_inv_pos hP hc q
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have hbase_nonneg : 0 ≤ N_hat⁻¹ * ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹) :=
    mul_nonneg (inv_nonneg.mpr hN.le) hS.le
  have hK_pos : 0 < mesoLagrangeConst P c q N_hat := by
    rw [mesoLagrangeConst_apply]
    exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hN) hS) _
  rw [mesoOptimalSteps_apply, ← Real.rpow_mul (div_nonneg (hc i hi).le hK_pos.le),
    inv_mul_cancel₀ hq1_ne, Real.rpow_one]
  exact div_div_cancel₀ (hc i hi).ne'

/-- Closed-form modeled total error `(∑_{i=0}^{P-1} c_i^{1/(q+1)})^{q+1} / N̂^q` achieved by
`mesoOptimalSteps`. -/
theorem meso_total_error_opt_eq {P : ℕ} (hP : 1 ≤ P) {c : ℕ → ℝ}
    (hc : ∀ i < P, 0 < c i) {q N_hat : ℝ} (hq : 0 < q) (hN : 0 < N_hat) :
    ∑ i ∈ range P, c i / (mesoOptimalSteps P c q N_hat i) ^ q =
      (∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹)) ^ (q + 1) / N_hat ^ q := by
  set S : ℝ := ∑ j ∈ range P, (c j) ^ ((q + 1)⁻¹)
  have hS : 0 < S := sum_rpow_inv_pos hP hc q
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have hterm : ∀ i ∈ range P,
      c i / (mesoOptimalSteps P c q N_hat i) ^ q =
        (S ^ q / N_hat ^ q) * (c i) ^ ((q + 1)⁻¹) := by
    intro i hi
    have hi' : i < P := mem_range.mp hi
    have hci : 0 < c i := hc i hi'
    rw [mesoOptimalSteps_eq_closed_form hP hc hq hN hi']
    have hrhs_pos : 0 < (c i) ^ ((q + 1)⁻¹) := Real.rpow_pos_of_pos hci _
    have hnum_nonneg : 0 ≤ N_hat * (c i) ^ ((q + 1)⁻¹) := mul_nonneg hN.le hrhs_pos.le
    rw [Real.div_rpow hnum_nonneg hS.le, Real.mul_rpow hN.le hrhs_pos.le, ← Real.rpow_mul hci.le]
    have hci_split : c i = (c i) ^ ((q + 1)⁻¹ * q) * (c i) ^ ((q + 1)⁻¹) := by
      rw [← Real.rpow_add hci]
      have hexp : (q + 1)⁻¹ * q + (q + 1)⁻¹ = 1 := by field_simp [hq1_ne]
      rw [hexp, Real.rpow_one]
    have hpow_ne : (c i) ^ ((q + 1)⁻¹ * q) ≠ 0 := (Real.rpow_pos_of_pos hci _).ne'
    have hNpow_ne : N_hat ^ q ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    have hSpow_ne : S ^ q ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    calc c i / (N_hat ^ q * (c i) ^ ((q + 1)⁻¹ * q) / S ^ q)
        = ((c i) ^ ((q + 1)⁻¹ * q) * (c i) ^ ((q + 1)⁻¹)) /
            (N_hat ^ q * (c i) ^ ((q + 1)⁻¹ * q) / S ^ q) := by
          conv_lhs => arg 1; rw [hci_split]
      _ = (S ^ q / N_hat ^ q) * (c i) ^ ((q + 1)⁻¹) := by
          field_simp [hpow_ne, hNpow_ne, hSpow_ne]
  rw [sum_congr rfl hterm, ← mul_sum]
  calc (S ^ q / N_hat ^ q) * S
      = (S ^ q * S ^ (1 : ℝ)) / N_hat ^ q := by rw [Real.rpow_one]; ring
    _ = S ^ (q + 1) / N_hat ^ q := by rw [← Real.rpow_add hS]

/-- Global optimality of the fixed-resource meso-scale allocation (`main.tex:445-458`): for any
positive subinterval counts `n_i > 0` satisfying `∑_{i=0}^{P-1} n_i ≤ N̂`, the modeled total error
`∑_{i=0}^{P-1} c_i / n_i^q` is minimized at `mesoOptimalSteps`. -/
theorem meso_total_error_minimization {P : ℕ} (hP : 1 ≤ P) {c n : ℕ → ℝ}
    (hc : ∀ i < P, 0 < c i) (hn : ∀ i < P, 0 < n i) {q N_hat : ℝ}
    (hq : 0 < q) (hN : 0 < N_hat) (hbudget : ∑ i ∈ range P, n i ≤ N_hat) :
    ∑ i ∈ range P, c i / (mesoOptimalSteps P c q N_hat i) ^ q ≤
      ∑ i ∈ range P, c i / (n i) ^ q := by
  set p : ℝ := q + 1
  set p' : ℝ := (q + 1) / q
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp'_pos : 0 < p' := div_pos hp_pos hq
  have hpq : Real.HolderConjugate p p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp [p, p']
    field_simp [hq.ne', hp_ne]
    ring
  let f : ℕ → ℝ := fun i ↦ (c i / (n i) ^ q) ^ (1 / p)
  let g : ℕ → ℝ := fun i ↦ (n i) ^ (q / p)
  have hf_nonneg : ∀ i ∈ range P, 0 ≤ f i := fun i hi ↦ by
    have hi' : i < P := mem_range.mp hi
    exact Real.rpow_nonneg (div_nonneg (hc i hi').le (Real.rpow_nonneg (hn i hi').le _)) _
  have hg_nonneg : ∀ i ∈ range P, 0 ≤ g i := fun i hi ↦
    Real.rpow_nonneg (hn i (mem_range.mp hi)).le _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (range P) hpq hf_nonneg hg_nonneg
  have hfg : ∑ i ∈ range P, f i * g i = ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < P := mem_range.mp hi
    have hci : 0 < c i := hc i hi'
    have hni : 0 < n i := hn i hi'
    dsimp [f, g, p]
    rw [Real.div_rpow hci.le (Real.rpow_nonneg hni.le _), ← Real.rpow_mul hni.le]
    have hexp : q * (1 / (q + 1)) = q / (q + 1) := by ring
    rw [hexp, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hni _).ne', one_div]
  have hfp : ∑ i ∈ range P, f i ^ p = ∑ i ∈ range P, c i / (n i) ^ q := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < P := mem_range.mp hi
    dsimp [f]
    rw [← Real.rpow_mul (div_nonneg (hc i hi').le (Real.rpow_nonneg (hn i hi').le _)),
      one_div_mul_cancel hp_ne, Real.rpow_one]
  have hgp' : ∑ i ∈ range P, g i ^ p' = ∑ i ∈ range P, n i := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < P := mem_range.mp hi
    dsimp [g, p, p']
    rw [← Real.rpow_mul (hn i hi').le]
    have hexp : q / (q + 1) * ((q + 1) / q) = 1 := by field_simp [hq.ne', hp_ne]
    rw [hexp, Real.rpow_one]
  rw [hfg, hfp, hgp'] at hholder
  set S : ℝ := ∑ i ∈ range P, (c i) ^ ((q + 1)⁻¹)
  set E : ℝ := ∑ i ∈ range P, c i / (n i) ^ q
  have hS : 0 < S := sum_rpow_inv_pos hP hc q
  have hE_nonneg : 0 ≤ E := sum_nonneg fun i hi ↦ by
    have hi' : i < P := mem_range.mp hi
    exact div_nonneg (hc i hi').le (Real.rpow_nonneg (hn i hi').le _)
  have hsum_n_nonneg : 0 ≤ ∑ i ∈ range P, n i :=
    sum_nonneg fun i hi ↦ (hn i (mem_range.mp hi)).le
  have hbud_rpow : (∑ i ∈ range P, n i) ^ (1 / p') ≤ N_hat ^ (1 / p') :=
    Real.rpow_le_rpow hsum_n_nonneg hbudget (div_nonneg zero_le_one hp'_pos.le)
  have hS_le : S ≤ E ^ (1 / p) * N_hat ^ (1 / p') :=
    hholder.trans (mul_le_mul_of_nonneg_left hbud_rpow (Real.rpow_nonneg hE_nonneg _))
  have hpow := Real.rpow_le_rpow hS.le hS_le hp_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hE_nonneg _) (Real.rpow_nonneg hN.le _)] at hpow
  rw [← Real.rpow_mul hE_nonneg, one_div_mul_cancel hp_ne, Real.rpow_one] at hpow
  rw [← Real.rpow_mul hN.le] at hpow
  have hexp2 : 1 / p' * p = q := by
    dsimp [p, p']
    field_simp [hq.ne', hp_ne]
  rw [hexp2] at hpow
  rw [meso_total_error_opt_eq hP hc hq hN, div_le_iff₀ (Real.rpow_pos_of_pos hN _)]
  exact hpow

/-- Common-refinement subinterval count `max(N_{ℓ-1,i}, N_{tent,i})` on each common meso-region
(`main.tex:471`). -/
def commonMesoSubintervals (nPrev nTent : ℕ → ℕ) (i : ℕ) : ℕ :=
  max (nPrev i) (nTent i)

lemma commonMesoSubintervals_def (nPrev nTent : ℕ → ℕ) (i : ℕ) :
    commonMesoSubintervals nPrev nTent i = max (nPrev i) (nTent i) := by
  rfl

@[simp, grind =]
lemma commonMesoSubintervals_apply (nPrev nTent : ℕ → ℕ) (i : ℕ) :
    commonMesoSubintervals nPrev nTent i = max (nPrev i) (nTent i) := by
  rfl

/-- Non-coarsening relative to level `ℓ - 1`: `N_{ℓ-1,i} ≤ N_{com,i}`. -/
theorem left_le_commonMesoSubintervals (nPrev nTent : ℕ → ℕ) (i : ℕ) :
    nPrev i ≤ commonMesoSubintervals nPrev nTent i :=
  le_max_left _ _

/-- Non-coarsening relative to the tentative grid: `N_{tent,i} ≤ N_{com,i}`. -/
theorem right_le_commonMesoSubintervals (nPrev nTent : ℕ → ℕ) (i : ℕ) :
    nTent i ≤ commonMesoSubintervals nPrev nTent i :=
  le_max_right _ _

/-- Step-size non-coarsening on any common meso-region of length `len ≥ 0`:
`len / N_{com,i} ≤ len / N_{ℓ-1,i}`. -/
theorem commonMesoStepSize_le {len : ℝ} (hlen : 0 ≤ len) {nPrev nTent : ℕ → ℕ}
    {i : ℕ} (hnPrev : 1 ≤ nPrev i) :
    len / (commonMesoSubintervals nPrev nTent i : ℝ) ≤ len / (nPrev i : ℝ) := by
  have hpos : (0 : ℝ) < (nPrev i : ℝ) := by exact_mod_cast (by omega : 0 < nPrev i)
  have hle : (nPrev i : ℝ) ≤ (commonMesoSubintervals nPrev nTent i : ℝ) := by
    exact_mod_cast left_le_commonMesoSubintervals nPrev nTent i
  exact div_le_div_of_nonneg_left hlen hpos hle

end MesoScaleRefinement

/-! ### 4. Adaptive MLMC Driver Algorithm (`Algorithm 1`) -/

section AdaptiveDriver

/-- Sample-count augmentation rule in Algorithm 1 (`main.tex:508, 515`): take `N_opt - N_cur`
additional samples when `N_opt > N_cur`, yielding `max N_cur N_opt` total samples. -/
def adaptiveSampleUpdate (N_cur N_opt : ℕ) : ℕ :=
  max N_cur N_opt

lemma adaptiveSampleUpdate_def (N_cur N_opt : ℕ) :
    adaptiveSampleUpdate N_cur N_opt = max N_cur N_opt := by
  rfl

@[simp, grind =]
lemma adaptiveSampleUpdate_apply (N_cur N_opt : ℕ) :
    adaptiveSampleUpdate N_cur N_opt = max N_cur N_opt := by
  rfl

/-- Equivalence of `max N_cur N_opt` with adding `N_opt - N_cur` new samples (`main.tex:508`). -/
theorem adaptiveSampleUpdate_eq_add_sub (N_cur N_opt : ℕ) :
    adaptiveSampleUpdate N_cur N_opt = N_cur + (N_opt - N_cur) := by
  rw [adaptiveSampleUpdate_apply]
  omega

/-- Level-wise sample count update across `0 ≤ ℓ < L` in the inner loop of Algorithm 1
(`main.tex:513-516`). -/
noncomputable def adaptiveLevelSampleUpdate (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ)
    (N_cur : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  adaptiveSampleUpdate (N_cur ℓ) (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ)

lemma adaptiveLevelSampleUpdate_def (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (N_cur : ℕ → ℕ) (ℓ : ℕ) :
    adaptiveLevelSampleUpdate L ε V C N_cur ℓ =
      adaptiveSampleUpdate (N_cur ℓ) (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ) := by
  rfl

@[simp, grind =]
lemma adaptiveLevelSampleUpdate_apply (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (N_cur : ℕ → ℕ) (ℓ : ℕ) :
    adaptiveLevelSampleUpdate L ε V C N_cur ℓ =
      max (N_cur ℓ) (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ) := by
  rfl

/-- Sample counts never decrease under `adaptiveLevelSampleUpdate`. -/
theorem le_adaptiveLevelSampleUpdate_initial (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ)
    (N_cur : ℕ → ℕ) (ℓ : ℕ) :
    N_cur ℓ ≤ adaptiveLevelSampleUpdate L ε V C N_cur ℓ :=
  le_max_left _ _

/-- Every level achieves at least Giles's optimal sample count after
`adaptiveLevelSampleUpdate`. -/
theorem mlmcOptimalSampleCount_le_adaptiveLevelSampleUpdate (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ)
    (N_cur : ℕ → ℕ) (ℓ : ℕ) :
    ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ ≤
      adaptiveLevelSampleUpdate L ε V C N_cur ℓ :=
  le_max_right _ _

/-- After updating sample counts via `adaptiveLevelSampleUpdate`, total MLMC variance is at most
`ε / 2`. -/
theorem mlmcTotalVariance_adaptiveLevelSampleUpdate_le {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ) (N_cur : ℕ → ℕ) :
    ProbabilityTheory.mlmcTotalVariance L
      (fun ℓ ↦ (adaptiveLevelSampleUpdate L ε V C N_cur ℓ : ℝ)) V ≤ ε / 2 := by
  have hle :
      ProbabilityTheory.mlmcTotalVariance L
        (fun ℓ ↦ (adaptiveLevelSampleUpdate L ε V C N_cur ℓ : ℝ)) V ≤
      ProbabilityTheory.mlmcTotalVariance L
        (fun ℓ ↦ (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ)) V := by
    simp only [ProbabilityTheory.mlmcTotalVariance_apply]
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ' : ℓ < L := mem_range.mp hℓ
    have hpos : (0 : ℝ) < (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ) := by
      exact_mod_cast (by
        have := ProbabilityTheory.mlmcOptimalSampleCount_pos hL hε hV hC hℓ'
        omega : 0 < ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ)
    have hcast :
        (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ) ≤
          (adaptiveLevelSampleUpdate L ε V C N_cur ℓ : ℝ) := by
      exact_mod_cast mlmcOptimalSampleCount_le_adaptiveLevelSampleUpdate L ε V C N_cur ℓ
    exact div_le_div_of_nonneg_left (hV ℓ hℓ').le hpos hcast
  exact hle.trans (gilesOptimalSampleCount_variance_le hL hε hV hC)

/-- Post-condition upon exiting the `while bias^2 > ε / 2` loop of Algorithm 1
(`\label{alg:driver}`, `main.tex:509-518`). -/
def IsAdaptiveMLMCConverged (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (N : ℕ → ℕ) (B : ℝ) : Prop :=
  1 ≤ L ∧ (∀ ℓ < L, ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ ≤ N ℓ) ∧ B ^ 2 ≤ ε / 2

lemma isAdaptiveMLMCConverged_def (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (N : ℕ → ℕ) (B : ℝ) :
    IsAdaptiveMLMCConverged L ε V C N B =
      (1 ≤ L ∧ (∀ ℓ < L, ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ ≤ N ℓ) ∧
        B ^ 2 ≤ ε / 2) := by
  rfl

@[simp, grind =]
lemma isAdaptiveMLMCConverged_iff {L : ℕ} {ε : ℝ} {V C : ℕ → ℝ} {N : ℕ → ℕ} {B : ℝ} :
    IsAdaptiveMLMCConverged L ε V C N B ↔
      1 ≤ L ∧ (∀ ℓ < L, ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ ≤ N ℓ) ∧
        B ^ 2 ≤ ε / 2 := by
  rfl

/-- Applying `adaptiveLevelSampleUpdate` and satisfying the loop exit condition `¬ (B^2 > ε / 2)`
establishes `IsAdaptiveMLMCConverged`. -/
theorem isAdaptiveMLMCConverged_of_driver_step {L : ℕ} (hL : 1 ≤ L) {ε : ℝ}
    {V C : ℕ → ℝ} (N_cur : ℕ → ℕ) {B : ℝ} (hbias : ¬ (B ^ 2 > ε / 2)) :
    IsAdaptiveMLMCConverged L ε V C (adaptiveLevelSampleUpdate L ε V C N_cur) B :=
  ⟨hL, fun ℓ _ ↦ mlmcOptimalSampleCount_le_adaptiveLevelSampleUpdate L ε V C N_cur ℓ,
    le_of_not_gt hbias⟩

/-- Algorithm 1 stopping-criterion guarantee (`main.tex:501-522`): upon termination with
`IsAdaptiveMLMCConverged L ε V C N B`, total variance is `≤ ε / 2`, squared bias is `≤ ε / 2`,
and theoretical MLMC MSE is `≤ ε`. -/
theorem adaptive_mlmc_driver_mse_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ)
    {N : ℕ → ℕ} {B : ℝ} (hconv : IsAdaptiveMLMCConverged L ε V C N B) :
    ProbabilityTheory.mlmcTotalVariance L (fun ℓ ↦ (N ℓ : ℝ)) V ≤ ε / 2 ∧
      B ^ 2 ≤ ε / 2 ∧
      ProbabilityTheory.mlmcTheoreticalMSE L (fun ℓ ↦ (N ℓ : ℝ)) V B ≤ ε := by
  rcases hconv with ⟨hL, hNopt, hbias⟩
  have hvar_le :
      ProbabilityTheory.mlmcTotalVariance L (fun ℓ ↦ (N ℓ : ℝ)) V ≤
        ProbabilityTheory.mlmcTotalVariance L
          (fun ℓ ↦ (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ)) V := by
    simp only [ProbabilityTheory.mlmcTotalVariance_apply]
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ' : ℓ < L := mem_range.mp hℓ
    have hpos : (0 : ℝ) < (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ) := by
      exact_mod_cast (by
        have := ProbabilityTheory.mlmcOptimalSampleCount_pos hL hε hV hC hℓ'
        omega : 0 < ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ)
    have hcast : (ProbabilityTheory.mlmcOptimalSampleCount L ε V C ℓ : ℝ) ≤ (N ℓ : ℝ) := by
      exact_mod_cast hNopt ℓ hℓ'
    exact div_le_div_of_nonneg_left (hV ℓ hℓ').le hpos hcast
  have hvar : ProbabilityTheory.mlmcTotalVariance L (fun ℓ ↦ (N ℓ : ℝ)) V ≤ ε / 2 :=
    hvar_le.trans (gilesOptimalSampleCount_variance_le hL hε hV hC)
  refine ⟨hvar, hbias, ?_⟩
  rw [ProbabilityTheory.mlmcTheoreticalMSE_apply]
  linarith

/-- Strict MSE tolerance `< ε` (`ProbabilityTheory.IsAcceptableMLMCMSE`) when Algorithm 1
terminates with `B ^ 2 < ε / 2`. -/
theorem adaptive_mlmc_driver_isAcceptableMSE {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ)
    {N : ℕ → ℕ} {B : ℝ} (hconv : IsAdaptiveMLMCConverged L ε V C N B)
    (hbias : B ^ 2 < ε / 2) :
    ProbabilityTheory.IsAcceptableMLMCMSE L N V B ε := by
  have hvar := (adaptive_mlmc_driver_mse_le hε hV hC hconv).1
  rw [ProbabilityTheory.isAcceptableMLMCMSE_iff, ← ProbabilityTheory.mlmcTotalVariance_apply]
  linarith

end AdaptiveDriver

end Papers.arxiv_2206_02905

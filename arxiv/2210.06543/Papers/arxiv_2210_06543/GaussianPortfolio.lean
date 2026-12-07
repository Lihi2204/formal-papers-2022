module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Letif Mones, Sean Lovett, "A General
   Stochastic Optimization Framework for Convergence Bidding", arXiv:2210.06543,
   https://arxiv.org/abs/2210.06543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06543.ModelReductions
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Analytical Gaussian Self-Scheduling Models and SOCP Reduction

This module formalizes the analytical Gaussian self-scheduling (V-model) portfolio optimization
formulations for convergence bidding and their second-order cone programming (SOCP) reductions,
explicitly bridged to `GeneralSO`, `IsFeasibleReturnESSO`, `IsFeasibleVModel`, `ConvergenceBid`,
and `VolumeBounds`:

1. **Portfolio moments and risk functionals**: `gaussianPortfolioMean`, `gaussianPortfolioVar`,
   `gaussianESMultiplier`, and `gaussianPortfolioES`, together with the feasibility predicates
   `IsFeasibleMarkowitz` and `IsFeasibleGaussianES`.
2. **Closed-form moments under multivariate Gaussian delta prices**:
   `gaussianDelta_expectedRevenue_eq`, `gaussianDelta_variance_eq`, `gaussianDelta_variance_nonneg`,
   and `convex_markowitzSet`.
3. **Closed-form Gaussian Expected Shortfall**: `rvExpectedShortfall_neg_gaussianReal_eq` and
   `gaussianDelta_expectedShortfall_eq`, proving that for a multivariate Gaussian spread vector
   `Δ ∼ N(μ, S)`, the lower-tail Expected Shortfall of portfolio revenue `⟪w, Δ⟫` at level
   `α ∈ (0, 1)` equals `-⟪w, μ⟫ + (φ(Φ⁻¹(α)) / α) * √⟪w, S w⟫`.
4. **Second-order cone equivalences and convexity**: `gaussianESMultiplier_pos`,
   `norm_toEuclideanCLM_sqrt_eq`, `gaussianES_le_iff_mem_secondOrderCone`,
   `gaussianVar_le_iff_mem_rotatedSecondOrderCone`, `gaussianVar_le_iff_mem_secondOrderCone`,
   `isFeasibleMarkowitz_iff_gaussianPortfolioVar`,
   `isFeasibleMarkowitz_iff_mem_rotatedSecondOrderCone`,
   `isFeasibleGaussianES_iff_mem_secondOrderCone`, `convex_gaussianESSet`,
   `convex_markowitzFeasiblePairSet`, `convex_gaussianESFeasiblePairSet`, and a 2-node benchmark
   witness `gaussianPortfolioES_fin2_half`.
5. **Bridges to the general convergence-bidding framework (`ModelReductions`)**:
   `euclideanVolumeSet`, `convex_euclideanVolumeSet`, `toEuclideanVolumeSet`,
   `gaussianClearingBid`, `returnMarkowitzGeneralSO`,
   `isFeasibleReturnMarkowitz_iff_isFeasibleVModel`,
   `isFeasibleReturnMarkowitz_iff_mem_rotatedSecondOrderCone`,
   `isFeasibleVModelESSO_iff_isFeasibleGaussianES`, `isFeasibleReturnESSO_iff_isFeasibleGaussianES`,
   `isFeasibleReturnESSO_iff_mem_secondOrderCone`, and the joint 2-node benchmark witness
   `exists_feasible_gaussianReturnESSO_and_markowitz_fin2`.

## Source correspondence

* Section II-E, Equations (10)–(13) of Mones and Lovett (`arXiv:2210.06543`):
  analytical Markowitz mean-variance self-scheduling model (`returnMarkowitzGeneralSO`,
  `IsFeasibleMarkowitz`, `gaussianDelta_expectedRevenue_eq`, `gaussianDelta_variance_eq`,
  `isFeasibleMarkowitz_iff_gaussianPortfolioVar`,
  `isFeasibleReturnMarkowitz_iff_mem_rotatedSecondOrderCone`,
  `gaussianVar_le_iff_mem_secondOrderCone`) and analytical Gaussian mean-Expected Shortfall
  self-scheduling model (`IsFeasibleGaussianES`, `rvExpectedShortfall_neg_gaussianReal_eq`,
  `gaussianDelta_expectedShortfall_eq`, `gaussianES_le_iff_mem_secondOrderCone`,
  `isFeasibleReturnESSO_iff_mem_secondOrderCone`, `convex_gaussianESSet`).

## Formalization Notes

In `main.tex:439`, the prose summarizes the Gaussian Expected Shortfall as "proportional to
`\sqrt{(w̄ + w̲)^T Σ (w̄ + w̲)}`" without mentioning the negated mean term `-⟪w, μ⟫`; the exact
closed form `-⟪w, μ⟫ + (φ(Φ⁻¹(α)) / α) √⟪w, S w⟫` (`gaussianPortfolioES`) is proved in
`gaussianDelta_expectedShortfall_eq`, and the proportionality discrepancy for `⟪w, μ⟫ ≠ 0` is
proved in `gaussianDelta_expectedShortfall_ne_proportional` and
`gaussianPortfolioES_fin2_not_proportional`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2210_06543

/-! ### Portfolio moment, Expected Shortfall, and feasibility definitions -/

/-- Expected hourly revenue `⟪w, μ⟫` of a net convergence-bidding volume vector `w` under a
multivariate Gaussian delta-price distribution `N(μ, S)`. -/
noncomputable def gaussianPortfolioMean {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪w, μ⟫

/-- Definitional equality for `gaussianPortfolioMean`. -/
lemma gaussianPortfolioMean_def {N : ℕ} (μ : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioMean μ = fun w ↦ ⟪w, μ⟫ := by rfl

/-- Pointwise evaluation formula for `gaussianPortfolioMean`. -/
@[simp, grind =]
lemma gaussianPortfolioMean_apply {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioMean μ w = ⟪w, μ⟫ := by rfl

/-- Portfolio revenue variance `⟪w, S.toEuclideanLin w⟫` of a net convergence-bidding volume
vector `w` under a multivariate Gaussian delta-price distribution `N(μ, S)`. -/
noncomputable def gaussianPortfolioVar {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪w, S.toEuclideanLin w⟫

/-- Definitional equality for `gaussianPortfolioVar`. -/
lemma gaussianPortfolioVar_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    gaussianPortfolioVar S = fun w ↦ ⟪w, S.toEuclideanLin w⟫ := by rfl

/-- Pointwise evaluation formula for `gaussianPortfolioVar`. -/
@[simp, grind =]
lemma gaussianPortfolioVar_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioVar S w = ⟪w, S.toEuclideanLin w⟫ := by rfl

/-- Standard normal Expected Shortfall multiplier `φ(Φ⁻¹(α)) / α` at tail probability level `α`,
where `φ` and `Φ⁻¹` are the standard Gaussian density and quantile function. -/
noncomputable def gaussianESMultiplier (α : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 ((ProbabilityTheory.gaussianReal 0 1).quantile α) / α

/-- Definitional equality for `gaussianESMultiplier`. -/
lemma gaussianESMultiplier_def :
    gaussianESMultiplier = fun α ↦
      ProbabilityTheory.gaussianPDFReal 0 1
        ((ProbabilityTheory.gaussianReal 0 1).quantile α) / α := by rfl

/-- Pointwise evaluation formula for `gaussianESMultiplier`. -/
@[simp, grind =]
lemma gaussianESMultiplier_apply (α : ℝ) :
    gaussianESMultiplier α =
      ProbabilityTheory.gaussianPDFReal 0 1
        ((ProbabilityTheory.gaussianReal 0 1).quantile α) / α := by rfl

/-- Closed-form portfolio Expected Shortfall `-⟪w, μ⟫ + (φ(Φ⁻¹(α)) / α) * √⟪w, S.toEuclideanLin w⟫`
for net volume vector `w` under a Gaussian delta-price model `N(μ, S)`. -/
noncomputable def gaussianPortfolioES {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -⟪w, μ⟫ + gaussianESMultiplier α * √⟪w, S.toEuclideanLin w⟫

/-- Definitional equality for `gaussianPortfolioES`. -/
lemma gaussianPortfolioES_def {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    gaussianPortfolioES μ S α =
      fun w ↦ -⟪w, μ⟫ + gaussianESMultiplier α * √⟪w, S.toEuclideanLin w⟫ := by rfl

/-- Pointwise evaluation formula for `gaussianPortfolioES`. -/
@[simp, grind =]
lemma gaussianPortfolioES_apply {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioES μ S α w = -⟪w, μ⟫ + gaussianESMultiplier α * √⟪w, S.toEuclideanLin w⟫ := by
  rfl

/-- Feasibility of a supply-demand volume pair `(wSup, wDem)` in the Gaussian Markowitz
self-scheduling model with mean `μ`, covariance `S`, volume constraint set `Wset`, and variance
upper bound `rho`. -/
def IsFeasibleMarkowitz {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) : Prop :=
  ProbabilityTheory.variance (fun Δ ↦ ⟪wSup + wDem, Δ⟫)
      (ProbabilityTheory.multivariateGaussian μ S) ≤ rho ∧
    (wSup, wDem) ∈ Wset

/-- Definitional equality for `IsFeasibleMarkowitz`. -/
lemma isFeasibleMarkowitz_def {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleMarkowitz μ S Wset rho wSup wDem =
      (ProbabilityTheory.variance (fun Δ ↦ ⟪wSup + wDem, Δ⟫)
          (ProbabilityTheory.multivariateGaussian μ S) ≤ rho ∧
        (wSup, wDem) ∈ Wset) := by rfl

/-- Equivalence characterization for `IsFeasibleMarkowitz`. -/
@[grind =]
lemma isFeasibleMarkowitz_iff {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleMarkowitz μ S Wset rho wSup wDem ↔
      ProbabilityTheory.variance (fun Δ ↦ ⟪wSup + wDem, Δ⟫)
          (ProbabilityTheory.multivariateGaussian μ S) ≤ rho ∧
        (wSup, wDem) ∈ Wset := .rfl

/-- Feasibility of a supply-demand volume pair `(wSup, wDem)` in the Gaussian mean-Expected
Shortfall self-scheduling model with mean `μ`, covariance `S`, volume constraint set `Wset`,
lower-tail quantile level `α`, and risk upper bound `rho`. -/
def IsFeasibleGaussianES {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) : Prop :=
  ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
      (1 - α) (fun Δ ↦ -⟪wSup + wDem, Δ⟫) ≤ rho ∧
    (wSup, wDem) ∈ Wset

/-- Definitional equality for `IsFeasibleGaussianES`. -/
lemma isFeasibleGaussianES_def {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleGaussianES μ S Wset α rho wSup wDem =
      (ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
          (1 - α) (fun Δ ↦ -⟪wSup + wDem, Δ⟫) ≤ rho ∧
        (wSup, wDem) ∈ Wset) := by rfl

/-- Equivalence characterization for `IsFeasibleGaussianES`. -/
@[grind =]
lemma isFeasibleGaussianES_iff {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleGaussianES μ S Wset α rho wSup wDem ↔
      ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
          (1 - α) (fun Δ ↦ -⟪wSup + wDem, Δ⟫) ≤ rho ∧
        (wSup, wDem) ∈ Wset := .rfl

/-! ### Expected revenue, variance, and Markowitz convexity -/

/-- Expected portfolio revenue under a multivariate Gaussian delta-price distribution equals
`gaussianPortfolioMean μ w = ⟪w, μ⟫`. -/
theorem gaussianDelta_expectedRevenue_eq {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ) :
    ∫ Δ, ⟪w, Δ⟫ ∂ProbabilityTheory.multivariateGaussian μ S =
      gaussianPortfolioMean μ w := by
  simpa [gaussianPortfolioMean_apply] using
    (innerSL ℝ w).integral_comp_id_comm
      (ProbabilityTheory.IsGaussian.integrable_id
        (μ := ProbabilityTheory.multivariateGaussian μ S))

/-- Portfolio revenue variance under a positive-semidefinite multivariate Gaussian delta-price
distribution equals `gaussianPortfolioVar S w = ⟪w, S.toEuclideanLin w⟫`. -/
theorem gaussianDelta_variance_eq {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    ProbabilityTheory.variance (fun Δ ↦ ⟪w, Δ⟫)
        (ProbabilityTheory.multivariateGaussian μ S) =
      gaussianPortfolioVar S w := by
  have hNonneg : 0 ≤ ⟪w, S.toEuclideanLin w⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right w
  have hMap := TauCeti.Probability.map_inner_multivariateGaussian μ w hS
  have hMeas : AEMeasurable (fun Δ : EuclideanSpace ℝ (Fin N) ↦ ⟪w, Δ⟫)
      (ProbabilityTheory.multivariateGaussian μ S) := by fun_prop
  rw [← ProbabilityTheory.variance_id_map hMeas, hMap]
  rw [ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal _ hNonneg]
  rw [gaussianPortfolioVar_apply]

/-- Squared Euclidean norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w` equals
`gaussianPortfolioVar S w` whenever `S` is positive semidefinite. -/
private lemma sq_norm_toEuclideanCLM_sqrt_eq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w‖ ^ 2 = gaussianPortfolioVar S w := by
  rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
  have h1 : ⟪(CFC.sqrt S).toEuclideanLin w, (CFC.sqrt S).toEuclideanLin w⟫ =
      ⟪(CFC.sqrt S).toEuclideanLin w,
        (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin w)⟫ := by
    simp
  rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin]
  have hstar : (CFC.sqrt S).conjTranspose = CFC.sqrt S := by
    rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg S).star_eq]
  rw [hstar, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg, gaussianPortfolioVar_apply]

/-- Euclidean norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w` equals
`√(gaussianPortfolioVar S w)` whenever `S` is positive semidefinite. -/
theorem norm_toEuclideanCLM_sqrt_eq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w‖ = √(gaussianPortfolioVar S w) := by
  rw [← sq_norm_toEuclideanCLM_sqrt_eq hS w, Real.sqrt_sq (norm_nonneg _)]

/-- Portfolio revenue variance is nonnegative whenever `S` is positive semidefinite. -/
theorem gaussianDelta_variance_nonneg {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gaussianPortfolioVar S w := by
  rw [← sq_norm_toEuclideanCLM_sqrt_eq hS w]
  exact sq_nonneg _

/-- Markowitz variance sublevel set `{w | gaussianPortfolioVar S w ≤ rho}` is convex whenever `S`
is positive semidefinite. -/
theorem convex_markowitzSet {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (rho : ℝ) :
    Convex ℝ {w : EuclideanSpace ℝ (Fin N) | gaussianPortfolioVar S w ≤ rho} := by
  by_cases hrho : rho < 0
  · have hempty : {w : EuclideanSpace ℝ (Fin N) | gaussianPortfolioVar S w ≤ rho} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hrho.trans_le (gaussianDelta_variance_nonneg hS w)
    rw [hempty]
    exact convex_empty
  · push Not at hrho
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hset : {w : EuclideanSpace ℝ (Fin N) | gaussianPortfolioVar S w ≤ rho} =
        {w | ‖T w‖ ≤ √rho} := by
      ext w
      simp only [Set.mem_ofPred_eq, T]
      rw [← Real.sqrt_sq (norm_nonneg (T w)), Real.sqrt_le_sqrt_iff hrho,
        sq_norm_toEuclideanCLM_sqrt_eq hS w]
    rw [hset]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul]
    calc
      ‖a • T x + b • T y‖ ≤ ‖a • T x‖ + ‖b • T y‖ := norm_add_le _ _
      _ = a * ‖T x‖ + b * ‖T y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * √rho + b * √rho :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = √rho := by rw [← add_mul, hab, one_mul]

/-! ### Closed-form Gaussian Expected Shortfall -/

/-- Symmetry of the standard Gaussian quantile: `Φ⁻¹(1 - α) = -Φ⁻¹(α)` for `α ∈ (0, 1)`. -/
private lemma quantile_gaussianReal_zero_one_one_sub {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α) =
      -(ProbabilityTheory.gaussianReal 0 1).quantile α := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one h1α,
    TauCeti.Probability.quantile_gaussianReal_zero_one hα]
  have harg : 2 * (1 - α) - 1 = -(2 * α - 1) := by ring
  rw [harg, Real.erfInv_neg]
  ring

/-- Tail expectation of excess above `c` for a standard Gaussian variable:
`∫ z, max (z - c) 0 ∂N(0, 1) = φ(c) - c * (1 - Φ(c))`. -/
private lemma integral_max_sub_gaussianReal_zero_one (c : ℝ) :
    ∫ z : ℝ, max (z - c) 0 ∂ProbabilityTheory.gaussianReal 0 1 =
      ProbabilityTheory.gaussianPDFReal 0 1 c -
        c * (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) c) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hint_prod : Integrable (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
    have h0 := TauCeti.Probability.gaussian_x_exp_integrable 0
    simp only [zero_mul, Real.exp_zero, mul_one] at h0
    have h1 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun z : ℝ ↦ z)).mp h0
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hint_pdf : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hset : ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z * max (z - c) 0 =
      ∫ z in Set.Ioi c, (z * ProbabilityTheory.gaussianPDFReal 0 1 z -
        c * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1
    ext z
    by_cases hz : c < z
    · rw [Set.indicator_of_mem hz, max_eq_left (sub_pos.mpr hz).le]
      ring
    · rw [Set.indicator_of_notMem hz, max_eq_right (sub_nonpos.mpr (not_lt.mp hz)), mul_zero]
  rw [hset, integral_sub hint_prod.integrableOn (hint_pdf.const_mul c).integrableOn,
    integral_const_mul]
  have hderiv : ∀ z ∈ Set.Ici c,
      HasDerivAt (fun x : ℝ ↦ -ProbabilityTheory.gaussianPDFReal 0 1 x)
        (z * ProbabilityTheory.gaussianPDFReal 0 1 z) z := by
    intro z _
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg
    convert hd using 1
    simp only [NNReal.coe_one, sub_zero, div_one]
    ring
  have htend : Tendsto (fun x : ℝ ↦ -ProbabilityTheory.gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two)
    have hexp : Tendsto (fun x : ℝ ↦ -(√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (-(√(2 * π))⁻¹)
    refine hexp.congr fun x ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring
  have hp1 : ∫ z in Set.Ioi c, z * ProbabilityTheory.gaussianPDFReal 0 1 z =
      ProbabilityTheory.gaussianPDFReal 0 1 c := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_prod.integrableOn htend,
      zero_sub, neg_neg]
  have hp2 : ∫ z in Set.Ioi c, ProbabilityTheory.gaussianPDFReal 0 1 z =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) c := by
    have htot : (∫ z in Set.Iic c, ProbabilityTheory.gaussianPDFReal 0 1 z) +
        ∫ z in Set.Ioi c, ProbabilityTheory.gaussianPDFReal 0 1 z = 1 := by
      have hcompl : (Set.Iic c)ᶜ = Set.Ioi c := Set.compl_Iic
      rw [← hcompl, MeasureTheory.integral_add_compl measurableSet_Iic hint_pdf]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    have hic : ∫ z in Set.Iic c, ProbabilityTheory.gaussianPDFReal 0 1 z =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) c := by
      rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero c,
        TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero c]
    linarith
  rw [hp1, hp2]

/-- Closed-form Expected Shortfall of `-X` for a real Gaussian variable `X ∼ N(m, v)` at
confidence level `1 - α` with `α ∈ (0, 1)`. -/
theorem rvExpectedShortfall_neg_gaussianReal_eq (m : ℝ) (v : ℝ≥0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.gaussianReal m v)
        (1 - α) (fun x ↦ -x) =
      -m + √(v : ℝ) * gaussianESMultiplier α := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hmap_neg : (ProbabilityTheory.gaussianReal m v).map (fun x : ℝ ↦ -x) =
      ProbabilityTheory.gaussianReal (-m) v := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul m v 0 (-1)
    simpa using h
  rw [ProbabilityTheory.rvExpectedShortfall_apply, hmap_neg]
  by_cases hv : v = 0
  · subst hv
    simp only [NNReal.coe_zero, Real.sqrt_zero, zero_mul, add_zero,
      ProbabilityTheory.gaussianReal_zero_var]
    have hdirac : Measure.dirac (-m) =
        (Measure.dirac (-m)).map (fun _ : ℝ ↦ (-m : ℝ)) := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hdirac, ← ProbabilityTheory.rvExpectedShortfall_apply]
    exact ProbabilityTheory.rvExpectedShortfall_const h1α (-m)
  · have hint : Integrable id (ProbabilityTheory.gaussianReal (-m) v) :=
      memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
    rw [← ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hint h1α,
      ProbabilityTheory.rockafellarUryasevObj_apply, ProbabilityTheory.valueAtRisk_apply,
      TauCeti.Probability.quantile_gaussianReal_eq_add_mul (-m) v h1α]
    set z0 : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile α
    have hq_symm : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α) = -z0 :=
      quantile_gaussianReal_zero_one_one_sub hα
    rw [hq_symm]
    have hstd_map : ProbabilityTheory.gaussianReal (-m) v =
        (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ -m + √(v : ℝ) * z) := by
      have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (-m) (√(v : ℝ))
      have hv_nn : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
        apply NNReal.coe_injective
        simp [Real.sq_sqrt v.coe_nonneg]
      rw [hv_nn, mul_zero, add_zero] at h
      exact h.symm
    have hint_map : ∫ y : ℝ, max (y - (-m + √(v : ℝ) * (-z0))) 0
          ∂ProbabilityTheory.gaussianReal (-m) v =
        √(v : ℝ) * ∫ z : ℝ, max (z - (-z0)) 0 ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [hstd_map, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
        ← integral_const_mul]
      congr 1
      ext z
      have hsub : -m + √(v : ℝ) * z - (-m + √(v : ℝ) * (-z0)) = √(v : ℝ) * (z - (-z0)) := by ring
      rw [hsub, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
    rw [hint_map, integral_max_sub_gaussianReal_zero_one (-z0)]
    have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-z0) = 1 - α := by
      rw [← hq_symm, TauCeti.Probability.quantile_gaussianReal_zero_one h1α,
        TauCeti.Probability.cdf_gaussianReal_zero_one, mul_div_cancel_left₀ _ (by positivity)]
      rw [Real.erf_erfInv ⟨by linarith [h1α.1], by linarith [h1α.2]⟩]
      ring
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (-z0) =
        ProbabilityTheory.gaussianPDFReal 0 1 z0 :=
      TauCeti.Probability.gaussianPDFReal_zero_neg 1 z0
    rw [hcdf, hpdf]
    have hα_ne : α ≠ 0 := hα.1.ne'
    have hsub1 : 1 - (1 - α) = α := by ring
    rw [hsub1, gaussianESMultiplier_apply]
    dsimp [z0]
    field_simp [hα_ne]
    ring

/-- Closed-form Expected Shortfall of portfolio loss `-⟪w, Δ⟫` under a positive-semidefinite
multivariate Gaussian delta-price distribution `N(μ, S)` equals `gaussianPortfolioES μ S α w`. -/
theorem gaussianDelta_expectedShortfall_eq {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
        (1 - α) (fun Δ ↦ -⟪w, Δ⟫) =
      gaussianPortfolioES μ S α w := by
  have hcomp : (fun Δ : EuclideanSpace ℝ (Fin N) ↦ -⟪w, Δ⟫) =
      (fun x : ℝ ↦ -x) ∘ (fun Δ ↦ ⟪w, Δ⟫) := rfl
  rw [ProbabilityTheory.rvExpectedShortfall_apply, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_inner_multivariateGaussian μ w hS,
    ← ProbabilityTheory.rvExpectedShortfall_apply,
    rvExpectedShortfall_neg_gaussianReal_eq ⟪w, μ⟫ (⟪w, S.toEuclideanLin w⟫).toNNReal hα,
    Real.coe_toNNReal _ ((Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right w),
    gaussianPortfolioES_apply, mul_comm]

/-! ### Second-order cone equivalences and convexity of feasible sets -/

/-- Standard normal Expected Shortfall multiplier `φ(Φ⁻¹(α)) / α` is strictly positive for
`α ∈ (0, 1)`. -/
theorem gaussianESMultiplier_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianESMultiplier α :=
  div_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero) hα.1

/-- Second-order cone equivalence for the Gaussian Expected Shortfall constraint:
`ES_{1 - α}(-⟪w, Δ⟫) ≤ rho` if and only if
`((rho + ⟪w, μ⟫) / gaussianESMultiplier α, S^{1/2} w) ∈ secondOrderCone`. -/
theorem gaussianES_le_iff_mem_secondOrderCone {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
        (1 - α) (fun Δ ↦ -⟪w, Δ⟫) ≤ rho ↔
      WithLp.toLp 2 ((rho + ⟪w, μ⟫) / gaussianESMultiplier α,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin N)) := by
  rw [gaussianDelta_expectedShortfall_eq μ w hS hα, gaussianPortfolioES_apply,
    ← gaussianPortfolioVar_apply S w, ← norm_toEuclideanCLM_sqrt_eq hS w,
    ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hmult : 0 < gaussianESMultiplier α := gaussianESMultiplier_pos hα
  rw [neg_add_le_iff_le_add', le_div_iff₀' hmult, add_comm]

/-- Rotated second-order cone equivalence for the Markowitz portfolio variance constraint:
`gaussianPortfolioVar S w ≤ rho` if and only if
`((1 / 2, rho), S^{1/2} w) ∈ rotatedSecondOrderCone`. -/
theorem gaussianVar_le_iff_mem_rotatedSecondOrderCone {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (rho : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioVar S w ≤ rho ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), rho),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w) ∈
          ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin N)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, ← sq_norm_toEuclideanCLM_sqrt_eq hS w]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hprod : 2 * (1 / 2 : ℝ) * rho = rho := by ring
  rw [hprod]
  refine ⟨fun h ↦ ⟨hhalf, (sq_nonneg _).trans h, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Lorentz second-order cone equivalence for the Markowitz portfolio variance constraint via
`ProperCone.rotatedSecondOrderEquiv`: `gaussianPortfolioVar S w ≤ rho` if and only if
`(((1 / 2 + rho) / √2), (((1 / 2 - rho) / √2), S^{1/2} w)) ∈ secondOrderCone`. -/
theorem gaussianVar_le_iff_mem_secondOrderCone {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (rho : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    gaussianPortfolioVar S w ≤ rho ↔
      WithLp.toLp 2 (((1 / 2 : ℝ) + rho) / √2,
        WithLp.toLp 2 (((1 / 2 : ℝ) - rho) / √2,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w)) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin N))) := by
  rw [gaussianVar_le_iff_mem_rotatedSecondOrderCone hS rho w,
    ← ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    ProperCone.rotatedSecondOrderEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]

/-- Feasibility in the Gaussian Markowitz model is equivalent to the quadratic variance bound
`gaussianPortfolioVar S (wSup + wDem) ≤ rho` together with `(wSup, wDem) ∈ Wset` whenever `S` is
positive semidefinite. -/
theorem isFeasibleMarkowitz_iff_gaussianPortfolioVar {N : ℕ}
    (μ : EuclideanSpace ℝ (Fin N)) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleMarkowitz μ S Wset rho wSup wDem ↔
      gaussianPortfolioVar S (wSup + wDem) ≤ rho ∧ (wSup, wDem) ∈ Wset := by
  rw [isFeasibleMarkowitz_iff, gaussianDelta_variance_eq μ (wSup + wDem) hS]

/-- Feasibility in the Gaussian Markowitz model is equivalent to membership in the rotated
second-order cone together with `(wSup, wDem) ∈ Wset` whenever `S` is positive semidefinite. -/
theorem isFeasibleMarkowitz_iff_mem_rotatedSecondOrderCone {N : ℕ}
    (μ : EuclideanSpace ℝ (Fin N)) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleMarkowitz μ S Wset rho wSup wDem ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), rho),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (wSup + wDem)) ∈
          ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin N)) ∧
        (wSup, wDem) ∈ Wset := by
  rw [isFeasibleMarkowitz_iff_gaussianPortfolioVar μ hS,
    gaussianVar_le_iff_mem_rotatedSecondOrderCone hS rho (wSup + wDem)]

/-- Feasibility in the Gaussian mean-Expected Shortfall model is equivalent to membership in the
Lorentz second-order cone together with `(wSup, wDem) ∈ Wset` whenever `S` is positive
semidefinite and `α ∈ (0, 1)`. -/
theorem isFeasibleGaussianES_iff_mem_secondOrderCone {N : ℕ}
    (μ : EuclideanSpace ℝ (Fin N)) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ)
    (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleGaussianES μ S Wset α rho wSup wDem ↔
      WithLp.toLp 2 ((rho + ⟪wSup + wDem, μ⟫) / gaussianESMultiplier α,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (wSup + wDem)) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin N)) ∧
        (wSup, wDem) ∈ Wset := by
  rw [isFeasibleGaussianES_iff, gaussianES_le_iff_mem_secondOrderCone μ hS hα rho (wSup + wDem)]

/-- Second-order cone affine embedding `w ↦ ((rho + ⟪w, μ⟫) / gaussianESMultiplier α, S^{1/2} w)`
preserving convex combinations. -/
private lemma socLift_convex_comb {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    (S : Matrix (Fin N) (Fin N) ℝ) (α rho : ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) {a b : ℝ} (hab : a + b = 1) :
    WithLp.toLp 2 ((rho + ⟪a • w₁ + b • w₂, μ⟫) / gaussianESMultiplier α,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (a • w₁ + b • w₂)) =
      a • WithLp.toLp 2 ((rho + ⟪w₁, μ⟫) / gaussianESMultiplier α,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w₁) +
        b • WithLp.toLp 2 ((rho + ⟪w₂, μ⟫) / gaussianESMultiplier α,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w₂) := by
  refine (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin N))).injective (Prod.ext ?_ ?_)
  · change (rho + ⟪a • w₁ + b • w₂, μ⟫) / gaussianESMultiplier α =
      a * ((rho + ⟪w₁, μ⟫) / gaussianESMultiplier α) +
        b * ((rho + ⟪w₂, μ⟫) / gaussianESMultiplier α)
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    have hrho : (a + b) * rho = rho := by rw [hab, one_mul]
    nth_rw 1 [← hrho]
    ring
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (a • w₁ + b • w₂) =
      a • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w₁ +
        b • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w₂
    rw [map_add, map_smul, map_smul]

/-- Gaussian Expected Shortfall sublevel set `{w | gaussianPortfolioES μ S α w ≤ rho}` is convex
whenever `S` is positive semidefinite and `α ∈ (0, 1)`. -/
theorem convex_gaussianESSet {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ) :
    Convex ℝ {w : EuclideanSpace ℝ (Fin N) | gaussianPortfolioES μ S α w ≤ rho} := by
  have hset : {w : EuclideanSpace ℝ (Fin N) | gaussianPortfolioES μ S α w ≤ rho} =
      {w | WithLp.toLp 2 ((rho + ⟪w, μ⟫) / gaussianESMultiplier α,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin N))} := by
    ext w
    simp only [Set.mem_ofPred_eq, ← gaussianDelta_expectedShortfall_eq μ w hS hα,
      gaussianES_le_iff_mem_secondOrderCone μ hS hα rho w]
  rw [hset]
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
  rw [socLift_convex_comb μ S α rho w₁ w₂ hab]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin N))).convex hw₁ hw₂ ha hb hab

/-- Feasible supply-demand volume set `{p | IsFeasibleMarkowitz μ S Wset rho p.1 p.2}` in the
Gaussian Markowitz self-scheduling model is convex whenever `S` is positive semidefinite and `Wset`
is convex. -/
theorem convex_markowitzFeasiblePairSet {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} (hW : Convex ℝ Wset)
    (rho : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      IsFeasibleMarkowitz μ S Wset rho p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isFeasibleMarkowitz_iff_gaussianPortfolioVar μ hS] at hp₁ hp₂ ⊢
  refine ⟨?_, hW hp₁.2 hp₂.2 ha hb hab⟩
  have hlin : (a • p₁ + b • p₂).1 + (a • p₁ + b • p₂).2 =
      a • (p₁.1 + p₁.2) + b • (p₂.1 + p₂.2) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    module
  rw [hlin]
  exact convex_markowitzSet hS rho hp₁.1 hp₂.1 ha hb hab

/-- Feasible supply-demand volume set `{p | IsFeasibleGaussianES μ S Wset α rho p.1 p.2}` in the
Gaussian mean-Expected Shortfall self-scheduling model is convex whenever `S` is positive
semidefinite, `α ∈ (0, 1)`, and `Wset` is convex. -/
theorem convex_gaussianESFeasiblePairSet {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {Wset : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} (hW : Convex ℝ Wset)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      IsFeasibleGaussianES μ S Wset α rho p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isFeasibleGaussianES_iff,
    gaussianDelta_expectedShortfall_eq _ _ hS hα] at hp₁ hp₂ ⊢
  refine ⟨?_, hW hp₁.2 hp₂.2 ha hb hab⟩
  have hlin : (a • p₁ + b • p₂).1 + (a • p₁ + b • p₂).2 =
      a • (p₁.1 + p₁.2) + b • (p₂.1 + p₂.2) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    module
  rw [hlin]
  exact convex_gaussianESSet μ hS hα rho hp₁.1 hp₂.1 ha hb hab

/-! ### Non-degenerate 2-node benchmark witness -/

/-- Closed-form Expected Shortfall evaluation on a correlated 2-node portfolio (`N = 2`) with
covariance matrix `!![2, 1; 1, 2]` and median tail level `α = 1 / 2`. -/
theorem gaussianPortfolioES_fin2_half (μ w : EuclideanSpace ℝ (Fin 2)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    S.PosSemidef ∧
      ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
          (1 - (1 / 2 : ℝ)) (fun Δ ↦ -⟪w, Δ⟫) =
        -⟪w, μ⟫ + (2 / √(2 * π)) * √⟪w, S.toEuclideanLin w⟫ := by
  intro S
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S], fun x ↦ ?_⟩
    simp only [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hS, ?_⟩
  rw [gaussianDelta_expectedShortfall_eq μ w hS hhalf, gaussianPortfolioES_apply]
  have hmult : gaussianESMultiplier (1 / 2 : ℝ) = 2 / √(2 * π) := by
    rw [gaussianESMultiplier_apply, TauCeti.Probability.quantile_gaussianReal_zero_one hhalf]
    have hzero : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hzero, Real.erfInv_zero, mul_zero, TauCeti.Probability.gaussianPDFReal_zero_one 0]
    norm_num
    ring
  rw [hmult]

/-! ### Bridges to `GeneralSO`, `IsFeasibleReturnESSO`, `IsFeasibleVModel`, and `VolumeBounds` -/

/-- Euclidean nodal volume constraint set induced by single-segment `VolumeBounds 1 N`. -/
def euclideanVolumeSet {N : ℕ} (V : VolumeBounds 1 N) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  {w | (fun _ : Fin 1 ↦ w.1.ofLp, fun _ : Fin 1 ↦ w.2.ofLp) ∈ feasibleVolumeSet V}

@[simp, grind =]
theorem mem_euclideanVolumeSet_iff {N : ℕ} (V : VolumeBounds 1 N)
    (w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    w ∈ euclideanVolumeSet V ↔
      (fun _ : Fin 1 ↦ w.1.ofLp, fun _ : Fin 1 ↦ w.2.ofLp) ∈ feasibleVolumeSet V :=
  by rfl

/-- Convexity of `euclideanVolumeSet V` inherited from `convex_feasibleVolumeSet V`. -/
theorem convex_euclideanVolumeSet {N : ℕ} (V : VolumeBounds 1 N) :
    Convex ℝ (euclideanVolumeSet V) := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ h₁ ⟨wSup₂, wDem₂⟩ h₂ a b ha hb hab
  rw [mem_euclideanVolumeSet_iff] at h₁ h₂ ⊢
  have hComb := convex_feasibleVolumeSet V h₁ h₂ ha hb hab
  have hEq :
      (fun _ : Fin 1 ↦ (a • (wSup₁, wDem₁) + b • (wSup₂, wDem₂)).1.ofLp,
        fun _ : Fin 1 ↦ (a • (wSup₁, wDem₁) + b • (wSup₂, wDem₂)).2.ofLp) =
      a • (fun _ : Fin 1 ↦ (wSup₁, wDem₁).1.ofLp,
            fun _ : Fin 1 ↦ (wSup₁, wDem₁).2.ofLp) +
        b • (fun _ : Fin 1 ↦ (wSup₂, wDem₂).1.ofLp,
            fun _ : Fin 1 ↦ (wSup₂, wDem₂).2.ofLp) := by
    ext s n <;> simp
  rw [hEq]
  exact hComb

/-- Lift a nodal volume constraint set `Wset ⊆ (Fin N → ℝ) × (Fin N → ℝ)` to
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)`. -/
def toEuclideanVolumeSet {N : ℕ} (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  {w | (w.1.ofLp, w.2.ofLp) ∈ Wset}

@[simp, grind =]
theorem mem_toEuclideanVolumeSet_iff {N : ℕ} (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    w ∈ toEuclideanVolumeSet Wset ↔ (w.1.ofLp, w.2.ofLp) ∈ Wset :=
  Iff.rfl

/-- Single-segment `ConvergenceBid 1 N` built from Euclidean nodal volumes `(wSup, wDem)` and
clearing prices `(pSup, pDem)`. -/
def gaussianClearingBid {N : ℕ} (wSup wDem : EuclideanSpace ℝ (Fin N))
    (pSup pDem : Fin 1 → Fin N → ℝ) : ConvergenceBid 1 N where
  supplyVol _ n := wSup.ofLp n
  supplyPrice := pSup
  demandVol _ n := wDem.ofLp n
  demandPrice := pDem

@[simp, grind =]
theorem gaussianClearingBid_supplyVol {N : ℕ} (wSup wDem : EuclideanSpace ℝ (Fin N))
    (pSup pDem : Fin 1 → Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (gaussianClearingBid wSup wDem pSup pDem).supplyVol s n = wSup.ofLp n := by rfl

@[simp, grind =]
theorem gaussianClearingBid_supplyPrice {N : ℕ} (wSup wDem : EuclideanSpace ℝ (Fin N))
    (pSup pDem : Fin 1 → Fin N → ℝ) :
    (gaussianClearingBid wSup wDem pSup pDem).supplyPrice = pSup := by rfl

@[simp, grind =]
theorem gaussianClearingBid_demandVol {N : ℕ} (wSup wDem : EuclideanSpace ℝ (Fin N))
    (pSup pDem : Fin 1 → Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (gaussianClearingBid wSup wDem pSup pDem).demandVol s n = wDem.ofLp n := by rfl

@[simp, grind =]
theorem gaussianClearingBid_demandPrice {N : ℕ} (wSup wDem : EuclideanSpace ℝ (Fin N))
    (pSup pDem : Fin 1 → Fin N → ℝ) :
    (gaussianClearingBid wSup wDem pSup pDem).demandPrice = pDem := by rfl

/-- Instantiation of `returnGeneralSO` representing the Markowitz mean-variance self-scheduling
formulation (Eq. (11), `main.tex:412-417`). -/
noncomputable def returnMarkowitzGeneralSO {N : ℕ} (P : Measure (PricePairSpace N))
    (rho : ℝ) (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) :
    GeneralSO 1 N :=
  returnGeneralSO P
    (fun Q X ↦ ∫ ω, X ω ∂Q)
    (fun Q X ↦ ProbabilityTheory.variance X Q - rho)
    Wset Pset

private lemma vModelRevenue_ofLp_eq_inner {N : ℕ} (wSup wDem delta : EuclideanSpace ℝ (Fin N)) :
    vModelRevenue wSup.ofLp wDem.ofLp delta = ⟪wSup + wDem, delta⟫ := by
  rw [vModelRevenue_eq_inner]
  congr 1

/-- Under `P`-a.e. clearing prices `(pSup, pDem) ∈ Pset`, feasibility of `gaussianClearingBid` in
`returnMarkowitzGeneralSO` coincides with feasibility in the marginal V-model `IsFeasibleVModel`. -/
theorem isFeasibleReturnMarkowitz_iff_isFeasibleVModel {N : ℕ}
    (P : Measure (PricePairSpace N)) (rho : ℝ)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin 1 → Fin N → ℝ) (hP : (pSup, pDem) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSup 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDem 0 n)
    (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleGeneralSO (returnMarkowitzGeneralSO P rho (singleSegVolLift Wset) Pset)
        (gaussianClearingBid wSup wDem pSup pDem) ↔
      IsFeasibleVModel (P.map Prod.fst)
        (fun Q X ↦ ProbabilityTheory.variance X Q - rho) Wset wSup.ofLp wDem.ofLp := by
  rw [returnMarkowitzGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff,
    isFeasibleVModel_iff, mem_singleSegVolLift_iff]
  have hVar := vModel_variance_eq_marginal P (gaussianClearingBid wSup wDem pSup pDem)
    (fun s n ↦ by fin_cases s; exact hSup n) (fun s n ↦ by fin_cases s; exact hDem n)
  simp only [gaussianClearingBid_supplyVol, gaussianClearingBid_demandVol, Fin.sum_univ_one]
    at hVar
  have hVol : ((fun _ : Fin 1 ↦ wSup.ofLp) 0, (fun _ : Fin 1 ↦ wDem.ofLp) 0) ∈ Wset ↔
      (wSup.ofLp, wDem.ofLp) ∈ Wset := Iff.rfl
  rw [hVar]
  exact ⟨fun ⟨hV, hW, _⟩ ↦ ⟨hV, hVol.mp hW⟩, fun ⟨hV, hW⟩ ↦ ⟨hV, hVol.mpr hW, hP⟩⟩

/-- When `P.map Prod.fst = multivariateGaussian μ S` with `S.PosSemidef` and `(pSup, pDem) ∈ Pset`
clears `P`-a.e., feasibility of `gaussianClearingBid` in `returnMarkowitzGeneralSO` over
`feasibleVolumeSet V` is equivalent to `IsFeasibleMarkowitz` and hence membership in
`ProperCone.rotatedSecondOrderCone`. -/
theorem isFeasibleReturnMarkowitz_iff_mem_rotatedSecondOrderCone {N : ℕ}
    (P : Measure (PricePairSpace N)) (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hMarg : P.map Prod.fst = ProbabilityTheory.multivariateGaussian μ S)
    (V : VolumeBounds 1 N) (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin 1 → Fin N → ℝ) (hP : (pSup, pDem) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSup 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDem 0 n)
    (rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleGeneralSO (returnMarkowitzGeneralSO P rho (feasibleVolumeSet V) Pset)
        (gaussianClearingBid wSup wDem pSup pDem) ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), rho),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (wSup + wDem)) ∈
          ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin N)) ∧
        (wSup, wDem) ∈ euclideanVolumeSet V := by
  have hVar := vModel_variance_eq_marginal P (gaussianClearingBid wSup wDem pSup pDem)
    (fun s n ↦ by fin_cases s; exact hSup n) (fun s n ↦ by fin_cases s; exact hDem n)
  simp only [gaussianClearingBid_supplyVol, gaussianClearingBid_demandVol, Fin.sum_univ_one]
    at hVar
  have hRev : vModelRevenue wSup.ofLp wDem.ofLp = fun Δ ↦ ⟪wSup + wDem, Δ⟫ :=
    funext (vModelRevenue_ofLp_eq_inner wSup wDem)
  rw [hRev, hMarg] at hVar
  rw [returnMarkowitzGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff, sub_nonpos, hVar,
    ← isFeasibleMarkowitz_iff_mem_rotatedSecondOrderCone μ hS (euclideanVolumeSet V) rho wSup wDem,
    isFeasibleMarkowitz_iff, mem_euclideanVolumeSet_iff]
  exact ⟨fun ⟨hV, hW, _⟩ ↦ ⟨hV, hW⟩, fun ⟨hV, hW⟩ ↦ ⟨hV, hW, hP⟩⟩

/-- Feasibility in the Gaussian marginal V-model (`IsFeasibleVModelESSO`) matches
`IsFeasibleGaussianES` on `toEuclideanVolumeSet Wset`. -/
theorem isFeasibleVModelESSO_iff_isFeasibleGaussianES {N : ℕ}
    (μ : EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleVModelESSO (ProbabilityTheory.multivariateGaussian μ S) α rho Wset
        wSup.ofLp wDem.ofLp ↔
      IsFeasibleGaussianES μ S (toEuclideanVolumeSet Wset) α rho wSup wDem := by
  have hRev : (fun Δ ↦ -vModelRevenue wSup.ofLp wDem.ofLp Δ) = fun Δ ↦ -⟪wSup + wDem, Δ⟫ :=
    funext fun Δ ↦ congrArg Neg.neg (vModelRevenue_ofLp_eq_inner wSup wDem Δ)
  rw [isFeasibleVModelESSO_iff, isFeasibleGaussianES_iff, hRev, mem_toEuclideanVolumeSet_iff]

/-- When `P.map Prod.fst = multivariateGaussian μ S` and `(pSup, pDem) ∈ Pset` clears `P`-a.e.,
feasibility of `gaussianClearingBid` in `IsFeasibleReturnESSO` over `feasibleVolumeSet V` coincides
with `IsFeasibleGaussianES` over `euclideanVolumeSet V`. -/
theorem isFeasibleReturnESSO_iff_isFeasibleGaussianES {N : ℕ}
    (P : Measure (PricePairSpace N)) (μ : EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hMarg : P.map Prod.fst = ProbabilityTheory.multivariateGaussian μ S)
    (V : VolumeBounds 1 N) (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin 1 → Fin N → ℝ) (hP : (pSup, pDem) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSup 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDem 0 n)
    (α rho : ℝ) (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleReturnESSO P α rho (feasibleVolumeSet V) Pset
        (gaussianClearingBid wSup wDem pSup pDem) ↔
      IsFeasibleGaussianES μ S (euclideanVolumeSet V) α rho wSup wDem := by
  have hES := vModel_expectedShortfall_eq_marginal P α (gaussianClearingBid wSup wDem pSup pDem)
    (fun s n ↦ by fin_cases s; exact hSup n) (fun s n ↦ by fin_cases s; exact hDem n)
  simp only [gaussianClearingBid_supplyVol, gaussianClearingBid_demandVol, Fin.sum_univ_one]
    at hES
  have hRev : (fun Δ ↦ -vModelRevenue wSup.ofLp wDem.ofLp Δ) = fun Δ ↦ -⟪wSup + wDem, Δ⟫ :=
    funext fun Δ ↦ congrArg Neg.neg (vModelRevenue_ofLp_eq_inner wSup wDem Δ)
  rw [hRev, hMarg] at hES
  rw [isFeasibleReturnESSO_iff, isFeasibleGaussianES_iff, hES, mem_euclideanVolumeSet_iff]
  exact ⟨fun ⟨hR, hW, _⟩ ↦ ⟨hR, hW⟩, fun ⟨hR, hW⟩ ↦ ⟨hR, hW, hP⟩⟩

/-- When `P.map Prod.fst = multivariateGaussian μ S` with `S.PosSemidef`, `α ∈ (0, 1)`, and
`(pSup, pDem) ∈ Pset` clears `P`-a.e., feasibility of `gaussianClearingBid` in
`IsFeasibleReturnESSO` over `feasibleVolumeSet V` is equivalent to membership in the Lorentz
second-order cone `ProperCone.secondOrderCone`. -/
theorem isFeasibleReturnESSO_iff_mem_secondOrderCone {N : ℕ}
    (P : Measure (PricePairSpace N)) (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hMarg : P.map Prod.fst = ProbabilityTheory.multivariateGaussian μ S)
    (V : VolumeBounds 1 N) (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin 1 → Fin N → ℝ) (hP : (pSup, pDem) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSup 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDem 0 n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ)
    (wSup wDem : EuclideanSpace ℝ (Fin N)) :
    IsFeasibleReturnESSO P α rho (feasibleVolumeSet V) Pset
        (gaussianClearingBid wSup wDem pSup pDem) ↔
      WithLp.toLp 2 ((rho + ⟪wSup + wDem, μ⟫) / gaussianESMultiplier α,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (wSup + wDem)) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin N)) ∧
        (wSup, wDem) ∈ euclideanVolumeSet V := by
  rw [isFeasibleReturnESSO_iff_isFeasibleGaussianES P μ S hMarg V Pset pSup pDem hP hSup hDem α rho
      wSup wDem,
    isFeasibleGaussianES_iff_mem_secondOrderCone μ hS (euclideanVolumeSet V) hα rho wSup wDem]

/-- Joint non-vacuity benchmark on `N = 2` connecting `ConvergenceBid 1 2`, `VolumeBounds 1 2`,
`PriceBounds 1 2`, `IsFeasibleReturnESSO`, `returnMarkowitzGeneralSO`, and `IsFeasibleVModel` under
`P_joint = (multivariateGaussian μ S).prod (Measure.dirac !₂[20, 20])`: expected revenue equals `1`,
variance equals `2`, and Expected Shortfall at `α = 1 / 2` is strictly below `1`. -/
theorem exists_feasible_gaussianReturnESSO_and_markowitz_fin2 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let μ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let P_joint : Measure (PricePairSpace 2) :=
      (ProbabilityTheory.multivariateGaussian μ S).prod (Measure.dirac !₂[20, 20])
    let V : VolumeBounds 1 2 :=
      { supplyMin := fun _ _ ↦ 0, supplyMax := fun _ _ ↦ 2
        demandMin := fun _ _ ↦ -2, demandMax := fun _ _ ↦ 0
        totalVolCap := 4, netVolMin := -2, netVolMax := 2 }
    let Pbounds : PriceBounds 1 2 :=
      { supplyMin := fun _ _ ↦ 0, supplyMax := fun _ _ ↦ 30
        demandMin := fun _ _ ↦ 10, demandMax := fun _ _ ↦ 50
        supplyMinGap := fun _ ↦ 0, demandMinGap := fun _ ↦ 0 }
    let wSup : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let wDem : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let b := gaussianClearingBid wSup wDem (fun _ _ ↦ 10) (fun _ _ ↦ 30)
    S.PosSemidef ∧
      P_joint.map Prod.fst = ProbabilityTheory.multivariateGaussian μ S ∧
      returnESSOExpectedRev P_joint b = 1 ∧
      ProbabilityTheory.variance (bidClearedRevenue b) P_joint = 2 ∧
      IsFeasibleReturnESSO P_joint (1 / 2) 1 (feasibleVolumeSet V) (orderedPriceSet Pbounds) b ∧
      IsFeasibleGeneralSO
        (returnMarkowitzGeneralSO P_joint 2 (feasibleVolumeSet V) (orderedPriceSet Pbounds)) b ∧
      IsFeasibleVModel (P_joint.map Prod.fst)
        (fun Q X ↦ ProbabilityTheory.variance X Q - 2)
        {w | (fun _ : Fin 1 ↦ w.1, fun _ : Fin 1 ↦ w.2) ∈ feasibleVolumeSet V}
        wSup.ofLp wDem.ofLp := by
  intro S μ P_joint V Pbounds wSup wDem b
  obtain ⟨hS, hES⟩ := gaussianPortfolioES_fin2_half μ (wSup + wDem)
  have hMarg : P_joint.map Prod.fst = ProbabilityTheory.multivariateGaussian μ S := by
    dsimp only [P_joint]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hAeLam : ∀ n : Fin 2, ∀ᵐ ω ∂P_joint, (10 : ℝ) ≤ ω.2.ofLp n ∧ ω.2.ofLp n ≤ 30 := by
    intro n
    rw [ae_iff]
    have hSub : {ω : PricePairSpace 2 | ¬ ((10 : ℝ) ≤ ω.2.ofLp n ∧ ω.2.ofLp n ≤ 30)} ⊆
        (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
          {lam : EuclideanSpace ℝ (Fin 2) | ¬ ((10 : ℝ) ≤ lam.ofLp n ∧ lam.ofLp n ≤ 30)} :=
      fun ω hω ↦ ⟨Set.mem_univ _, hω⟩
    refine measure_mono_null hSub ?_
    dsimp only [P_joint]
    rw [Measure.prod_prod]
    have hMeas : MeasurableSet {lam : EuclideanSpace ℝ (Fin 2) |
        ¬ ((10 : ℝ) ≤ lam.ofLp n ∧ lam.ofLp n ≤ 30)} :=
      ((measurableSet_le measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) n).measurable).inter
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) n).measurable
          measurable_const)).compl
    have hDirac0 : Measure.dirac (!₂[20, 20] : EuclideanSpace ℝ (Fin 2))
        {lam : EuclideanSpace ℝ (Fin 2) | ¬ ((10 : ℝ) ≤ lam.ofLp n ∧ lam.ofLp n ≤ 30)} = 0 := by
      rw [Measure.dirac_apply' _ hMeas]
      fin_cases n <;> simp <;> norm_num
    rw [hDirac0, mul_zero]
  have hSupAE : ∀ s : Fin 1, ∀ n : Fin 2, ∀ᵐ ω ∂P_joint, b.supplyPrice s n ≤ ω.2.ofLp n :=
    fun s n ↦ by fin_cases s; exact (hAeLam n).mono fun ω h ↦ h.1
  have hDemAE : ∀ s : Fin 1, ∀ n : Fin 2, ∀ᵐ ω ∂P_joint, ω.2.ofLp n ≤ b.demandPrice s n :=
    fun s n ↦ by fin_cases s; exact (hAeLam n).mono fun ω h ↦ h.2
  have hPset : (b.supplyPrice, b.demandPrice) ∈ orderedPriceSet Pbounds := by
    rw [mem_orderedPriceSet_iff]
    refine ⟨fun s n ↦ ?_, fun s n ↦ ?_, fun s h _ ↦ ?_, fun s h _ ↦ ?_⟩
    · dsimp [b, Pbounds]; norm_num
    · dsimp [b, Pbounds]; norm_num
    · fin_cases s; dsimp at h; omega
    · fin_cases s; dsimp at h; omega
  have hVset : (wSup, wDem) ∈ euclideanVolumeSet V := by
    rw [mem_euclideanVolumeSet_iff, mem_feasibleVolumeSet_iff]
    refine ⟨fun _ n ↦ ?_, fun _ n ↦ ?_, fun _ n ↦ ?_, fun _ n ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases n <;> simp [wSup]
    · fin_cases n <;> simp [wDem]
    · fin_cases n <;> simp [wSup, V]
    · fin_cases n <;> simp [wDem, V]
    · simp [wSup, wDem, V]; norm_num
    · simp [wSup, wDem, V]
    · simp [wSup, wDem, V]
  have hMeanVal : ⟪wSup + wDem, μ⟫ = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, wSup, wDem, μ]
    norm_num
  have hVarVal : ⟪wSup + wDem, S.toEuclideanLin (wSup + wDem)⟫ = 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply, S, wSup, wDem]
    norm_num
  have hExpRev : returnESSOExpectedRev P_joint b = 1 := by
    have hExp := vModel_expectedRevenue_eq_marginal P_joint b hSupAE hDemAE
    simp only [b, gaussianClearingBid_supplyVol, gaussianClearingBid_demandVol,
      Fin.sum_univ_one] at hExp
    have hRev : vModelRevenue wSup.ofLp wDem.ofLp = fun Δ ↦ ⟪wSup + wDem, Δ⟫ :=
      funext (vModelRevenue_ofLp_eq_inner wSup wDem)
    rw [returnESSOExpectedRev_apply, hExp, hRev, hMarg,
      gaussianDelta_expectedRevenue_eq μ (wSup + wDem) S, gaussianPortfolioMean_apply, hMeanVal]
  have hVarEq : ProbabilityTheory.variance (bidClearedRevenue b) P_joint = 2 := by
    have hVar := vModel_variance_eq_marginal P_joint b hSupAE hDemAE
    simp only [b, gaussianClearingBid_supplyVol, gaussianClearingBid_demandVol,
      Fin.sum_univ_one] at hVar
    have hRev : vModelRevenue wSup.ofLp wDem.ofLp = fun Δ ↦ ⟪wSup + wDem, Δ⟫ :=
      funext (vModelRevenue_ofLp_eq_inner wSup wDem)
    rw [hVar, hRev, hMarg, gaussianDelta_variance_eq μ (wSup + wDem) hS,
      gaussianPortfolioVar_apply, hVarVal]
  have hESBound : ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
      (1 - (1 / 2 : ℝ)) (fun Δ ↦ -⟪wSup + wDem, Δ⟫) ≤ 1 := by
    rw [hES, hMeanVal, hVarVal]
    have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
    have hSqrtPi : 1 < √π := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
    have hQuot : (2 / √(2 * π)) * √2 = 2 / √π := by
      rw [h2pi]
      have hs2 : √2 ≠ 0 := by positivity
      field_simp [hs2]
    rw [hQuot]
    have hDiv : 2 / √π < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hFeasESSO :
      IsFeasibleReturnESSO P_joint (1 / 2) 1 (feasibleVolumeSet V) (orderedPriceSet Pbounds) b := by
    refine (isFeasibleReturnESSO_iff_isFeasibleGaussianES P_joint μ S hMarg V
      (orderedPriceSet Pbounds) _ _ hPset (fun n ↦ hSupAE 0 n) (fun n ↦ hDemAE 0 n)
      (1 / 2) 1 wSup wDem).mpr ⟨hESBound, hVset⟩
  have hFeasMarkowitz : IsFeasibleGeneralSO
      (returnMarkowitzGeneralSO P_joint 2 (feasibleVolumeSet V) (orderedPriceSet Pbounds)) b := by
    rw [returnMarkowitzGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff, sub_nonpos, hVarEq]
    exact ⟨le_rfl, hVset, hPset⟩
  have hFeasV : IsFeasibleVModel (P_joint.map Prod.fst)
      (fun Q X ↦ ProbabilityTheory.variance X Q - 2)
      {w | (fun _ : Fin 1 ↦ w.1, fun _ : Fin 1 ↦ w.2) ∈ feasibleVolumeSet V}
      wSup.ofLp wDem.ofLp := by
    rw [isFeasibleVModel_iff, hMarg, sub_nonpos]
    have hRev : vModelRevenue wSup.ofLp wDem.ofLp = fun Δ ↦ ⟪wSup + wDem, Δ⟫ :=
      funext (vModelRevenue_ofLp_eq_inner wSup wDem)
    rw [hRev, gaussianDelta_variance_eq μ (wSup + wDem) hS, gaussianPortfolioVar_apply, hVarVal]
    exact ⟨le_rfl, hVset⟩
  exact ⟨hS, hMarg, hExpRev, hVarEq, hFeasESSO, hFeasMarkowitz, hFeasV⟩

/-- Source proportionality check (`main.tex:439`): whenever `⟪w, μ⟫ ≠ 0`, Gaussian Expected
Shortfall is strictly shifted by `-⟪w, μ⟫` rather than proportional to
`√⟪w, S.toEuclideanLin w⟫`. -/
theorem gaussianDelta_expectedShortfall_ne_proportional {N : ℕ} (μ w : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hMean : ⟪w, μ⟫ ≠ 0) :
    ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
        (1 - α) (fun Δ ↦ -⟪w, Δ⟫) ≠
      gaussianESMultiplier α * √⟪w, S.toEuclideanLin w⟫ := by
  rw [gaussianDelta_expectedShortfall_eq μ w hS hα, gaussianPortfolioES_apply]
  intro hEq
  apply hMean
  linarith

/-- Concrete 2-node counterexample (`μ = !₂[2, 1]`, `w = !₂[1, -1]`, `α = 1 / 2`) showing
Gaussian Expected Shortfall equals `-1 + (2 / √(2 * π)) * √2 < (2 / √(2 * π)) * √2`. -/
theorem gaussianPortfolioES_fin2_not_proportional :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let μ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.multivariateGaussian μ S)
        (1 - (1 / 2 : ℝ)) (fun Δ ↦ -⟪w, Δ⟫) <
      gaussianESMultiplier (1 / 2) * √⟪w, S.toEuclideanLin w⟫ := by
  intro S μ w
  obtain ⟨hS, hES⟩ := gaussianPortfolioES_fin2_half μ w
  have hMean : ⟪w, μ⟫ = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, w, μ]
    norm_num
  have hMult : gaussianESMultiplier (1 / 2 : ℝ) = 2 / √(2 * π) := by
    rw [gaussianESMultiplier_apply,
      TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
    have hzero : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hzero, Real.erfInv_zero, mul_zero, TauCeti.Probability.gaussianPDFReal_zero_one 0]
    norm_num
    ring
  rw [hES, hMean, hMult]
  linarith

end Papers.arxiv_2210_06543

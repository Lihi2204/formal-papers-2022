module

/- Source paper attribution (adapted work):
   Adapted from: Sen Xue and Chuanhou Gao,
   "Use statistical analysis to approximate integrated order batching problem",
   arXiv:2206.11464 (2022-06-22), https://arxiv.org/abs/2206.11464.
   Copyright (c) 2022 Sen Xue and Chuanhou Gao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Dimension
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.LowDimension
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Constructions.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Correlation-based Approximation Framework for Order Batching

This module formalizes Section 3.2 (*Correlation-based approximation framework*) of Sen Xue and
Chuanhou Gao, *Use statistical analysis to approximate integrated order batching problem*,
`arXiv:2206.11464` (2022-06-22).

It covers four components:
1. The Max-Correlation-Reformulation problem (MCRP) primitives: polytope dimension, Pearson
   correlation coefficient (with Cauchy--Schwarz bound `|pearsonCorr X Y μ| ≤ 1`), the MCRP
   objective, and MCRP feasibility.
2. Bivariate Gaussian conditional law and conditional expectation for jointly normal variables.
3. Bivariate Gaussian conditional upper quantile bounds (`1 - α` level).
4. Empirical joint and marginal cumulative distribution functions and almost-sure strong
   consistency of the empirical conditional ratio via Etemadi's strong law of large numbers.

## Main declarations

* `Papers.arxiv_2206_11464.polytopeDim`: affine dimension of the convex hull of a set.
* `Papers.arxiv_2206_11464.pearsonCorr`,
  `Papers.arxiv_2206_11464.abs_pearsonCorr_le_one`: Pearson correlation and its
  Cauchy--Schwarz bound `|ρ| ≤ 1`.
* `Papers.arxiv_2206_11464.mcrpObj`, `Papers.arxiv_2206_11464.IsMCRPFeasible`,
  `Papers.arxiv_2206_11464.isMCRPFeasible_def`,
  `Papers.arxiv_2206_11464.isMCRPFeasible_iff`: the MCRP objective and feasibility.
* `Papers.arxiv_2206_11464.bivarGaussianCov`,
  `Papers.arxiv_2206_11464.posSemidef_bivarGaussianCov`,
  `Papers.arxiv_2206_11464.posDef_bivarGaussianCov`: bivariate Gaussian covariance matrix and
  positivity.
* `Papers.arxiv_2206_11464.bivarPair`, `Papers.arxiv_2206_11464.bivarMeanVec`,
  `Papers.arxiv_2206_11464.bivarCondMean`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian`,
  `Papers.arxiv_2206_11464.integral_bivarCondGaussian_eq`,
  `Papers.arxiv_2206_11464.integral_condDistrib_bivarGaussian`,
  `Papers.arxiv_2206_11464.condExp_bivarGaussian`: bivariate Gaussian conditional distribution
  and mean.
* `Papers.arxiv_2206_11464.stdNormalCDF`, `Papers.arxiv_2206_11464.stdNormalCDF_def`,
  `Papers.arxiv_2206_11464.stdNormalQuantile`,
  `Papers.arxiv_2206_11464.stdNormalQuantile_def`,
  `Papers.arxiv_2206_11464.stdNormalCDF_eq_integral`,
  `Papers.arxiv_2206_11464.bivarCondStd`, `Papers.arxiv_2206_11464.bivarUpperBound`,
  `Papers.arxiv_2206_11464.condGaussian_real_Iio_bivarUpperBound`,
  `Papers.arxiv_2206_11464.condGaussian_real_Iio_eq_iff`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile_iff`: conditional upper
  quantile bounds and uniqueness characterizations.
* `Papers.arxiv_2206_11464.empJointCDF`, `Papers.arxiv_2206_11464.empMarginalCDF`,
  `Papers.arxiv_2206_11464.empMarginalCDF_eq_empiricalCDF`,
  `Papers.arxiv_2206_11464.empJointCDF_div_empMarginalCDF_eq`,
  `Papers.arxiv_2206_11464.cond_real_le_eq_div`,
  `Papers.arxiv_2206_11464.tendsto_empJointCDF_div_empMarginalCDF_ae`: empirical CDFs and
  strong consistency of the conditional empirical CDF ratio.

## Source correspondence

* Eqs. (24)–(26) (lines 343–356):
  `Papers.arxiv_2206_11464.mcrpObj`, `Papers.arxiv_2206_11464.polytopeDim`,
  `Papers.arxiv_2206_11464.pearsonCorr`, `Papers.arxiv_2206_11464.IsMCRPFeasible`.
* Eq. (27) and Proposition 2 (lines 362–375):
  `Papers.arxiv_2206_11464.bivarGaussianCov`, `Papers.arxiv_2206_11464.bivarCondMean`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian`,
  `Papers.arxiv_2206_11464.integral_condDistrib_bivarGaussian`,
  `Papers.arxiv_2206_11464.condExp_bivarGaussian`.
* Repaired Proposition 3 (lines 381–427):
  `Papers.arxiv_2206_11464.stdNormalCDF`, `Papers.arxiv_2206_11464.stdNormalQuantile`,
  `Papers.arxiv_2206_11464.bivarCondStd`, `Papers.arxiv_2206_11464.bivarUpperBound`,
  `Papers.arxiv_2206_11464.condGaussian_real_Iio_bivarUpperBound`,
  `Papers.arxiv_2206_11464.condGaussian_real_Iio_eq_iff`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile`,
  `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile_iff`.
* Repaired Proposition 4 (lines 431–439):
  `Papers.arxiv_2206_11464.empJointCDF`, `Papers.arxiv_2206_11464.empMarginalCDF`,
  `Papers.arxiv_2206_11464.empMarginalCDF_eq_empiricalCDF`,
  `Papers.arxiv_2206_11464.empJointCDF_div_empMarginalCDF_eq`,
  `Papers.arxiv_2206_11464.cond_real_le_eq_div`,
  `Papers.arxiv_2206_11464.tendsto_empJointCDF_div_empMarginalCDF_ae`.

## Formalization notes

* In Proposition 3 (lines 381–427): line 386 prints `e^{-t / 2}` in the integrand of `\Phi` rather
  than `e^{-t^2 / 2}`; line 390 prints `\sigma_{X|Y} = (1 - \rho^2) \sigma_X^2` (the conditional
  variance rather than the conditional standard deviation `\sqrt{1 - \rho^2} \sigma_X`); line 403
  prints `\sqrt{1 - \rho}` instead of `\sqrt{1 - \rho^2}` in the joint density; and line 412
  swaps `\sigma_X` and `\sigma_Y` in the conditional mean. The declarations
  `stdNormalCDF_eq_integral`, `bivarCondStd`, and `bivarCondMean` state the standard formulas.
* In Proposition 4 (lines 431–439): the source equates the population conditional probability
  `P(X^{\pi_0} \le z \mid Y^\pi \le Y_0)` with the finite-sample empirical ratio
  `\widehat{F}_n(z, Y_0) / \widehat{F}_n(Y_0)`, which holds almost surely in the limit
  `n \to \infty` (`tendsto_empJointCDF_div_empMarginalCDF_ae`) rather than for fixed finite `n`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Function NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2206_11464

/-! ### 1. MCRP Framework -/

/-- The affine dimension of the convex hull of a set `P` in a real vector space. -/
def polytopeDim {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ (convexHull ℝ P)).direction

/-- Unfolding identity for `polytopeDim`. -/
theorem polytopeDim_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    polytopeDim P = Module.finrank ℝ (affineSpan ℝ (convexHull ℝ P)).direction :=
  rfl

/-- Taking the convex hull does not change `polytopeDim`. -/
@[simp]
theorem polytopeDim_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    polytopeDim (convexHull ℝ P) = polytopeDim P := by
  rw [polytopeDim_def, polytopeDim_def, (convex_convexHull ℝ P).convexHull_eq]

/-- In a finite-dimensional real vector space, `polytopeDim` is monotone under set inclusion. -/
@[gcongr]
theorem polytopeDim_mono {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (hPQ : P ⊆ Q) :
    polytopeDim P ≤ polytopeDim Q :=
  Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ (convexHull_mono hPQ)))

/-- In a finite-dimensional real vector space, `polytopeDim` is bounded by the ambient dimension. -/
theorem polytopeDim_le_finrank {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) :
    polytopeDim P ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

/-- Linear maps do not increase `polytopeDim` of subsets of finite-dimensional spaces. -/
theorem polytopeDim_image_linearMap_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (P : Set E) :
    polytopeDim (f '' P) ≤ polytopeDim P := by
  rw [polytopeDim_def, polytopeDim_def, affineSpan_convexHull, affineSpan_convexHull]
  change Module.finrank ℝ (affineSpan ℝ (f.toAffineMap '' P)).direction ≤
    Module.finrank ℝ (affineSpan ℝ P).direction
  rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
  exact Submodule.finrank_map_le f _

/-- The empty set has `polytopeDim` zero. -/
@[simp]
theorem polytopeDim_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    polytopeDim (∅ : Set E) = 0 := by
  rw [polytopeDim_def, convexHull_empty, direction_affineSpan, vectorSpan_empty, finrank_bot]

/-- A singleton set has `polytopeDim` zero. -/
@[simp]
theorem polytopeDim_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    polytopeDim ({x} : Set E) = 0 := by
  rw [polytopeDim_def, convexHull_singleton, direction_affineSpan, vectorSpan_singleton,
    finrank_bot]

/-- The Pearson correlation coefficient of two real random variables `X` and `Y` under `μ`. -/
abbrev pearsonCorr {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.pearsonCorr X Y μ

/-- Unfolding identity for `pearsonCorr`. -/
theorem pearsonCorr_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ]) :=
  ProbabilityTheory.pearsonCorr_def X Y μ

/-- Pearson correlation is symmetric in its two random variables. -/
theorem pearsonCorr_comm {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = pearsonCorr Y X μ :=
  ProbabilityTheory.pearsonCorr_comm X Y μ

/-- Cauchy--Schwarz bound: the Pearson correlation of two square-integrable random variables has
absolute value at most `1`. -/
theorem abs_pearsonCorr_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |pearsonCorr X Y μ| ≤ 1 :=
  ProbabilityTheory.abs_pearsonCorr_le_one hX hY

/-- The objective value `corr - ε * log β` of the Max-Correlation-Reformulation problem. -/
def mcrpObj (β ε corr : ℝ) : ℝ := corr - ε * Real.log β

/-- Unfolding identity for `mcrpObj`. -/
theorem mcrpObj_def (β ε corr : ℝ) : mcrpObj β ε corr = corr - ε * Real.log β :=
  rfl

/-- Feasibility of a reformulated polytope `P_Y` with projection `projY` to `M` at compression
ratio `β ∈ (0, 1)` relative to `P_X`. -/
def IsMCRPFeasible {E₁ E₂ E₀ E₃ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (P_X : Set E₁) (P_Y : Set E₂)
    (projY : E₂ → E₀) (M : Set E₃) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ (polytopeDim P_Y : ℝ) ≤ β * (polytopeDim P_X : ℝ) ∧
    Nonempty ((projY '' P_Y) ≃ M)

/-- Unfolding identity for `IsMCRPFeasible`. -/
theorem isMCRPFeasible_def {E₁ E₂ E₀ E₃ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (P_X : Set E₁) (P_Y : Set E₂)
    (projY : E₂ → E₀) (M : Set E₃) (β : ℝ) :
    IsMCRPFeasible P_X P_Y projY M β =
      (0 < β ∧ β < 1 ∧ (polytopeDim P_Y : ℝ) ≤ β * (polytopeDim P_X : ℝ) ∧
        Nonempty ((projY '' P_Y) ≃ M)) :=
  rfl

/-- Characterization of `IsMCRPFeasible`. -/
@[simp, grind =]
lemma isMCRPFeasible_iff {E₁ E₂ E₀ E₃ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (P_X : Set E₁) (P_Y : Set E₂)
    (projY : E₂ → E₀) (M : Set E₃) (β : ℝ) :
    IsMCRPFeasible P_X P_Y projY M β ↔
      0 < β ∧ β < 1 ∧ (polytopeDim P_Y : ℝ) ≤ β * (polytopeDim P_X : ℝ) ∧
        Nonempty ((projY '' P_Y) ≃ M) :=
  Iff.rfl

/-! ### 2. Bivariate Gaussian Conditional Expectation -/

/-- The `2 × 2` covariance matrix on `Fin 1 ⊕ Fin 1` for standard deviations `σX, σY` and
correlation `ρ`. -/
def bivarGaussianCov (σX σY ρ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => σX ^ 2
    | Sum.inr _, Sum.inr _ => σY ^ 2
    | Sum.inl _, Sum.inr _ => ρ * σX * σY
    | Sum.inr _, Sum.inl _ => ρ * σX * σY

/-- Unfolding identity for `bivarGaussianCov`. -/
theorem bivarGaussianCov_def (σX σY ρ : ℝ) :
    bivarGaussianCov σX σY ρ =
      Matrix.of fun i j ↦ match i, j with
        | Sum.inl _, Sum.inl _ => σX ^ 2
        | Sum.inr _, Sum.inr _ => σY ^ 2
        | Sum.inl _, Sum.inr _ => ρ * σX * σY
        | Sum.inr _, Sum.inl _ => ρ * σX * σY :=
  rfl

/-- Top-left block entry of `bivarGaussianCov`. -/
@[simp]
theorem bivarGaussianCov_inl_inl (σX σY ρ : ℝ) (i j : Fin 1) :
    bivarGaussianCov σX σY ρ (Sum.inl i) (Sum.inl j) = σX ^ 2 :=
  rfl

/-- Bottom-right block entry of `bivarGaussianCov`. -/
@[simp]
theorem bivarGaussianCov_inr_inr (σX σY ρ : ℝ) (i j : Fin 1) :
    bivarGaussianCov σX σY ρ (Sum.inr i) (Sum.inr j) = σY ^ 2 :=
  rfl

/-- Top-right block entry of `bivarGaussianCov`. -/
@[simp]
theorem bivarGaussianCov_inl_inr (σX σY ρ : ℝ) (i j : Fin 1) :
    bivarGaussianCov σX σY ρ (Sum.inl i) (Sum.inr j) = ρ * σX * σY :=
  rfl

/-- Bottom-left block entry of `bivarGaussianCov`. -/
@[simp]
theorem bivarGaussianCov_inr_inl (σX σY ρ : ℝ) (i j : Fin 1) :
    bivarGaussianCov σX σY ρ (Sum.inr i) (Sum.inl j) = ρ * σX * σY :=
  rfl

private theorem bivarGaussianCov_isHermitian (σX σY ρ : ℝ) :
    (bivarGaussianCov σX σY ρ).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

private theorem bivarGaussianCov_quad_eq (σX σY ρ : ℝ) (x : Fin 1 ⊕ Fin 1 → ℝ) :
    star x ⬝ᵥ Matrix.mulVec (bivarGaussianCov σX σY ρ) x =
      (x (Sum.inl 0) * σX + ρ * x (Sum.inr 0) * σY) ^ 2 +
        (1 - ρ ^ 2) * (x (Sum.inr 0) * σY) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, bivarGaussianCov_inl_inl, bivarGaussianCov_inl_inr,
    bivarGaussianCov_inr_inl, bivarGaussianCov_inr_inr]
  ring

/-- `bivarGaussianCov σX σY ρ` is positive semidefinite when `0 ≤ σX`, `0 ≤ σY`, and `|ρ| ≤ 1`. -/
theorem posSemidef_bivarGaussianCov {σX σY ρ : ℝ} (hσX : 0 ≤ σX) (hσY : 0 ≤ σY)
    (hρ : |ρ| ≤ 1) :
    (bivarGaussianCov σX σY ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨bivarGaussianCov_isHermitian σX σY ρ, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ Matrix.mulVec (bivarGaussianCov σX σY ρ) x =
      (x (Sum.inl 0) * σX) ^ 2 + 2 * (ρ * σX * σY * x (Sum.inl 0) * x (Sum.inr 0)) +
        (x (Sum.inr 0) * σY) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, bivarGaussianCov_inl_inl, bivarGaussianCov_inl_inr,
      bivarGaussianCov_inr_inl, bivarGaussianCov_inr_inr]
    ring
  have hcross : -(2 * (ρ * σX * σY * x (Sum.inl 0) * x (Sum.inr 0))) ≤
      (x (Sum.inl 0) * σX) ^ 2 + (x (Sum.inr 0) * σY) ^ 2 := by
    have habs : |ρ * σX * σY * x (Sum.inl 0) * x (Sum.inr 0)| =
        |ρ| * (σX * |x (Sum.inl 0)|) * (σY * |x (Sum.inr 0)|) := by
      simp only [abs_mul, abs_of_nonneg hσX, abs_of_nonneg hσY]
      ring
    have hbound : |ρ * σX * σY * x (Sum.inl 0) * x (Sum.inr 0)| ≤
        (σX * |x (Sum.inl 0)|) * (σY * |x (Sum.inr 0)|) := by
      rw [habs, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hρ
    have hamgm : 2 * (σX * |x (Sum.inl 0)|) * (σY * |x (Sum.inr 0)|) ≤
        (σX * |x (Sum.inl 0)|) ^ 2 + (σY * |x (Sum.inr 0)|) ^ 2 :=
      two_mul_le_add_sq _ _
    have hsq1 : (σX * |x (Sum.inl 0)|) ^ 2 = (x (Sum.inl 0) * σX) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have hsq2 : (σY * |x (Sum.inr 0)|) ^ 2 = (x (Sum.inr 0) * σY) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hsq1, hsq2] at hamgm
    linarith [neg_le_abs (ρ * σX * σY * x (Sum.inl 0) * x (Sum.inr 0))]
  linarith

/-- `bivarGaussianCov σX σY ρ` is positive definite when `0 < σX`, `0 < σY`, and `|ρ| < 1`. -/
theorem posDef_bivarGaussianCov {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) :
    (bivarGaussianCov σX σY ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨bivarGaussianCov_isHermitian σX σY ρ, fun x hx ↦ ?_⟩
  rw [bivarGaussianCov_quad_eq]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  by_cases hx2 : x (Sum.inr 0) = 0
  · have hx1 : x (Sum.inl 0) ≠ 0 := by
      intro h1
      apply hx
      ext (i | i) <;> simp [Fin.eq_zero i, h1, hx2]
    rw [hx2]
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  · have hterm2 : 0 < (1 - ρ ^ 2) * (x (Sum.inr 0) * σY) ^ 2 := by positivity
    linarith [sq_nonneg (x (Sum.inl 0) * σX + ρ * x (Sum.inr 0) * σY)]

/-- Packages two real random variables `(X, Y)` into `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
def bivarPair {Ω : Type*} (X Y : Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ X ω) (fun _ ↦ Y ω))

/-- Unfolding identity for `bivarPair`. -/
theorem bivarPair_def {Ω : Type*} (X Y : Ω → ℝ) (ω : Ω) :
    bivarPair X Y ω = WithLp.toLp 2 (Sum.elim (fun _ ↦ X ω) (fun _ ↦ Y ω)) :=
  rfl

/-- First coordinate evaluation of `bivarPair`. -/
@[simp]
theorem bivarPair_apply_inl {Ω : Type*} (X Y : Ω → ℝ) (ω : Ω) (i : Fin 1) :
    bivarPair X Y ω (Sum.inl i) = X ω :=
  rfl

/-- Second coordinate evaluation of `bivarPair`. -/
@[simp]
theorem bivarPair_apply_inr {Ω : Type*} (X Y : Ω → ℝ) (ω : Ω) (i : Fin 1) :
    bivarPair X Y ω (Sum.inr i) = Y ω :=
  rfl

/-- Packages the bivariate mean `(μX, μY)` as a vector in `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
def bivarMeanVec (μX μY : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ μX) (fun _ ↦ μY))

/-- Unfolding identity for `bivarMeanVec`. -/
theorem bivarMeanVec_def (μX μY : ℝ) :
    bivarMeanVec μX μY = WithLp.toLp 2 (Sum.elim (fun _ ↦ μX) (fun _ ↦ μY)) :=
  rfl

/-- First coordinate evaluation of `bivarMeanVec`. -/
@[simp]
theorem bivarMeanVec_apply_inl (μX μY : ℝ) (i : Fin 1) :
    bivarMeanVec μX μY (Sum.inl i) = μX :=
  rfl

/-- Second coordinate evaluation of `bivarMeanVec`. -/
@[simp]
theorem bivarMeanVec_apply_inr (μX μY : ℝ) (i : Fin 1) :
    bivarMeanVec μX μY (Sum.inr i) = μY :=
  rfl

/-- The linear regression mean `μX + σX * ρ * ((y₀ - μY) / σY)` of a bivariate Gaussian. -/
def bivarCondMean (μX μY σX σY ρ y₀ : ℝ) : ℝ :=
  μX + σX * ρ * ((y₀ - μY) / σY)

/-- Unfolding identity for `bivarCondMean`. -/
theorem bivarCondMean_def (μX μY σX σY ρ y₀ : ℝ) :
    bivarCondMean μX μY σX σY ρ y₀ = μX + σX * ρ * ((y₀ - μY) / σY) :=
  rfl

private theorem bivarCondMean_eq_of_nonneg (μX μY σX σY ρ y₀ : ℝ)
    (hσX : 0 ≤ σX) (hσY : 0 < σY) :
    bivarMeanVec μX μY (Sum.inl default) +
      (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inr default) /
        Real.sqrt (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inl default) *
          bivarGaussianCov σX σY ρ (Sum.inr default) (Sum.inr default))) *
        Real.sqrt (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inl default) /
          bivarGaussianCov σX σY ρ (Sum.inr default) (Sum.inr default)) *
          (y₀ - bivarMeanVec μX μY (Sum.inr default)) =
      bivarCondMean μX μY σX σY ρ y₀ := by
  simp only [bivarMeanVec_apply_inl, bivarMeanVec_apply_inr, bivarGaussianCov_inl_inr,
    bivarGaussianCov_inl_inl, bivarGaussianCov_inr_inr, bivarCondMean_def]
  rcases hσX.eq_or_lt with rfl | hσX_pos
  · simp
  · rw [← mul_pow, Real.sqrt_sq (by positivity), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hσX_pos.le, Real.sqrt_sq hσY.le]
    field_simp

private theorem bivarCondVar_eq_of_nonneg (σX σY ρ : ℝ) (hσX : 0 ≤ σX) (hσY : 0 < σY) :
    (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inl default) *
      (1 - (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inr default) /
        Real.sqrt (bivarGaussianCov σX σY ρ (Sum.inl default) (Sum.inl default) *
          bivarGaussianCov σX σY ρ (Sum.inr default) (Sum.inr default))) ^ 2)).toNNReal =
      ((1 - ρ ^ 2) * σX ^ 2).toNNReal := by
  simp only [bivarGaussianCov_inl_inl, bivarGaussianCov_inl_inr, bivarGaussianCov_inr_inr]
  rcases hσX.eq_or_lt with rfl | hσX_pos
  · simp
  · rw [← mul_pow, Real.sqrt_sq (by positivity)]
    congr 1
    field_simp

/-- For a jointly Gaussian pair `(X, Y)` with standard deviations `σX ≥ 0`, `σY > 0`, and
correlation `ρ ∈ [-1, 1]`, the regular conditional distribution of `X` given `Y = y₀` is
`gaussianReal (bivarCondMean μX μY σX σY ρ y₀) ((1 - ρ^2) * σX^2).toNNReal` almost everywhere
under the marginal law of `Y`. -/
theorem condDistrib_bivarGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY σX σY ρ : ℝ}
    (hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec μX μY) (bivarGaussianCov σX σY ρ)) P)
    (hσX : 0 ≤ σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    condDistrib X Y P =ᵐ[P.map Y] fun y₀ ↦
      gaussianReal (bivarCondMean μX μY σX σY ρ y₀) ((1 - ρ ^ 2) * σX ^ 2).toNNReal := by
  have hS : (bivarGaussianCov σX σY ρ).PosSemidef :=
    posSemidef_bivarGaussianCov hσX hσY.le hρ
  let eval0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v default
  have heval0 : Measurable eval0 := by fun_prop
  have hX_eq : X = eval0 ∘ fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).1 := by
    ext ω
    rfl
  have hY_eq : Y = eval0 ∘ fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).2 := by
    ext ω
    rfl
  have hZ₁_aem : AEMeasurable (fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).1) P :=
    (continuous_fst.comp EuclideanSpace.sumEquivProd.continuous).measurable.comp_aemeasurable
      hXY.aemeasurable
  have hZ₂_aem : AEMeasurable (fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).2) P :=
    (continuous_snd.comp EuclideanSpace.sumEquivProd.continuous).measurable.comp_aemeasurable
      hXY.aemeasurable
  have hX_aem : AEMeasurable X P := hX_eq ▸ heval0.comp_aemeasurable hZ₁_aem
  have hY_aem : AEMeasurable Y P := hY_eq ▸ heval0.comp_aemeasurable hZ₂_aem
  have hm_meas : Measurable fun y₀ ↦ bivarCondMean μX μY σX σY ρ y₀ := by
    simp only [bivarCondMean_def]
    fun_prop
  let κ : Kernel ℝ ℝ :=
    ⟨fun y₀ ↦ gaussianReal (bivarCondMean μX μY σX σY ρ y₀) ((1 - ρ ^ 2) * σX ^ 2).toNNReal, by
      change Measurable (Function.uncurry gaussianReal ∘
        fun y₀ ↦ (bivarCondMean μX μY σX σY ρ y₀, ((1 - ρ ^ 2) * σX ^ 2).toNNReal))
      exact measurable_gaussianReal.comp (hm_meas.prodMk measurable_const)⟩
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun y₀ ↦ inferInstanceAs (IsProbabilityMeasure
      (gaussianReal (bivarCondMean μX μY σX σY ρ y₀) ((1 - ρ ^ 2) * σX ^ 2).toNNReal))⟩
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian_of_unique
    (bivarPair X Y) (bivarMeanVec μX μY) hXY hS rfl rfl rfl
  change condDistrib X Y P =ᵐ[P.map Y] ⇑κ
  refine condDistrib_ae_eq_of_measure_eq_compProd hY_aem hX_aem ?_
  ext s hs
  have h_comp : P.map (fun ω ↦ (Y ω, X ω)) =
      (P.map fun ω ↦ ((EuclideanSpace.sumEquivProd (bivarPair X Y ω)).2,
        (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).1)).map (Prod.map eval0 eval0) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ₂_aem.prodMk hZ₁_aem)]
    rfl
  rw [h_comp, Measure.map_apply (by fun_prop) hs,
    ← compProd_map_condDistrib hZ₂_aem hZ₁_aem,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs]
  have hmap_Y : P.map Y =
      (P.map fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).2).map eval0 := by
    rw [AEMeasurable.map_map_of_aemeasurable heval0.aemeasurable hZ₂_aem]
    rfl
  rw [hmap_Y, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) heval0]
  refine lintegral_congr_ae ?_
  filter_upwards [hcd] with x₂ hx₂
  have hpre : Prod.mk x₂ ⁻¹' (Prod.map eval0 eval0 ⁻¹' s) =
      eval0 ⁻¹' (Prod.mk (eval0 x₂) ⁻¹' s) := by
    ext v
    rfl
  have hx₂' : (condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (bivarPair X Y ω)).2) P x₂) = _ := hx₂
  rw [hpre, hx₂', ← Measure.map_apply heval0 (measurable_prodMk_left hs),
    Measure.map_map heval0 (EuclideanSpace.measurable_single default)]
  have hid : eval0 ∘ EuclideanSpace.single (default : Fin 1) = id := by
    ext r
    simp [eval0]
  rw [hid, Measure.map_id, bivarCondMean_eq_of_nonneg _ _ _ _ _ _ hσX hσY,
    bivarCondVar_eq_of_nonneg _ _ _ hσX hσY]
  rfl

/-- The expectation of the bivariate Gaussian conditional law at `y₀` is `bivarCondMean`. -/
theorem integral_bivarCondGaussian_eq (μX μY σX σY ρ y₀ : ℝ) :
    ∫ x, x ∂(gaussianReal (bivarCondMean μX μY σX σY ρ y₀)
      ((1 - ρ ^ 2) * σX ^ 2).toNNReal) = bivarCondMean μX μY σX σY ρ y₀ :=
  integral_id_gaussianReal

/-- Almost surely under the marginal law of `Y`, the expectation under the regular conditional
distribution of `X` given `Y = y₀` equals `bivarCondMean μX μY σX σY ρ y₀`. -/
theorem integral_condDistrib_bivarGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY σX σY ρ : ℝ}
    (hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec μX μY) (bivarGaussianCov σX σY ρ)) P)
    (hσX : 0 ≤ σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    ∀ᵐ y₀ ∂(P.map Y),
      ∫ x, x ∂(condDistrib X Y P y₀) = bivarCondMean μX μY σX σY ρ y₀ := by
  filter_upwards [condDistrib_bivarGaussian hXY hσX hσY hρ] with y₀ hy₀
  rw [hy₀, integral_bivarCondGaussian_eq]

/-- **Conditional expectation of a bivariate Gaussian**: if `(X, Y)` has bivariate normal law
with standard deviations `σX ≥ 0`, `σY > 0`, and correlation `ρ ∈ [-1, 1]`, and `Y` is
measurable, then `P[X | σ(Y)] = μX + σX * ρ * ((Y - μY) / σY)` almost surely. -/
theorem condExp_bivarGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX μY σX σY ρ : ℝ} (hY : Measurable Y)
    (hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec μX μY) (bivarGaussianCov σX σY ρ)) P)
    (hσX : 0 ≤ σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ bivarCondMean μX μY σX σY ρ (Y ω) := by
  have hP : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hZ_int : Integrable (bivarPair X Y) P :=
    (integrable_map_measure aestronglyMeasurable_id hXY.aemeasurable).mp
      (hXY.map_eq ▸ IsGaussian.integrable_id)
  have hX_int : Integrable X P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).integrable_comp hZ_int
  have hce := condExp_ae_eq_integral_condDistrib' hY hX_int
  have hcd := ae_of_ae_map hY.aemeasurable (condDistrib_bivarGaussian hXY hσX hσY hρ)
  filter_upwards [hce, hcd] with ω hω_ce hω_cd
  rw [hω_ce, hω_cd, integral_bivarCondGaussian_eq]

/-! ### 3. Bivariate Gaussian Conditional Upper Bound -/

/-- The cumulative distribution function `Φ` of the standard normal distribution `N(0, 1)`. -/
def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Unfolding identity for `stdNormalCDF`. -/
theorem stdNormalCDF_def (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z :=
  rfl

/-- The quantile function `Φ⁻¹` of the standard normal distribution `N(0, 1)`. -/
def stdNormalQuantile (p : ℝ) : ℝ := (gaussianReal 0 1).quantile p

/-- Unfolding identity for `stdNormalQuantile`. -/
theorem stdNormalQuantile_def (p : ℝ) : stdNormalQuantile p = (gaussianReal 0 1).quantile p :=
  rfl

/-- Integral representation of the standard normal cumulative distribution function. -/
theorem stdNormalCDF_eq_integral (z : ℝ) :
    stdNormalCDF z = (√(2 * π))⁻¹ * ∫ t in Set.Iic z, Real.exp (-t ^ 2 / 2) := by
  rw [stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero z,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero z]
  simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
  exact integral_const_mul _ _

/-- The conditional standard deviation `√(1 - ρ^2) * σX` of a bivariate Gaussian. -/
def bivarCondStd (σX ρ : ℝ) : ℝ := √(1 - ρ ^ 2) * σX

/-- Unfolding identity for `bivarCondStd`. -/
theorem bivarCondStd_def (σX ρ : ℝ) : bivarCondStd σX ρ = √(1 - ρ ^ 2) * σX :=
  rfl

/-- The `(1 - α)`-level conditional upper confidence bound for `X` given `Y = y₀`. -/
def bivarUpperBound (μX μY σX σY ρ α y₀ : ℝ) : ℝ :=
  bivarCondStd σX ρ * stdNormalQuantile (1 - α) + bivarCondMean μX μY σX σY ρ y₀

/-- Unfolding identity for `bivarUpperBound`. -/
theorem bivarUpperBound_def (μX μY σX σY ρ α y₀ : ℝ) :
    bivarUpperBound μX μY σX σY ρ α y₀ =
      bivarCondStd σX ρ * stdNormalQuantile (1 - α) + bivarCondMean μX μY σX σY ρ y₀ :=
  rfl

/-- The conditional Gaussian law assigns probability `1 - α` to the open left half-line below
`bivarUpperBound μX μY σX σY ρ α y₀` for `σX > 0`, `|ρ| < 1`, and `α ∈ (0, 1)`. -/
theorem condGaussian_real_Iio_bivarUpperBound (μX μY σX σY ρ α y₀ : ℝ)
    (hσX : 0 < σX) (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal (bivarCondMean μX μY σX σY ρ y₀)
      ((bivarCondStd σX ρ) ^ 2).toNNReal).real
      (Set.Iio (bivarUpperBound μX μY σX σY ρ α y₀)) = 1 - α := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hs_pos : 0 < bivarCondStd σX ρ := by
    rw [bivarCondStd_def]
    positivity
  set v : ℝ≥0 := ((bivarCondStd σX ρ) ^ 2).toNNReal
  have hv_ne : v ≠ 0 := by
    simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have hsqrt_v : √(v : ℝ) = bivarCondStd σX ρ := by
    simp only [v, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hs_pos.le]
  have hnoatom := nullSingletonClass_gaussianReal (μ := bivarCondMean μX μY σX σY ρ y₀) hv_ne
  rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne,
    bivarUpperBound_def, add_sub_cancel_right, hsqrt_v,
    mul_div_cancel_left₀ _ hs_pos.ne', stdNormalQuantile_def]
  have hnoatom01 := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

/-- Uniqueness characterization of `bivarUpperBound`: for `σX > 0`, `|ρ| < 1`, and `α ∈ (0, 1)`,
the open left half-line `(-∞, z)` has conditional Gaussian probability `1 - α` if and only if
`z = bivarUpperBound μX μY σX σY ρ α y₀`. -/
theorem condGaussian_real_Iio_eq_iff (μX μY σX σY ρ α y₀ z : ℝ)
    (hσX : 0 < σX) (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal (bivarCondMean μX μY σX σY ρ y₀)
      ((bivarCondStd σX ρ) ^ 2).toNNReal).real (Set.Iio z) = 1 - α ↔
      z = bivarUpperBound μX μY σX σY ρ α y₀ := by
  constructor
  · intro hz
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
    have hs_pos : 0 < bivarCondStd σX ρ := by
      rw [bivarCondStd_def]
      positivity
    set v : ℝ≥0 := ((bivarCondStd σX ρ) ^ 2).toNNReal
    have hv_ne : v ≠ 0 := by
      simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]
      positivity
    have hnoatom := nullSingletonClass_gaussianReal (μ := bivarCondMean μX μY σX σY ρ y₀) hv_ne
    have hcdf_eq : cdf (gaussianReal (bivarCondMean μX μY σX σY ρ y₀) v) z =
        cdf (gaussianReal (bivarCondMean μX μY σX σY ρ y₀) v)
          (bivarUpperBound μX μY σX σY ρ α y₀) := by
      rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), hz,
        ← condGaussian_real_Iio_bivarUpperBound μX μY σX σY ρ α y₀ hσX hρ hα0 hα1,
        measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal
      (bivarCondMean μX μY σX σY ρ y₀) hv_ne).injective hcdf_eq
  · rintro rfl
    exact condGaussian_real_Iio_bivarUpperBound μX μY σX σY ρ α y₀ hσX hρ hα0 hα1

/-- Almost surely under the marginal law of `Y`, the regular conditional distribution of `X` given
`Y = y₀` assigns probability `1 - α` to `(-∞, bivarUpperBound μX μY σX σY ρ α y₀)`. -/
theorem condDistrib_bivarGaussian_real_Iio_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY σX σY ρ α : ℝ}
    (hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec μX μY) (bivarGaussianCov σX σY ρ)) P)
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ y₀ ∂(P.map Y),
      (condDistrib X Y P y₀).real (Set.Iio (bivarUpperBound μX μY σX σY ρ α y₀)) = 1 - α := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hvar_eq : (bivarCondStd σX ρ) ^ 2 = (1 - ρ ^ 2) * σX ^ 2 := by
    rw [bivarCondStd_def, mul_pow, Real.sq_sqrt h1ρ]
  filter_upwards [condDistrib_bivarGaussian hXY hσX.le hσY hρ.le] with y₀ hy₀
  rw [hy₀, ← hvar_eq]
  exact condGaussian_real_Iio_bivarUpperBound μX μY σX σY ρ α y₀ hσX hρ hα0 hα1

/-- Almost surely under the marginal law of `Y`, `z = bivarUpperBound μX μY σX σY ρ α y₀` is the
unique threshold whose open left half-line receives conditional probability `1 - α`. -/
theorem condDistrib_bivarGaussian_real_Iio_quantile_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {μX μY σX σY ρ α : ℝ}
    (hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec μX μY) (bivarGaussianCov σX σY ρ)) P)
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ y₀ ∂(P.map Y), ∀ z : ℝ,
      (condDistrib X Y P y₀).real (Set.Iio z) = 1 - α ↔
        z = bivarUpperBound μX μY σX σY ρ α y₀ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hvar_eq : (bivarCondStd σX ρ) ^ 2 = (1 - ρ ^ 2) * σX ^ 2 := by
    rw [bivarCondStd_def, mul_pow, Real.sq_sqrt h1ρ]
  filter_upwards [condDistrib_bivarGaussian hXY hσX.le hσY hρ.le] with y₀ hy₀ z
  rw [hy₀, ← hvar_eq]
  exact condGaussian_real_Iio_eq_iff μX μY σX σY ρ α y₀ z hσX hρ hα0 hα1

/-! ### 4. Empirical Conditional CDF & Strong Consistency -/

/-- The joint empirical cumulative distribution function of `(X₁, Y₁), …, (Xₙ, Yₙ)` at `(u, v)`. -/
def empJointCDF {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (u v : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ u ∧ Y i ω ≤ v then 1 else 0

/-- Unfolding identity for `empJointCDF`. -/
theorem empJointCDF_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (u v : ℝ) (ω : Ω) :
    empJointCDF X Y n u v ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ u ∧ Y i ω ≤ v then 1 else 0 :=
  rfl

/-- The marginal empirical cumulative distribution function of `Y₁, …, Yₙ` at `v`. -/
def empMarginalCDF {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if Y i ω ≤ v then 1 else 0

/-- Unfolding identity for `empMarginalCDF`. -/
theorem empMarginalCDF_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ) (ω : Ω) :
    empMarginalCDF Y n v ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if Y i ω ≤ v then 1 else 0 :=
  rfl

/-- `empMarginalCDF` agrees with `Statistics.empiricalCdf` on the first `n` observations. -/
theorem empMarginalCDF_eq_empiricalCDF {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (n : ℕ) (v : ℝ) (ω : Ω) :
    empMarginalCDF Y n v ω = Statistics.empiricalCdf Finset.univ (fun i : Fin n ↦ Y i ω) v := by
  rw [empMarginalCDF_def, Statistics.empiricalCdf_eq_sum_ite, Finset.card_univ, Fintype.card_fin,
    div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range (fun i ↦ if Y i ω ≤ v then (1 : ℝ) else 0)]

/-- Cancellation of the `n⁻¹` normalization factor in the empirical conditional CDF ratio. -/
theorem empJointCDF_div_empMarginalCDF_eq {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (z Y₀ : ℝ) (ω : Ω) :
    empJointCDF X Y n z Y₀ ω / empMarginalCDF Y n Y₀ ω =
      (∑ i ∈ Finset.range n, if X i ω ≤ z ∧ Y i ω ≤ Y₀ then (1 : ℝ) else 0) /
        (∑ i ∈ Finset.range n, if Y i ω ≤ Y₀ then (1 : ℝ) else 0) := by
  rw [empJointCDF_def, empMarginalCDF_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn))

/-- Expresses the real-valued conditional probability `(P[| {ω | Y ω ≤ Y₀}]).real {ω | X ω ≤ z}`
as the ratio `P.real {ω | X ω ≤ z ∧ Y ω ≤ Y₀} / P.real {ω | Y ω ≤ Y₀}` when `Y` is measurable
and the conditioning event has positive probability. -/
theorem cond_real_le_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hY : Measurable Y)
    {z Y₀ : ℝ} (hY_pos : 0 < P.real {ω | Y ω ≤ Y₀}) :
    (P[| {ω | Y ω ≤ Y₀}]).real {ω | X ω ≤ z} =
      P.real {ω | X ω ≤ z ∧ Y ω ≤ Y₀} / P.real {ω | Y ω ≤ Y₀} := by
  have hSY : MeasurableSet {ω | Y ω ≤ Y₀} := hY measurableSet_Iic
  have hinter : {ω | Y ω ≤ Y₀} ∩ {ω | X ω ≤ z} = {ω | X ω ≤ z ∧ Y ω ≤ Y₀} := by
    ext ω
    simp [and_comm]
  have hmul := congrArg ENNReal.toReal
    (ProbabilityTheory.cond_mul_eq_inter hSY {ω | X ω ≤ z} P)
  rw [ENNReal.toReal_mul, hinter, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hmul
  exact eq_div_of_mul_eq hY_pos.ne' hmul

/-- **Strong consistency of the empirical conditional CDF ratio**: for an i.i.d. sequence
`(Xᵢ, Yᵢ)` with `P(Y₀ ≤ y₀) > 0`, the ratio `empJointCDF X Y n z y₀ / empMarginalCDF Y n y₀`
converges almost surely to `(P[| {ω | Y 0 ω ≤ y₀}]).real {ω | X 0 ω ≤ z}`. -/
theorem tendsto_empJointCDF_div_empMarginalCDF_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {z Y₀ : ℝ} (hY_pos : 0 < P.real {ω | Y 0 ω ≤ Y₀}) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empJointCDF X Y n z Y₀ ω / empMarginalCDF Y n Y₀ ω) atTop
      (𝓝 ((P[| {ω | Y 0 ω ≤ Y₀}]).real {ω | X 0 ω ≤ z})) := by
  let fJ : ℝ × ℝ → ℝ := (Set.Iic z ×ˢ Set.Iic Y₀).indicator (fun _ ↦ (1 : ℝ))
  let fM : ℝ × ℝ → ℝ := (Set.univ ×ˢ Set.Iic Y₀).indicator (fun _ ↦ (1 : ℝ))
  have hfJ : Measurable fJ :=
    measurable_const.indicator (measurableSet_Iic.prod measurableSet_Iic)
  have hfM : Measurable fM :=
    measurable_const.indicator (MeasurableSet.univ.prod measurableSet_Iic)
  let J : ℕ → Ω → ℝ := fun i ω ↦ fJ (X i ω, Y i ω)
  let M : ℕ → Ω → ℝ := fun i ω ↦ fM (X i ω, Y i ω)
  have hJ_eq (i : ℕ) (ω : Ω) :
      J i ω = if X i ω ≤ z ∧ Y i ω ≤ Y₀ then (1 : ℝ) else 0 := by
    simp [J, fJ, Set.indicator_apply]
  have hM_eq (i : ℕ) (ω : Ω) :
      M i ω = if Y i ω ≤ Y₀ then (1 : ℝ) else 0 := by
    simp [M, fM, Set.indicator_apply]
  have hJ_int : Integrable (J 0) P := by
    refine Integrable.of_mem_Icc 0 1 ?_ (.of_forall fun ω ↦ ?_)
    · exact (hfJ.comp ((hX 0).prodMk (hY 0))).aemeasurable
    · rw [hJ_eq]; split_ifs <;> norm_num
  have hM_int : Integrable (M 0) P := by
    refine Integrable.of_mem_Icc 0 1 ?_ (.of_forall fun ω ↦ ?_)
    · exact (hfM.comp ((hX 0).prodMk (hY 0))).aemeasurable
    · rw [hM_eq]; split_ifs <;> norm_num
  have hJ_slln := ProbabilityTheory.strong_law_ae_real J hJ_int
    (fun i j hij ↦ (hindep hij).comp hfJ hfJ) (fun i ↦ (hident i).comp hfJ)
  have hM_slln := ProbabilityTheory.strong_law_ae_real M hM_int
    (fun i j hij ↦ (hindep hij).comp hfM hfM) (fun i ↦ (hident i).comp hfM)
  have hPJ : P[J 0] = P.real {ω | X 0 ω ≤ z ∧ Y 0 ω ≤ Y₀} := by
    have hSJ : MeasurableSet {ω | X 0 ω ≤ z ∧ Y 0 ω ≤ Y₀} :=
      ((hX 0) measurableSet_Iic).inter ((hY 0) measurableSet_Iic)
    have hJ0 : J 0 = {ω | X 0 ω ≤ z ∧ Y 0 ω ≤ Y₀}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [hJ_eq, Set.indicator_apply]
    rw [hJ0, integral_indicator_const 1 hSJ, smul_eq_mul, mul_one]
  have hPM : P[M 0] = P.real {ω | Y 0 ω ≤ Y₀} := by
    have hSM : MeasurableSet {ω | Y 0 ω ≤ Y₀} := (hY 0) measurableSet_Iic
    have hM0 : M 0 = {ω | Y 0 ω ≤ Y₀}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [hM_eq, Set.indicator_apply]
    rw [hM0, integral_indicator_const 1 hSM, smul_eq_mul, mul_one]
  filter_upwards [hJ_slln, hM_slln] with ω hωJ hωM
  have hJ_t : Tendsto (fun n ↦ empJointCDF X Y n z Y₀ ω) atTop
      (𝓝 (P.real {ω | X 0 ω ≤ z ∧ Y 0 ω ≤ Y₀})) := by
    rw [← hPJ]
    refine hωJ.congr fun n ↦ ?_
    simp_rw [empJointCDF_def, ← hJ_eq, div_eq_inv_mul]
  have hM_t : Tendsto (fun n ↦ empMarginalCDF Y n Y₀ ω) atTop
      (𝓝 (P.real {ω | Y 0 ω ≤ Y₀})) := by
    rw [← hPM]
    refine hωM.congr fun n ↦ ?_
    simp_rw [empMarginalCDF_def, ← hM_eq, div_eq_inv_mul]
  rw [cond_real_le_eq_div (X := X 0) (hY 0) hY_pos]
  exact hJ_t.div hM_t hY_pos.ne'

end Papers.arxiv_2206_11464

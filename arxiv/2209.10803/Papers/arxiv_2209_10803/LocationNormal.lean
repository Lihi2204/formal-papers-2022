module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_10803.LocationTheorems
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bivariate Normal Location Examples (Examples 3.1.1 and 3.2.1)

Formalization of Examples 3.1.1 and 3.2.1 in Garg and Misra (`arXiv:2209.10803`): bivariate normal
location family (`σ₁, σ₂ > 0`, `|ρ| < 1`), conditional normal laws/medians given `D = X₂ - X₁`,
Cases I–IV for `θ₁` (Example 3.1.1), and domination of `δ*_{2,PNLEE} = δ_{2,RMLE}` over `X₂` for
`α ≠ 0` (Example 3.2.1; `Paper4.tex` L285–416, L586–611; errata in
`README.md#formalization-notes` #1–#3, #5).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_10803

section BivariateNormalSetup

/-- Centered bivariate normal density `f(z₁, z₂)` with parameters `σ₁, σ₂, ρ`. -/
def bivariateNormalZeroPDF (σ₁ σ₂ ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (σ₁ * σ₂)⁻¹ * bivariateStdGaussianPDF (p.1 / σ₁) (p.2 / σ₂) ρ
/-- Unapplied unfolding lemma for `bivariateNormalZeroPDF`. -/
theorem bivariateNormalZeroPDF_def (σ₁ σ₂ ρ : ℝ) : bivariateNormalZeroPDF σ₁ σ₂ ρ =
    fun p ↦ (σ₁ * σ₂)⁻¹ * bivariateStdGaussianPDF (p.1 / σ₁) (p.2 / σ₂) ρ := by rfl
/-- Pointwise unfolding lemma for `bivariateNormalZeroPDF`. -/
@[simp] theorem bivariateNormalZeroPDF_apply (σ₁ σ₂ ρ : ℝ) (p : ℝ × ℝ) :
    bivariateNormalZeroPDF σ₁ σ₂ ρ p =
      (σ₁ * σ₂)⁻¹ * bivariateStdGaussianPDF (p.1 / σ₁) (p.2 / σ₂) ρ := by rfl
/-- Measurability of `bivariateNormalZeroPDF σ₁ σ₂ ρ`. -/
theorem measurable_bivariateNormalZeroPDF (σ₁ σ₂ ρ : ℝ) :
    Measurable (bivariateNormalZeroPDF σ₁ σ₂ ρ) :=
  ((measurable_bivariateStdGaussianPDF ρ).comp
    ((measurable_fst.div_const σ₁).prodMk (measurable_snd.div_const σ₂))).const_mul _
/-- Nonnegativity of `bivariateNormalZeroPDF` when `0 ≤ σ₁` and `0 ≤ σ₂`. -/
theorem bivariateNormalZeroPDF_nonneg {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (ρ : ℝ)
    (p : ℝ × ℝ) : 0 ≤ bivariateNormalZeroPDF σ₁ σ₂ ρ p :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg hσ₁ hσ₂)) (bivariateStdGaussianPDF_nonneg _ _ ρ)
/-- Strict positivity of `bivariateNormalZeroPDF` when `0 < σ₁`, `0 < σ₂`, and `|ρ| < 1`. -/
theorem bivariateNormalZeroPDF_pos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (p : ℝ × ℝ) : 0 < bivariateNormalZeroPDF σ₁ σ₂ ρ p :=
  mul_pos (inv_pos.mpr (mul_pos hσ₁ hσ₂)) (bivariateStdGaussianPDF_pos _ _ hρ)

private lemma volume_map_add_mul (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (volume : Measure ℝ).map (fun x ↦ θ + σ * x) = ENNReal.ofReal σ⁻¹ • volume := by
  rw [show (fun x : ℝ ↦ θ + σ * x) = (θ + ·) ∘ (σ * ·) from rfl,
    ← Measure.map_map (measurable_const_add θ) (measurable_const_mul σ),
    Real.map_volume_mul_left hσ.ne', Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left volume θ).map_eq, abs_of_pos (inv_pos.mpr hσ)]

/-- Difference-variable variance parameter `τ² = σ₁² + σ₂² - 2 ρ σ₁ σ₂`. -/
def bivNormTauSq (σ₁ σ₂ ρ : ℝ) : ℝ := σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂
/-- Pointwise unfolding lemma for `bivNormTauSq`. -/
@[simp] theorem bivNormTauSq_apply (σ₁ σ₂ ρ : ℝ) :
    bivNormTauSq σ₁ σ₂ ρ = σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ := by rfl
/-- Regression-slope parameter `α = σ₂ (σ₂ - ρ σ₁) / τ²`. -/
def bivNormAlpha (σ₁ σ₂ ρ : ℝ) : ℝ := σ₂ * (σ₂ - ρ * σ₁) / bivNormTauSq σ₁ σ₂ ρ
/-- Pointwise unfolding lemma for `bivNormAlpha`. -/
@[simp] theorem bivNormAlpha_apply (σ₁ σ₂ ρ : ℝ) :
    bivNormAlpha σ₁ σ₂ ρ = σ₂ * (σ₂ - ρ * σ₁) / bivNormTauSq σ₁ σ₂ ρ := by rfl
/-- Clamping parameter `β(α) = min 1 (max 0 α)` used in the PDT estimator. -/
def bivNormBeta (α : ℝ) : ℝ := min 1 (max 0 α)
/-- Pointwise unfolding lemma for `bivNormBeta`. -/
@[simp] theorem bivNormBeta_apply (α : ℝ) : bivNormBeta α = min 1 (max 0 α) := by rfl
/-- `0 ≤ bivNormBeta α` for all `α`. -/
theorem bivNormBeta_nonneg (α : ℝ) : 0 ≤ bivNormBeta α := by simp
/-- `bivNormBeta α ≤ 1` for all `α`. -/
theorem bivNormBeta_le_one (α : ℝ) : bivNormBeta α ≤ 1 := min_le_left _ _
/-- `bivNormBeta α = 0` when `α ≤ 0`. -/
theorem bivNormBeta_of_nonpos {α : ℝ} (hα : α ≤ 0) : bivNormBeta α = 0 := by simp [hα]
/-- `bivNormBeta α = α` when `0 ≤ α ≤ 1`. -/
theorem bivNormBeta_of_mem_Icc {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : bivNormBeta α = α := by
  simp [h0, h1]
/-- `bivNormBeta α = 1` when `1 ≤ α`. -/
theorem bivNormBeta_of_one_le {α : ℝ} (hα : 1 ≤ α) : bivNormBeta α = 1 := by
  simp [zero_le_one.trans hα, hα]
/-- Conditional variance `(1 - ρ²) σ₁² σ₂² / τ²` of `Z₁ | D = t` and `Z₂ | D = t`. -/
def bivNormCondVar (σ₁ σ₂ ρ : ℝ) : ℝ≥0 :=
  ((1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / bivNormTauSq σ₁ σ₂ ρ).toNNReal
/-- Unapplied unfolding lemma for `bivNormCondVar`. -/
theorem bivNormCondVar_def : bivNormCondVar =
    fun σ₁ σ₂ ρ ↦ ((1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / bivNormTauSq σ₁ σ₂ ρ).toNNReal := by rfl

/-- Median of a nondegenerate univariate Gaussian `gaussianReal m v` equals `m`. -/
theorem quantile_half_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).quantile (1 / 2) = m :=
  Measure.quantile_eq_of_cdf_eq (gaussianReal m v)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal m hv).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self m hv) ⟨by norm_num, by norm_num⟩
/-- Centered normal median `(gaussianReal 0 v).quantile (1 / 2) = 0` (`m₀₁ = m₀₂ = 0`). -/
theorem quantile_half_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).quantile (1 / 2) = 0 := quantile_half_gaussianReal 0 hv
/-- Any nondegenerate Gaussian satisfies `HasStrictMedianNeighborhood` at its mean. -/
theorem hasStrictMedianNeighborhood_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasStrictMedianNeighborhood (gaussianReal m v) m := by
  rw [gaussianReal_of_var_ne_zero m hv]; simp_rw [gaussianPDF_def]
  exact hasStrictMedianNeighborhood_withDensity_of_pos_Ioo (a := m - 1) (b := m + 1)
    (measurable_gaussianPDFReal m v) ⟨by linarith, by linarith⟩
    fun x _ ↦ gaussianPDFReal_pos m v x hv

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]; nlinarith [abs_nonneg ρ]

section
variable {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
include hσ₁ hσ₂ hρ

/-- Bivariate normal location measure as the affine pushforward of `bivariateStdNormal`. -/
theorem bivariateLocationMeasure_bivariateNormalZeroPDF_eq_map (θ : ℝ × ℝ) :
    bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ =
      (bivariateStdNormal ρ).map (fun p ↦ (θ.1 + σ₁ * p.1, θ.2 + σ₂ * p.2)) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (θ.1 + σ₁ * p.1, θ.2 + σ₂ * p.2)
  let f₀ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (bivariateStdGaussianPDF ((q.1 - θ.1) / σ₁) ((q.2 - θ.2) / σ₂) ρ)
  have hf₀ : Measurable f₀ := ((measurable_bivariateStdGaussianPDF ρ).comp
    (((measurable_fst.sub_const θ.1).div_const σ₁).prodMk
      ((measurable_snd.sub_const θ.2).div_const σ₂))).ennreal_ofReal
  refine Measure.ext fun S hS ↦ ?_
  rw [bivariateLocationMeasure_def, withDensity_apply _ hS, Measure.map_apply (by fun_prop) hS,
    bivariateStdGaussian_eq_withDensity hρ, withDensity_apply _ (hS.preimage (by fun_prop)),
    show (fun q ↦ ENNReal.ofReal (bivariateNormalZeroPDF σ₁ σ₂ ρ (q.1 - θ.1, q.2 - θ.2))) =
      fun q ↦ ENNReal.ofReal (σ₁ * σ₂)⁻¹ * f₀ q from funext fun q ↦ by simp only [f₀,
        bivariateNormalZeroPDF_apply, ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hσ₁ hσ₂).le)],
    lintegral_const_mul _ hf₀, show (fun p ↦ ENNReal.ofReal (bivariateStdGaussianPDF p.1 p.2 ρ))
      = fun p ↦ f₀ (g p) from funext fun p ↦ by simp [f₀, g, hσ₁.ne', hσ₂.ne'],
    ← setLIntegral_map hS hf₀ (by fun_prop),
    show (volume : Measure (ℝ × ℝ)).map g = ENNReal.ofReal (σ₁ * σ₂)⁻¹ • volume from by
      rw [Measure.volume_eq_prod, show g = Prod.map (θ.1 + σ₁ * ·) (θ.2 + σ₂ * ·) from rfl,
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), volume_map_add_mul θ.1 hσ₁,
        volume_map_add_mul θ.2 hσ₂, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (inv_pos.2 hσ₁).le, ← mul_inv],
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- `bivariateNormalZeroPDF σ₁ σ₂ ρ` is a bivariate probability density. -/
theorem isBivariateDensity_bivariateNormalZeroPDF :
    IsBivariateDensity (bivariateNormalZeroPDF σ₁ σ₂ ρ) := by
  have heq := congrArg (fun μ : Measure (ℝ × ℝ) ↦ (μ univ).toReal)
    (bivariateLocationMeasure_bivariateNormalZeroPDF_eq_map hσ₁ hσ₂ hρ (0, 0))
  rw [bivariateLocationMeasure_def, withDensity_apply _ .univ, setLIntegral_univ,
    Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ] at heq
  refine isBivariateDensity_iff.2 ⟨bivariateNormalZeroPDF_nonneg hσ₁.le hσ₂.le ρ,
    measurable_bivariateNormalZeroPDF σ₁ σ₂ ρ, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (bivariateNormalZeroPDF_nonneg hσ₁.le
    hσ₂.le ρ)) (measurable_bivariateNormalZeroPDF σ₁ σ₂ ρ).aestronglyMeasurable]
  simpa only [sub_zero, Prod.mk.eta, ENNReal.toReal_one] using heq

/-- Positivity of `bivNormTauSq σ₁ σ₂ ρ` when `0 < σ₁`, `0 < σ₂`, and `|ρ| < 1`. -/
theorem bivNormTauSq_pos : 0 < bivNormTauSq σ₁ σ₂ ρ := by
  rw [bivNormTauSq_apply]
  nlinarith [sq_nonneg (σ₁ - σ₂), mul_pos (sub_pos.2 (abs_lt.1 hρ).2) (mul_pos hσ₁ hσ₂)]
/-- Formula `1 - α = σ₁ (σ₁ - ρ σ₂) / τ²`. -/
theorem one_sub_bivNormAlpha :
    1 - bivNormAlpha σ₁ σ₂ ρ = σ₁ * (σ₁ - ρ * σ₂) / bivNormTauSq σ₁ σ₂ ρ := by
  rw [bivNormAlpha_apply, one_sub_div (bivNormTauSq_pos hσ₁ hσ₂ hρ).ne', bivNormTauSq_apply]
  congr 1; ring
/-- Positivity of `bivNormCondVar σ₁ σ₂ ρ` when `0 < σ₁`, `0 < σ₂`, and `|ρ| < 1`. -/
theorem bivNormCondVar_pos : 0 < bivNormCondVar σ₁ σ₂ ρ := by
  have := one_sub_sq_pos hρ; have := bivNormTauSq_pos hσ₁ hσ₂ hρ
  rw [bivNormCondVar, Real.lt_toNNReal_iff_coe_lt]; positivity
/-- Real coercion of `bivNormCondVar σ₁ σ₂ ρ` under `0 < σ₁, σ₂` and `|ρ| < 1`. -/
@[simp] theorem coe_bivNormCondVar :
    (bivNormCondVar σ₁ σ₂ ρ : ℝ) = (1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / bivNormTauSq σ₁ σ₂ ρ :=
  Real.coe_toNNReal _ (Real.lt_toNNReal_iff_coe_lt.1 (bivNormCondVar_pos hσ₁ hσ₂ hρ)).le
private lemma bivNormTauSq_toNNReal_ne_zero : (bivNormTauSq σ₁ σ₂ ρ).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.2 (bivNormTauSq_pos hσ₁ hσ₂ hρ)).ne'

private lemma bivariateNormalZeroPDF_eq_mul_gaussianPDFReal (z₁ z₂ : ℝ) :
    bivariateNormalZeroPDF σ₁ σ₂ ρ (z₁, z₂) =
      gaussianPDFReal 0 (bivNormTauSq σ₁ σ₂ ρ).toNNReal (z₂ - z₁) *
        gaussianPDFReal (-(1 - bivNormAlpha σ₁ σ₂ ρ) * (z₂ - z₁))
          (bivNormCondVar σ₁ σ₂ ρ) z₁ := by
  have h1ρ := one_sub_sq_pos hρ; set τ := bivNormTauSq σ₁ σ₂ ρ
  have hτ : 0 < τ := bivNormTauSq_pos hσ₁ hσ₂ hρ
  rw [bivariateNormalZeroPDF_apply, bivariateStdGaussianPDF_of_abs_lt_one hρ, gaussianPDFReal_def,
    gaussianPDFReal_def, Real.coe_toNNReal _ hτ.le, coe_bivNormCondVar hσ₁ hσ₂ hρ]
  dsimp only; rw [← mul_assoc, show (σ₁ * σ₂)⁻¹ * (2 * π * √(1 - ρ ^ 2))⁻¹ =
      (√(2 * π * τ))⁻¹ * (√(2 * π * ((1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / τ)))⁻¹ from by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
        show 2 * π * τ * (2 * π * ((1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / τ)) =
          (2 * π * σ₁ * σ₂) ^ 2 * (1 - ρ ^ 2) by field_simp [hτ.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring,
    show -((z₁ / σ₁) ^ 2 - 2 * ρ * (z₁ / σ₁) * (z₂ / σ₂) + (z₂ / σ₂) ^ 2) / (2 * (1 - ρ ^ 2)) =
      -(z₂ - z₁ - 0) ^ 2 / (2 * τ) + -(z₁ - -(1 - bivNormAlpha σ₁ σ₂ ρ) * (z₂ - z₁)) ^ 2 /
        (2 * ((1 - ρ ^ 2) * σ₁ ^ 2 * σ₂ ^ 2 / τ)) from by
      rw [show 1 - bivNormAlpha σ₁ σ₂ ρ = σ₁ * (σ₁ - ρ * σ₂) / τ from
        one_sub_bivNormAlpha hσ₁ hσ₂ hρ]
      field_simp [hσ₁.ne', hσ₂.ne', h1ρ.ne', hτ.ne']; dsimp [τ]; rw [bivNormTauSq_apply]; ring,
    Real.exp_add]; ring

private lemma bivariateNormalZeroPDF_slice1 (lam t s : ℝ) :
    bivariateNormalZeroPDF σ₁ σ₂ ρ (s, s + t - lam) =
      gaussianPDFReal lam (bivNormTauSq σ₁ σ₂ ρ).toNNReal t *
        gaussianPDFReal ((1 - bivNormAlpha σ₁ σ₂ ρ) * (lam - t)) (bivNormCondVar σ₁ σ₂ ρ) s := by
  rw [bivariateNormalZeroPDF_eq_mul_gaussianPDFReal hσ₁ hσ₂ hρ,
    show s + t - lam - s = t - lam by ring, gaussianPDFReal_sub, zero_add]; congr 2; ring

private lemma bivariateNormalZeroPDF_slice2 (lam t s : ℝ) :
    bivariateNormalZeroPDF σ₁ σ₂ ρ (s - t + lam, s) =
      gaussianPDFReal lam (bivNormTauSq σ₁ σ₂ ρ).toNNReal t *
        gaussianPDFReal (bivNormAlpha σ₁ σ₂ ρ * (t - lam)) (bivNormCondVar σ₁ σ₂ ρ) s := by
  rw [bivariateNormalZeroPDF_eq_mul_gaussianPDFReal hσ₁ hσ₂ hρ,
    show s - (s - t + lam) = t - lam by ring, gaussianPDFReal_sub, zero_add,
    show s - t + lam = s - (t - lam) by ring, gaussianPDFReal_sub]; congr 2; ring

/-- Marginal density `locDiffPDF` of `D = X₂ - X₁` is `N(λ, τ²)`. -/
theorem locDiffPDF_bivariateNormalZeroPDF (lam t : ℝ) :
    locDiffPDF (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t =
      gaussianPDFReal lam (bivNormTauSq σ₁ σ₂ ρ).toNNReal t := by
  rw [locDiffPDF_def]; simp_rw [bivariateNormalZeroPDF_slice1 hσ₁ hσ₂ hρ lam t]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne',
    mul_one]
/-- Strict positivity of `locDiffPDF` everywhere for the bivariate normal density. -/
theorem locDiffPDF_bivariateNormalZeroPDF_pos (lam t : ℝ) :
    0 < locDiffPDF (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t := by
  rw [locDiffPDF_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]
  exact gaussianPDFReal_pos _ _ _ (bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ)
private lemma locCondMeasure_aux {lam t m : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s, g s = gaussianPDFReal lam (bivNormTauSq σ₁ σ₂ ρ).toNNReal t *
      gaussianPDFReal m (bivNormCondVar σ₁ σ₂ ρ) s) :
    volume.withDensity (fun s ↦ ENNReal.ofReal
      (g s / locDiffPDF (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t)) =
      gaussianReal m (bivNormCondVar σ₁ σ₂ ρ) := by
  rw [locDiffPDF_bivariateNormalZeroPDF hσ₁ hσ₂ hρ,
    gaussianReal_of_var_ne_zero m (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne']
  simp_rw [gaussianPDF_def, hg, mul_div_cancel_left₀ _
    (gaussianPDFReal_pos _ _ _ (bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ)).ne']
/-- Conditional distribution of `Z₁` given `D = t` is `N((1 - α)(λ - t), bivNormCondVar)`. -/
theorem locCondMeasure1_bivariateNormalZeroPDF (lam t : ℝ) :
    locCondMeasure1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t =
      gaussianReal ((1 - bivNormAlpha σ₁ σ₂ ρ) * (lam - t)) (bivNormCondVar σ₁ σ₂ ρ) := by
  simpa only [locCondMeasure1_def, locCondPDF1_def] using
    locCondMeasure_aux hσ₁ hσ₂ hρ (bivariateNormalZeroPDF_slice1 hσ₁ hσ₂ hρ lam t)
/-- Conditional distribution of `Z₂` given `D = t` is `N(α(t - λ), bivNormCondVar)`. -/
theorem locCondMeasure2_bivariateNormalZeroPDF (lam t : ℝ) :
    locCondMeasure2 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t =
      gaussianReal (bivNormAlpha σ₁ σ₂ ρ * (t - lam)) (bivNormCondVar σ₁ σ₂ ρ) := by
  simpa only [locCondMeasure2_def, locCondPDF2_def] using
    locCondMeasure_aux hσ₁ hσ₂ hρ (bivariateNormalZeroPDF_slice2 hσ₁ hσ₂ hρ lam t)
/-- Conditional median `m_λ^{(1)}(t)` of `Z₁ | D = t` equals `(1 - α)(λ - t)`. -/
theorem locCondMedian1_bivariateNormalZeroPDF (lam t : ℝ) :
    locCondMedian1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t =
      (1 - bivNormAlpha σ₁ σ₂ ρ) * (lam - t) := by
  rw [locCondMedian1_def, locCondMeasure1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ,
    quantile_half_gaussianReal _ (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne']
/-- Conditional median `m_λ^{(2)}(t)` of `Z₂ | D = t` equals `α(t - λ)`. -/
theorem locCondMedian2_bivariateNormalZeroPDF (lam t : ℝ) :
    locCondMedian2 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t = bivNormAlpha σ₁ σ₂ ρ * (t - lam) := by
  rw [locCondMedian2_def, locCondMeasure2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ,
    quantile_half_gaussianReal _ (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne']
/-- `locCondMeasure1` satisfies `HasStrictMedianNeighborhood` at `locCondMedian1`. -/
theorem hasStrictMedianNeighborhood_locCondMeasure1_bivariateNormalZeroPDF (lam t : ℝ) :
    HasStrictMedianNeighborhood (locCondMeasure1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t)
      (locCondMedian1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t) :=
  (locCondMeasure1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ lam t).symm ▸
    (locCondMedian1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ lam t).symm ▸
    hasStrictMedianNeighborhood_gaussianReal _ (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne'
/-- `locCondMeasure2` satisfies `HasStrictMedianNeighborhood` at `locCondMedian2`. -/
theorem hasStrictMedianNeighborhood_locCondMeasure2_bivariateNormalZeroPDF (lam t : ℝ) :
    HasStrictMedianNeighborhood (locCondMeasure2 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t)
      (locCondMedian2 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t) :=
  (locCondMeasure2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ lam t).symm ▸
    (locCondMedian2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ lam t).symm ▸
    hasStrictMedianNeighborhood_gaussianReal _ (bivNormCondVar_pos hσ₁ hσ₂ hρ).ne'

/-- Distribution of `D = X₂ - X₁` under the bivariate normal location measure. -/
theorem bivariateLocation_diff_measureReal_bivariateNormalZeroPDF (θ : ℝ × ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ).real {p | p.2 - p.1 ∈ S} =
      (gaussianReal (θ.2 - θ.1) (bivNormTauSq σ₁ σ₂ ρ).toNNReal).real S := by
  rw [bivariateLocation_diff_measureReal_eq (isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ)
      θ hS, gaussianReal_of_var_ne_zero _ (bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ)]
  simp_rw [gaussianPDF_def, locDiffPDF_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]
  exact (TauCeti.Probability.measureReal_withDensity_ofReal
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _) hS
    (integrable_gaussianPDFReal _ _).integrableOn.aestronglyMeasurable.aemeasurable).symm
/-- Every nonempty open interval `(a, b)` has strictly positive probability for `D = X₂ - X₁`. -/
theorem bivariateLocation_diff_Ioo_pos_bivariateNormalZeroPDF (θ : ℝ × ℝ) {a b : ℝ}
    (hab : a < b) : 0 < (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ).real
      {p | p.2 - p.1 ∈ Ioo a b} := by
  rw [bivariateLocation_diff_measureReal_bivariateNormalZeroPDF hσ₁ hσ₂ hρ θ measurableSet_Ioo]
  exact TauCeti.Probability.measureReal_gaussianReal_pos _
    (bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ) (EReal.coe_lt_coe_iff.2 hab)
    fun _ hx ↦ ⟨EReal.coe_lt_coe_iff.1 hx.1, EReal.coe_lt_coe_iff.1 hx.2⟩
/-- The negative half-line `{p | p.2 - p.1 < 0}` has strictly positive probability. -/
theorem bivariateLocation_diff_Iio_zero_pos_bivariateNormalZeroPDF (θ : ℝ × ℝ) :
    0 < (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ).real
      {p | p.2 - p.1 ∈ Iio 0} := by
  rw [bivariateLocation_diff_measureReal_bivariateNormalZeroPDF hσ₁ hσ₂ hρ θ measurableSet_Iio]
  exact TauCeti.Probability.measureReal_gaussianReal_pos _
    (bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ) (EReal.bot_lt_coe 0)
    fun _ hx ↦ EReal.coe_lt_coe_iff.1 hx.2
private lemma bivNorm_lt_one (θ : ℝ × ℝ) {A : Set (ℝ × ℝ)} (hdisj : ∀ p ∈ A, 0 ≤ p.2 - p.1) :
    (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ).real A < 1 := by
  have := isProbabilityMeasure_bivariateLocationMeasure
    (isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ) θ
  have hm := measureReal_mono (μ := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ) θ)
    (show A ⊆ ({p : ℝ × ℝ | p.2 - p.1 ∈ Iio 0})ᶜ from
      fun p hp hneg ↦ not_le_of_gt (mem_Iio.1 hneg) (hdisj p hp)) (measure_ne_top _ _)
  rw [measureReal_compl (s := {p : ℝ × ℝ | p.2 - p.1 ∈ Iio 0})
    (measurableSet_Iio.preimage (measurable_snd.sub measurable_fst)), probReal_univ] at hm
  linarith [bivariateLocation_diff_Iio_zero_pos_bivariateNormalZeroPDF hσ₁ hσ₂ hρ θ]
end

end BivariateNormalSetup

section BivariateNormalEstimators

/-- Unrestricted PNLEE of `θ₁`: `X₁`. -/
def bivNormEst1PNLEE (p : ℝ × ℝ) : ℝ := p.1
/-- Pointwise unfolding lemma for `bivNormEst1PNLEE`. -/
@[simp] theorem bivNormEst1PNLEE_apply (p : ℝ × ℝ) : bivNormEst1PNLEE p = p.1 := by rfl
/-- Restricted MLE of `θ₁`: `X₁ - (1 - α) max(0, -D)`. -/
def bivNormEst1RMLE (α : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - (1 - α) * max 0 (-(p.2 - p.1))
/-- Pointwise unfolding lemma for `bivNormEst1RMLE`. -/
@[simp] theorem bivNormEst1RMLE_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1RMLE α p = p.1 - (1 - α) * max 0 (-(p.2 - p.1)) := by rfl
/-- Hwang–Peddada estimator of `θ₁`: `min(X₁, α X₁ + (1 - α) X₂)`. -/
def bivNormEst1HP (α : ℝ) (p : ℝ × ℝ) : ℝ := min p.1 (α * p.1 + (1 - α) * p.2)
/-- Pointwise unfolding lemma for `bivNormEst1HP`. -/
@[simp] theorem bivNormEst1HP_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1HP α p = min p.1 (α * p.1 + (1 - α) * p.2) := by rfl
/-- Equivariant form `bivNormEst1HP α p = p.1 - max 0 ((α - 1) * (p.2 - p.1))`. -/
theorem bivNormEst1HP_eq (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1HP α p = p.1 - max 0 ((α - 1) * (p.2 - p.1)) := by
  rw [bivNormEst1HP_apply, show α * p.1 + (1 - α) * p.2 = p.1 - (α - 1) * (p.2 - p.1) by ring]
  rcases le_or_gt 0 ((α - 1) * (p.2 - p.1)) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_self _ h)]
  · rw [max_eq_left h.le, min_eq_left (by linarith), sub_zero]
/-- For `α ≤ 1`, `bivNormEst1HP α = bivNormEst1RMLE α`. -/
theorem bivNormEst1HP_eq_RMLE_of_le_one {α : ℝ} (hα : α ≤ 1) :
    bivNormEst1HP α = bivNormEst1RMLE α := by
  ext p; rw [bivNormEst1HP_eq, bivNormEst1RMLE_apply, show (α - 1) * (p.2 - p.1) =
    (1 - α) * -(p.2 - p.1) by ring, mul_max_of_nonneg _ _ (sub_nonneg.2 hα), mul_zero]
/-- For `1 ≤ α`, `bivNormEst1HP α p = p.1 - (α - 1) * max 0 (p.2 - p.1)`. -/
theorem bivNormEst1HP_eq_of_one_le {α : ℝ} (hα : 1 ≤ α) (p : ℝ × ℝ) :
    bivNormEst1HP α p = p.1 - (α - 1) * max 0 (p.2 - p.1) := by
  rw [bivNormEst1HP_eq, mul_max_of_nonneg _ _ (sub_nonneg.2 hα), mul_zero]
/-- Tan–Peddada estimator of `θ₁`: `min(X₁, β(α) X₁ + (1 - β(α)) X₂)`. -/
def bivNormEst1PDT (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  min p.1 (bivNormBeta α * p.1 + (1 - bivNormBeta α) * p.2)
/-- Pointwise unfolding lemma for `bivNormEst1PDT`. -/
@[simp] theorem bivNormEst1PDT_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1PDT α p = min p.1 (bivNormBeta α * p.1 + (1 - bivNormBeta α) * p.2) := by rfl
/-- Equivariant form `bivNormEst1PDT α p = p.1 - (1 - bivNormBeta α) * max 0 (-(p.2 - p.1))`. -/
theorem bivNormEst1PDT_eq (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1PDT α p = p.1 - (1 - bivNormBeta α) * max 0 (-(p.2 - p.1)) := by
  rw [bivNormEst1PDT_apply, ← bivNormEst1HP_apply,
    bivNormEst1HP_eq_RMLE_of_le_one (bivNormBeta_le_one α), bivNormEst1RMLE_apply]
/-- Improved Hwang–Peddada estimator `α X₁ + (1 - α) X₂` for `α > 1`. -/
def bivNormEst1HPStar (α : ℝ) (p : ℝ × ℝ) : ℝ := α * p.1 + (1 - α) * p.2
/-- Pointwise unfolding lemma for `bivNormEst1HPStar`. -/
@[simp] theorem bivNormEst1HPStar_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1HPStar α p = α * p.1 + (1 - α) * p.2 := by rfl
/-- Equivariant form `bivNormEst1HPStar α p = p.1 - (-(1 - α) * (p.2 - p.1))`. -/
theorem bivNormEst1HPStar_eq (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst1HPStar α p = p.1 - (-(1 - α) * (p.2 - p.1)) := by
  rw [bivNormEst1HPStar_apply]; ring
/-- Parametric shrinkage profile `ψ_{1,ν}(t) = -(1 - ν) t` for `t ≤ 0`, `0` for `t > 0`. -/
def bivNormPsi1Nu (ν t : ℝ) : ℝ := if t ≤ 0 then -(1 - ν) * t else 0
/-- Pointwise unfolding lemma for `bivNormPsi1Nu`. -/
@[simp] theorem bivNormPsi1Nu_apply (ν t : ℝ) :
    bivNormPsi1Nu ν t = if t ≤ 0 then -(1 - ν) * t else 0 := by rfl
/-- Measurability of `bivNormPsi1Nu ν`. -/
theorem measurable_bivNormPsi1Nu (ν : ℝ) : Measurable (bivNormPsi1Nu ν) :=
  Measurable.ite measurableSet_Iic (measurable_const_mul _) measurable_const
/-- Parametric shrinkage profile `ψ_{1,ν}` for Case III(iv) (`α > 1`). -/
def bivNormPsi1NuCaseIIIiv (α ν t : ℝ) : ℝ := if t ≤ 0 then -(1 - ν) * t else -(1 - α) * t
/-- Pointwise unfolding lemma for `bivNormPsi1NuCaseIIIiv`. -/
@[simp] theorem bivNormPsi1NuCaseIIIiv_apply (α ν t : ℝ) : bivNormPsi1NuCaseIIIiv α ν t =
    if t ≤ 0 then -(1 - ν) * t else -(1 - α) * t := by rfl
/-- Measurability of `bivNormPsi1NuCaseIIIiv α ν`. -/
theorem measurable_bivNormPsi1NuCaseIIIiv (α ν : ℝ) : Measurable (bivNormPsi1NuCaseIIIiv α ν) :=
  Measurable.ite measurableSet_Iic (measurable_const_mul _) (measurable_const_mul _)
/-- Unrestricted PNLEE of `θ₂`: `X₂`. -/
def bivNormEst2PNLEE (p : ℝ × ℝ) : ℝ := p.2
/-- Pointwise unfolding lemma for `bivNormEst2PNLEE`. -/
@[simp] theorem bivNormEst2PNLEE_apply (p : ℝ × ℝ) : bivNormEst2PNLEE p = p.2 := by rfl
/-- Restricted MLE of `θ₂`: `X₂ + α max(0, -D)`. -/
def bivNormEst2RMLE (α : ℝ) (p : ℝ × ℝ) : ℝ := p.2 + α * max 0 (-(p.2 - p.1))
/-- Pointwise unfolding lemma for `bivNormEst2RMLE`. -/
@[simp] theorem bivNormEst2RMLE_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst2RMLE α p = p.2 + α * max 0 (-(p.2 - p.1)) := by rfl
/-- Hwang–Peddada estimator of `θ₂`: `X₂ + max(0, -α D)`. -/
def bivNormEst2HP (α : ℝ) (p : ℝ × ℝ) : ℝ := p.2 + max 0 (-α * (p.2 - p.1))
/-- Pointwise unfolding lemma for `bivNormEst2HP`. -/
@[simp] theorem bivNormEst2HP_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst2HP α p = p.2 + max 0 (-α * (p.2 - p.1)) := by rfl
/-- Tan–Peddada estimator of `θ₂`: `X₂ + β(α) max(0, -D)`. -/
def bivNormEst2PDT (α : ℝ) (p : ℝ × ℝ) : ℝ := p.2 + bivNormBeta α * max 0 (-(p.2 - p.1))
/-- Pointwise unfolding lemma for `bivNormEst2PDT`. -/
@[simp] theorem bivNormEst2PDT_apply (α : ℝ) (p : ℝ × ℝ) :
    bivNormEst2PDT α p = p.2 + bivNormBeta α * max 0 (-(p.2 - p.1)) := by rfl
/-- Improved estimator `δ*_{2,PNLEE}` for `θ₂` in Example 3.2.1. -/
def bivNormEst2PNLEEStar (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  if α ≤ 0 then min p.2 (α * p.1 + (1 - α) * p.2) else max p.2 (α * p.1 + (1 - α) * p.2)
/-- Pointwise unfolding lemma for `bivNormEst2PNLEEStar`. -/
@[simp] theorem bivNormEst2PNLEEStar_apply (α : ℝ) (p : ℝ × ℝ) : bivNormEst2PNLEEStar α p =
    if α ≤ 0 then min p.2 (α * p.1 + (1 - α) * p.2)
    else max p.2 (α * p.1 + (1 - α) * p.2) := by rfl
/-- For every `α : ℝ`, `bivNormEst2PNLEEStar α = bivNormEst2RMLE α`. -/
theorem bivNormEst2PNLEEStar_eq_bivNormEst2RMLE (α : ℝ) :
    bivNormEst2PNLEEStar α = bivNormEst2RMLE α := by
  ext p; rw [bivNormEst2PNLEEStar_apply, bivNormEst2RMLE_apply]
  split_ifs with hα <;> rcases le_or_gt (p.2 - p.1) 0 with hd | hd
  · rw [min_eq_right (by nlinarith), max_eq_right (neg_nonneg.2 hd)]; ring
  · rw [min_eq_left (by nlinarith), max_eq_left (neg_nonpos.2 hd.le)]; ring
  · rw [max_eq_right (by nlinarith [(not_le.1 hα).le]), max_eq_right (neg_nonneg.2 hd)]; ring
  · rw [max_eq_left (by nlinarith [(not_le.1 hα).le]), max_eq_left (neg_nonpos.2 hd.le)]; ring

end BivariateNormalEstimators

section Example311

/-- **Example 3.1.1, Case I (`0 ≤ α < 1`) equalities**: `HP = PDT = RMLE`. -/
theorem bivNorm_example311_caseI_eq {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    bivNormEst1HP α = bivNormEst1RMLE α ∧ bivNormEst1PDT α = bivNormEst1RMLE α :=
  ⟨bivNormEst1HP_eq_RMLE_of_le_one h1.le,
    by ext p; rw [bivNormEst1PDT_eq, bivNormEst1RMLE_apply, bivNormBeta_of_mem_Icc h0 h1.le]⟩
/-- **Example 3.1.1, Case II (`α = 1`) equalities**: `RMLE = HP = PDT = PNLEE`. -/
theorem bivNorm_example311_caseII_eq :
    bivNormEst1RMLE 1 = bivNormEst1PNLEE ∧ bivNormEst1HP 1 = bivNormEst1PNLEE ∧
      bivNormEst1PDT 1 = bivNormEst1PNLEE :=
  ⟨by ext p; simp, by ext p; simp,
    by ext p; rw [bivNormEst1PDT_eq, bivNormBeta_of_one_le le_rfl]; simp⟩
/-- **Example 3.1.1, Case III (`α > 1`) equalities**: `PDT = PNLEE` and `HP` form. -/
theorem bivNorm_example311_caseIII_eq {α : ℝ} (hα : 1 < α) :
    bivNormEst1PDT α = bivNormEst1PNLEE ∧
      ∀ p : ℝ × ℝ, bivNormEst1HP α p = p.1 - (α - 1) * max 0 (p.2 - p.1) :=
  ⟨by ext p; rw [bivNormEst1PDT_eq, bivNormBeta_of_one_le hα.le]; simp,
    bivNormEst1HP_eq_of_one_le hα.le⟩
/-- **Example 3.1.1, Case IV (`α < 0`) equalities**: `HP = RMLE` and `PDT` form. -/
theorem bivNorm_example311_caseIV_eq {α : ℝ} (hα : α < 0) :
    bivNormEst1HP α = bivNormEst1RMLE α ∧
      ∀ p : ℝ × ℝ, bivNormEst1PDT α p = p.1 - max 0 (-(p.2 - p.1)) :=
  ⟨bivNormEst1HP_eq_RMLE_of_le_one (hα.le.trans zero_le_one), fun p ↦ by
    rw [bivNormEst1PDT_eq, bivNormBeta_of_nonpos hα.le, sub_zero, one_mul]⟩

private lemma bivNormPsi1Nu_neg {ν t : ℝ} (ht : t < 0) : bivNormPsi1Nu ν t = -(1 - ν) * t :=
  by rw [bivNormPsi1Nu_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
private lemma bivNormPsi1Nu_nonneg {ν t : ℝ} (ht : 0 ≤ t) : bivNormPsi1Nu ν t = 0 := by
  rw [bivNormPsi1Nu_apply, ite_eq_right_iff.mpr fun h ↦ by simp [le_antisymm h ht]]

section
variable {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
  {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0)
include hσ₁ hσ₂ hρ hW hWc

private lemma est1_cor_lower (hα : bivNormAlpha σ₁ σ₂ ρ < 1) {ψ ψ₁₀ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ₁₀ : Measurable ψ₁₀)
    (hψ_lt : ∀ t < 0, ψ t < -(1 - bivNormAlpha σ₁ σ₂ ρ) * t)
    (hψ_ge : ∀ t ≥ 0, -(1 - bivNormAlpha σ₁ σ₂ ρ) * t ≤ ψ t)
    (hneg : ∀ t < 0, ψ t < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - bivNormAlpha σ₁ σ₂ ρ) * t)
    (hnonneg : ∀ t ≥ 0, ψ₁₀ t = ψ t) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  location_first_cor_lower (isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ) hW hWc
    (fun _ _ _ _ ↦
      hasStrictMedianNeighborhood_locCondMeasure1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ _ _) hψ hψ₁₀
    (fun _ _ _ _ ↦ by
      rw [locCondMedian1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]; nlinarith [sub_pos.2 hα])
    (fun _ ht ↦ hneg _ (not_le.1 (mt (hψ_ge _) (not_le.2 ht))))
    (fun _ ht ↦ hnonneg _ (not_lt.1 (mt (hψ_lt _) (not_lt.2 ht))))
    fun θ _ ↦ bivNorm_lt_one hσ₁ hσ₂ hρ θ fun _ hp ↦ not_lt.1 (mt (hψ_lt _) (not_lt.2 hp))

private lemma est1_cor_upper (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) {ψ ψ₁₀ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ₁₀ : Measurable ψ₁₀)
    (hψ_lt : ∀ t < 0, -(1 - bivNormAlpha σ₁ σ₂ ρ) * t < ψ t)
    (hψ_ge : ∀ t ≥ 0, ψ t ≤ -(1 - bivNormAlpha σ₁ σ₂ ρ) * t)
    (hneg : ∀ t < 0, -(1 - bivNormAlpha σ₁ σ₂ ρ) * t ≤ ψ₁₀ t ∧ ψ₁₀ t < ψ t)
    (hnonneg : ∀ t ≥ 0, ψ₁₀ t = ψ t) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  location_first_cor_upper (isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ) hW hWc
    (fun _ _ _ _ ↦
      hasStrictMedianNeighborhood_locCondMeasure1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ _ _) hψ hψ₁₀
    (fun _ _ _ _ ↦ by
      rw [locCondMedian1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]; nlinarith [sub_neg.2 hα])
    (fun _ ht ↦ hneg _ (not_le.1 (mt (hψ_ge _) (not_le.2 ht))))
    (fun _ ht ↦ hnonneg _ (not_lt.1 (mt (hψ_lt _) (not_lt.2 ht))))
    fun θ _ ↦ bivNorm_lt_one hσ₁ hσ₂ hρ θ fun _ hp ↦ not_lt.1 (mt (hψ_lt _) (not_lt.2 hp))

private lemma est1_pnlee_lt_one (hα : bivNormAlpha σ₁ σ₂ ρ < 1) {ψ₁₀ : ℝ → ℝ}
    (hψ₁₀ : Measurable ψ₁₀)
    (hneg : ∀ t < 0, 0 < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - bivNormAlpha σ₁ σ₂ ρ) * t)
    (hnonneg : ∀ t ≥ 0, ψ₁₀ t = 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1))
      bivNormEst1PNLEE := by
  rw [show bivNormEst1PNLEE = fun p : ℝ × ℝ ↦ p.1 - (0 : ℝ) by ext p; simp]
  exact est1_cor_lower hσ₁ hσ₂ hρ hW hWc hα measurable_const hψ₁₀
    (fun _ ht ↦ by nlinarith [sub_pos.2 hα]) (fun _ _ ↦ by nlinarith [sub_pos.2 hα])
    hneg hnonneg

private lemma est1_rmle_pnlee (hα : bivNormAlpha σ₁ σ₂ ρ < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (bivNormEst1RMLE (bivNormAlpha σ₁ σ₂ ρ))
      bivNormEst1PNLEE :=
  est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc hα
    ((measurable_const.max measurable_neg).const_mul _) (fun t ht ↦ by
      rw [max_eq_right (neg_pos.2 ht).le]; exact ⟨by nlinarith [sub_pos.2 hα], by nlinarith⟩)
    fun t ht ↦ by rw [max_eq_left (neg_nonpos.2 ht), mul_zero]

/-- **Example 3.1.1, Case I(i)**: for `0 ≤ α < 1`, `δ_{1,RMLE} = δ_{1,HP} = δ_{1,PDT}` dominates
`δ_{1,PNLEE} = X₁`. -/
theorem bivNorm_example311_caseI_i (h0 : 0 ≤ bivNormAlpha σ₁ σ₂ ρ)
    (h1 : bivNormAlpha σ₁ σ₂ ρ < 1) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    IsGenPitmanNearerEverywhere P L orderedLocationSet (bivNormEst1RMLE α) bivNormEst1PNLEE ∧
      IsGenPitmanNearerEverywhere P L orderedLocationSet (bivNormEst1HP α) bivNormEst1PNLEE ∧
      IsGenPitmanNearerEverywhere P L orderedLocationSet (bivNormEst1PDT α) bivNormEst1PNLEE :=
  let h := est1_rmle_pnlee hσ₁ hσ₂ hρ hW hWc h1
  let e := bivNorm_example311_caseI_eq h0 h1; ⟨h, e.1 ▸ h, e.2 ▸ h⟩

/-- **Example 3.1.1, Case I(ii)**: for `α < 1` (in particular Case I, `0 ≤ α < 1`), `X₁ - ψ₁₀(D)`
(`0 < ψ₁₀(t) ≤ -(1 - α) t` on `t < 0`, `ψ₁₀(t) = 0` on `t ≥ 0`, e.g. `ψ₁,ν` for `α ≤ ν < 1`)
dominates `X₁`. -/
theorem bivNorm_example311_caseI_ii (h1 : bivNormAlpha σ₁ σ₂ ρ < 1) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    (∀ {ψ₁₀ : ℝ → ℝ}, Measurable ψ₁₀ → (∀ t < 0, 0 < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - α) * t) →
      (∀ t ≥ 0, ψ₁₀ t = 0) → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) bivNormEst1PNLEE) ∧
    (∀ {ν : ℝ}, α ≤ ν → ν < 1 → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - bivNormPsi1Nu ν (p.2 - p.1)) bivNormEst1PNLEE) :=
  ⟨est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc h1, fun {ν} _ hν ↦
    est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc h1 (measurable_bivNormPsi1Nu _) (fun t ht ↦ by
        rw [bivNormPsi1Nu_neg ht]; exact ⟨by nlinarith [sub_pos.2 hν], by nlinarith⟩)
      fun _ ht ↦ bivNormPsi1Nu_nonneg ht⟩

/-- **Example 3.1.1, Case II (`α = 1`) optimality**: `X₁` (`= RMLE = HP = PDT`) is generalized
Pitman nearest among all measurable location equivariant estimators `X₁ - ψ(D)`. -/
theorem bivNorm_example311_caseII_nearest (hα : bivNormAlpha σ₁ σ₂ ρ = 1) :
    IsGenPitmanNearest (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet
      {δ : ℝ × ℝ → ℝ | ∃ ψ : ℝ → ℝ, Measurable ψ ∧ δ = fun p ↦ p.1 - ψ (p.2 - p.1)}
      bivNormEst1PNLEE := by
  have hf := isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ
  have hmed0 : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t →
      (0 : ℝ) ≤ locCondMedian1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t ∧
        locCondMedian1 (bivariateNormalZeroPDF σ₁ σ₂ ρ) lam t ≤ 0 := fun _ _ _ _ ↦ by
    rw [locCondMedian1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ, hα]; simp
  rw [isGenPitmanNearest_iff]; refine ⟨⟨0, measurable_const, by ext p; simp⟩, ?_⟩
  rintro δ ⟨ψ, hψ, rfl⟩
  have hc : bivNormEst1PNLEE = fun p ↦ p.1 - max 0 (min (ψ (p.2 - p.1)) 0) := by ext p; simp
  refine ⟨fun θ hθ ↦ hc ▸ location_first_shrinkage_gpn_ge_half hf hW hψ
    measurable_const measurable_const hmed0 hθ, fun ⟨θ₀, hθ₀, hne⟩ ↦ ⟨θ₀, hθ₀, ?_⟩⟩
  have hS : MeasurableSet {t : ℝ | ψ t ≠ 0} := (hψ (measurableSet_singleton 0)).compl
  have hτ := bivNormTauSq_toNNReal_ne_zero hσ₁ hσ₂ hρ
  have hvol : volume {t | ψ t ≠ 0} ≠ 0 := fun h ↦ hne <| by
    have := isProbabilityMeasure_bivariateLocationMeasure hf θ₀
    have heq := bivariateLocation_diff_measureReal_bivariateNormalZeroPDF hσ₁ hσ₂ hρ θ₀ hS
    rw [measureReal_def, measureReal_def, gaussianReal_absolutelyContinuous _ hτ h,
      ENNReal.toReal_zero, ENNReal.toReal_eq_zero_iff] at heq
    simpa [eq_sub_iff_add_eq] using heq.resolve_right (measure_ne_top _ _)
  rw [hc]; refine (isGenPitmanNearerEverywhere_iff _ _ _ _ _).1
    (location_first_shrinkage hf hW hWc (fun _ _ _ _ ↦
      hasStrictMedianNeighborhood_locCondMeasure1_bivariateNormalZeroPDF hσ₁ hσ₂ hρ _ _)
      hψ (l := fun _ ↦ 0) (u := fun _ ↦ 0) measurable_const measurable_const hmed0
      fun θ _ ↦ ?_) θ₀ hθ₀
  have := isProbabilityMeasure_bivariateLocationMeasure hf θ
  rw [show {p : ℝ × ℝ | (0 : ℝ) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ 0} =
      ({p : ℝ × ℝ | p.2 - p.1 ∈ {t | ψ t ≠ 0}})ᶜ by ext p; simp [le_antisymm_iff, and_comm],
    measureReal_compl (s := {p : ℝ × ℝ | p.2 - p.1 ∈ {t | ψ t ≠ 0}})
      (hS.preimage (measurable_snd.sub measurable_fst)), probReal_univ,
    bivariateLocation_diff_measureReal_bivariateNormalZeroPDF hσ₁ hσ₂ hρ θ hS, measureReal_def]
  exact sub_lt_self 1 (ENNReal.toReal_pos
    (fun h ↦ hvol (gaussianReal_absolutelyContinuous' _ hτ h)) (measure_ne_top _ _))

/-- **Example 3.1.1, Case III(iii)**: for `α > 1`, `X₁ - ψ₁₀(D)` (`-(1 - α) t ≤ ψ₁₀(t) < 0` on
`t < 0`, `ψ₁₀(t) = 0` on `t ≥ 0`, e.g. `ψ₁,ν` for `1 < ν ≤ α`) dominates `X₁`. -/
theorem bivNorm_example311_caseIII_iii (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    (∀ {ψ₁₀ : ℝ → ℝ}, Measurable ψ₁₀ → (∀ t < 0, -(1 - α) * t ≤ ψ₁₀ t ∧ ψ₁₀ t < 0) →
      (∀ t ≥ 0, ψ₁₀ t = 0) → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) bivNormEst1PNLEE) ∧
    (∀ {ν : ℝ}, 1 < ν → ν ≤ α → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - bivNormPsi1Nu ν (p.2 - p.1)) bivNormEst1PNLEE) := by
  rw [show bivNormEst1PNLEE = fun p : ℝ × ℝ ↦ p.1 - (0 : ℝ) by ext p; simp]
  let hgen {ψ₁₀ : ℝ → ℝ} (hm : Measurable ψ₁₀)
      (h1 : ∀ t < 0, -(1 - bivNormAlpha σ₁ σ₂ ρ) * t ≤ ψ₁₀ t ∧ ψ₁₀ t < 0)
      (h2 : ∀ t ≥ 0, ψ₁₀ t = 0) :=
    est1_cor_upper hσ₁ hσ₂ hρ hW hWc hα measurable_const hm
      (fun _ _ ↦ by nlinarith [sub_neg.2 hα]) (fun _ _ ↦ by nlinarith [sub_neg.2 hα]) h1 h2
  refine ⟨hgen, fun {ν} h1 _ ↦ hgen (measurable_bivNormPsi1Nu ν) (fun t ht ↦ by
      rw [bivNormPsi1Nu_neg ht]; exact ⟨by nlinarith, by nlinarith [sub_neg.2 h1]⟩)
    fun _ ht ↦ bivNormPsi1Nu_nonneg ht⟩

/-- **Example 3.1.1, Case III(i)**: for `α > 1`, `δ_{1,RMLE}` dominates `δ_{1,PDT}`
(`= δ_{1,PNLEE}`). -/
theorem bivNorm_example311_caseIII_i (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (bivNormEst1RMLE (bivNormAlpha σ₁ σ₂ ρ))
      (bivNormEst1PDT (bivNormAlpha σ₁ σ₂ ρ)) :=
  (bivNorm_example311_caseIII_eq hα).1.symm ▸
    (bivNorm_example311_caseIII_iii hσ₁ hσ₂ hρ hW hWc hα).1
      ((measurable_const.max measurable_neg).const_mul _) (fun t ht ↦ by
        rw [max_eq_right (neg_pos.2 ht).le]; exact ⟨by nlinarith, by nlinarith [sub_neg.2 hα]⟩)
      fun t ht ↦ by rw [max_eq_left (neg_nonpos.2 ht), mul_zero]

/-- **Example 3.1.1, Case III(iv) (repaired)**: for `α > 1`, `X₁ - ψ₁₀(D)` (`-(1 - α) t ≤ ψ₁₀ < 0`
on `t < 0`, `ψ₁₀ = -(1 - α) t` on `t ≥ 0`, e.g. `bivNormPsi1NuCaseIIIiv`) dominates `δ_{1,HP}`. -/
theorem bivNorm_example311_caseIII_iv (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    (∀ {ψ₁₀ : ℝ → ℝ}, Measurable ψ₁₀ → (∀ t < 0, -(1 - α) * t ≤ ψ₁₀ t ∧ ψ₁₀ t < 0) →
      (∀ t ≥ 0, ψ₁₀ t = -(1 - α) * t) → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1HP α)) ∧
    (∀ {ν : ℝ}, 1 < ν → ν ≤ α → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - bivNormPsi1NuCaseIIIiv α ν (p.2 - p.1)) (bivNormEst1HP α)) := by
  dsimp only; rw [show bivNormEst1HP (bivNormAlpha σ₁ σ₂ ρ) =
      fun p : ℝ × ℝ ↦ p.1 - (-(1 - bivNormAlpha σ₁ σ₂ ρ) * max 0 (p.2 - p.1)) by
    ext p; rw [(bivNorm_example311_caseIII_eq hα).2]; ring]
  let hgen {ψ₁₀ : ℝ → ℝ} (hm : Measurable ψ₁₀)
      (h1 : ∀ t < 0, -(1 - bivNormAlpha σ₁ σ₂ ρ) * t ≤ ψ₁₀ t ∧ ψ₁₀ t < 0)
      (h2 : ∀ t ≥ 0, ψ₁₀ t = -(1 - bivNormAlpha σ₁ σ₂ ρ) * t) :=
    est1_cor_upper hσ₁ hσ₂ hρ hW hWc hα ((measurable_const.max measurable_id').const_mul _) hm
      (fun t ht ↦ by rw [max_eq_left ht.le, mul_zero]; nlinarith [sub_neg.2 hα])
      (fun t ht ↦ by rw [max_eq_right ht])
      (fun t ht ↦ by rw [max_eq_left ht.le, mul_zero]; exact h1 t ht)
      fun t ht ↦ by rw [max_eq_right ht, h2 t ht]
  exact ⟨hgen, fun {ν} h1 _ ↦ hgen (measurable_bivNormPsi1NuCaseIIIiv _ ν) (fun t ht ↦ by
      rw [bivNormPsi1NuCaseIIIiv_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
      exact ⟨by nlinarith, by nlinarith [sub_neg.2 h1]⟩) fun t ht ↦ by
    rw [bivNormPsi1NuCaseIIIiv_apply, ite_eq_right_iff.mpr fun h ↦ by simp [le_antisymm h ht]]⟩

/-- **Example 3.1.1, Case III(ii)**: for `α > 1`, `δ*_{1,HP}(X) = α X₁ + (1 - α) X₂` dominates
`δ_{1,HP}`. -/
theorem bivNorm_example311_caseIII_ii (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (bivNormEst1HPStar (bivNormAlpha σ₁ σ₂ ρ))
      (bivNormEst1HP (bivNormAlpha σ₁ σ₂ ρ)) :=
  (funext (bivNormEst1HPStar_eq _)).symm ▸ (bivNorm_example311_caseIII_iv hσ₁ hσ₂ hρ hW hWc hα).1
    (measurable_const_mul _) (fun _ _ ↦ ⟨le_rfl, by nlinarith [sub_neg.2 hα]⟩) fun _ _ ↦ rfl

/-- **Example 3.1.1, Case IV(i)**: for `α < 0`, `δ_{1,RMLE}` (`= δ_{1,HP}`) and `δ_{1,PDT}`
dominate `δ_{1,PNLEE} = X₁`. -/
theorem bivNorm_example311_caseIV_i (hα : bivNormAlpha σ₁ σ₂ ρ < 0) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    IsGenPitmanNearerEverywhere P L orderedLocationSet (bivNormEst1RMLE α) bivNormEst1PNLEE ∧
      IsGenPitmanNearerEverywhere P L orderedLocationSet (bivNormEst1PDT α) bivNormEst1PNLEE := by
  refine ⟨est1_rmle_pnlee hσ₁ hσ₂ hρ hW hWc (hα.trans zero_lt_one), ?_⟩
  rw [funext (bivNorm_example311_caseIV_eq hα).2]
  exact est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc (hα.trans zero_lt_one)
    (measurable_const.max measurable_neg)
    (fun t ht ↦ by rw [max_eq_right (neg_pos.2 ht).le]; exact ⟨neg_pos.2 ht, by nlinarith⟩)
    fun _ ht ↦ max_eq_left (neg_nonpos.2 ht)

/-- **Example 3.1.1, Case IV(iii)**: for `α < 0`, `X₁ - ψ₁₀(D)` (`0 < ψ₁₀(t) ≤ -(1 - α) t` on
`t < 0`, `ψ₁₀(t) = 0` on `t ≥ 0`, e.g. `ψ₁,ν` for `α ≤ ν < 0`) dominates `X₁`. -/
theorem bivNorm_example311_caseIV_iii (hα : bivNormAlpha σ₁ σ₂ ρ < 0) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    (∀ {ψ₁₀ : ℝ → ℝ}, Measurable ψ₁₀ → (∀ t < 0, 0 < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - α) * t) →
      (∀ t ≥ 0, ψ₁₀ t = 0) → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) bivNormEst1PNLEE) ∧
    (∀ {ν : ℝ}, α ≤ ν → ν < 0 → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - bivNormPsi1Nu ν (p.2 - p.1)) bivNormEst1PNLEE) :=
  ⟨est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc (hα.trans zero_lt_one), fun {ν} _ hν ↦
    est1_pnlee_lt_one hσ₁ hσ₂ hρ hW hWc (hα.trans zero_lt_one) (measurable_bivNormPsi1Nu _)
      (fun t ht ↦ by rw [bivNormPsi1Nu_neg ht]; exact
        ⟨by nlinarith [sub_pos.2 (hν.trans zero_lt_one)], by nlinarith⟩)
      fun _ ht ↦ bivNormPsi1Nu_nonneg ht⟩

/-- **Example 3.1.1, Case IV(iv) (repaired)**: for `α < 0`, `X₁ - ψ₁₀(D)` (`-t < ψ₁₀ ≤ -(1 - α) t`
on `t < 0`, `ψ₁₀ = 0` on `t ≥ 0`, e.g. `ψ₁,ν` for `α ≤ ν < 0`) dominates `δ_{1,PDT}`. -/
theorem bivNorm_example311_caseIV_iv (hα : bivNormAlpha σ₁ σ₂ ρ < 0) :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ)
    let L := fun (θ : ℝ × ℝ) (a : ℝ) ↦ W (a - θ.1); let α := bivNormAlpha σ₁ σ₂ ρ
    (∀ {ψ₁₀ : ℝ → ℝ}, Measurable ψ₁₀ → (∀ t < 0, -t < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - α) * t) →
      (∀ t ≥ 0, ψ₁₀ t = 0) → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1PDT α)) ∧
    (∀ {ν : ℝ}, α ≤ ν → ν < 0 → IsGenPitmanNearerEverywhere P L orderedLocationSet
        (fun p ↦ p.1 - bivNormPsi1Nu ν (p.2 - p.1)) (bivNormEst1PDT α)) := by
  dsimp only; rw [funext (bivNorm_example311_caseIV_eq hα).2]
  let hgen {ψ₁₀ : ℝ → ℝ} (hm : Measurable ψ₁₀)
      (h1 : ∀ t < 0, -t < ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - bivNormAlpha σ₁ σ₂ ρ) * t)
      (h2 : ∀ t ≥ 0, ψ₁₀ t = 0) :=
    est1_cor_lower hσ₁ hσ₂ hρ hW hWc (hα.trans zero_lt_one)
      (measurable_const.max measurable_neg) hm
      (fun t ht ↦ by rw [max_eq_right (neg_pos.2 ht).le]; nlinarith)
      (fun t ht ↦ by rw [max_eq_left (neg_nonpos.2 ht)]; nlinarith)
      (fun t ht ↦ by rw [max_eq_right (neg_pos.2 ht).le]; exact h1 t ht)
      fun t ht ↦ by rw [h2 t ht, max_eq_left (neg_nonpos.2 ht)]
  exact ⟨hgen, fun {ν} _ _ ↦ hgen (measurable_bivNormPsi1Nu ν)
    (fun t ht ↦ by rw [bivNormPsi1Nu_neg ht]; exact ⟨by nlinarith, by nlinarith⟩)
    fun _ ht ↦ bivNormPsi1Nu_nonneg ht⟩

/-- **Example 3.1.1, Case IV(ii)**: for `α < 0`, `δ_{1,RMLE}` (`= δ_{1,HP}`) dominates
`δ_{1,PDT}`. -/
theorem bivNorm_example311_caseIV_ii (hα : bivNormAlpha σ₁ σ₂ ρ < 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (bivNormEst1RMLE (bivNormAlpha σ₁ σ₂ ρ))
      (bivNormEst1PDT (bivNormAlpha σ₁ σ₂ ρ)) :=
  (bivNorm_example311_caseIV_iv hσ₁ hσ₂ hρ hW hWc hα).1
    ((measurable_const.max measurable_neg).const_mul _)
    (fun t ht ↦ by rw [max_eq_right (neg_pos.2 ht).le]; exact ⟨by nlinarith, by nlinarith⟩)
    fun t ht ↦ by rw [max_eq_left (neg_nonpos.2 ht), mul_zero]

end

end Example311

section Example321

/-- **Example 3.2.1**: when `α ≠ 0` (`README.md#formalization-notes` #3), `δ*_{2,PNLEE}`
(`= δ_{2,RMLE}`) dominates
`δ_{2,PNLEE} = X₂` everywhere for `θ₂`. -/
theorem bivNorm_example321_pnleeStar_nearer {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (hα : bivNormAlpha σ₁ σ₂ ρ ≠ 0) {W : ℝ → ℝ}
    (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.2)) orderedLocationSet (bivNormEst2PNLEEStar (bivNormAlpha σ₁ σ₂ ρ))
      bivNormEst2PNLEE := by
  have hf := isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ
  rw [bivNormEst2PNLEEStar_eq_bivNormEst2RMLE,
    show bivNormEst2PNLEE = fun p : ℝ × ℝ ↦ p.2 - (0 : ℝ) by ext p; simp]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [show bivNormEst2RMLE (bivNormAlpha σ₁ σ₂ ρ) =
        fun p : ℝ × ℝ ↦ p.2 - max (bivNormAlpha σ₁ σ₂ ρ * (p.2 - p.1)) 0 by
      ext p; rw [bivNormEst2RMLE_apply]; rcases le_or_gt (p.2 - p.1) 0 with h | h
      · rw [max_eq_right (neg_nonneg.2 h), max_eq_left (by nlinarith)]; ring
      · rw [max_eq_left (neg_nonpos.2 h.le), max_eq_right (by nlinarith)]; ring]
    exact location_second_pnlee_nearer_lower hf hW hWc (fun _ _ _ _ ↦
        hasStrictMedianNeighborhood_locCondMeasure2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ _ _) 0
      (measurable_const_mul _)
      (fun _ _ _ _ ↦ by rw [locCondMedian2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]; nlinarith)
      fun θ _ ↦ bivNorm_lt_one hσ₁ hσ₂ hρ θ fun p hp ↦ by dsimp at hp; nlinarith
  · rw [show bivNormEst2RMLE (bivNormAlpha σ₁ σ₂ ρ) =
        fun p : ℝ × ℝ ↦ p.2 - min 0 (bivNormAlpha σ₁ σ₂ ρ * (p.2 - p.1)) by
      ext p; rw [bivNormEst2RMLE_apply]; rcases le_or_gt (p.2 - p.1) 0 with h | h
      · rw [max_eq_right (neg_nonneg.2 h), min_eq_right (by nlinarith)]; ring
      · rw [max_eq_left (neg_nonpos.2 h.le), min_eq_left (by nlinarith)]; ring]
    exact location_second_pnlee_nearer_upper hf hW hWc (fun _ _ _ _ ↦
        hasStrictMedianNeighborhood_locCondMeasure2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ _ _) 0
      (measurable_const_mul _)
      (fun _ _ _ _ ↦ by rw [locCondMedian2_bivariateNormalZeroPDF hσ₁ hσ₂ hρ]; nlinarith)
      fun θ _ ↦ bivNorm_lt_one hσ₁ hσ₂ hρ θ fun p hp ↦ by dsimp at hp; nlinarith

/-- **Example 3.2.1 (`δ_{2,RMLE}` form)**: for `α ≠ 0`, `δ_{2,RMLE}` dominates `δ_{2,PNLEE}`. -/
theorem bivNorm_example321_rmle_nearer {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (hα : bivNormAlpha σ₁ σ₂ ρ ≠ 0) {W : ℝ → ℝ}
    (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - θ.2)) orderedLocationSet (bivNormEst2RMLE (bivNormAlpha σ₁ σ₂ ρ))
      bivNormEst2PNLEE :=
  (bivNormEst2PNLEEStar_eq_bivNormEst2RMLE _).symm ▸
    bivNorm_example321_pnleeStar_nearer hσ₁ hσ₂ hρ hα hW hWc

/-- Boundary coincidence for `α = 0` (`README.md#formalization-notes` #3):
`δ*_{2,PNLEE} = δ_{2,PNLEE}`. -/
theorem bivNormEst2PNLEEStar_zero : bivNormEst2PNLEEStar 0 = bivNormEst2PNLEE := by ext p; simp

end Example321

end Papers.arxiv_2209_10803

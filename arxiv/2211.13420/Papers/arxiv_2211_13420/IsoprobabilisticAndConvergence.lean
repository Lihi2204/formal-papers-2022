module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Probability.Distributions.Scheffe
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.LogNormal.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Isoprobabilistic Transformations and Density-to-Distribution Convergence

Formalization of the probabilistic transformations and density-estimation / convergence criteria
used in Xiaoshu Zeng and Roger Ghanem, *Projection pursuit adaptation on polynomial chaos
expansions* (`arXiv:2211.13420`, `PPA.tex`):

## Main declarations

1. **Isoprobabilistic transformations (Section 3.1, line 457)**:
   - `Papers.«arxiv-2211.13420».toStandardGaussian`,
     `Papers.«arxiv-2211.13420».map_toStandardGaussian`,
     `Papers.«arxiv-2211.13420».hasLaw_toStandardGaussian`,
     `Papers.«arxiv-2211.13420».toStandardGaussianPi`,
     `Papers.«arxiv-2211.13420».map_toStandardGaussianPi`,
     `Papers.«arxiv-2211.13420».hasLaw_toStandardGaussianPi`,
     `Papers.«arxiv-2211.13420».map_toStandardGaussian_uniformMeasure`,
     `Papers.«arxiv-2211.13420».map_toStandardGaussian_logNormalMeasure`,
     `Papers.«arxiv-2211.13420».toStandardGaussian_normalToUniform`,
     `Papers.«arxiv-2211.13420».toStandardGaussian_normalToLogNormal`: forward inverse-CDF
     isoprobabilistic transformations mapping atomless (and uniform/lognormal) inputs to
     standard Gaussian variables.
   - `Papers.«arxiv-2211.13420».normalToUniform`,
     `Papers.«arxiv-2211.13420».quantile_uniformMeasure_cdf_gaussianReal`,
     `Papers.«arxiv-2211.13420».map_normalToUniform`,
     `Papers.«arxiv-2211.13420».hasLaw_normalToUniform`: mapping a standard Gaussian random
     variable to `TauCeti.Probability.uniformMeasure a b`.
   - `Papers.«arxiv-2211.13420».normalToLogNormal`,
     `Papers.«arxiv-2211.13420».quantile_logNormalMeasure_cdf_gaussianReal`,
     `Papers.«arxiv-2211.13420».map_normalToLogNormal`,
     `Papers.«arxiv-2211.13420».hasLaw_normalToLogNormal`: mapping a standard Gaussian random
     variable to `TauCeti.Probability.logNormalMeasure`.
   - `Papers.«arxiv-2211.13420».logNormalVarianceFromCV`,
     `Papers.«arxiv-2211.13420».logNormalLocationFromMeanCV`,
     `Papers.«arxiv-2211.13420».integral_id_logNormalMeasure_fromMeanCV`,
     `Papers.«arxiv-2211.13420».variance_id_logNormalMeasure_fromMeanCV`,
     `Papers.«arxiv-2211.13420».hasLaw_normalToLogNormal_fromMeanCV`: moment-matching lognormal
     parameterization from mean $\mu > 0$ and coefficient of variation $\mathrm{cv} > 0$.
2. **Relative $\ell^2$ difference, Gaussian KDE, and $L^2(\mathbb{R})$-to-law convergence
   (lines 319–321, 601–604, 624)**:
   - `Papers.«arxiv-2211.13420».relL2Diff`,
     `Papers.«arxiv-2211.13420».relL2Diff_eq_l2GridNorm_div`: relative discrete $\ell^2$
     difference via `NumericalAnalysis.relativeL2Error`.
   - `Papers.«arxiv-2211.13420».isDensityKernel_gaussianPDFReal`,
     `Papers.«arxiv-2211.13420».isSecondOrderKernel_gaussianPDFReal`,
     `Papers.«arxiv-2211.13420».memLp_parzenRosenblattKDE_gaussian`: Gaussian kernel verification
     for `ProbabilityTheory.parzenRosenblattKDE`.
   - `Papers.«arxiv-2211.13420».tendsto_l1_of_l2_density`,
     `Papers.«arxiv-2211.13420».tendsto_uniform_cdf_of_l1_density`,
     `Papers.«arxiv-2211.13420».tendsto_l1_and_cdf_and_law_of_l2_density`,
     `Papers.«arxiv-2211.13420».tendsto_law_parzenRosenblattKDE_gaussian_of_l2`: $L^2(\mathbb{R})$
     PDF convergence implies $L^1(\mathbb{R})$ PDF convergence, uniform CDF convergence, and
     weak convergence in `ProbabilityMeasure ℝ`.

## Source correspondence

From `PPA.tex` (compiled text before `\end{document}`):
- Line 457: `toStandardGaussian`, `toStandardGaussianPi`, `hasLaw_toStandardGaussian`,
  `hasLaw_toStandardGaussianPi`, `normalToUniform`, `normalToLogNormal`,
  `hasLaw_normalToUniform`, `hasLaw_normalToLogNormal`.
- Lines 319–321, 601: `isDensityKernel_gaussianPDFReal`, `isSecondOrderKernel_gaussianPDFReal`,
  `memLp_parzenRosenblattKDE_gaussian`.
- Lines 602–604: `relL2Diff`, `relL2Diff_eq_l2GridNorm_div`.
- Line 624: `tendsto_l1_and_cdf_and_law_of_l2_density`,
  `tendsto_law_parzenRosenblattKDE_gaussian_of_l2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_13420

/-! ### 1. Inverse transform and Gaussian isoprobabilistic transformations -/

section IsoprobabilisticTransforms

/-- Gaussian-to-uniform isoprobabilistic transformation mapping a standard Gaussian coordinate to
the uniform distribution on `(a, b]` via `a + (b - a) * Φ(x)`. -/
def normalToUniform (a b x : ℝ) : ℝ :=
  a + (b - a) * cdf (gaussianReal 0 1) x

/-- Definitional equation for `normalToUniform`. -/
lemma normalToUniform_def (a b : ℝ) :
    normalToUniform a b = fun x ↦ a + (b - a) * cdf (gaussianReal 0 1) x := rfl

/-- Pointwise evaluation of `normalToUniform`. -/
@[simp, grind =]
lemma normalToUniform_apply (a b x : ℝ) :
    normalToUniform a b x = a + (b - a) * cdf (gaussianReal 0 1) x := rfl

/-- Borel measurability of `normalToUniform a b`. -/
@[fun_prop]
lemma measurable_normalToUniform (a b : ℝ) : Measurable (normalToUniform a b) := by
  rw [normalToUniform_def]
  exact measurable_const.add (measurable_const.mul (cdf (gaussianReal 0 1)).mono.measurable)

/-- Continuity of `normalToUniform a b`. -/
lemma continuous_normalToUniform (a b : ℝ) : Continuous (normalToUniform a b) := by
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [normalToUniform_def]
  exact continuous_const.add
    (continuous_const.mul (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)))

/-- For `a < b`, `normalToUniform a b` maps every real number into the open interval `(a, b)`. -/
lemma normalToUniform_mem_Ioo {a b : ℝ} (hab : a < b) (x : ℝ) :
    normalToUniform a b x ∈ Ioo a b := by
  have h0 : 0 < cdf (gaussianReal 0 1) x := cdf_gaussianReal_pos 0 one_ne_zero x
  have h1 : cdf (gaussianReal 0 1) x < 1 := cdf_gaussianReal_lt_one 0 one_ne_zero x
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [normalToUniform_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `a < b`, `normalToUniform a b` is strictly increasing on `ℝ`. -/
lemma strictMono_normalToUniform {a b : ℝ} (hab : a < b) : StrictMono (normalToUniform a b) := by
  intro x y hxy
  rw [normalToUniform_apply, normalToUniform_apply]
  have hcdf : cdf (gaussianReal 0 1) x < cdf (gaussianReal 0 1) y :=
    strictMono_cdf_gaussianReal 0 one_ne_zero hxy
  nlinarith [sub_pos.mpr hab]

/-- Inverse-transform identification: `normalToUniform a b` is the composition of the uniform
quantile function with the standard Gaussian CDF. -/
theorem quantile_uniformMeasure_cdf_gaussianReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    (uniformMeasure a b).quantile (cdf (gaussianReal 0 1) x) = normalToUniform a b x := by
  have hu : cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  rw [quantile_uniformMeasure hab hu, normalToUniform_apply]

/-- Pushforward law of `normalToUniform a b`: when `a < b`, it transports the standard Gaussian
law `gaussianReal 0 1` to `uniformMeasure a b`. -/
theorem map_normalToUniform {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1).map (normalToUniform a b) = uniformMeasure a b := by
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hcdf : (gaussianReal 0 1).map (cdf (gaussianReal 0 1)) = volume.restrict (Icc 0 1) :=
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1)
  have hu01 : uniformMeasure (0 : ℝ) 1 = volume.restrict (Icc 0 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hcomp : normalToUniform a b = (fun y : ℝ ↦ a + (b - a) * y) ∘ cdf (gaussianReal 0 1) := by
    ext x
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (cdf (gaussianReal 0 1)).mono.measurable, hcdf,
    ← hu01, map_uniformMeasure_affine hab]

/-- If `X` has standard Gaussian law `gaussianReal 0 1` under `P` and `a < b`, then
`normalToUniform a b (X ω)` has law `uniformMeasure a b` under `P`. -/
theorem hasLaw_normalToUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) {a b : ℝ} (hab : a < b) :
    HasLaw (fun ω ↦ normalToUniform a b (X ω)) (uniformMeasure a b) P := by
  have hmap : HasLaw (normalToUniform a b) (uniformMeasure a b) (gaussianReal 0 1) :=
    ⟨(measurable_normalToUniform a b).aemeasurable, map_normalToUniform hab⟩
  exact hmap.fun_comp hX

/-- Gaussian-to-lognormal isoprobabilistic transformation `x ↦ exp (m + σ * x)`. -/
def normalToLogNormal (m σ x : ℝ) : ℝ :=
  Real.exp (m + σ * x)

/-- Definitional equation for `normalToLogNormal`. -/
lemma normalToLogNormal_def (m σ : ℝ) :
    normalToLogNormal m σ = fun x ↦ Real.exp (m + σ * x) := rfl

/-- Pointwise evaluation of `normalToLogNormal`. -/
@[simp, grind =]
lemma normalToLogNormal_apply (m σ x : ℝ) :
    normalToLogNormal m σ x = Real.exp (m + σ * x) := rfl

/-- Borel measurability of `normalToLogNormal m σ`. -/
@[fun_prop]
lemma measurable_normalToLogNormal (m σ : ℝ) : Measurable (normalToLogNormal m σ) := by
  rw [normalToLogNormal_def]
  fun_prop

/-- Continuity of `normalToLogNormal m σ`. -/
lemma continuous_normalToLogNormal (m σ : ℝ) : Continuous (normalToLogNormal m σ) := by
  rw [normalToLogNormal_def]
  fun_prop

/-- Positivity of `normalToLogNormal m σ x`. -/
lemma normalToLogNormal_pos (m σ x : ℝ) : 0 < normalToLogNormal m σ x := by
  rw [normalToLogNormal_apply]
  exact Real.exp_pos _

/-- For `0 < σ`, `normalToLogNormal m σ` is strictly increasing on `ℝ`. -/
lemma strictMono_normalToLogNormal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (normalToLogNormal m σ) := by
  intro x y hxy
  rw [normalToLogNormal_apply, normalToLogNormal_apply, Real.exp_lt_exp]
  nlinarith

/-- Inverse-transform identification: for `0 ≤ σ`, `normalToLogNormal m σ` equals the lognormal
quantile function composed with the standard Gaussian CDF. -/
theorem quantile_logNormalMeasure_cdf_gaussianReal (m : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩).quantile (cdf (gaussianReal 0 1) x) =
      normalToLogNormal m σ x := by
  have hu : cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  have herf : Real.erfInv (2 * cdf (gaussianReal 0 1) x - 1) = x / √2 := by
    rw [cdf_gaussianReal_zero_one]
    have hring : 2 * ((1 + TauCeti.Real.erf (x / √2)) / 2) - 1 = TauCeti.Real.erf (x / √2) := by
      ring
    rw [hring, Real.erfInv_erf]
  rw [quantile_logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩ hu, herf, normalToLogNormal_apply]
  congr 1
  have hsqrt : √(2 * σ ^ 2) = √2 * σ := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ]
  change m + √(2 * σ ^ 2) * (x / √2) = m + σ * x
  rw [hsqrt]
  field_simp

/-- Pushforward law of `normalToLogNormal m σ`: it transports the standard Gaussian law
`gaussianReal 0 1` to `logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem map_normalToLogNormal (m σ : ℝ) :
    (gaussianReal 0 1).map (normalToLogNormal m σ) =
      logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have hcomp : normalToLogNormal m σ = Real.exp ∘ (fun x : ℝ ↦ m + σ * x) := rfl
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ m + σ * x) =
      gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
  rw [hcomp, ← Measure.map_map measurable_exp (by fun_prop), hmap,
    ← logNormalMeasure_map_exp m ⟨σ ^ 2, sq_nonneg σ⟩]

/-- If `X` has standard Gaussian law `gaussianReal 0 1` under `P`, then
`normalToLogNormal m σ (X ω)` has law `logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩` under `P`.
(This holds for every `σ : ℝ`, including `0 ≤ σ`.) -/
theorem hasLaw_normalToLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (m σ : ℝ) :
    HasLaw (fun ω ↦ normalToLogNormal m σ (X ω))
      (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  have hmap : HasLaw (normalToLogNormal m σ)
      (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal 0 1) :=
    ⟨(measurable_normalToLogNormal m σ).aemeasurable, map_normalToLogNormal m σ⟩
  exact hmap.fun_comp hX

/-- Log-variance parameter `v = log (1 + cv ^ 2)` determined by coefficient of variation `cv`. -/
def logNormalVarianceFromCV (cv : ℝ) : ℝ≥0 :=
  ⟨Real.log (1 + cv ^ 2), Real.log_nonneg (by linarith [sq_nonneg cv])⟩

/-- Definitional expansion of `logNormalVarianceFromCV`. -/
lemma logNormalVarianceFromCV_def (cv : ℝ) :
    logNormalVarianceFromCV cv =
      ⟨Real.log (1 + cv ^ 2), Real.log_nonneg (by linarith [sq_nonneg cv])⟩ := rfl

/-- Real coercion of `logNormalVarianceFromCV cv`. -/
@[simp, grind =]
lemma logNormalVarianceFromCV_coe (cv : ℝ) :
    (logNormalVarianceFromCV cv : ℝ) = Real.log (1 + cv ^ 2) := rfl

/-- Positivity of `logNormalVarianceFromCV cv` when `0 < cv`. -/
lemma logNormalVarianceFromCV_pos {cv : ℝ} (hcv : 0 < cv) :
    0 < logNormalVarianceFromCV cv := by
  rw [← NNReal.coe_pos, logNormalVarianceFromCV_coe]
  exact Real.log_pos (by nlinarith)

/-- Log-mean parameter `m = log μ - log (1 + cv ^ 2) / 2` determined by target mean `μ` and
coefficient of variation `cv`. -/
def logNormalLocationFromMeanCV (μ cv : ℝ) : ℝ :=
  Real.log μ - (logNormalVarianceFromCV cv : ℝ) / 2

/-- Definitional equation for `logNormalLocationFromMeanCV`. -/
lemma logNormalLocationFromMeanCV_def (μ cv : ℝ) :
    logNormalLocationFromMeanCV μ cv = Real.log μ - (logNormalVarianceFromCV cv : ℝ) / 2 := rfl

/-- Exact mean of the moment-matched lognormal distribution for `0 < μ`. -/
theorem integral_id_logNormalMeasure_fromMeanCV {μ : ℝ} (hμ : 0 < μ) (cv : ℝ) :
    ∫ x, x ∂logNormalMeasure (logNormalLocationFromMeanCV μ cv)
      (logNormalVarianceFromCV cv) = μ := by
  rw [integral_id_logNormalMeasure, logNormalLocationFromMeanCV_def, sub_add_cancel,
    Real.exp_log hμ]

/-- Exact variance `(cv * μ) ^ 2` of the moment-matched lognormal distribution for `0 < μ`. -/
theorem variance_id_logNormalMeasure_fromMeanCV {μ : ℝ} (hμ : 0 < μ) (cv : ℝ) :
    Var[id; logNormalMeasure (logNormalLocationFromMeanCV μ cv)
      (logNormalVarianceFromCV cv)] = (cv * μ) ^ 2 := by
  rw [variance_id_logNormalMeasure, logNormalVarianceFromCV_coe, logNormalLocationFromMeanCV_def]
  have h1cv : 0 < 1 + cv ^ 2 := by positivity
  have hexp1 : Real.exp (Real.log (1 + cv ^ 2)) - 1 = cv ^ 2 := by
    rw [Real.exp_log h1cv]
    ring
  have hexp2 : 2 * (Real.log μ - (logNormalVarianceFromCV cv : ℝ) / 2) +
      Real.log (1 + cv ^ 2) = ((2 : ℕ) : ℝ) * Real.log μ := by
    rw [logNormalVarianceFromCV_coe]
    norm_num
    ring
  rw [hexp1, hexp2, Real.exp_nat_mul, Real.exp_log hμ]
  ring

/-- A standard Gaussian mapped through `normalToLogNormal` with the moment-matched parameters has
the exact target lognormal law. -/
theorem hasLaw_normalToLogNormal_fromMeanCV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (μ cv : ℝ) :
    HasLaw (fun ω ↦ normalToLogNormal (logNormalLocationFromMeanCV μ cv)
        (Real.sqrt (logNormalVarianceFromCV cv : ℝ)) (X ω))
      (logNormalMeasure (logNormalLocationFromMeanCV μ cv) (logNormalVarianceFromCV cv)) P := by
  have hsq : (⟨(Real.sqrt (logNormalVarianceFromCV cv : ℝ)) ^ 2,
      sq_nonneg _⟩ : ℝ≥0) = logNormalVarianceFromCV cv := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt (NNReal.coe_nonneg _)
  simpa only [hsq] using hasLaw_normalToLogNormal hX (logNormalLocationFromMeanCV μ cv)
    (Real.sqrt (logNormalVarianceFromCV cv : ℝ))

/-- Exact expectation `μ` of the moment-matched lognormal image of a standard Gaussian (`0 < μ`). -/
theorem integral_normalToLogNormal_fromMeanCV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {μ : ℝ} (hμ : 0 < μ) (cv : ℝ) :
    P[fun ω ↦ normalToLogNormal (logNormalLocationFromMeanCV μ cv)
        (Real.sqrt (logNormalVarianceFromCV cv : ℝ)) (X ω)] = μ := by
  rw [(hasLaw_normalToLogNormal_fromMeanCV hX μ cv).integral_eq,
    integral_id_logNormalMeasure_fromMeanCV hμ cv]

/-- Exact variance `(cv * μ) ^ 2` of the moment-matched lognormal image of a standard Gaussian
(`0 < μ`). -/
theorem variance_normalToLogNormal_fromMeanCV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {μ : ℝ} (hμ : 0 < μ) (cv : ℝ) :
    Var[fun ω ↦ normalToLogNormal (logNormalLocationFromMeanCV μ cv)
        (Real.sqrt (logNormalVarianceFromCV cv : ℝ)) (X ω); P] = (cv * μ) ^ 2 := by
  rw [(hasLaw_normalToLogNormal_fromMeanCV hX μ cv).variance_eq,
    variance_id_logNormalMeasure_fromMeanCV hμ cv]

/-- Forward isoprobabilistic transformation mapping a random variable with continuous CDF `cdf ν`
to a standard Gaussian distribution via `Φ⁻¹(F_ν(x))`. -/
def toStandardGaussian (ν : Measure ℝ) (x : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (cdf ν x)

/-- Definitional equation for `toStandardGaussian`. -/
lemma toStandardGaussian_def (ν : Measure ℝ) :
    toStandardGaussian ν = fun x ↦ (gaussianReal 0 1).quantile (cdf ν x) := rfl

/-- Pointwise evaluation of `toStandardGaussian`. -/
@[simp, grind =]
lemma toStandardGaussian_apply (ν : Measure ℝ) (x : ℝ) :
    toStandardGaussian ν x = (gaussianReal 0 1).quantile (cdf ν x) := rfl

/-- Borel measurability of `toStandardGaussian ν`. -/
@[fun_prop]
lemma measurable_toStandardGaussian (ν : Measure ℝ) : Measurable (toStandardGaussian ν) :=
  (gaussianReal 0 1).measurable_quantile.comp (cdf ν).mono.measurable

/-- Pushforward law of `toStandardGaussian ν`: for any atomless probability measure `ν` on `ℝ`,
`ν.map (toStandardGaussian ν) = gaussianReal 0 1`. -/
theorem map_toStandardGaussian (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν.map (toStandardGaussian ν) = gaussianReal 0 1 := by
  have hcomp : toStandardGaussian ν = (gaussianReal 0 1).quantile ∘ cdf ν := rfl
  rw [hcomp, ← Measure.map_map (gaussianReal 0 1).measurable_quantile (cdf ν).mono.measurable,
    Measure.cdf_map_eq_volume_restrict ν, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    Measure.map_quantile_volume_Ioo (gaussianReal 0 1)]

/-- If `X` has atomless law `ν` under `P`, then `toStandardGaussian ν (X ω)` has standard
Gaussian law `gaussianReal 0 1` under `P`. -/
theorem hasLaw_toStandardGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (hX : HasLaw X ν P) :
    HasLaw (fun ω ↦ toStandardGaussian ν (X ω)) (gaussianReal 0 1) P := by
  have hmap : HasLaw (toStandardGaussian ν) (gaussianReal 0 1) ν :=
    ⟨(measurable_toStandardGaussian ν).aemeasurable, map_toStandardGaussian ν⟩
  exact hmap.fun_comp hX

/-- Componentwise forward isoprobabilistic transformation mapping a `d`-dimensional product law
`Measure.pi ν` to the standard `d`-dimensional Gaussian product measure. -/
def toStandardGaussianPi {d : ℕ} (ν : Fin d → Measure ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ toStandardGaussian (ν i) (x i)

/-- Definitional equation for `toStandardGaussianPi`. -/
lemma toStandardGaussianPi_def {d : ℕ} (ν : Fin d → Measure ℝ) :
    toStandardGaussianPi ν = fun x i ↦ toStandardGaussian (ν i) (x i) := rfl

/-- Pointwise evaluation of `toStandardGaussianPi`. -/
@[simp, grind =]
lemma toStandardGaussianPi_apply {d : ℕ} (ν : Fin d → Measure ℝ) (x : Fin d → ℝ) (i : Fin d) :
    toStandardGaussianPi ν x i = toStandardGaussian (ν i) (x i) := rfl

/-- Borel measurability of `toStandardGaussianPi ν`. -/
@[fun_prop]
lemma measurable_toStandardGaussianPi {d : ℕ} (ν : Fin d → Measure ℝ) :
    Measurable (toStandardGaussianPi ν) :=
  Measurable.of_eval fun i ↦
    (measurable_toStandardGaussian (ν i)).comp (measurable_pi_apply i)

/-- Pushforward law of `toStandardGaussianPi ν`: for independent atomless marginals `ν i`,
`(Measure.pi ν).map (toStandardGaussianPi ν)` is the standard `d`-dimensional Gaussian measure.
-/
theorem map_toStandardGaussianPi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] :
    (Measure.pi ν).map (toStandardGaussianPi ν) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
  have hcomp : toStandardGaussianPi ν = fun x i ↦ toStandardGaussian (ν i) (x i) := rfl
  rw [hcomp, Measure.pi_map_pi fun i ↦ (measurable_toStandardGaussian (ν i)).aemeasurable]
  congr 1
  ext1 i
  exact map_toStandardGaussian (ν i)

/-- If `X` has product law `Measure.pi ν` with atomless marginals under `P`, then
`toStandardGaussianPi ν (X ω)` has standard `d`-dimensional Gaussian law under `P`. -/
theorem hasLaw_toStandardGaussianPi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → Fin d → ℝ} {ν : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]
    (hX : HasLaw X (Measure.pi ν) P) :
    HasLaw (fun ω ↦ toStandardGaussianPi ν (X ω))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P := by
  have hmap : HasLaw (toStandardGaussianPi ν)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (Measure.pi ν) :=
    ⟨(measurable_toStandardGaussianPi ν).aemeasurable, map_toStandardGaussianPi ν⟩
  exact hmap.fun_comp hX

/-- Uniform specialization of `map_toStandardGaussian`: for `a < b`, `toStandardGaussian` maps
`uniformMeasure a b` to `gaussianReal 0 1`. -/
theorem map_toStandardGaussian_uniformMeasure {a b : ℝ} (hab : a < b) :
    (uniformMeasure a b).map (toStandardGaussian (uniformMeasure a b)) = gaussianReal 0 1 := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have : NullSingletonClass (uniformMeasure a b) := ⟨fun x ↦ by
    rw [uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left]⟩
  exact map_toStandardGaussian (uniformMeasure a b)

/-- Lognormal specialization of `map_toStandardGaussian`: for `0 < σ`, `toStandardGaussian` maps
`logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩` to `gaussianReal 0 1`. -/
theorem map_toStandardGaussian_logNormalMeasure (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩).map
        (toStandardGaussian (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩)) =
      gaussianReal 0 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    change σ ^ 2 = 0 at h0
    nlinarith
  have : IsProbabilityMeasure (logNormalMeasure m v) := by
    rw [logNormalMeasure_map_exp]
    exact (Measure.isProbabilityMeasure_map_iff measurable_exp.aemeasurable).2 inferInstance
  have : NullSingletonClass (logNormalMeasure m v) := ⟨fun x ↦ by
    rw [logNormalMeasure_map_exp, Measure.map_apply measurable_exp (measurableSet_singleton x)]
    refine measure_mono_null (fun t (ht : Real.exp t = x) ↦ ?_)
      (@measure_singleton _ _ (gaussianReal m v) (nullSingletonClass_gaussianReal hv) (Real.log x))
    have hx : 0 < x := ht ▸ Real.exp_pos t
    exact Real.exp_injective (ht.trans (Real.exp_log hx).symm)⟩
  exact map_toStandardGaussian (logNormalMeasure m v)

/-- Left-inverse identity for `uniformMeasure a b` (`a < b`): `toStandardGaussian` recovers `x`
from `normalToUniform a b x`. -/
theorem toStandardGaussian_normalToUniform {a b : ℝ} (hab : a < b) (x : ℝ) :
    toStandardGaussian (uniformMeasure a b) (normalToUniform a b x) = x := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have : NullSingletonClass (uniformMeasure a b) := ⟨fun t ↦ by
    rw [uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left]⟩
  have hu : cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  rw [toStandardGaussian_apply, ← quantile_uniformMeasure_cdf_gaussianReal hab x,
    Measure.cdf_quantile_of_noAtoms (uniformMeasure a b) hu.1 hu.2,
    quantile_gaussianReal_zero_one hu, cdf_gaussianReal_zero_one]
  have hring : 2 * ((1 + TauCeti.Real.erf (x / √2)) / 2) - 1 = TauCeti.Real.erf (x / √2) := by
    ring
  rw [hring, Real.erfInv_erf]
  field_simp

/-- Left-inverse identity for `logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩` (`0 < σ`):
`toStandardGaussian` recovers `x` from `normalToLogNormal m σ x`. -/
theorem toStandardGaussian_normalToLogNormal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    toStandardGaussian (logNormalMeasure m ⟨σ ^ 2, sq_nonneg σ⟩) (normalToLogNormal m σ x) = x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    change σ ^ 2 = 0 at h0
    nlinarith
  have : IsProbabilityMeasure (logNormalMeasure m v) := by
    rw [logNormalMeasure_map_exp]
    exact (Measure.isProbabilityMeasure_map_iff measurable_exp.aemeasurable).2 inferInstance
  have : NullSingletonClass (logNormalMeasure m v) := ⟨fun t ↦ by
    rw [logNormalMeasure_map_exp, Measure.map_apply measurable_exp (measurableSet_singleton t)]
    refine measure_mono_null (fun s (hs : Real.exp s = t) ↦ ?_)
      (@measure_singleton _ _ (gaussianReal m v) (nullSingletonClass_gaussianReal hv) (Real.log t))
    have ht : 0 < t := hs ▸ Real.exp_pos s
    exact Real.exp_injective (hs.trans (Real.exp_log ht).symm)⟩
  have hu : cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  rw [toStandardGaussian_apply, ← quantile_logNormalMeasure_cdf_gaussianReal m hσ.le x,
    Measure.cdf_quantile_of_noAtoms (logNormalMeasure m v) hu.1 hu.2,
    quantile_gaussianReal_zero_one hu, cdf_gaussianReal_zero_one]
  have hring : 2 * ((1 + TauCeti.Real.erf (x / √2)) / 2) - 1 = TauCeti.Real.erf (x / √2) := by
    ring
  rw [hring, Real.erfInv_erf]
  field_simp

end IsoprobabilisticTransforms

/-! ### 2. Relative `l²` difference, Gaussian KDE, and `L²(ℝ)`-to-law convergence -/

section RelativeL2AndKdeAndConvergence

/-- Relative discrete $\ell^2$ difference `NumericalAnalysis.relativeL2Error u v` between finite
vectors `u` and `v` (`relL2Diff v u = ‖u - v‖₂ / ‖v‖₂`). -/
def relL2Diff {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error u v

/-- Definitional equation for `relL2Diff`. -/
lemma relL2Diff_def {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    relL2Diff u v = NumericalAnalysis.relativeL2Error u v := rfl

/-- Pointwise evaluation of `relL2Diff`. -/
@[simp, grind =]
lemma relL2Diff_apply {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    relL2Diff u v = NumericalAnalysis.relativeL2Error u v := rfl

/-- Decomposition of the relative $\ell^2$ difference as `‖u - v‖₂ / ‖v‖₂`. -/
theorem relL2Diff_eq_l2GridNorm_div {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    relL2Diff v u = NumericalAnalysis.l2GridNorm (u - v) / NumericalAnalysis.l2GridNorm v := by
  rw [relL2Diff_def, NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_sub_comm]

/-- Nonnegativity of `relL2Diff`. -/
theorem relL2Diff_nonneg {ι : Type*} [Fintype ι] (u v : ι → ℝ) : 0 ≤ relL2Diff u v := by
  rw [relL2Diff_def]
  exact NumericalAnalysis.relativeL2Error_nonneg u v

/-- On a nonzero reference vector `u ≠ 0`, `relL2Diff u v = 0` if and only if `v = u`. -/
theorem relL2Diff_eq_zero_iff {ι : Type*} [Fintype ι] {u v : ι → ℝ} (hu : u ≠ 0) :
    relL2Diff u v = 0 ↔ v = u := by
  rw [relL2Diff_def]
  exact NumericalAnalysis.relativeL2Error_eq_zero_iff hu

/-- The standard normal PDF `gaussianPDFReal 0 1` is a probability density kernel. -/
theorem isDensityKernel_gaussianPDFReal : IsDensityKernel (gaussianPDFReal 0 1) := by
  rw [isDensityKernel_iff]
  exact ⟨integrable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- The standard normal PDF `gaussianPDFReal 0 1` is a second-order smoothing kernel. -/
theorem isSecondOrderKernel_gaussianPDFReal : IsSecondOrderKernel (gaussianPDFReal 0 1) := by
  refine isSecondOrderKernel_of_even (gaussianPDFReal_zero_neg 1) (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero) ?_ ?_
  · have h1 : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • u) volume :=
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
        (by simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1)
    simpa only [smul_eq_mul, mul_comm] using h1
  · have h2 : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • u ^ 2) volume :=
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
        (TauCeti.integrable_pow_gaussianReal 0 1 2)
    simpa only [smul_eq_mul, mul_comm] using h2

/-- The standard normal PDF `gaussianPDFReal 0 1` has square-integrable Lebesgue density. -/
theorem integrable_sq_gaussianPDFReal :
    Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u ^ 2) volume := by
  have hexp : Integrable (fun u : ℝ ↦ (2 * π)⁻¹ * Real.exp (-1 * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (2 * π)⁻¹
  refine hexp.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_zero_one, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  ring

/-- For any finite sample `x : κ → ℝ` and bandwidth `0 < h`, the Gaussian Parzen–Rosenblatt KDE
belongs to `L²(ℝ, volume)`. -/
theorem memLp_parzenRosenblattKDE_gaussian {κ : Type*} [Fintype κ] {h : ℝ} (hh : 0 < h)
    (x : κ → ℝ) :
    MemLp (parzenRosenblattKDE (gaussianPDFReal 0 1) h x) 2 volume := by
  have hterm : ∀ i : κ, MemLp (fun t ↦ scaledKernel (gaussianPDFReal 0 1) h (t - x i)) 2 volume :=
    fun i ↦ by
      refine (memLp_two_iff_integrable_sq ?_).2 ?_
      · exact ((measurable_scaledKernel (measurable_gaussianPDFReal 0 1) h).comp
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      · have hbase : Integrable (fun t ↦ (gaussianPDFReal 0 1 (t / h)) ^ 2) volume :=
          integrable_sq_gaussianPDFReal.comp_div hh.ne'
        have hshift := (hbase.const_mul (h⁻¹ ^ 2)).comp_sub_right (x i)
        refine hshift.congr (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [scaledKernel_apply, mul_pow]
  have hsum : MemLp (fun t ↦ ∑ i : κ, scaledKernel (gaussianPDFReal 0 1) h (t - x i)) 2 volume := by
    simpa only [Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun i _ ↦ hterm i
  simpa only [parzenRosenblattKDE_def] using hsum.const_mul ((Fintype.card κ : ℕ) : ℝ)⁻¹

private lemma setIntegral_abs_le_sqrt_Icc {f : ℝ → ℝ} (hf : MemLp f 2 volume) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ x in Icc (-R) R, |f x| ≤ √(2 * R) * √(∫ x, f x ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Icc]; simp)
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc (-R) R)) := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ)
  have hf2 : MemLp |f| (ENNReal.ofReal 2) (volume.restrict (Icc (-R) R)) := by
    simpa only [ENNReal.ofReal_ofNat] using hf.abs.restrict (Icc (-R) R)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun x ↦ abs_nonneg (f x)) h1 hf2
  have hleft : ∫ x in Icc (-R) R, (1 : ℝ) * |f x| = ∫ x in Icc (-R) R, |f x| := by
    simp only [one_mul]
  have hvol : (∫ _ in Icc (-R) R, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(2 * R) := by
    have hconst : ∫ _ in Icc (-R) R, (1 : ℝ) ^ (2 : ℝ) = 2 * R := by
      rw [Real.one_rpow, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R), smul_eq_mul, mul_one]
      ring
    rw [hconst, ← Real.sqrt_eq_rpow]
  have hsq : (∫ x in Icc (-R) R, |f x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ √(∫ x, f x ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    have heq : (fun x ↦ |f x| ^ (2 : ℝ)) = fun x ↦ f x ^ 2 := by
      ext x
      rw [Real.rpow_two, sq_abs]
    rw [heq]
    exact setIntegral_le_integral hf.integrable_sq (ae_of_all _ fun x ↦ sq_nonneg (f x))
  calc
    ∫ x in Icc (-R) R, |f x| = ∫ x in Icc (-R) R, (1 : ℝ) * |f x| := hleft.symm
    _ ≤ (∫ _ in Icc (-R) R, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ x in Icc (-R) R, |f x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.abs_apply] using hcs
    _ = √(2 * R) * (∫ x in Icc (-R) R, |f x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by rw [hvol]
    _ ≤ √(2 * R) * √(∫ x, f x ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)

private lemma tendsto_setIntegral_Icc_compl_zero {q : ℝ → ℝ} (hq : Integrable q volume) :
    Tendsto (fun R : ℕ ↦ ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, q x) atTop (𝓝 0) := by
  have hind : ∀ R : ℕ,
      ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, q x =
        ∫ x, (Icc (-(R : ℝ)) (R : ℝ))ᶜ.indicator q x := fun R ↦ by
    rw [integral_indicator measurableSet_Icc.compl]
  simp_rw [hind]
  have hlim :
      Tendsto (fun R : ℕ ↦ ∫ x, (Icc (-(R : ℝ)) (R : ℝ))ᶜ.indicator q x)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖q x‖)
      (Eventually.of_forall fun R : ℕ ↦ hq.1.indicator measurableSet_Icc.compl)
      (Eventually.of_forall fun R : ℕ ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ (Icc (-(R : ℝ)) (R : ℝ))ᶜ
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, norm_zero]
          exact norm_nonneg _)
      hq.norm
      (ae_of_all _ fun x ↦ by
        refine tendsto_nhds_of_eventually_eq ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        filter_upwards [eventually_ge_atTop N] with R hR
        have hxR : |x| < (R : ℝ) := hN.trans_le (Nat.cast_le.mpr hR)
        have hmem : x ∈ Icc (-(R : ℝ)) (R : ℝ) := by
          rw [abs_lt] at hxR
          exact ⟨hxR.1.le, hxR.2.le⟩
        exact indicator_of_notMem (notMem_compl_iff.mpr hmem) _)
  simpa only [integral_zero] using hlim

private lemma integral_abs_sub_le_two_mul_Icc_add_tail {p q : ℝ → ℝ}
    (hp_nn : 0 ≤ᵐ[volume] p) (hq_nn : 0 ≤ᵐ[volume] q)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume)
    (hp_one : ∫ x, p x = 1) (hq_one : ∫ x, q x = 1) (K : Set ℝ) (hK : MeasurableSet K) :
    ∫ x, |p x - q x| ≤ 2 * (∫ x in K, |p x - q x|) + 2 * (∫ x in Kᶜ, q x) := by
  have habs_int : Integrable (fun x ↦ |p x - q x|) volume := (hp_int.sub hq_int).abs
  have hsplit : ∫ x, |p x - q x| =
      (∫ x in K, |p x - q x|) + ∫ x in Kᶜ, |p x - q x| :=
    (integral_add_compl hK habs_int).symm
  have htail : ∫ x in Kᶜ, |p x - q x| ≤
      (∫ x in Kᶜ, p x) + ∫ x in Kᶜ, q x := by
    calc
      ∫ x in Kᶜ, |p x - q x| ≤ ∫ x in Kᶜ, (p x + q x) := by
        refine integral_mono_ae habs_int.integrableOn (hp_int.add hq_int).integrableOn ?_
        filter_upwards [ae_restrict_of_ae hp_nn, ae_restrict_of_ae hq_nn] with x hpx hqx
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpx, abs_of_nonneg hqx])
      _ = (∫ x in Kᶜ, p x) + ∫ x in Kᶜ, q x :=
        integral_add hp_int.integrableOn hq_int.integrableOn
  have hp_bal : ∫ x in Kᶜ, p x = (∫ x in Kᶜ, q x) + ∫ x in K, (q x - p x) := by
    have hp_tot := integral_add_compl hK hp_int
    have hq_tot := integral_add_compl hK hq_int
    rw [hp_one] at hp_tot
    rw [hq_one] at hq_tot
    rw [integral_sub hq_int.integrableOn hp_int.integrableOn]
    linarith
  have hK_le : ∫ x in K, (q x - p x) ≤ ∫ x in K, |p x - q x| := by
    refine integral_mono (hq_int.sub hp_int).integrableOn habs_int.integrableOn fun x ↦ ?_
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- **$L^2(\mathbb{R})$ convergence of probability densities implies $L^1(\mathbb{R})$
convergence.** Since `volume` on `ℝ` is infinite, unit total mass (`∫ p n = 1` and `∫ q = 1`) plus
nonnegativity provides the tightness control on `(Icc (-R) R)ᶜ` needed alongside Cauchy–Schwarz on
`Icc (-R) R`. -/
theorem tendsto_l1_of_l2_density {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp_nn : ∀ n, 0 ≤ᵐ[volume] p n) (hq_nn : 0 ≤ᵐ[volume] q)
    (hp_int : ∀ n, Integrable (p n) volume) (hq_int : Integrable q volume)
    (hp_one : ∀ n, ∫ x, p n x = 1) (hq_one : ∫ x, q x = 1)
    (hp_l2 : ∀ n, MemLp (p n) 2 volume) (hq_l2 : MemLp q 2 volume)
    (hl2 : Tendsto (fun n ↦ ∫ x, (p n x - q x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |p n x - q x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_Icc_compl_zero hq_int))
    (ε / 4) (by positivity)
  have hR_tail : ∫ x in (Icc (-(R : ℝ)) (R : ℝ))ᶜ, q x < ε / 4 := by
    have h0 := hR R le_rfl
    rw [Real.dist_eq, sub_zero] at h0
    exact (le_abs_self _).trans_lt h0
  let K : Set ℝ := Icc (-(R : ℝ)) (R : ℝ)
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_bound : ∀ n, ∫ x, |p n x - q x| ≤
      2 * √(2 * (R : ℝ)) * √(∫ x, (p n x - q x) ^ 2) + 2 * ∫ x in Kᶜ, q x := fun n ↦ by
    have h1 := integral_abs_sub_le_two_mul_Icc_add_tail (hp_nn n) hq_nn (hp_int n) hq_int
      (hp_one n) hq_one K hK_meas
    have h2 := setIntegral_abs_le_sqrt_Icc ((hp_l2 n).sub hq_l2) hR_nn
    dsimp only [K, Pi.sub_apply] at h1 h2
    linarith
  have hscale : Tendsto (fun n ↦ 2 * √(2 * (R : ℝ)) * √(∫ x, (p n x - q x) ^ 2))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ √(∫ x, (p n x - q x) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hl2.sqrt
    simpa only [mul_zero] using hsqrt.const_mul (2 * √(2 * (R : ℝ)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hscale) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : 2 * √(2 * (R : ℝ)) * √(∫ x, (p n x - q x) ^ 2) < ε / 2 := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hnonneg : 0 ≤ ∫ x, |p n x - q x| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith [h_bound n]

private lemma measureReal_withDensity_ofReal_Iic {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_int : Integrable f volume) (t : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (Iic t) = ∫ x in Iic t, f x := by
  have h_nn : 0 ≤ᵐ[volume.restrict (Iic t)] f := ae_restrict_of_ae hf_nn
  have h_int : IntegrableOn f (Iic t) volume := hf_int.integrableOn
  rw [Measure.real_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal h_int h_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn)]

/-- **$L^1(\mathbb{R})$ convergence of probability densities implies uniform CDF convergence.** -/
theorem tendsto_uniform_cdf_of_l1_density {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp_nn : ∀ n, 0 ≤ᵐ[volume] p n) (hq_nn : 0 ≤ᵐ[volume] q)
    (hp_int : ∀ n, Integrable (p n) volume) (hq_int : Integrable q volume)
    (hp_one : ∀ n, ∫ x, p n x = 1) (hq_one : ∫ x, q x = 1)
    (hl1 : Tendsto (fun n ↦ ∫ x, |p n x - q x|) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : ℝ,
      |cdf (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) t -
        cdf (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) t| < ε := by
  have hp_prob : ∀ n, IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) :=
    fun n ↦ isProbabilityMeasure_withDensity_ofReal (hp_int n) (hp_nn n) (hp_one n)
  have hq_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    isProbabilityMeasure_withDensity_ofReal hq_int hq_nn hq_one
  have hbound : ∀ n (t : ℝ),
      |cdf (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) t -
        cdf (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) t| ≤
        ∫ x, |p n x - q x| := fun n t ↦ by
    have := hp_prob n
    rw [cdf_eq_real, cdf_eq_real,
      measureReal_withDensity_ofReal_Iic (hp_nn n) (hp_int n) t,
      measureReal_withDensity_ofReal_Iic hq_nn hq_int t,
      ← integral_sub (hp_int n).integrableOn hq_int.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [Real.norm_eq_abs]
    exact setIntegral_le_integral ((hp_int n).sub hq_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl1) ε hε
  refine ⟨N, fun n hn t ↦ (hbound n t).trans_lt ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
  exact hdist

/-- **$L^2(\mathbb{R})$ PDF convergence implies $L^1(\mathbb{R})$ convergence, uniform CDF
convergence, and weak convergence in `ProbabilityMeasure ℝ`.** -/
theorem tendsto_l1_and_cdf_and_law_of_l2_density {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp_nn : ∀ n, 0 ≤ᵐ[volume] p n) (hq_nn : 0 ≤ᵐ[volume] q)
    (hp_int : ∀ n, Integrable (p n) volume) (hq_int : Integrable q volume)
    (hp_one : ∀ n, ∫ x, p n x = 1) (hq_one : ∫ x, q x = 1)
    (hp_l2 : ∀ n, MemLp (p n) 2 volume) (hq_l2 : MemLp q 2 volume)
    (hl2 : Tendsto (fun n ↦ ∫ x, (p n x - q x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |p n x - q x|) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : ℝ,
        |cdf (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) t -
          cdf (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) t| < ε) ∧
      Tendsto
        (fun n ↦ @Measure.toProbabilityMeasure ℝ _
          (volume.withDensity fun x ↦ ENNReal.ofReal (p n x))
          (isProbabilityMeasure_withDensity_ofReal (hp_int n) (hp_nn n) (hp_one n)))
        atTop
        (𝓝 (@Measure.toProbabilityMeasure ℝ _
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
          (isProbabilityMeasure_withDensity_ofReal hq_int hq_nn hq_one))) := by
  have hl1 : Tendsto (fun n ↦ ∫ x, |p n x - q x|) atTop (𝓝 0) :=
    tendsto_l1_of_l2_density hp_nn hq_nn hp_int hq_int hp_one hq_one hp_l2 hq_l2 hl2
  have hcdf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : ℝ,
      |cdf (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) t -
        cdf (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) t| < ε :=
    tendsto_uniform_cdf_of_l1_density hp_nn hq_nn hp_int hq_int hp_one hq_one hl1
  refine ⟨hl1, hcdf, ?_⟩
  let ν : ProbabilityMeasure ℝ :=
    @Measure.toProbabilityMeasure ℝ _ (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
      (isProbabilityMeasure_withDensity_ofReal hq_int hq_nn hq_one)
  have hnull : NullSingletonClass (ν : Measure ℝ) :=
    ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro t
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hcdf ε hε
  exact ⟨N, fun n hn ↦ hN n hn t⟩

/-- Corollary for Gaussian Parzen–Rosenblatt KDE sequences: if a sequence of Gaussian KDEs over
nonempty finite samples converges in `L²(ℝ)` to a probability density `q ∈ L¹ ∩ L²`, then the
associated probability measures converge weakly (along with `L¹` and uniform CDF convergence). -/
theorem tendsto_law_parzenRosenblattKDE_gaussian_of_l2 {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (x : ∀ n, κ n → ℝ) {q : ℝ → ℝ} (hq_nn : 0 ≤ᵐ[volume] q) (hq_int : Integrable q volume)
    (hq_one : ∫ t, q t = 1) (hq_l2 : MemLp q 2 volume)
    (hl2 : Tendsto (fun n ↦
      ∫ t, (parzenRosenblattKDE (gaussianPDFReal 0 1) (h n) (x n) t - q t) ^ 2) atTop (𝓝 0)) :
    let p : ℕ → ℝ → ℝ := fun n ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) (h n) (x n)
    Tendsto (fun n ↦ ∫ t, |p n t - q t|) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : ℝ,
        |cdf (volume.withDensity fun y ↦ ENNReal.ofReal (p n y)) t -
          cdf (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) t| < ε) ∧
      Tendsto
        (fun n ↦ @Measure.toProbabilityMeasure ℝ _
          (volume.withDensity fun y ↦ ENNReal.ofReal (p n y))
          (isDensityKernel_gaussianPDFReal.isProbabilityMeasure_withDensity_parzenRosenblattKDE
            (hh n) (x n)))
        atTop
        (𝓝 (@Measure.toProbabilityMeasure ℝ _
          (volume.withDensity fun y ↦ ENNReal.ofReal (q y))
          (isProbabilityMeasure_withDensity_ofReal hq_int hq_nn hq_one))) := by
  intro p
  have hp_nn : ∀ n, 0 ≤ᵐ[volume] p n := fun n ↦ ae_of_all _ fun t ↦
    parzenRosenblattKDE_nonneg isDensityKernel_gaussianPDFReal (hh n) (x n) t
  have hp_int : ∀ n, Integrable (p n) volume := fun n ↦
    integrable_parzenRosenblattKDE isDensityKernel_gaussianPDFReal.integrable (hh n) (x n)
  have hp_one : ∀ n, ∫ t, p n t = 1 := fun n ↦
    isDensityKernel_gaussianPDFReal.integral_parzenRosenblattKDE_eq_one (hh n) (x n)
  have hp_l2 : ∀ n, MemLp (p n) 2 volume := fun n ↦
    memLp_parzenRosenblattKDE_gaussian (hh n) (x n)
  simpa only [p] using
    tendsto_l1_and_cdf_and_law_of_l2_density hp_nn hq_nn hp_int hq_int hp_one hq_one hp_l2 hq_l2 hl2

end RelativeL2AndKdeAndConvergence

end Papers.arxiv_2211_13420

end

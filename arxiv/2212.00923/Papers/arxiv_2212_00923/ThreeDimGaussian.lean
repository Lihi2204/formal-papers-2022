module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, "A
   Tractable Probability Distribution with Applications in Three-Dimensional Statistics",
   arXiv:2212.00923 (v6), https://arxiv.org/abs/2212.00923. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00923.AbarPlus
public import TauCeti.Probability.Distributions.NoncentralChi.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChi.PDF

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.Probability.Density

/-!
# Three-Dimensional Gaussian Norm Applications: Theorems 1 and 2 and Thomas Cluster Processes

This module formalizes Section III (Applications 1, 2, and 3: Theorem 1 and its proof Eqs.
(10)–(13), Application 2 on three-dimensional Thomas cluster process offspring distances, and
Theorem 2 on the squared Euclidean norm of three independent Gaussian random variables) of
`arXiv:2212.00923v6`.

## Main declarations

- `Papers.«arxiv-2212.00923».abarPlusMeasure_eq_map_noncentralChiSquaredMeasure`,
  `Papers.«arxiv-2212.00923».abarMeasure_eq_noncentralChiMeasure`,
  `Papers.«arxiv-2212.00923».abarPDFReal_eq_noncentralChiPDFReal`,
  `Papers.«arxiv-2212.00923».abarPlusPDFReal_eq_noncentralChiSquaredPDFReal_div`: identifications
  of the Abar+ and Abar measures and densities with the three-degree noncentral chi-squared and
  noncentral chi distributions.
- `Papers.«arxiv-2212.00923».hasPDF_of_hasLaw_abarMeasure`,
  `Papers.«arxiv-2212.00923».pdf_eq_abarPDF_of_hasLaw_abarMeasure`,
  `Papers.«arxiv-2212.00923».hasPDF_of_hasLaw_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».pdf_eq_abarPlusPDF_of_hasLaw_abarPlusMeasure`: Radon–Nikodym `HasPDF`
  and `pdf` bridges for random variables with `abarMeasure` or `abarPlusMeasure` law.
- `Papers.«arxiv-2212.00923».intervalIntegral_inv_sqrt_sq_sub_sq`,
  `Papers.«arxiv-2212.00923».intervalIntegral_inv_sqrt_sub_sq_sub_sq`,
  `Papers.«arxiv-2212.00923».intervalIntegral_exp_mul_div_sq`,
  `Papers.«arxiv-2212.00923».abarPDFReal_eq_iteratedIntegral`: proof steps of Theorem 1 (Eqs. (11),
  `\label{reason}` / (12), and (13)), including the semicircular integral identity
  `∫_{-√(y^2 - z₁^2)}^{√(y^2 - z₁^2)} 1 / √(y^2 - z₁^2 - z₂^2) dz₂ = π` and the outer
  exponential integral leading to the closed-form Abar density.
- `Papers.«arxiv-2212.00923».map_norm_multivariateGaussian_three_eq_abarMeasure`,
  `Papers.«arxiv-2212.00923».map_norm_sq_multivariateGaussian_three_eq_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».multivariateGaussian_three_ball_eq_ofReal_abarCDFReal`,
  `Papers.«arxiv-2212.00923».multivariateGaussian_three_ball_eq_aligned`,
  `Papers.«arxiv-2212.00923».multivariateGaussian_three_ball_eq_tripleIntegral`,
  `Papers.«arxiv-2212.00923».tripleIntegral_three_gaussian_eq_aligned`: pushforward laws,
  explicit triple-iterated-integral representation, and rotational invariance of three-dimensional
  spherical Gaussian ball probabilities (Eq. (10), `\label{pdfproof}`).
- `Papers.«arxiv-2212.00923».hasLaw_sum_sq_fin3_gaussianReal_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».hasPDF_sum_sq_three_gaussianReal`,
  `Papers.«arxiv-2212.00923».pdf_sum_sq_three_gaussianReal_eq_abarPlusPDF`,
  `Papers.«arxiv-2212.00923».cdf_sum_sq_three_gaussianReal_eq`: Theorem 2 (Section III.C,
  Application 3, Eqs. `\label{abar+}` and `\label{abar+cdf}`).
- `Papers.«arxiv-2212.00923».hasLaw_sqrt_sum_sq_fin3_gaussianReal_abarMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure`,
  `Papers.«arxiv-2212.00923».hasPDF_sqrt_sum_sq_three_gaussianReal`,
  `Papers.«arxiv-2212.00923».pdf_sqrt_sum_sq_three_gaussianReal_eq_abarPDF`,
  `Papers.«arxiv-2212.00923».cdf_sqrt_sum_sq_three_gaussianReal_eq`,
  `Papers.«arxiv-2212.00923».nonvacuous_three_gaussianReal_hypotheses`: Theorem 1 (Section III.A,
  Application 1) and joint non-vacuity witness on `Fin 3 → ℝ`.
- `Papers.«arxiv-2212.00923».hasLaw_norm_multivariateGaussian_three_abarMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_norm_sq_multivariateGaussian_three_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_dist_thomasClusterOffspring_abarMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_sq_dist_thomasClusterOffspring_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».hasLaw_dist_thomasClusterOffspring_self_chiMeasure`: Application 2
  (Section III.B, three-dimensional Thomas cluster process offspring distance laws).

## Source correspondence

- Section III.A, Theorem 1 (`AzimiPDF_arXiv.tex`):
  `hasLaw_sqrt_sum_sq_fin3_gaussianReal_abarMeasure`,
  `hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure`,
  `hasPDF_sqrt_sum_sq_three_gaussianReal`,
  `pdf_sqrt_sum_sq_three_gaussianReal_eq_abarPDF`,
  `cdf_sqrt_sum_sq_three_gaussianReal_eq`,
  `nonvacuous_three_gaussianReal_hypotheses`.
- Section III.A, proof of Theorem 1, Eqs. `\label{pdfproof}` (10), (11), `\label{reason}` (12), (13)
  (`AzimiPDF_arXiv.tex`):
  `map_norm_multivariateGaussian_three_eq_abarMeasure`,
  `multivariateGaussian_three_ball_eq_ofReal_abarCDFReal`,
  `multivariateGaussian_three_ball_eq_aligned`,
  `multivariateGaussian_three_ball_eq_tripleIntegral`,
  `tripleIntegral_three_gaussian_eq_aligned`,
  `intervalIntegral_inv_sqrt_sq_sub_sq`,
  `intervalIntegral_inv_sqrt_sub_sq_sub_sq`,
  `intervalIntegral_exp_mul_div_sq`,
  `abarPDFReal_eq_iteratedIntegral`.
- Section III.B, Application 2 (`AzimiPDF_arXiv.tex`):
  `hasLaw_norm_multivariateGaussian_three_abarMeasure`,
  `hasLaw_dist_thomasClusterOffspring_abarMeasure`,
  `hasLaw_dist_thomasClusterOffspring_self_chiMeasure`.
- Section III.C, Theorem 2, Application 3 (`AzimiPDF_arXiv.tex`):
  `hasLaw_sum_sq_fin3_gaussianReal_abarPlusMeasure`,
  `hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure`,
  `hasPDF_sum_sq_three_gaussianReal`,
  `pdf_sum_sq_three_gaussianReal_eq_abarPlusPDF`,
  `cdf_sum_sq_three_gaussianReal_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology MatrixOrder

namespace Papers.arxiv_2212_00923

/-! ### Section 1: Identification with degree-3 noncentral chi-squared and noncentral chi laws -/

/-- For `a ≥ 0` and `σ > 0`, `abarPlusMeasure a σ` is the pushforward of the degree-3 noncentral
chi-squared measure `noncentralChiSquaredMeasure 3 ((a / σ).toNNReal ^ 2)` under scaling by
`σ ^ 2`. -/
theorem abarPlusMeasure_eq_map_noncentralChiSquaredMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    abarPlusMeasure a σ =
      (TauCeti.Probability.noncentralChiSquaredMeasure 3 ((a / σ).toNNReal ^ 2)).map
        (fun x : ℝ ↦ σ ^ 2 * x) := by
  let l : ℝ≥0 := (a / σ).toNNReal ^ 2
  have hk : (0 : ℝ) ≤ 3 := by norm_num
  let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hmeas : Measurable (fun x : ℝ ↦ σ ^ 2 * x) := by fun_prop
  have _ : IsProbabilityMeasure
      ((TauCeti.Probability.noncentralChiSquaredMeasure 3 l).map (fun x : ℝ ↦ σ ^ 2 * x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_abarPlusMeasure ha hσ) ?_
  filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2))] with t ht
  have ht_mem : t < 1 / (2 * σ ^ 2) := ht
  have hst : σ ^ 2 * t < (2⁻¹ : ℝ) := by
    have h1 : 2 * σ ^ 2 * t < 1 := (lt_div_iff₀' (by positivity)).mp ht_mem
    linarith
  rw [mgf_id_abarPlusMeasure ha hσ ht_mem, mgf_id_map hmeas.aemeasurable,
    show (fun x : ℝ ↦ σ ^ 2 * x) = fun x : ℝ ↦ σ ^ 2 * id x from rfl,
    mgf_const_mul (σ ^ 2),
    TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hk l hst]
  have has : 0 ≤ a / σ := div_nonneg ha hσ.le
  have hl_coe : (l : ℝ) * (σ ^ 2 * t) = a ^ 2 * t := by
    simp only [l, NNReal.coe_pow, Real.coe_toNNReal _ has]
    field_simp [hσ.ne']
  rw [hl_coe]
  ring_nf

/-- For `a ≥ 0` and `σ > 0`, `abarMeasure a σ` coincides with the degree-3 noncentral chi measure
`TauCeti.Probability.noncentralChiMeasure 3 (a / σ).toNNReal σ`. -/
theorem abarMeasure_eq_noncentralChiMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    abarMeasure a σ = TauCeti.Probability.noncentralChiMeasure 3 (a / σ).toNNReal σ := by
  rw [← abarPlusMeasure_map_sqrt ha hσ,
    abarPlusMeasure_eq_map_noncentralChiSquaredMeasure ha hσ,
    TauCeti.Probability.noncentralChiMeasure_of_scale_pos hσ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- Every random variable with law `abarMeasure a σ` has a probability density function with
respect to Lebesgue measure. -/
theorem hasPDF_of_hasLaw_abarMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a σ : ℝ} (hX : HasLaw X (abarMeasure a σ) P) : HasPDF X P := by
  rw [abarMeasure_def] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_abarPDF a σ).aemeasurable hX

/-- The canonical density `pdf X P` of a random variable with law `abarMeasure a σ` agrees almost
everywhere with `abarPDF a σ`. -/
theorem pdf_eq_abarPDF_of_hasLaw_abarMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a σ : ℝ} (hX : HasLaw X (abarMeasure a σ) P) :
    pdf X P =ᵐ[volume] abarPDF a σ := by
  rw [abarMeasure_def] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_abarPDF a σ).aemeasurable hX

/-- Every random variable with law `abarPlusMeasure a σ` has a probability density function with
respect to Lebesgue measure. -/
theorem hasPDF_of_hasLaw_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a σ : ℝ} (hX : HasLaw X (abarPlusMeasure a σ) P) : HasPDF X P := by
  rw [abarPlusMeasure_def] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_abarPlusPDF a σ).aemeasurable hX

/-- The canonical density `pdf X P` of a random variable with law `abarPlusMeasure a σ` agrees
almost everywhere with `abarPlusPDF a σ`. -/
theorem pdf_eq_abarPlusPDF_of_hasLaw_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {a σ : ℝ} (hX : HasLaw X (abarPlusMeasure a σ) P) :
    pdf X P =ᵐ[volume] abarPlusPDF a σ := by
  rw [abarPlusMeasure_def] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_abarPlusPDF a σ).aemeasurable hX

private theorem continuousOn_abarPDFReal (a σ : ℝ) :
    ContinuousOn (abarPDFReal a σ) (Ioi 0) := by
  by_cases hσ : 0 < σ
  · by_cases ha : a = 0
    · subst ha
      refine ContinuousOn.congr ?_ fun y (hy : 0 < y) ↦ abarPDFReal_zero_left hσ hy.le
      fun_prop
    · refine ContinuousOn.congr ?_ fun y (hy : 0 < y) ↦ abarPDFReal_of_ne_zero ha hσ hy.le
      fun_prop
  · refine continuousOn_const.congr fun y _ ↦ abarPDFReal_of_scale_nonpos (not_lt.mp hσ)

/-- For `a ≥ 0`, `σ > 0`, and all `y ∈ ℝ`, the real Abar density `abarPDFReal a σ y` coincides with
the degree-3 noncentral chi density
`TauCeti.Probability.noncentralChiPDFReal 3 (a / σ).toNNReal σ y`. -/
theorem abarPDFReal_eq_noncentralChiPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (y : ℝ) :
    abarPDFReal a σ y = TauCeti.Probability.noncentralChiPDFReal 3 (a / σ).toNNReal σ y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [abarPDFReal_of_nonpos hy, TauCeti.Probability.noncentralChiPDFReal_of_nonpos hy]
  have hmeas_eq : volume.withDensity (abarPDF a σ) =
      volume.withDensity (TauCeti.Probability.noncentralChiPDF 3 (a / σ).toNNReal σ) := by
    rw [← abarMeasure_def, abarMeasure_eq_noncentralChiMeasure ha hσ,
      TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hσ]
  have hrn1 := Measure.rnDeriv_withDensity volume (measurable_abarPDF a σ)
  have hrn2 := Measure.rnDeriv_withDensity volume
    (TauCeti.Probability.measurable_noncentralChiPDF 3 (a / σ).toNNReal σ)
  rw [hmeas_eq] at hrn1
  have hae_enn : abarPDF a σ =ᵐ[volume]
      TauCeti.Probability.noncentralChiPDF 3 (a / σ).toNNReal σ :=
    hrn1.symm.trans hrn2
  have hae_real : abarPDFReal a σ =ᵐ[volume]
      TauCeti.Probability.noncentralChiPDFReal 3 (a / σ).toNNReal σ := by
    filter_upwards [hae_enn] with x hx
    have h := congrArg ENNReal.toReal hx
    rwa [toReal_abarPDF ha σ x, TauCeti.Probability.toReal_noncentralChiPDF] at h
  have heqOn : EqOn (abarPDFReal a σ)
      (TauCeti.Probability.noncentralChiPDFReal 3 (a / σ).toNNReal σ) (Ioi 0) :=
    Measure.eqOn_of_ae_eq (ae_restrict_of_ae hae_real) (continuousOn_abarPDFReal a σ)
      (TauCeti.Probability.continuousOn_noncentralChiPDFReal 3 (a / σ).toNNReal σ)
      (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  exact heqOn hy

/-- For `a ≥ 0`, `σ > 0`, and all `y ∈ ℝ`, the real Abar+ density `abarPlusPDFReal a σ y` equals
the rescaled degree-3 noncentral chi-squared density
`(1 / σ ^ 2) * noncentralChiSquaredPDFReal 3 ((a / σ).toNNReal ^ 2) (y / σ ^ 2)`. -/
theorem abarPlusPDFReal_eq_noncentralChiSquaredPDFReal_div {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (y : ℝ) :
    abarPlusPDFReal a σ y =
      (1 / σ ^ 2) *
        TauCeti.Probability.noncentralChiSquaredPDFReal 3 ((a / σ).toNNReal ^ 2) (y / σ ^ 2) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [abarPlusPDFReal_of_nonpos hy,
      TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hy (sq_nonneg σ)),
      mul_zero]
  have hsqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy
  have hsqrt_ne : √y ≠ 0 := hsqrt_pos.ne'
  rw [abarPlusPDFReal_eq_abarPDFReal_div hσ hy, abarPDFReal_eq_noncentralChiPDFReal ha hσ √y,
    TauCeti.Probability.noncentralChiPDFReal_of_pos hσ hsqrt_pos, div_pow, Real.sq_sqrt hy.le]
  field_simp

/-! ### Section 2: Proof steps of Theorem 1 (Eqs. (10)–(13)) -/

/-- The semicircular arcsin integral identity over `[-R, R]` for `R > 0`:
`∫ z₂ in -R..R, 1 / √(R^2 - z₂^2) = π`. -/
theorem intervalIntegral_inv_sqrt_sq_sub_sq {R : ℝ} (hR : 0 < R) :
    (∫ z₂ in -R..R, 1 / √(R ^ 2 - z₂ ^ 2)) = π := by
  have hlt : -R < R := by linarith
  have hcongr : ∀ z₂ : ℝ, 1 / √(R ^ 2 - z₂ ^ 2) = 1 / √((z₂ - -R) * (R - z₂)) := by
    intro z₂
    congr 2
    ring
  simp_rw [hcongr]
  exact TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hlt

/-- Equation `\label{reason}` (Eq. (12), Section III.A, `AzimiPDF_arXiv.tex`): for `z₁^2 < y^2`,
the inner
`z₂`-integral in the derivation of the 3D Gaussian radial PDF evaluates to the constant `π`:
`∫ z₂ in -√(y^2 - z₁^2)..√(y^2 - z₁^2), 1 / √(y^2 - z₁^2 - z₂^2) = π`. -/
theorem intervalIntegral_inv_sqrt_sub_sq_sub_sq {y z₁ : ℝ} (hz₁ : z₁ ^ 2 < y ^ 2) :
    (∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2), 1 / √(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) = π := by
  have hsub : 0 < y ^ 2 - z₁ ^ 2 := sub_pos.mpr hz₁
  have hR : 0 < √(y ^ 2 - z₁ ^ 2) := Real.sqrt_pos.mpr hsub
  have hsq : √(y ^ 2 - z₁ ^ 2) ^ 2 = y ^ 2 - z₁ ^ 2 := Real.sq_sqrt hsub.le
  simpa only [hsq] using intervalIntegral_inv_sqrt_sq_sub_sq hR

/-- The outer `z₁`-integral in the proof of Theorem 1 (Eqs. (11) and (13)): for `a ≠ 0` and
`σ ≠ 0`,
`∫ z₁ in -y..y, exp (a * z₁ / σ^2) = (σ^2 / a) * (exp (y * a / σ^2) - exp (-y * a / σ^2))`. -/
theorem intervalIntegral_exp_mul_div_sq {a σ : ℝ} (ha : a ≠ 0) (hσ : σ ≠ 0) (y : ℝ) :
    (∫ z₁ in -y..y, exp (a * z₁ / σ ^ 2)) =
      (σ ^ 2 / a) * (exp (y * a / σ ^ 2) - exp (-(y * a / σ ^ 2))) := by
  have hderiv : ∀ z₁ ∈ uIcc (-y) y,
      HasDerivAt (fun t : ℝ ↦ (σ ^ 2 / a) * exp (a * t / σ ^ 2))
        (exp (a * z₁ / σ ^ 2)) z₁ := by
    intro z₁ _
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t / σ ^ 2) (a / σ ^ 2) z₁ := by
      simpa using ((hasDerivAt_id z₁).const_mul a).div_const (σ ^ 2)
    refine (hlin.exp.const_mul (σ ^ 2 / a)).congr_deriv ?_
    field_simp
  have hcont : Continuous (fun t : ℝ ↦ exp (a * t / σ ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-y) y)]
  have h1 : a * y / σ ^ 2 = y * a / σ ^ 2 := by ring
  have h2 : a * -y / σ ^ 2 = -(y * a / σ ^ 2) := by ring
  rw [h1, h2, mul_sub]

/-- Derivation of the closed-form Abar density from the iterated integral in Eq. (11) via
Eq. `\label{reason}` (Eq. (12)) and Eq. (13) (`AzimiPDF_arXiv.tex`), valid for all
`a ≥ 0`, `σ > 0`, and `y > 0`. -/
theorem abarPDFReal_eq_iteratedIntegral {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 < y) :
    (2 * y / ((2 * π) ^ (3 / 2 : ℝ) * σ ^ 3)) * exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
        (∫ z₁ in -y..y, exp (a * z₁ / σ ^ 2) *
          (∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2), 1 / √(y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) =
      abarPDFReal a σ y := by
  have hly : -y ≤ y := by linarith
  have hae : ∀ᵐ z₁ ∂volume, z₁ ∈ uIoc (-y) y →
      exp (a * z₁ / σ ^ 2) *
          (∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2), 1 / √(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) =
        exp (a * z₁ / σ ^ 2) * π := by
    have hnot : ∀ᵐ z₁ : ℝ ∂volume, z₁ ≠ y := by
      rw [ae_iff]
      simp
    filter_upwards [hnot] with z₁ hz₁ hmem
    rw [uIoc_of_le hly, mem_Ioc] at hmem
    have hlt : z₁ < y := lt_of_le_of_ne hmem.2 hz₁
    have hsq : z₁ ^ 2 < y ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hy]
      exact abs_lt.mpr ⟨hmem.1, hlt⟩
    rw [intervalIntegral_inv_sqrt_sub_sq_sub_sq hsq]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const]
  have h2π : 0 < 2 * π := by positivity
  have hrpow : (2 * π) ^ (3 / 2 : ℝ) = 2 * π * √(2 * π) := by
    have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by ring
    rw [he, Real.rpow_add h2π, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hπne : π ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr h2π
  rcases ha.eq_or_lt' with rfl | ha_pos
  · simp only [zero_mul, zero_div, Real.exp_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      smul_eq_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [hrpow, abarPDFReal_zero_left hσ hy.le, Real.sqrt_div zero_le_two,
      Real.sqrt_mul zero_le_two]
    have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hπsqrt : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp
    nlinarith [h2sq]
  · rw [intervalIntegral_exp_mul_div_sq ha_pos.ne' hσ.ne' y, hrpow,
      abarPDFReal_of_pos ha_pos hσ hy.le]
    have h1 : -(y - a) ^ 2 / (2 * σ ^ 2) = -(y ^ 2 + a ^ 2) / (2 * σ ^ 2) + y * a / σ ^ 2 := by
      field_simp
      ring
    have h2 : -(y + a) ^ 2 / (2 * σ ^ 2) = -(y ^ 2 + a ^ 2) / (2 * σ ^ 2) + -(y * a / σ ^ 2) := by
      field_simp
      ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    field_simp

/-- The pushforward of the three-dimensional spherical Gaussian measure
`multivariateGaussian m (σ^2 • 1)` under the Euclidean norm `x ↦ ‖x‖` is `abarMeasure ‖m‖ σ`. -/
theorem map_norm_multivariateGaussian_three_eq_abarMeasure (m : EuclideanSpace ℝ (Fin 3))
    {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))).map (fun x ↦ ‖x‖) =
      abarMeasure ‖m‖ σ := by
  rw [TauCeti.Probability.map_norm_multivariateGaussian_noncentral_of_scale m hσ,
    abarMeasure_eq_noncentralChiMeasure (norm_nonneg m) hσ]
  have h1 : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num [Fintype.card_fin]
  have h2 : ‖m‖₊ / σ.toNNReal = (‖m‖ / σ).toNNReal := by
    apply NNReal.eq
    simp [Real.coe_toNNReal _ hσ.le, Real.coe_toNNReal _ (div_nonneg (norm_nonneg m) hσ.le)]
  rw [h1, h2]

/-- The pushforward of the three-dimensional spherical Gaussian measure
`multivariateGaussian m (σ^2 • 1)` under the squared Euclidean norm `x ↦ ‖x‖^2` is
`abarPlusMeasure ‖m‖ σ`. -/
theorem map_norm_sq_multivariateGaussian_three_eq_abarPlusMeasure (m : EuclideanSpace ℝ (Fin 3))
    {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))).map (fun x ↦ ‖x‖ ^ 2) =
      abarPlusMeasure ‖m‖ σ := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) =
      (fun y : ℝ ↦ y ^ 2) ∘ fun x ↦ ‖x‖ := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_norm_multivariateGaussian_three_eq_abarMeasure m hσ,
    abarMeasure_map_sq (norm_nonneg m) hσ]

/-- For any mean vector `m ∈ ℝ^3`, scale `σ > 0`, and radius `y ∈ ℝ`, the three-dimensional
spherical Gaussian probability of the open ball `{x | ‖x‖ < y}` equals
`ENNReal.ofReal (abarCDFReal ‖m‖ σ y)` (Eq. `\label{pdfproof}`). -/
theorem multivariateGaussian_three_ball_eq_ofReal_abarCDFReal (m : EuclideanSpace ℝ (Fin 3))
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) {x | ‖x‖ < y} =
      ENNReal.ofReal (abarCDFReal ‖m‖ σ y) := by
  have hpre : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ < y} = (fun x ↦ ‖x‖) ⁻¹' Iio y := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_Iio,
    map_norm_multivariateGaussian_three_eq_abarMeasure m hσ]
  let _ := isProbabilityMeasure_abarMeasure (norm_nonneg m) hσ
  have hnoatom : abarMeasure ‖m‖ σ {y} = 0 := by
    rw [abarMeasure_def, withDensity_apply _ (measurableSet_singleton y)]
    simp [Measure.restrict_singleton]
  have hIio : abarMeasure ‖m‖ σ (Iio y) = abarMeasure ‖m‖ σ (Iic y) := by
    rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (lt_irrefl y))
      (measurableSet_singleton y), hnoatom, add_zero]
  rw [hIio, ← ofReal_measureReal, ← cdf_eq_real, cdf_abarMeasure_eq (norm_nonneg m) hσ y]

/-- Rotational invariance of the three-dimensional spherical Gaussian ball probability (Eq. (10),
`\label{pdfproof}`, `AzimiPDF_arXiv.tex`): the probability of `{x | ‖x‖ < y}` under
`N(m, σ^2 I_3)` equals the probability under the coordinate-aligned Gaussian
`N(![‖m‖, 0, 0], σ^2 I_3)`. -/
theorem multivariateGaussian_three_ball_eq_aligned (m : EuclideanSpace ℝ (Fin 3))
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) {x | ‖x‖ < y} =
      multivariateGaussian (WithLp.toLp 2 ![‖m‖, 0, 0])
        (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) {x | ‖x‖ < y} := by
  rw [multivariateGaussian_three_ball_eq_ofReal_abarCDFReal m hσ y,
    multivariateGaussian_three_ball_eq_ofReal_abarCDFReal (WithLp.toLp 2 ![‖m‖, 0, 0]) hσ y]
  have hnorm : ‖(WithLp.toLp 2 ![‖m‖, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖m‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq (norm_nonneg m)]
  rw [hnorm]

/-! ### Section 3: Theorems 1 and 2 for three independent Gaussian random variables -/

/-- **Theorem 2 (`Fin 3` family form, Section III.C, Application 3)**: If `Y : Fin 3 → Ω → ℝ` is an
independent family of Gaussian random variables with means `a : Fin 3 → ℝ` and common variance
`σ^2` (`σ > 0`), then `∑ i, (Y i)^2` has law `abarPlusMeasure √(∑ i, (a i)^2) σ`. -/
theorem hasLaw_sum_sq_fin3_gaussianReal_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin 3 → Ω → ℝ} {a : Fin 3 → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ i : Fin 3, HasLaw (Y i) (gaussianReal (a i) (σ.toNNReal ^ 2)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin 3, Y i ω ^ 2)
      (abarPlusMeasure √(∑ i : Fin 3, a i ^ 2) σ) P := by
  have hindep_div : iIndepFun (fun i ω ↦ Y i ω / σ) P :=
    hindep.comp (fun _ x ↦ x / σ) (fun _ ↦ by fun_prop)
  have hlaw_div : ∀ i : Fin 3, HasLaw (fun ω ↦ Y i ω / σ) (gaussianReal (a i / σ) 1) P := by
    intro i
    have h := gaussianReal_div_const (hlaw i) σ
    have hvar : σ.toNNReal ^ 2 / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
      apply NNReal.eq
      simp [Real.coe_toNNReal _ hσ.le, div_self (pow_ne_zero 2 hσ.ne')]
    rwa [hvar] at h
  have hchi := hindep_div.hasLaw_sum_sq_gaussianReal_noncentral hlaw_div
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num [Fintype.card_fin]
  have hparam : (∑ i : Fin 3, ‖a i / σ‖₊ ^ 2) =
      (√(∑ i : Fin 3, a i ^ 2) / σ).toNNReal ^ 2 := by
    apply NNReal.eq
    have hsum_nn : 0 ≤ ∑ i : Fin 3, a i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
    have hdiv_nn : 0 ≤ √(∑ i : Fin 3, a i ^ 2) / σ :=
      div_nonneg (Real.sqrt_nonneg _) hσ.le
    simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
      Real.coe_toNNReal _ hdiv_nn, div_pow, Real.sq_sqrt hsum_nn, Finset.sum_div]
  rw [hcard, hparam] at hchi
  have hmap := (HasLaw.mk (by fun_prop : AEMeasurable (fun x : ℝ ↦ σ ^ 2 * x) _)
    (abarPlusMeasure_eq_map_noncentralChiSquaredMeasure (Real.sqrt_nonneg _) hσ).symm).fun_comp hchi
  refine hmap.congr (.of_forall fun ω ↦ ?_)
  simp only [div_pow, ← Finset.sum_div]
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')).symm

/-- **Theorem 2 (Section III.C, Application 3, `AzimiPDF_arXiv.tex`)**: If `Y₁, Y₂, Y₃`
are independent Gaussian random variables with means `a₁, a₂, a₃` and common variance `σ^2`
(`σ > 0`), then `Y₁^2 + Y₂^2 + Y₃^2` has law `abarPlusMeasure √(a₁^2 + a₂^2 + a₃^2) σ`. -/
theorem hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    HasLaw (fun ω ↦ Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2)
      (abarPlusMeasure √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ) P := by
  have hlaw : ∀ i : Fin 3,
      HasLaw (![Y₁, Y₂, Y₃] i) (gaussianReal (![a₁, a₂, a₃] i) (σ.toNNReal ^ 2)) P := by
    intro i
    fin_cases i
    · exact hY₁
    · exact hY₂
    · exact hY₃
  have h := hasLaw_sum_sq_fin3_gaussianReal_abarPlusMeasure hσ hindep hlaw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  exact h

/-- Under the hypotheses of Theorem 2, `Y₁^2 + Y₂^2 + Y₃^2` has a probability density function with
respect to Lebesgue measure. -/
theorem hasPDF_sum_sq_three_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    HasPDF (fun ω ↦ Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2) P :=
  hasPDF_of_hasLaw_abarPlusMeasure
    (hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure hσ hindep hY₁ hY₂ hY₃)

/-- **Theorem 2 PDF formula (Eq. `\label{abar+}` / Eq. (14), `AzimiPDF_arXiv.tex`)**: The
probability density function of `Y₁^2 + Y₂^2 + Y₃^2` agrees almost everywhere with
`abarPlusPDF √(a₁^2 + a₂^2 + a₃^2) σ`. -/
theorem pdf_sum_sq_three_gaussianReal_eq_abarPlusPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    pdf (fun ω ↦ Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2) P =ᵐ[volume]
      abarPlusPDF √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ :=
  pdf_eq_abarPlusPDF_of_hasLaw_abarPlusMeasure
    (hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure hσ hindep hY₁ hY₂ hY₃)

/-- **Proof of Theorem 2 CDF formula (Eq. `\label{abar+cdf}` / Eq. (15), `AzimiPDF_arXiv.tex`)**:
The cumulative distribution function of the law of `Y₁^2 + Y₂^2 + Y₃^2` at `y` equals
`abarCDFReal √(a₁^2 + a₂^2 + a₃^2) σ √y`. -/
theorem cdf_sum_sq_three_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) (y : ℝ) :
    cdf (P.map (fun ω ↦ Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2)) y =
      abarCDFReal √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ √y := by
  rw [(hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure hσ hindep hY₁ hY₂ hY₃).map_eq,
    cdf_abarPlusMeasure_eq (Real.sqrt_nonneg _) hσ y]

/-- **Theorem 1 (`Fin 3` family form, Section III.A, Application 1)**: If `Y : Fin 3 → Ω → ℝ` is an
independent family of Gaussian random variables with means `a : Fin 3 → ℝ` and common variance
`σ^2` (`σ > 0`), then `√(∑ i, (Y i)^2)` has law `abarMeasure √(∑ i, (a i)^2) σ`. -/
theorem hasLaw_sqrt_sum_sq_fin3_gaussianReal_abarMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin 3 → Ω → ℝ} {a : Fin 3 → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ i : Fin 3, HasLaw (Y i) (gaussianReal (a i) (σ.toNNReal ^ 2)) P) :
    HasLaw (fun ω ↦ √(∑ i : Fin 3, Y i ω ^ 2))
      (abarMeasure √(∑ i : Fin 3, a i ^ 2) σ) P :=
  (HasLaw.mk (by fun_prop : AEMeasurable Real.sqrt _)
    (abarPlusMeasure_map_sqrt (Real.sqrt_nonneg _) hσ)).fun_comp
    (hasLaw_sum_sq_fin3_gaussianReal_abarPlusMeasure hσ hindep hlaw)

/-- **Theorem 1 (Section III.A, Application 1, `AzimiPDF_arXiv.tex`)**: If `Y₁, Y₂, Y₃`
are independent Gaussian random variables with means `a₁, a₂, a₃` and common variance `σ^2`
(`σ > 0`), then `√(Y₁^2 + Y₂^2 + Y₃^2)` has the Abar distribution
`abarMeasure √(a₁^2 + a₂^2 + a₃^2) σ`. -/
theorem hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    HasLaw (fun ω ↦ √(Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2))
      (abarMeasure √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ) P :=
  (HasLaw.mk (by fun_prop : AEMeasurable Real.sqrt _)
    (abarPlusMeasure_map_sqrt (Real.sqrt_nonneg _) hσ)).fun_comp
    (hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure hσ hindep hY₁ hY₂ hY₃)

/-- Under the hypotheses of Theorem 1, `√(Y₁^2 + Y₂^2 + Y₃^2)` has a probability density function
with respect to Lebesgue measure. -/
theorem hasPDF_sqrt_sum_sq_three_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    HasPDF (fun ω ↦ √(Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2)) P :=
  hasPDF_of_hasLaw_abarMeasure
    (hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure hσ hindep hY₁ hY₂ hY₃)

/-- **Theorem 1 PDF formula (`AzimiPDF_arXiv.tex`)**: The probability density
function of `√(Y₁^2 + Y₂^2 + Y₃^2)` agrees almost everywhere with
`abarPDF √(a₁^2 + a₂^2 + a₃ ^ 2) σ`. -/
theorem pdf_sqrt_sum_sq_three_gaussianReal_eq_abarPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) :
    pdf (fun ω ↦ √(Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2)) P =ᵐ[volume]
      abarPDF √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ :=
  pdf_eq_abarPDF_of_hasLaw_abarMeasure
    (hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure hσ hindep hY₁ hY₂ hY₃)

/-- **Theorem 1 CDF formula**: The cumulative distribution function of the law of
`√(Y₁^2 + Y₂^2 + Y₃^2)` at `y` equals `abarCDFReal √(a₁^2 + a₂^2 + a₃^2) σ y`. -/
theorem cdf_sqrt_sum_sq_three_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ Y₃ : Ω → ℝ} {a₁ a₂ a₃ σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P)
    (hY₂ : HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P)
    (hY₃ : HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P) (y : ℝ) :
    cdf (P.map (fun ω ↦ √(Y₁ ω ^ 2 + Y₂ ω ^ 2 + Y₃ ω ^ 2))) y =
      abarCDFReal √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) σ y := by
  rw [(hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure hσ hindep hY₁ hY₂ hY₃).map_eq,
    cdf_abarMeasure_eq (Real.sqrt_nonneg _) hσ y]

/-! ### Section 4: Application 2 — 3D Thomas cluster process offspring distance laws -/

/-- If a random vector `X : Ω → EuclideanSpace ℝ (Fin 3)` has the three-dimensional spherical
Gaussian law `multivariateGaussian c (σ^2 • 1)` with `σ > 0`, then its Euclidean norm `‖X ω‖` has
law `abarMeasure ‖c‖ σ`. -/
theorem hasLaw_norm_multivariateGaussian_three_abarMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 3)} {c : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (hσ : 0 < σ)
    (hX : HasLaw X (multivariateGaussian c (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P) :
    HasLaw (fun ω ↦ ‖X ω‖) (abarMeasure ‖c‖ σ) P :=
  (HasLaw.mk (by fun_prop) (map_norm_multivariateGaussian_three_eq_abarMeasure c hσ)).fun_comp hX

/-- If a random vector `X : Ω → EuclideanSpace ℝ (Fin 3)` has the three-dimensional spherical
Gaussian law `multivariateGaussian c (σ^2 • 1)` with `σ > 0`, then its squared Euclidean norm
`‖X ω‖^2` has law `abarPlusMeasure ‖c‖ σ`. -/
theorem hasLaw_norm_sq_multivariateGaussian_three_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 3)} {c : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (hσ : 0 < σ)
    (hX : HasLaw X (multivariateGaussian c (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (abarPlusMeasure ‖c‖ σ) P :=
  (HasLaw.mk (by fun_prop)
    (map_norm_sq_multivariateGaussian_three_eq_abarPlusMeasure c hσ)).fun_comp hX

/-- **Application 2 (Section III.B, 3D Thomas cluster process offspring distance distribution,
`AzimiPDF_arXiv.tex`)**: For a parent cluster center `c ∈ ℝ^3`, a reference point
`x₀ ∈ ℝ^3`, and an isotropic 3D Gaussian offspring displacement
`Z : Ω → EuclideanSpace ℝ (Fin 3)` with law `multivariateGaussian 0 (σ^2 • 1)` (`σ > 0`), the
Euclidean distance `dist (c + Z ω) x₀` from the offspring location `c + Z ω` to `x₀` has the Abar
distribution `abarMeasure (dist c x₀) σ`. -/
theorem hasLaw_dist_thomasClusterOffspring_abarMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 3)}
    (c x₀ : EuclideanSpace ℝ (Fin 3)) {σ : ℝ} (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P) :
    HasLaw (fun ω ↦ dist (c + Z ω) x₀) (abarMeasure (dist c x₀) σ) P := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hshift_map :
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))).map
        (fun z ↦ (c - x₀) + z) =
        multivariateGaussian (c - x₀) (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) hS (c - x₀) 1
  have hshift : HasLaw (fun ω ↦ (c - x₀) + Z ω)
      (multivariateGaussian (c - x₀) (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P :=
    (HasLaw.mk (by fun_prop) hshift_map).fun_comp hZ
  have hnorm := hasLaw_norm_multivariateGaussian_three_abarMeasure hσ hshift
  rw [← dist_eq_norm c x₀] at hnorm
  refine hnorm.congr (.of_forall fun ω ↦ ?_)
  dsimp
  rw [dist_eq_norm, add_sub_right_comm]

/-- In a 3D Thomas cluster process, the squared Euclidean distance `dist (c + Z ω) x₀ ^ 2` from an
offspring point `c + Z ω` to a reference point `x₀` has law `abarPlusMeasure (dist c x₀) σ`. -/
theorem hasLaw_sq_dist_thomasClusterOffspring_abarPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 3)}
    (c x₀ : EuclideanSpace ℝ (Fin 3)) {σ : ℝ} (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P) :
    HasLaw (fun ω ↦ dist (c + Z ω) x₀ ^ 2) (abarPlusMeasure (dist c x₀) σ) P :=
  (HasLaw.mk (by fun_prop : AEMeasurable (fun y : ℝ ↦ y ^ 2) _)
    (abarMeasure_map_sq dist_nonneg hσ)).fun_comp
    (hasLaw_dist_thomasClusterOffspring_abarMeasure c x₀ hσ hZ)

/-- When the reference point is the parent cluster center itself (`x₀ = c`), the intra-cluster
offspring distance `dist (c + Z ω) c` in a 3D Thomas cluster process has the three-degree central
chi (Maxwell–Boltzmann) law `abarMeasure 0 σ = TauCeti.Probability.chiMeasure 3 σ`. -/
theorem hasLaw_dist_thomasClusterOffspring_self_chiMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 3)}
    (c : EuclideanSpace ℝ (Fin 3)) {σ : ℝ} (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P) :
    HasLaw (fun ω ↦ dist (c + Z ω) c) (TauCeti.Probability.chiMeasure 3 σ) P := by
  have h := hasLaw_dist_thomasClusterOffspring_abarMeasure c c hσ hZ
  rwa [dist_self, abarMeasure_zero_left hσ] at h

/-! ### Section 5: Non-vacuity witness and explicit triple-integral form of Eq. (10) -/

/-- **Non-vacuity witness for Theorems 1 and 2**: for any means `a₁, a₂, a₃ ∈ ℝ` and scale `σ > 0`,
the product probability space `Fin 3 → ℝ` equipped with `Measure.pi` jointly satisfies every
hypothesis of `hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure` (Theorem 1) and
`hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure` (Theorem 2). -/
theorem nonvacuous_three_gaussianReal_hypotheses (a₁ a₂ a₃ σ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₁ Y₂ Y₃ : Ω → ℝ),
      iIndepFun ![Y₁, Y₂, Y₃] P ∧
        HasLaw Y₁ (gaussianReal a₁ (σ.toNNReal ^ 2)) P ∧
        HasLaw Y₂ (gaussianReal a₂ (σ.toNNReal ^ 2)) P ∧
        HasLaw Y₃ (gaussianReal a₃ (σ.toNNReal ^ 2)) P := by
  let μ : Fin 3 → Measure ℝ := fun i ↦ gaussianReal (![a₁, a₂, a₃] i) (σ.toNNReal ^ 2)
  refine ⟨Fin 3 → ℝ, inferInstance, Measure.pi μ, inferInstance,
    fun ω ↦ ω 0, fun ω ↦ ω 1, fun ω ↦ ω 2, ?_, ?_, ?_, ?_⟩
  · have hpi : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) (Measure.pi μ) :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hfun : ![fun ω : Fin 3 → ℝ ↦ ω 0, fun ω ↦ ω 1, fun ω ↦ ω 2] =
        fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i := by
      ext i ω
      fin_cases i <;> rfl
    rwa [hfun]
  · exact ⟨(measurable_pi_apply (0 : Fin 3)).aemeasurable,
      (MeasureTheory.measurePreserving_eval μ 0).map_eq⟩
  · exact ⟨(measurable_pi_apply (1 : Fin 3)).aemeasurable,
      (MeasureTheory.measurePreserving_eval μ 1).map_eq⟩
  · exact ⟨(measurable_pi_apply (2 : Fin 3)).aemeasurable,
      (MeasureTheory.measurePreserving_eval μ 2).map_eq⟩

private theorem integral_gaussianReal_eq_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂gaussianReal μ (σ.toNNReal ^ 2)) =
      ∫ x : ℝ, gaussianPDFReal μ (σ.toNNReal ^ 2) x * f x := by
  have hv : σ.toNNReal ^ 2 ≠ 0 := pow_ne_zero 2 (Real.toNNReal_pos.mpr hσ).ne'
  rw [gaussianReal_of_var_ne_zero μ hv]
  have hwd : volume.withDensity (gaussianPDF μ (σ.toNNReal ^ 2)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal μ (σ.toNNReal ^ 2) x)) := rfl
  rw [hwd,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gaussianPDFReal μ (σ.toNNReal ^ 2)).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg μ (σ.toNNReal ^ 2)))]
  simp_rw [smul_eq_mul]

private theorem integral_eq_intervalIntegral_of_zero_outside {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ}
    (hzero : ∀ x ∉ Ioo (-r) r, f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in -r..r, f x := by
  have hle : -r ≤ r := by linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]

/-- Explicit triple-iterated-integral representation of Eq. `\label{pdfproof}` (Eq. (10),
`AzimiPDF_arXiv.tex`): for any mean vector `m ∈ ℝ^3`, scale `σ > 0`, and radius `y ≥ 0`,
the three-dimensional spherical Gaussian ball probability equals the triple iterated integral over
the Euclidean ball `z₁^2 + z₂^2 + z₃^2 < y^2`. -/
theorem multivariateGaussian_three_ball_eq_tripleIntegral (m : EuclideanSpace ℝ (Fin 3))
    {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) {x | ‖x‖ < y}).toReal =
      ∫ z₁ in -y..y,
        ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
          ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
            (1 / ((2 * π) ^ (3 / 2 : ℝ) * σ ^ 3)) *
              exp (-((z₁ - m 0) ^ 2 + (z₂ - m 1) ^ 2 + (z₃ - m 2) ^ 2) / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := σ.toNNReal ^ 2
  let μ : Fin 3 → Measure ℝ := fun i ↦ gaussianReal (m i) v
  let Ppi : Measure (Fin 3 → ℝ) := Measure.pi μ
  let Pprod : Measure (ℝ × (ℝ × ℝ)) := (μ 0).prod ((μ 1).prod (μ 2))
  let B : Set (ℝ × (ℝ × ℝ)) := {z | z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 < y ^ 2}
  have hBmeas : MeasurableSet B :=
    (isOpen_lt (by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) ↦
      z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) continuous_const).measurableSet
  have hstep1 :
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) {x | ‖x‖ < y}).toReal =
        Pprod.real B := by
    have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) Ppi :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (μ i) Ppi := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval μ i).map_eq⟩
    have hsqrt := hasLaw_sqrt_sum_sq_fin3_gaussianReal_abarMeasure hσ hindep hlaw
    have hnorm : √(∑ i : Fin 3, m i ^ 2) = ‖m‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm] at hsqrt
    have hball_pi :
        Ppi {ω : Fin 3 → ℝ | √(∑ i : Fin 3, ω i ^ 2) < y} =
          ENNReal.ofReal (abarCDFReal ‖m‖ σ y) := by
      have hpre : {ω : Fin 3 → ℝ | √(∑ i : Fin 3, ω i ^ 2) < y} =
          (fun ω : Fin 3 → ℝ ↦ √(∑ i : Fin 3, ω i ^ 2)) ⁻¹' Iio y := rfl
      rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_Iio, hsqrt.map_eq]
      let _ := isProbabilityMeasure_abarMeasure (norm_nonneg m) hσ
      have hnoatom : abarMeasure ‖m‖ σ {y} = 0 := by
        rw [abarMeasure_def, withDensity_apply _ (measurableSet_singleton y)]
        simp [Measure.restrict_singleton]
      have hIio : abarMeasure ‖m‖ σ (Iio y) = abarMeasure ‖m‖ σ (Iic y) := by
        rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (lt_irrefl y))
          (measurableSet_singleton y), hnoatom, add_zero]
      rw [hIio, ← ofReal_measureReal, ← cdf_eq_real, cdf_abarMeasure_eq (norm_nonneg m) hσ y]
    let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)))
    have he : MeasurePreserving e Ppi Pprod :=
      (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).trans
        ((MeasurePreserving.id (μ 0)).prod
          (MeasureTheory.measurePreserving_piFinTwo (fun j : Fin 2 ↦ μ (Fin.succAbove 0 j))))
    have hpreB : e ⁻¹' B = {ω : Fin 3 → ℝ | √(∑ i : Fin 3, ω i ^ 2) < y} := by
      ext ω
      have he_eq : (e ω).1 ^ 2 + (e ω).2.1 ^ 2 + (e ω).2.2 ^ 2 = ∑ i : Fin 3, ω i ^ 2 := by
        rw [Fin.sum_univ_three]
        rfl
      change (e ω).1 ^ 2 + (e ω).2.1 ^ 2 + (e ω).2.2 ^ 2 < y ^ 2 ↔ √(∑ i : Fin 3, ω i ^ 2) < y
      rw [he_eq]
      rcases hy.eq_or_lt' with rfl | hypos
      · refine iff_of_false ?_ ?_
        · exact not_lt.mpr (by rw [sq, mul_zero]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        · exact not_lt.mpr (Real.sqrt_nonneg _)
      · exact (Real.sqrt_lt' hypos).symm
    rw [multivariateGaussian_three_ball_eq_ofReal_abarCDFReal m hσ y, ← hball_pi, ← hpreB,
      Measure.real_def, he.measure_preimage hBmeas.nullMeasurableSet]
  rw [hstep1]
  have hind : Pprod.real B = ∫ z : ℝ × (ℝ × ℝ), B.indicator (fun _ ↦ (1 : ℝ)) z ∂Pprod :=
    (integral_indicator_one hBmeas).symm
  have hintB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) Pprod :=
    (integrableOn_const (hs := measure_ne_top Pprod B)).integrable_indicator hBmeas
  have hfub1 := MeasureTheory.integral_prod (B.indicator (fun _ ↦ (1 : ℝ))) hintB
  have hint2 : ∀ᵐ z₁ ∂(μ 0),
      Integrable (fun p : ℝ × ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (z₁, p)) ((μ 1).prod (μ 2)) :=
    hintB.prod_right_ae
  have hfub2 :
      (∫ z₁ : ℝ, ∫ p : ℝ × ℝ, B.indicator (fun _ ↦ (1 : ℝ)) (z₁, p) ∂(μ 1).prod (μ 2) ∂μ 0) =
        ∫ z₁ : ℝ, ∫ z₂ : ℝ, ∫ z₃ : ℝ,
          B.indicator (fun _ ↦ (1 : ℝ)) (z₁, z₂, z₃) ∂μ 2 ∂μ 1 ∂μ 0 := by
    refine integral_congr_ae ?_
    filter_upwards [hint2] with z₁ hz₁
    exact MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (z₁, p)) hz₁
  rw [hind, hfub1, hfub2]
  have hinner3 : ∀ z₁ z₂ : ℝ,
      (∫ z₃ : ℝ, B.indicator (fun _ ↦ (1 : ℝ)) (z₁, z₂, z₃) ∂μ 2) =
        ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
          gaussianPDFReal (m 2) v z₃ := by
    intro z₁ z₂
    rw [integral_gaussianReal_eq_mul (m 2) hσ]
    by_cases hpos : 0 < y ^ 2 - z₁ ^ 2 - z₂ ^ 2
    · set r : ℝ := √(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = y ^ 2 - z₁ ^ 2 - z₂ ^ 2 := Real.sq_sqrt hpos.le
      have hcongr : ∀ z₃ : ℝ,
          gaussianPDFReal (m 2) (σ.toNNReal ^ 2) z₃ * B.indicator (fun _ ↦ (1 : ℝ)) (z₁, z₂, z₃) =
            (Ioo (-r) r).indicator (gaussianPDFReal (m 2) v) z₃ := by
        intro z₃
        have hmem : (z₁, z₂, z₃) ∈ B ↔ z₃ ∈ Ioo (-r) r := by
          simp only [B, mem_ofPred_eq, mem_Ioo]
          have h1 : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 < y ^ 2 ↔ z₃ ^ 2 < r ^ 2 := by
            rw [hr2]
            constructor <;> intro h <;> linarith
          rw [h1, sq_lt_sq, abs_of_pos hr, abs_lt]
        by_cases h : (z₁, z₂, z₃) ∈ B
        · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h), mul_one]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h), mul_zero]
      simp_rw [hcongr]
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    · have hle : y ^ 2 - z₁ ^ 2 - z₂ ^ 2 ≤ 0 := not_lt.mp hpos
      have hr0 : √(y ^ 2 - z₁ ^ 2 - z₂ ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
      rw [hr0, neg_zero, intervalIntegral.integral_same]
      have hzero : ∀ z₃ : ℝ,
          gaussianPDFReal (m 2) (σ.toNNReal ^ 2) z₃ *
            B.indicator (fun _ ↦ (1 : ℝ)) (z₁, z₂, z₃) = 0 := by
        intro z₃
        have hnot : (z₁, z₂, z₃) ∉ B := by
          simp only [B, mem_ofPred_eq, not_lt]
          nlinarith [sq_nonneg z₃]
        rw [indicator_of_notMem hnot, mul_zero]
      simp_rw [hzero, integral_zero]
  simp_rw [hinner3]
  have hinner2 : ∀ z₁ : ℝ,
      (∫ z₂ : ℝ,
          (∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
            gaussianPDFReal (m 2) v z₃) ∂μ 1) =
        ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
          gaussianPDFReal (m 1) v z₂ *
            ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
              gaussianPDFReal (m 2) v z₃ := by
    intro z₁
    rw [integral_gaussianReal_eq_mul (m 1) hσ]
    refine integral_eq_intervalIntegral_of_zero_outside (Real.sqrt_nonneg _) fun z₂ hz₂ ↦ ?_
    have hle : y ^ 2 - z₁ ^ 2 - z₂ ^ 2 ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hpos1 : 0 < y ^ 2 - z₁ ^ 2 := by nlinarith [sq_nonneg z₂]
      have hR : 0 < √(y ^ 2 - z₁ ^ 2) := Real.sqrt_pos.mpr hpos1
      have hsq : z₂ ^ 2 < √(y ^ 2 - z₁ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hpos1.le]
        linarith
      rw [sq_lt_sq, abs_of_pos hR, abs_lt] at hsq
      exact hz₂ hsq
    rw [Real.sqrt_eq_zero_of_nonpos hle, neg_zero, intervalIntegral.integral_same, mul_zero]
  simp_rw [hinner2]
  rw [integral_gaussianReal_eq_mul (m 0) hσ]
  have houter1 :
      (∫ z₁ : ℝ,
          gaussianPDFReal (m 0) v z₁ *
            ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
              gaussianPDFReal (m 1) v z₂ *
                ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
                  gaussianPDFReal (m 2) v z₃) =
        ∫ z₁ in -y..y,
          gaussianPDFReal (m 0) v z₁ *
            ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
              gaussianPDFReal (m 1) v z₂ *
                ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
                  gaussianPDFReal (m 2) v z₃ := by
    refine integral_eq_intervalIntegral_of_zero_outside hy fun z₁ hz₁ ↦ ?_
    have hle : y ^ 2 - z₁ ^ 2 ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hy_pos : 0 < y := by
        rcases hy.eq_or_lt' with rfl | h
        · nlinarith [sq_nonneg z₁]
        · exact h
      have hsq : z₁ ^ 2 < y ^ 2 := by linarith
      rw [sq_lt_sq, abs_of_pos hy_pos, abs_lt] at hsq
      exact hz₁ hsq
    rw [Real.sqrt_eq_zero_of_nonpos hle, neg_zero, intervalIntegral.integral_same, mul_zero]
  rw [houter1]
  have hprod_pdf : ∀ z₁ z₂ z₃ : ℝ,
      gaussianPDFReal (m 0) v z₁ * (gaussianPDFReal (m 1) v z₂ * gaussianPDFReal (m 2) v z₃) =
        (1 / ((2 * π) ^ (3 / 2 : ℝ) * σ ^ 3)) *
          exp (-((z₁ - m 0) ^ 2 + (z₂ - m 1) ^ 2 + (z₃ - m 2) ^ 2) / (2 * σ ^ 2)) := by
    intro z₁ z₂ z₃
    rw [gaussianPDFReal_eq_exp (m 0) hσ z₁, gaussianPDFReal_eq_exp (m 1) hσ z₂,
      gaussianPDFReal_eq_exp (m 2) hσ z₃]
    have h2π : 0 < 2 * π := by positivity
    have hrpow : (2 * π) ^ (3 / 2 : ℝ) = √(2 * π) ^ 3 := by
      have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt h2π.le
      have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by ring
      rw [he, Real.rpow_add h2π, Real.rpow_one, ← Real.sqrt_eq_rpow]
      calc
        2 * π * √(2 * π) = √(2 * π) ^ 2 * √(2 * π) := by rw [hsq]
        _ = √(2 * π) ^ 3 := by ring
    have hexp :
        exp (-(z₁ - m 0) ^ 2 / (2 * σ ^ 2)) *
            (exp (-(z₂ - m 1) ^ 2 / (2 * σ ^ 2)) * exp (-(z₃ - m 2) ^ 2 / (2 * σ ^ 2))) =
          exp (-((z₁ - m 0) ^ 2 + (z₂ - m 1) ^ 2 + (z₃ - m 2) ^ 2) / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hrpow, ← hexp]
    ring
  refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z₃ _ ↦ ?_
  exact hprod_pdf z₁ z₂ z₃

/-- Rotational invariance of the triple iterated Gaussian ball integral in Eq. `\label{pdfproof}`
(Eq. (10), `AzimiPDF_arXiv.tex`): the triple integral with mean vector `(a₁, a₂, a₃)`
equals the coordinate-aligned triple integral with mean vector `(a, 0, 0)` where
`a = √(a₁^2 + a₂^2 + a₃^2)`, and both equal `abarCDFReal a σ y`. -/
theorem tripleIntegral_three_gaussian_eq_aligned (a₁ a₂ a₃ : ℝ) {σ y : ℝ} (hσ : 0 < σ)
    (hy : 0 ≤ y) :
    (∫ z₁ in -y..y,
      ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
        ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
          (1 / ((2 * π) ^ (3 / 2 : ℝ) * σ ^ 3)) *
            exp (-((z₁ - a₁) ^ 2 + (z₂ - a₂) ^ 2 + (z₃ - a₃) ^ 2) / (2 * σ ^ 2))) =
      ∫ z₁ in -y..y,
        ∫ z₂ in -√(y ^ 2 - z₁ ^ 2)..√(y ^ 2 - z₁ ^ 2),
          ∫ z₃ in -√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2)..√(y ^ 2 - z₁ ^ 2 - z₂ ^ 2),
            (1 / ((2 * π) ^ (3 / 2 : ℝ) * σ ^ 3)) *
              exp (-((z₁ - √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) ^ 2 + z₂ ^ 2 + z₃ ^ 2) / (2 * σ ^ 2)) := by
  let m : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a₁, a₂, a₃]
  have hnorm : ‖m‖ = √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [m]
  have h1 := multivariateGaussian_three_ball_eq_tripleIntegral m hσ hy
  have h2 := multivariateGaussian_three_ball_eq_tripleIntegral
    (WithLp.toLp 2 ![‖m‖, 0, 0]) hσ hy
  have hrot := congrArg ENNReal.toReal (multivariateGaussian_three_ball_eq_aligned m hσ y)
  rw [h1, h2] at hrot
  have hm0 : m 0 = a₁ := rfl
  have hm1 : m 1 = a₂ := rfl
  have hm2 : m 2 = a₃ := rfl
  have ha0 : (WithLp.toLp 2 ![‖m‖, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = ‖m‖ := rfl
  have ha1 : (WithLp.toLp 2 ![‖m‖, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  have ha2 : (WithLp.toLp 2 ![‖m‖, 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  rw [hm0, hm1, hm2, ha0, ha1, ha2, hnorm] at hrot
  simpa only [sub_zero] using hrot

end Papers.arxiv_2212_00923

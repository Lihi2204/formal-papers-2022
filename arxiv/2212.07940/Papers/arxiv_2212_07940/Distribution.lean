module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma

import PaperLib.Probability.Distributions.GammaExponentialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exponential-Gamma$(3,\lambda)$ Distribution

This file defines the Exponential-Gamma$(3, \lambda)$ probability density, measure, and cumulative
distribution function on $\mathbb{R}$, proves its convex mixture representation in terms of
`ProbabilityTheory.expMeasure` and `ProbabilityTheory.gammaMeasure`, establishes its CDF and
survival function formulas, and derives its exponential-power moments and $L^2$ integrability.

## Main declarations

- `Papers.«arxiv-2212.07940».egdPDFReal`, `Papers.«arxiv-2212.07940».egdPDF`: real-valued and
  extended-nonnegative probability density functions of $EGD(3, \lambda)$.
- `Papers.«arxiv-2212.07940».egdPDFReal_eq_mixture`: pointwise mixture decomposition into
  exponential and $\mathrm{Gamma}(3, \lambda)$ densities with weight $\lambda / (1 + \lambda)$.
- `Papers.«arxiv-2212.07940».egdMeasure`: the probability measure `volume.withDensity (egdPDF r)`.
- `Papers.«arxiv-2212.07940».egdMeasure_eq_mixture`: measure-level convex mixture decomposition.
- `Papers.«arxiv-2212.07940».egdCDFFormula`, `Papers.«arxiv-2212.07940».cdf_egdMeasure_eq`:
  closed-form CDF of $EGD(3, \lambda)$.
- `Papers.«arxiv-2212.07940».integral_pow_mul_exp_neg_mul_egdMeasure`,
  `Papers.«arxiv-2212.07940».integral_id_egdMeasure`,
  `Papers.«arxiv-2212.07940».integral_sq_egdMeasure`,
  `Papers.«arxiv-2212.07940».memLp_id_egdMeasure`:
  exponential-power moments and finite second moment of $EGD(3, \lambda)$.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 1 (`\eqref{pdfegd}` and line 63): `egdPDFReal`, `egdPDFReal_eq_mixture`,
    `egdMeasure_eq_mixture`.
  - Section 2 (line 83 CDF bracket): `egdCDFFormula`, `cdf_egdMeasure_eq`.
-/

namespace Papers.arxiv_2212_07940

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

/-- Real-valued probability density function of the Exponential-Gamma$(3, r)$ distribution,
supported on `[0, ∞)` and vanishing on `(-∞, 0)`. -/
noncomputable def egdPDFReal (r x : ℝ) : ℝ :=
  if 0 ≤ x then r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x)) else 0

lemma egdPDFReal_def (r x : ℝ) :
    egdPDFReal r x =
      if 0 ≤ x then r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x)) else 0 := by
  rfl

@[simp]
lemma egdPDFReal_of_neg {r x : ℝ} (hx : x < 0) : egdPDFReal r x = 0 := by
  rw [egdPDFReal_def, ite_eq_right_iff]; intro h; exact absurd h (not_le.mpr hx)

@[simp]
lemma egdPDFReal_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    egdPDFReal r x = r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x)) := by
  rw [egdPDFReal_def, ite_eq_left_iff]; intro h; exact absurd hx h

lemma egdPDFReal_pos {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 0 < egdPDFReal r x := by
  rw [egdPDFReal_of_nonneg hx]
  positivity

lemma egdPDFReal_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ egdPDFReal r x := by
  by_cases hx : 0 ≤ x
  · exact (egdPDFReal_pos hr hx).le
  · rw [egdPDFReal_of_neg (not_le.mp hx)]

@[fun_prop]
lemma measurable_egdPDFReal (r : ℝ) : Measurable (egdPDFReal r) := by
  unfold egdPDFReal
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  fun_prop

lemma stronglyMeasurable_egdPDFReal (r : ℝ) : StronglyMeasurable (egdPDFReal r) :=
  (measurable_egdPDFReal r).stronglyMeasurable

/-- Extended-nonnegative probability density function of $EGD(3, r)$. -/
noncomputable def egdPDF (r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (egdPDFReal r x)

lemma egdPDF_def (r x : ℝ) : egdPDF r x = ENNReal.ofReal (egdPDFReal r x) := by rfl

@[simp]
lemma egdPDF_of_neg {r x : ℝ} (hx : x < 0) : egdPDF r x = 0 := by
  rw [egdPDF_def, egdPDFReal_of_neg hx, ENNReal.ofReal_zero]

lemma egdPDF_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    egdPDF r x = ENNReal.ofReal (r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x))) := by
  rw [egdPDF_def, egdPDFReal_of_nonneg hx]

@[fun_prop]
lemma measurable_egdPDF (r : ℝ) : Measurable (egdPDF r) :=
  (measurable_egdPDFReal r).ennreal_ofReal

private lemma gamma3PDFReal_eq {r x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal 3 r x = r ^ 3 / 2 * x ^ 2 * Real.exp (-(r * x)) := by
  have hgam : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpow : x ^ ((3 : ℝ) - 1) = x ^ 2 := by
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr3 : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by norm_cast
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, hgam, hpow, hr3]

/-- Mixture decomposition of the $EGD(3, r)$ real density as a convex combination of
$\mathrm{Exp}(r)$ and $\mathrm{Gamma}(3, r)$ with mixing proportion $r / (1 + r)$. -/
theorem egdPDFReal_eq_mixture {r : ℝ} (hr : 0 < r) (x : ℝ) :
    egdPDFReal r x =
      r / (1 + r) * exponentialPDFReal r x + 1 / (1 + r) * gammaPDFReal 3 r x := by
  by_cases hx : 0 ≤ x
  · have hexp : exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
      simp [exponentialPDFReal, hx]
    rw [egdPDFReal_of_nonneg hx, hexp, gamma3PDFReal_eq hx]
    have hr1 : 1 + r ≠ 0 := by linarith
    field_simp [hr1]
  · have hlt := not_le.mp hx
    have hexp : exponentialPDFReal r x = 0 := by
      rw [exponentialPDFReal, gammaPDFReal, ite_eq_right_iff]; intro h; exact absurd h hx
    have hgam : gammaPDFReal 3 r x = 0 := by
      rw [gammaPDFReal, ite_eq_right_iff]; intro h; exact absurd h hx
    rw [egdPDFReal_of_neg hlt, hexp, hgam]
    ring

private lemma egdPDF_eq_mixture {r : ℝ} (hr : 0 < r) (x : ℝ) :
    egdPDF r x =
      ENNReal.ofReal (r / (1 + r)) * exponentialPDF r x +
        ENNReal.ofReal (1 / (1 + r)) * gammaPDF 3 r x := by
  have hr1 : 0 ≤ r / (1 + r) := by positivity
  have h1r : 0 ≤ 1 / (1 + r) := by positivity
  have hexp_nn : 0 ≤ exponentialPDFReal r x := exponentialPDFReal_nonneg hr x
  have hgam_nn : 0 ≤ gammaPDFReal 3 r x := gammaPDFReal_nonneg (by norm_num) hr x
  rw [egdPDF_def, egdPDFReal_eq_mixture hr x,
    ENNReal.ofReal_add (mul_nonneg hr1 hexp_nn) (mul_nonneg h1r hgam_nn),
    ENNReal.ofReal_mul hr1, ENNReal.ofReal_mul h1r]
  rfl

/-- The $EGD(3, r)$ density integrates to $1$ on $\mathbb{R}$ for $r > 0$. -/
theorem lintegral_egdPDF_eq_one {r : ℝ} (hr : 0 < r) : ∫⁻ x, egdPDF r x = 1 := by
  have hfun : ∀ x, egdPDF r x =
      ENNReal.ofReal (r / (1 + r)) * exponentialPDF r x +
        ENNReal.ofReal (1 / (1 + r)) * gammaPDF 3 r x :=
    fun x ↦ egdPDF_eq_mixture hr x
  have hm_exp : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hm_gam : Measurable (gammaPDF 3 r) := (measurable_gammaPDFReal 3 r).ennreal_ofReal
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (r / (1 + r)) * exponentialPDF r x) :=
    measurable_const.mul hm_exp
  simp_rw [hfun]
  rw [lintegral_add_left hm1,
    lintegral_const_mul _ hm_exp, lintegral_const_mul _ hm_gam,
    lintegral_exponentialPDF_eq_one hr, lintegral_gammaPDF_eq_one (by norm_num) hr,
    mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hr1 : 1 + r ≠ 0 := by linarith
  rw [show r / (1 + r) + 1 / (1 + r) = 1 by field_simp [hr1]; ring, ENNReal.ofReal_one]

/-- The Exponential-Gamma$(3, r)$ measure on `ℝ`. -/
noncomputable def egdMeasure (r : ℝ) : Measure ℝ :=
  volume.withDensity (egdPDF r)

lemma egdMeasure_def (r : ℝ) : egdMeasure r = volume.withDensity (egdPDF r) := by rfl

lemma isProbabilityMeasure_egdMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (egdMeasure r) := by
  refine ⟨?_⟩
  rw [egdMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_egdPDF_eq_one hr

lemma nullSingletonClass_egdMeasure (r : ℝ) : NullSingletonClass (egdMeasure r) := by
  refine ⟨fun x ↦ ?_⟩
  rw [egdMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  simp

lemma egdMeasure_Iio_zero (r : ℝ) : egdMeasure r (Set.Iio 0) = 0 := by
  rw [egdMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio ?_
  intro x hx
  exact egdPDF_of_neg hx

lemma ae_pos_egdMeasure (r : ℝ) : ∀ᵐ x ∂egdMeasure r, 0 < x := by
  have hnull : NullSingletonClass (egdMeasure r) := nullSingletonClass_egdMeasure r
  have hset : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq]
  have hIic : egdMeasure r (Set.Iic 0) = 0 := by
    rw [hset, measure_union (by simp) (by simp),
      egdMeasure_Iio_zero r, measure_singleton, add_zero]
  rw [ae_iff]
  convert hIic using 2
  ext x
  simp [not_lt]

/-- Measure-level mixture characterization: for $r > 0$, `egdMeasure r` is the convex mixture
of `expMeasure r` and `gammaMeasure 3 r` with weight $r / (1 + r)$. -/
theorem egdMeasure_eq_mixture {r : ℝ} (hr : 0 < r) :
    egdMeasure r =
      ENNReal.ofReal (r / (1 + r)) • expMeasure r +
        ENNReal.ofReal (1 / (1 + r)) • gammaMeasure 3 r := by
  rw [egdMeasure_def]
  have hm1 : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 3 r) := (measurable_gammaPDFReal 3 r).ennreal_ofReal
  have hfun : egdPDF r =
      (ENNReal.ofReal (r / (1 + r)) • exponentialPDF r) +
        (ENNReal.ofReal (1 / (1 + r)) • gammaPDF 3 r) := by
    ext x
    exact egdPDF_eq_mixture hr x
  have hgam_eq : gammaMeasure 3 r = volume.withDensity (gammaPDF 3 r) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal 3 r]
    congr 1
  rw [hfun, withDensity_add_left (hm1.const_smul _),
    withDensity_smul _ hm1, withDensity_smul _ hm2,
    ← TauCeti.Probability.expMeasure_eq_withDensity r, ← hgam_eq]

lemma integrable_egdMeasure_iff {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (egdMeasure r) ↔ Integrable (fun x ↦ egdPDFReal r x • g x) := by
  have hfin : ∀ᵐ x ∂volume, egdPDF r x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [egdMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (measurable_egdPDF r).aemeasurable hfin]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [egdPDF_def, ENNReal.toReal_ofReal (egdPDFReal_nonneg hr x)]

lemma integral_egdMeasure_eq {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂egdMeasure r = ∫ x, egdPDFReal r x • g x := by
  rw [egdMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (measurable_egdPDF r).aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [egdPDF_def, ENNReal.toReal_ofReal (egdPDFReal_nonneg hr x)]

lemma integrable_egdMeasure_iff_mixture {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} :
    Integrable g (egdMeasure r) ↔
      Integrable g (expMeasure r) ∧ Integrable g (gammaMeasure 3 r) := by
  rw [egdMeasure_eq_mixture hr, integrable_add_measure]
  have h1 : ENNReal.ofReal (r / (1 + r)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (by positivity)
  have h2 : ENNReal.ofReal (1 / (1 + r)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (by positivity)
  rw [integrable_smul_measure h1 ENNReal.ofReal_ne_top,
    integrable_smul_measure h2 ENNReal.ofReal_ne_top]

lemma integral_egdMeasure_eq_mixture {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E}
    (hg_exp : Integrable g (expMeasure r)) (hg_gam : Integrable g (gammaMeasure 3 r)) :
    ∫ x, g x ∂egdMeasure r =
      (r / (1 + r)) • (∫ x, g x ∂expMeasure r) +
        (1 / (1 + r)) • (∫ x, g x ∂gammaMeasure 3 r) := by
  have hg1 : Integrable g (ENNReal.ofReal (r / (1 + r)) • expMeasure r) :=
    hg_exp.smul_measure ENNReal.ofReal_ne_top
  have hg2 : Integrable g (ENNReal.ofReal (1 / (1 + r)) • gammaMeasure 3 r) :=
    hg_gam.smul_measure ENNReal.ofReal_ne_top
  rw [egdMeasure_eq_mixture hr, integral_add_measure hg1 hg2,
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Closed-form cumulative distribution function formula for $EGD(3, r)$. -/
noncomputable def egdCDFFormula (r x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - (r * (x * (r * x + 2) + 2) + 2) * Real.exp (-(r * x)) / (2 * (1 + r))
  else 0

lemma egdCDFFormula_def (r x : ℝ) :
    egdCDFFormula r x =
      if 0 ≤ x then
        1 - (r * (x * (r * x + 2) + 2) + 2) * Real.exp (-(r * x)) / (2 * (1 + r))
      else 0 := by rfl

@[simp]
lemma egdCDFFormula_of_neg {r x : ℝ} (hx : x < 0) : egdCDFFormula r x = 0 := by
  rw [egdCDFFormula_def, ite_eq_right_iff]; intro h; exact absurd h (not_le.mpr hx)

@[simp]
lemma egdCDFFormula_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    egdCDFFormula r x =
      1 - (r * (x * (r * x + 2) + 2) + 2) * Real.exp (-(r * x)) / (2 * (1 + r)) := by
  rw [egdCDFFormula_def, ite_eq_left_iff]; intro h; exact absurd hx h

private lemma hasDerivAt_egdCDFFormula_body {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt
      (fun u ↦ 1 - (r * (u * (r * u + 2) + 2) + 2) * Real.exp (-(r * u)) / (2 * (1 + r)))
      (r ^ 2 / (1 + r) * (1 + r / 2 * t ^ 2) * Real.exp (-(r * t))) t := by
  have hp : HasDerivAt (fun u ↦ r * (u * (r * u + 2) + 2) + 2) (2 * r ^ 2 * t + 2 * r) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul (r ^ 2)).add ((hasDerivAt_id t).const_mul (2 * r))
    have h2 := h1.add (hasDerivAt_const t (2 * r + 2))
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · dsimp; ring
  have hexp : HasDerivAt (fun u ↦ Real.exp (-(r * u))) (-r * Real.exp (-(r * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (-r)).exp
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · simp [neg_mul]
    · simp [neg_mul]; ring
  have hprod := (hp.mul hexp).div_const (2 * (1 + r))
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hprod
  refine hsub.congr_deriv ?_
  have hr1 : (1 + r) ≠ 0 := by linarith
  field_simp [hr1]
  ring

private lemma integrable_egdPDFReal {r : ℝ} (hr : 0 < r) : Integrable (egdPDFReal r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (egdMeasure r) := integrable_const (1 : ℝ)
  simpa [smul_eq_mul, mul_one] using
    (integrable_egdMeasure_iff hr (g := fun _ ↦ (1 : ℝ))).mp hint1

/-- Exact closed-form formula for the CDF of `egdMeasure r` on `ℝ` (`r > 0`). -/
theorem cdf_egdMeasure_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (egdMeasure r) x = egdCDFFormula r x := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  rw [cdf_eq_real, measureReal_def, egdMeasure_def,
    withDensity_apply _ measurableSet_Iic]
  have hnn : ∀ t, 0 ≤ egdPDFReal r t := egdPDFReal_nonneg hr
  have h_all : Integrable (egdPDFReal r) := integrable_egdPDFReal hr
  have h_int : IntegrableOn (egdPDFReal r) (Set.Iic x) := h_all.integrableOn
  have hlhs : (∫⁻ t in Set.Iic x, egdPDF r t).toReal = ∫ t in Set.Iic x, egdPDFReal r t := by
    have h_eq : ∫⁻ t in Set.Iic x, egdPDF r t =
        ∫⁻ t in Set.Iic x, ENNReal.ofReal (egdPDFReal r t) := rfl
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun t ↦ hnn t),
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ hnn t)]
  rw [hlhs]
  by_cases hx : 0 ≤ x
  · rw [egdCDFFormula_of_nonneg hx]
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le_of_gt ht1 ht2.1
    have hsplit : ∫ t in Set.Iic x, egdPDFReal r t =
        (∫ t in Set.Iio 0, egdPDFReal r t) + ∫ t in Set.Icc 0 x, egdPDFReal r t := by
      rw [← setIntegral_union hdisj measurableSet_Icc h_all.integrableOn h_all.integrableOn]
      congr 2; ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro h; by_cases ht : t < 0 <;> [exact Or.inl ht; exact Or.inr ⟨not_lt.mp ht, h⟩]
      · rintro (ht | ⟨_, ht⟩) <;> [exact ht.le.trans hx; exact ht]
    have hzero : ∫ t in Set.Iio 0, egdPDFReal r t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ egdPDFReal_of_neg ht
    have hIcc : ∫ t in Set.Icc 0 x, egdPDFReal r t = ∫ t in (0 : ℝ)..x, egdPDFReal r t := by
      rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]
    rw [hsplit, hzero, zero_add, hIcc]
    have hcongr : ∫ t in (0 : ℝ)..x, egdPDFReal r t =
        ∫ t in (0 : ℝ)..x, r ^ 2 / (1 + r) * (1 + r / 2 * t ^ 2) * Real.exp (-(r * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      exact egdPDFReal_of_nonneg ht.1
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_egdCDFFormula_body hr t)
      (by
        have hcont : Continuous (fun t : ℝ ↦
            r ^ 2 / (1 + r) * (1 + r / 2 * t ^ 2) * Real.exp (-(r * t))) := by fun_prop
        exact hcont.intervalIntegrable 0 x)]
    have hr1 : 1 + r ≠ 0 := by linarith
    simp only [zero_mul, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
    have h0 : 1 - (r * 2 + 2) / (2 * (1 + r)) = 0 := by field_simp [hr1]; ring
    rw [h0, sub_zero]
  · have hlt := not_le.mp hx
    rw [egdCDFFormula_of_neg hlt]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact egdPDFReal_of_neg (lt_of_le_of_lt ht hlt)

/-- Closed-form survival function of `egdMeasure r` on `[0, ∞)` (`r > 0`). -/
theorem survivalFun_egdMeasure_of_nonneg {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (egdMeasure r) x =
      (r * (x * (r * x + 2) + 2) + 2) * Real.exp (-(r * x)) / (2 * (1 + r)) := by
  rw [survivalFun_def, cdf_egdMeasure_eq hr, egdCDFFormula_of_nonneg hx]
  ring

theorem integrable_pow_mul_exp_neg_mul_egdMeasure {r τ : ℝ} (hr : 0 < r) (hτ : -r < τ)
    (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (egdMeasure r) := by
  rw [integrable_egdMeasure_iff_mixture hr]
  refine ⟨?_, integrable_pow_mul_exp_neg_mul_gammaMeasure (by norm_num) hr hτ n⟩
  have h1 : Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaMeasure 1 r) :=
    integrable_pow_mul_exp_neg_mul_gammaMeasure one_pos hr hτ n
  have hexp_eq : expMeasure r = gammaMeasure 1 r := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    rfl
  rwa [hexp_eq]

/-- Exponential-power moments of `egdMeasure r` for `-r < τ`. -/
theorem integral_pow_mul_exp_neg_mul_egdMeasure {r τ : ℝ} (hr : 0 < r) (hτ : -r < τ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * Real.exp (-(τ * x)) ∂egdMeasure r =
      (Nat.factorial n : ℝ) * r ^ 2 / ((1 + r) * (r + τ) ^ (n + 1)) +
        (Nat.factorial (n + 2) : ℝ) * r ^ 3 / (2 * (1 + r) * (r + τ) ^ (n + 3)) := by
  have hexp_eq : expMeasure r = gammaMeasure 1 r := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    rfl
  have hint_exp : Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (expMeasure r) := by
    rw [hexp_eq]; exact integrable_pow_mul_exp_neg_mul_gammaMeasure one_pos hr hτ n
  have hint_gam : Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaMeasure 3 r) :=
    integrable_pow_mul_exp_neg_mul_gammaMeasure (by norm_num) hr hτ n
  rw [integral_egdMeasure_eq_mixture hr hint_exp hint_gam,
    integral_pow_mul_exp_neg_mul_expMeasure hr hτ n,
    integral_pow_mul_exp_neg_mul_gammaMeasure (by norm_num) hr hτ n]
  have hgam3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hgam3n : Real.Gamma ((3 : ℝ) + n) = ((Nat.factorial (n + 2) : ℕ) : ℝ) := by
    rw [show (3 : ℝ) + n = (((n + 2 : ℕ) : ℝ) + 1) by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hrpow : (r + τ) ^ ((3 : ℝ) + n) = (r + τ) ^ (n + 3) := by
    rw [show (3 : ℝ) + n = ((n + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hr3 : r ^ (3 : ℝ) = r ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hgam3, hgam3n, hrpow, hr3]
  simp only [smul_eq_mul]
  have hr1 : 1 + r ≠ 0 := by linarith
  have hrt : r + τ ≠ 0 := by linarith
  field_simp [hr1, hrt]

theorem integrable_pow_egdMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (egdMeasure r) := by
  simpa using integrable_pow_mul_exp_neg_mul_egdMeasure hr (neg_lt_zero.mpr hr) n

theorem integral_pow_egdMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂egdMeasure r =
      (Nat.factorial n : ℝ) * (r + ((n + 1 : ℝ) * (n + 2)) / 2) / ((1 + r) * r ^ n) := by
  have h := integral_pow_mul_exp_neg_mul_egdMeasure hr (neg_lt_zero.mpr hr) n
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero] at h
  rw [h]
  have hfac : (Nat.factorial (n + 2) : ℝ) = (n + 2) * (n + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  field_simp [hr0, hr1]
  have hp1 : r ^ (n + 1) = r ^ n * r := by ring
  have hp3 : r ^ (n + 3) = r ^ n * r ^ 3 := by ring
  rw [hp1, hp3]
  ring

theorem integral_id_egdMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ∂egdMeasure r = (r + 3) / (r * (1 + r)) := by
  have h := integral_pow_egdMeasure hr 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  field_simp [hr0, hr1]
  norm_num
  ring

theorem integral_sq_egdMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ^ 2 ∂egdMeasure r = 2 * (r + 6) / (r ^ 2 * (1 + r)) := by
  have h := integral_pow_egdMeasure hr 2
  rw [h]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  field_simp [hr0, hr1]
  norm_num
  ring

theorem memLp_id_egdMeasure {r : ℝ} (hr : 0 < r) :
    MemLp id 2 (egdMeasure r) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (by simpa using integrable_pow_egdMeasure hr 2)

end

end Papers.arxiv_2212_07940

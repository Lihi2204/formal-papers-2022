module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2208_02127.ProbabilityModel
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# SARS-CoV-2 Gamma Antibody Response Kinetics

Formalizes the bit-scale antibody fluorescence transformation and time-dependent Gamma kinetics
model from Section 3, Equations (31)--(35), and Figures 1--2 of Prajakta
Bedekar, Anthony J. Kearsley, and Paul N. Patrone, *Prevalence Estimation and Optimal Classification
Methods to Account for Time Dependence in Antibody Levels* (`arXiv:2208.02127v1`), verified
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_02127.bitTransform`, `Papers.arxiv_2208_02127.inverseBitTransform`,
  `Papers.arxiv_2208_02127.strictMonoOn_bitTransform`: logarithmic bit-scale transformation
  $Tr(x) = \log_2(x + 2) - 1$ (Equation (31), ), its inverse
  $Tr^{-1}(r) = 2^{r + 1} - 2$, positivity/nonnegativity characterizations, and strict
  monotonicity on $(-2, \infty)$.
- `Papers.arxiv_2208_02127.covidShape0`, `Papers.arxiv_2208_02127.covidScale`,
  `Papers.arxiv_2208_02127.covidTheta1`, `Papers.arxiv_2208_02127.covidTheta2`:
  maximum-likelihood parameters $(a, b, \theta_1, \theta_2) = (17.5825, 0.1233, 2.2251, 0.0005)$
  fitted to the SARS-CoV-2 IgG dataset of Abela et al. (2021).
- `Papers.arxiv_2208_02127.covidNegDensity`, `Papers.arxiv_2208_02127.covidNegDensity_eq`,
  `Papers.arxiv_2208_02127.setIntegral_covidNegDensity_Ioi_eq_one`,
  `Papers.arxiv_2208_02127.negProbMeasure_covidNegDensity_eq_gammaMeasure`: pre-pandemic negative
  Gamma density $N(r) = \frac{r^{a - 1} e^{-r / b}}{\Gamma(a) b^a}$ on $(0, \infty)$ (Equation (32),
  , Figure 1), its normalization, and identification with
  `ProbabilityTheory.gammaMeasure a b⁻¹`.
- `Papers.arxiv_2208_02127.covidPosShape`, `Papers.arxiv_2208_02127.covidPosResponse`,
  `Papers.arxiv_2208_02127.covidPosResponse_zero`,
  `Papers.arxiv_2208_02127.covidPosShape_le_peak`,
  `Papers.arxiv_2208_02127.tendsto_covidPosShape_atTop`,
  `Papers.arxiv_2208_02127.tendsto_covidPosResponse_atTop`: time-dependent Gamma shape
  $a(t) = \frac{\theta_1 t}{1 + \theta_2 t^2} + a$ and positive antibody response kernel
  $R(r, t) = \frac{r^{a(t) - 1} e^{-r / b}}{\Gamma(a(t)) b^{a(t)}}$
  (Equations (33)--(35), , Figure 2), establishing $R(r, 0) = N(r)$, the peak
  shape bound $a + \theta_1 / (2 \sqrt{\theta_2})$ attained at $t_{\mathrm{peak}} = 1 /
  \sqrt{\theta_2}$,
  unit normalization on $(0, \infty)$, and asymptotic decay $\lim_{t \to \infty} R(r, t) = N(r)$.

## Source correspondence

- Section 3:
  - Equation (31): `Papers.arxiv_2208_02127.bitTransform`,
    `Papers.arxiv_2208_02127.inverseBitTransform`, `Papers.arxiv_2208_02127.bitTransform_zero`,
    `Papers.arxiv_2208_02127.bitTransform_pos_iff`,
    `Papers.arxiv_2208_02127.bitTransform_nonneg_iff`,
    `Papers.arxiv_2208_02127.strictMonoOn_bitTransform`.
  - Equation (32) (, Figure 1): `Papers.arxiv_2208_02127.covidShape0`,
    `Papers.arxiv_2208_02127.covidScale`, `Papers.arxiv_2208_02127.covidNegDensity`,
    `Papers.arxiv_2208_02127.covidNegDensity_eq`,
    `Papers.arxiv_2208_02127.setIntegral_covidNegDensity_Ioi_eq_one`,
    `Papers.arxiv_2208_02127.negProbMeasure_covidNegDensity_eq_gammaMeasure`.
  - Equations (33)--(35) (, Figure 2): `Papers.arxiv_2208_02127.covidPosShape`,
    `Papers.arxiv_2208_02127.covidTheta1`, `Papers.arxiv_2208_02127.covidTheta2`,
    `Papers.arxiv_2208_02127.covidPosResponse`, `Papers.arxiv_2208_02127.covidPosResponse_zero`,
    `Papers.arxiv_2208_02127.covidPosResponse_eq`,
    `Papers.arxiv_2208_02127.covidPosShape_le_peak`,
    `Papers.arxiv_2208_02127.covidPosShape_peak_eq`,
    `Papers.arxiv_2208_02127.tendsto_covidPosShape_atTop`,
    `Papers.arxiv_2208_02127.setIntegral_covidPosResponse_Ioi_eq_one`,
    `Papers.arxiv_2208_02127.tendsto_covidPosResponse_atTop`.
-/

public section

namespace Papers.arxiv_2208_02127

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal

section BitTransformation

/-- Logarithmic bit transformation $Tr(x) = \log_2(x + 2) - 1$ mapping antibody
fluorescence measurements to a bit scale. -/
@[expose] noncomputable def bitTransform (x : ℝ) : ℝ :=
  Real.logb 2 (x + 2) - 1

/-- Definitional unfolding of `Papers.arxiv_2208_02127.bitTransform`. -/
lemma bitTransform_def (x : ℝ) :
    bitTransform x = Real.logb 2 (x + 2) - 1 := rfl

/-- Zero fluorescence maps to zero bits: $Tr(0) = \log_2(2) - 1 = 0$. -/
@[simp]
lemma bitTransform_zero : bitTransform 0 = 0 := by
  simp [bitTransform_def]

/-- Inverse bit transformation $Tr^{-1}(r) = 2^{r + 1} - 2$. -/
@[expose] noncomputable def inverseBitTransform (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (r + 1) - 2

/-- Definitional unfolding of `Papers.arxiv_2208_02127.inverseBitTransform`. -/
lemma inverseBitTransform_def (r : ℝ) :
    inverseBitTransform r = (2 : ℝ) ^ (r + 1) - 2 := rfl

/-- Left inverse property $Tr^{-1}(Tr(x)) = x$ on $(-2, \infty)$. -/
lemma inverseBitTransform_bitTransform {x : ℝ} (hx : -2 < x) :
    inverseBitTransform (bitTransform x) = x := by
  have hx2 : 0 < x + 2 := by linarith
  rw [inverseBitTransform_def, bitTransform_def, sub_add_cancel,
    Real.rpow_logb zero_lt_two (by norm_num) hx2, add_sub_cancel_right]

/-- Right inverse property $Tr(Tr^{-1}(r)) = r$ for all $r \in \mathbb{R}$. -/
@[simp]
lemma bitTransform_inverseBitTransform (r : ℝ) :
    bitTransform (inverseBitTransform r) = r := by
  rw [bitTransform_def, inverseBitTransform_def, sub_add_cancel,
    Real.logb_rpow zero_lt_two (by norm_num), add_sub_cancel_right]

/-- Positivity characterization $Tr(x) > 0 \iff x > 0$ on $(-2, \infty)$. -/
lemma bitTransform_pos_iff {x : ℝ} (hx : -2 < x) :
    0 < bitTransform x ↔ 0 < x := by
  have hx2 : 0 < x + 2 := by linarith
  rw [bitTransform_def, sub_pos, Real.lt_logb_iff_rpow_lt one_lt_two hx2, Real.rpow_one]
  constructor <;> intro h <;> linarith

/-- Nonnegativity characterization $Tr(x) \ge 0 \iff x \ge 0$ on $(-2, \infty)$. -/
lemma bitTransform_nonneg_iff {x : ℝ} (hx : -2 < x) :
    0 ≤ bitTransform x ↔ 0 ≤ x := by
  have hx2 : 0 < x + 2 := by linarith
  rw [bitTransform_def, sub_nonneg, Real.le_logb_iff_rpow_le one_lt_two hx2, Real.rpow_one]
  constructor <;> intro h <;> linarith

/-- Strict monotonicity of $Tr$ on $(-2, \infty)$. -/
lemma strictMonoOn_bitTransform :
    StrictMonoOn bitTransform (Set.Ioi (-2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : 0 < x + 2 := by linarith [Set.mem_Ioi.mp hx]
  have hy2 : 0 < y + 2 := by linarith [Set.mem_Ioi.mp hy]
  rw [bitTransform_def, bitTransform_def]
  exact sub_lt_sub_right (Real.strictMonoOn_logb one_lt_two hx2 hy2 (by linarith)) 1

end BitTransformation

section GammaKinetics

/-- Baseline pre-pandemic Gamma shape parameter $a = 17.5825$ for transformed SARS-CoV-2 IgG
measurements. -/
@[expose] def covidShape0 : ℝ := 17.5825

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidShape0`. -/
lemma covidShape0_def : covidShape0 = 17.5825 := rfl

/-- Shared Gamma scale parameter $b = 0.1233$ for transformed SARS-CoV-2 IgG measurements. -/
@[expose] def covidScale : ℝ := 0.1233

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidScale`. -/
lemma covidScale_def : covidScale = 0.1233 := rfl

/-- Positive shape amplitude parameter $\theta_1 = 2.2251$ governing peak antibody elevation in
$a(t) = \frac{\theta_1 t}{1 + \theta_2 t^2} + a$. -/
@[expose] def covidTheta1 : ℝ := 2.2251

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidTheta1`. -/
lemma covidTheta1_def : covidTheta1 = 2.2251 := rfl

/-- Positive shape decay curvature parameter $\theta_2 = 0.0005$ governing post-peak decay in
$a(t) = \frac{\theta_1 t}{1 + \theta_2 t^2} + a$. -/
@[expose] def covidTheta2 : ℝ := 0.0005

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidTheta2`. -/
lemma covidTheta2_def : covidTheta2 = 0.0005 := rfl

/-- Pre-pandemic negative probability density
$N(r) = \frac{r^{a - 1} e^{-r / b}}{\Gamma(a) b^a}$ on $(0, \infty)$,
expressed via `ProbabilityTheory.gammaPDFReal a b⁻¹ r`. -/
@[expose] noncomputable def covidNegDensity (a b r : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal a b⁻¹ r

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidNegDensity`. -/
lemma covidNegDensity_def (a b r : ℝ) :
    covidNegDensity a b r = ProbabilityTheory.gammaPDFReal a b⁻¹ r := rfl

/-- Explicit rational-exponential form of `Papers.arxiv_2208_02127.covidNegDensity` for
$r \ge 0$ and $b > 0$:
$$N(r) = \frac{r^{a - 1} e^{-r / b}}{\Gamma(a) b^a}.$$ -/
theorem covidNegDensity_eq {a b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    covidNegDensity a b r =
      r ^ (a - 1) * Real.exp (-r / b) / (Real.Gamma a * b ^ a) := by
  rw [covidNegDensity_def, TauCeti.Probability.gammaPDFReal_of_nonneg hr, Real.inv_rpow hb.le]
  have hbne : b ≠ 0 := hb.ne'
  have hbpow : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb a).ne'
  field_simp

/-- Positivity of `Papers.arxiv_2208_02127.covidNegDensity` on $(0, \infty)$. -/
lemma covidNegDensity_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    0 < covidNegDensity a b r :=
  ProbabilityTheory.gammaPDFReal_pos ha (inv_pos.mpr hb) hr

/-- Nonnegativity of `Papers.arxiv_2208_02127.covidNegDensity` everywhere on $\mathbb{R}$. -/
lemma covidNegDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    0 ≤ covidNegDensity a b r :=
  ProbabilityTheory.gammaPDFReal_nonneg ha (inv_pos.mpr hb) r

/-- Measurability of `Papers.arxiv_2208_02127.covidNegDensity`. -/
@[fun_prop]
lemma measurable_covidNegDensity (a b : ℝ) :
    Measurable (covidNegDensity a b) :=
  ProbabilityTheory.measurable_gammaPDFReal a b⁻¹

/-- Continuity of `Papers.arxiv_2208_02127.covidNegDensity` on $(0, \infty)$. -/
lemma continuousOn_covidNegDensity (a b : ℝ) :
    ContinuousOn (covidNegDensity a b) (Set.Ioi 0) := by
  intro r hr
  have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
  have hcont : ContinuousAt (fun x : ℝ ↦
      b⁻¹ ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b⁻¹ * x))) r := by
    refine ((continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hr0.ne'))).mul (Continuous.continuousAt (by fun_prop)))
  have heq : (fun x : ℝ ↦ b⁻¹ ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b⁻¹ * x))) =ᶠ[𝓝 r]
      covidNegDensity a b := by
    filter_upwards [eventually_gt_nhds hr0] with x hx
    rw [covidNegDensity_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  exact (hcont.congr heq).continuousWithinAt

private lemma integral_covidNegDensity_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r, covidNegDensity a b r = 1 := by
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  have hlin : ∫⁻ r, ProbabilityTheory.gammaPDF a b⁻¹ r = 1 :=
    ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr
  simp_rw [covidNegDensity_def]
  have hnonneg : 0 ≤ᵐ[volume] ProbabilityTheory.gammaPDFReal a b⁻¹ :=
    ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg ha hr)
  have hae : (fun r ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal a b⁻¹ r)) =
      ProbabilityTheory.gammaPDF a b⁻¹ := rfl
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg
    (ProbabilityTheory.stronglyMeasurable_gammaPDFReal a b⁻¹).aestronglyMeasurable,
    hae, hlin, ENNReal.toReal_one]

/-- Integrability of `Papers.arxiv_2208_02127.covidNegDensity` over $(0, \infty)$. -/
theorem integrableOn_covidNegDensity_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (covidNegDensity a b) (Set.Ioi 0) :=
  (integrable_of_integral_eq_one (integral_covidNegDensity_eq_one ha hb)).integrableOn

/-- Lebesgue integral of `Papers.arxiv_2208_02127.covidNegDensity` over $(0, \infty)$ equals $1$.
-/
theorem setIntegral_covidNegDensity_Ioi_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Set.Ioi 0, covidNegDensity a b r = 1 := by
  have hint_all := integral_covidNegDensity_eq_one ha hb
  have hintegrable : Integrable (covidNegDensity a b) := integrable_of_integral_eq_one hint_all
  have hleft : ∫ r in Set.Iic (0 : ℝ), covidNegDensity a b r = 0 := by
    have hzero : ∫ r in Set.Iio (0 : ℝ), covidNegDensity a b r = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr0 : r < 0) ↦ ?_
      simp [covidNegDensity_def, ProbabilityTheory.gammaPDFReal, hr0]
    rwa [integral_Iic_eq_integral_Iio]
  have hsplit : ∫ r, covidNegDensity a b r =
      (∫ r in Set.Iic (0 : ℝ), covidNegDensity a b r) +
        ∫ r in Set.Ioi (0 : ℝ), covidNegDensity a b r := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi
      hintegrable.integrableOn hintegrable.integrableOn, Set.Iic_union_Ioi,
      Measure.restrict_univ]
  linarith

/-- Borel probability measure on $(0, \infty)$ induced by
`Papers.arxiv_2208_02127.covidNegDensity` coincides with `ProbabilityTheory.gammaMeasure a b⁻¹`.
-/
theorem negProbMeasure_covidNegDensity_eq_gammaMeasure (a b : ℝ) :
    negProbMeasure volume (Set.Ioi 0) (covidNegDensity a b) =
      ProbabilityTheory.gammaMeasure a b⁻¹ := by
  rw [negProbMeasure_def, domainDensityMeasure_def]
  exact (TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a b⁻¹).symm

/-- Time-dependent Gamma shape parameter:
$$a(t) = \frac{\theta_1 t}{1 + \theta_2 t^2} + a.$$ -/
@[expose] noncomputable def covidPosShape (a θ₁ θ₂ t : ℝ) : ℝ :=
  θ₁ * t / (1 + θ₂ * t ^ 2) + a

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidPosShape`. -/
lemma covidPosShape_def (a θ₁ θ₂ t : ℝ) :
    covidPosShape a θ₁ θ₂ t = θ₁ * t / (1 + θ₂ * t ^ 2) + a := rfl

/-- At infection time $t = 0$, $a(0) = a$. -/
@[simp]
lemma covidPosShape_zero (a θ₁ θ₂ : ℝ) :
    covidPosShape a θ₁ θ₂ 0 = a := by
  simp [covidPosShape_def]

/-- Positivity of $a(t)$ for $a > 0$, $\theta_1, \theta_2 \ge 0$, and $t \ge 0$. -/
lemma covidPosShape_pos {a θ₁ θ₂ t : ℝ} (ha : 0 < a) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (ht : 0 ≤ t) :
    0 < covidPosShape a θ₁ θ₂ t := by
  rw [covidPosShape_def]
  have h1 : 0 ≤ θ₁ * t / (1 + θ₂ * t ^ 2) := by positivity
  linarith

/-- Strict shape elevation $a < a(t)$ for all strictly positive infection times $t > 0$ when
$\theta_1 > 0$ and $\theta_2 \ge 0$. -/
lemma lt_covidPosShape {a θ₁ θ₂ t : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) (ht : 0 < t) :
    a < covidPosShape a θ₁ θ₂ t := by
  rw [covidPosShape_def, lt_add_iff_pos_left]
  positivity

/-- Analytical peak bound on $a(t)$ for all $t \in \mathbb{R}$ when $\theta_2 > 0$:
$$a(t) \le a + \frac{\theta_1}{2 \sqrt{\theta_2}},$$
with equality attained at the peak time $t_{\mathrm{peak}} = 1 / \sqrt{\theta_2}$. -/
theorem covidPosShape_le_peak {a θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂) (t : ℝ) :
    covidPosShape a θ₁ θ₂ t ≤ a + θ₁ / (2 * √θ₂) := by
  rw [covidPosShape_def]
  have hdenom_pos : 0 < 1 + θ₂ * t ^ 2 := by positivity
  have hamgm : 2 * √θ₂ * t ≤ 1 + θ₂ * t ^ 2 := by
    have hsq : 0 ≤ (1 - √θ₂ * t) ^ 2 := sq_nonneg _
    have hroot : (√θ₂ * t) ^ 2 = θ₂ * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hθ₂.le]
    nlinarith
  have hfrac : θ₁ * t / (1 + θ₂ * t ^ 2) ≤ θ₁ / (2 * √θ₂) := by
    rw [div_le_div_iff₀ hdenom_pos (by positivity)]
    calc
      θ₁ * t * (2 * √θ₂) = θ₁ * (2 * √θ₂ * t) := by ring
      _ ≤ θ₁ * (1 + θ₂ * t ^ 2) := mul_le_mul_of_nonneg_left hamgm hθ₁
  linarith

/-- Exact peak shape value attained at $t = 1 / \sqrt{\theta_2}$. -/
lemma covidPosShape_peak_eq {a θ₁ θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    covidPosShape a θ₁ θ₂ (1 / √θ₂) = a + θ₁ / (2 * √θ₂) := by
  rw [covidPosShape_def]
  have hne : √θ₂ ≠ 0 := (Real.sqrt_pos.mpr hθ₂).ne'
  have hsq : √θ₂ ^ 2 = θ₂ := Real.sq_sqrt hθ₂.le
  calc
    θ₁ * (1 / √θ₂) / (1 + θ₂ * (1 / √θ₂) ^ 2) + a
      = θ₁ * (1 / √θ₂) / (1 + √θ₂ ^ 2 * (1 / √θ₂) ^ 2) + a := by rw [hsq]
    _ = a + θ₁ / (2 * √θ₂) := by
      field_simp
      ring

/-- Asymptotic convergence $\lim_{t \to \infty} a(t) = a$ when $\theta_2 > 0$. -/
theorem tendsto_covidPosShape_atTop (a θ₁ θ₂ : ℝ) (hθ₂ : 0 < θ₂) :
    Tendsto (covidPosShape a θ₁ θ₂) atTop (nhds a) := by
  have hratio : Tendsto (fun t : ℝ ↦ θ₁ * t / (1 + θ₂ * t ^ 2)) atTop (nhds 0) := by
    have heq : (fun t : ℝ ↦ θ₁ * t / (1 + θ₂ * t ^ 2)) =ᶠ[atTop]
        fun t : ℝ ↦ (θ₁ * t⁻¹) / ((t ^ 2)⁻¹ + θ₂) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    refine Tendsto.congr' heq.symm ?_
    have hnum : Tendsto (fun t : ℝ ↦ θ₁ * t⁻¹) atTop (nhds (θ₁ * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    have hden : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ + θ₂) atTop (nhds (0 + θ₂)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide))).add tendsto_const_nhds
    have hdiv : Tendsto (fun t : ℝ ↦ (θ₁ * t⁻¹) / ((t ^ 2)⁻¹ + θ₂))
        atTop (nhds ((θ₁ * 0) / (0 + θ₂))) :=
      hnum.div hden (by positivity)
    simpa using hdiv
  change Tendsto (fun t ↦ θ₁ * t / (1 + θ₂ * t ^ 2) + a) atTop (nhds a)
  simpa using hratio.add_const a

/-- Time-dependent positive antibody response density $R(r, t)$ at infection age $t \in \mathbb{R}$:
$$R(r, t) = \frac{r^{a(t) - 1} e^{-r / b}}{\Gamma(a(t)) b^{a(t)}}.$$ -/
@[expose] noncomputable def covidPosResponse (a b θ₁ θ₂ : ℝ) (r t : ℝ) : ℝ :=
  covidNegDensity (covidPosShape a θ₁ θ₂ t) b r

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidPosResponse`. -/
lemma covidPosResponse_def (a b θ₁ θ₂ : ℝ) (r t : ℝ) :
    covidPosResponse a b θ₁ θ₂ r t = covidNegDensity (covidPosShape a θ₁ θ₂ t) b r := rfl

/-- Boundary identity at day $t = 0$: $R(r, 0) = N(r)$ for every $r \in \mathbb{R}$. -/
@[simp]
lemma covidPosResponse_zero (a b θ₁ θ₂ r : ℝ) :
    covidPosResponse a b θ₁ θ₂ r 0 = covidNegDensity a b r := by
  simp [covidPosResponse_def]

/-- Explicit rational-exponential formula for `Papers.arxiv_2208_02127.covidPosResponse` on
$[0, \infty)$:
$$R(r, t) = \frac{r^{a(t) - 1} e^{-r / b}}{\Gamma(a(t)) b^{a(t)}}.$$ -/
theorem covidPosResponse_eq {a b θ₁ θ₂ r t : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    covidPosResponse a b θ₁ θ₂ r t =
      r ^ (covidPosShape a θ₁ θ₂ t - 1) * Real.exp (-r / b) /
        (Real.Gamma (covidPosShape a θ₁ θ₂ t) * b ^ (covidPosShape a θ₁ θ₂ t)) :=
  covidNegDensity_eq hb hr

/-- Positivity of $R(r, t)$ on $r > 0$ for all $t \ge 0$. -/
lemma covidPosResponse_pos {a b θ₁ θ₂ r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 ≤ θ₁)
    (hθ₂ : 0 ≤ θ₂) (hr : 0 < r) (ht : 0 ≤ t) :
    0 < covidPosResponse a b θ₁ θ₂ r t :=
  covidNegDensity_pos (covidPosShape_pos ha hθ₁ hθ₂ ht) hb hr

/-- Nonnegativity of $R(r, t)$ everywhere when $a > 0$, $b > 0$, $\theta_1, \theta_2 \ge 0$,
and $t \ge 0$. -/
lemma covidPosResponse_nonneg {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 ≤ θ₁)
    (hθ₂ : 0 ≤ θ₂) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    0 ≤ covidPosResponse a b θ₁ θ₂ r t :=
  covidNegDensity_nonneg (covidPosShape_pos ha hθ₁ hθ₂ ht) hb r

/-- Normalization $\int_0^\infty R(r, t)\,dr = 1$ for every infection age $t \ge 0$. -/
theorem setIntegral_covidPosResponse_Ioi_eq_one {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in Set.Ioi 0, covidPosResponse a b θ₁ θ₂ r t = 1 :=
  setIntegral_covidNegDensity_Ioi_eq_one (covidPosShape_pos ha hθ₁ hθ₂ ht) hb

/-- Asymptotic convergence $\lim_{t \to \infty} R(r, t) = N(r)$ for every positive antibody
level $r > 0$ when $a > 0$, $b > 0$, and $\theta_2 > 0$. -/
theorem tendsto_covidPosResponse_atTop {a b θ₁ θ₂ r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₂ : 0 < θ₂) (hr : 0 < r) :
    Tendsto (fun t ↦ covidPosResponse a b θ₁ θ₂ r t) atTop (nhds (covidNegDensity a b r)) := by
  have hshape : Tendsto (covidPosShape a θ₁ θ₂) atTop (nhds a) :=
    tendsto_covidPosShape_atTop a θ₁ θ₂ hθ₂
  have hg : ContinuousAt (fun u : ℝ ↦
      r ^ (u - 1) * Real.exp (-r / b) / (Real.Gamma u * b ^ u)) a := by
    have h1 : ContinuousAt (fun u : ℝ ↦ r ^ (u - 1) * Real.exp (-r / b)) a :=
      (ContinuousAt.rpow continuousAt_const (continuous_sub_right 1).continuousAt
        (Or.inl hr.ne')).mul continuousAt_const
    have hgamma : ContinuousAt Real.Gamma a :=
      (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hbpow : ContinuousAt (fun u : ℝ ↦ b ^ u) a :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hb.ne')
    have hden_ne : Real.Gamma a * b ^ a ≠ 0 :=
      mul_ne_zero (Real.Gamma_pos_of_pos ha).ne' (Real.rpow_pos_of_pos hb a).ne'
    exact h1.div (hgamma.mul hbpow) hden_ne
  rw [covidNegDensity_eq hb hr.le]
  refine (hg.tendsto.comp hshape).congr fun t ↦ ?_
  exact (covidPosResponse_eq hb hr.le).symm

end GammaKinetics

end Papers.arxiv_2208_02127

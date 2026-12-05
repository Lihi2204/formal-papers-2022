module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_01468.MGFAndPrivacy
public import Papers.arxiv_2209_01468.UtilityAndNecessary
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Continuous Inverse-Scale Distributions: Gamma, Uniform, and Truncated Gaussian

This module formalizes Section 4.4.2 (`Continuous Probability Distributions`) of Meisam Mohammady,
*Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`,
`main.tex`, lines 540–662):

1. **Gamma distribution** (Theorem 4.9 `\label{gamadist}`, Lemma 4.10 `\label{necsgama}`):
   when $1/b \sim \Gamma(k, \theta)$ (`ProbabilityTheory.gammaMeasure k θ⁻¹` with shape $k > 0$
   and scale $\theta > 0$), the Randomized DP Laplace mechanism achieves pure
   $(k + 1)\ln(1 + \Delta q\,\theta)$-differential privacy (`gamma_randLaplacePrivacyParam_eq`,
   `gamma_randLaplace_isPureDP`) and satisfies the necessary condition for strictly improving over
   the classical Laplace mechanism (`gamma_satisfies_necessary_condition`).
2. **Uniform distribution** (Theorem 4.11 `\label{uniformdist}`, Lemma 4.12
   `\label{necsuniform}`): when $1/b \sim U(a, b)$ (`TauCeti.Probability.uniformMeasure a b` with
   $0 \le a < b$), the Randomized DP Laplace mechanism achieves pure
   $\ln\bigl[(\alpha^2 - \beta^2) / (2((1+\beta)e^{-\beta} - (1+\alpha)e^{-\alpha}))\bigr]$-DP
   for $\alpha = a\,\Delta q$ and $\beta = b\,\Delta q$ (`uniform_randLaplacePrivacyParam_eq`,
   `uniform_randLaplace_isPureDP`), and satisfies the necessary condition
   (`uniform_satisfies_necessary_condition`).
3. **Truncated Gaussian distribution** (Theorem 4.13 `\label{truncateddist}`, Lemma 4.14
   `\label{necstrunc}`): when $1/b \sim \mathcal{N}^T(\mu, \sigma, a, b)$
   (`truncatedGaussianMeasure` on $[a, b]$ with $0 \le a < b$ and $\sigma > 0$), we establish the
   probability-measure property, mean formula, pure differential privacy guarantee
   (`truncatedGaussian_randLaplacePrivacyParam_eq`, `truncatedGaussian_randLaplace_isPureDP`), and
   satisfaction of the necessary condition (`truncatedGaussian_satisfies_necessary_condition`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_01468

/-! ### Gamma inverse-scale distribution (Theorem 4.9 and Lemma 4.10) -/

section GammaDistribution

/-- Closed-form pure differential privacy parameter for the Gamma inverse-scale distribution
$1/b \sim \Gamma(k, \theta)$ (`ProbabilityTheory.gammaMeasure k θ⁻¹` with shape $k > 0$ and scale
$\theta > 0$): $\varepsilon(\Gamma(k, \theta), \Delta q) = (k + 1) \ln(1 + \Delta q\,\theta)$. -/
theorem gamma_randLaplacePrivacyParam_eq {k θ Δq : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hΔq : 0 ≤ Δq) :
    randLaplacePrivacyParam (ProbabilityTheory.gammaMeasure k θ⁻¹) Δq =
      (k + 1) * Real.log (1 + Δq * θ) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hbase : 0 < 1 + Δq * θ := by positivity
  have hderiv : deriv (mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹)) (-Δq) =
      k * θ * (1 + Δq * θ) ^ (-(k + 1)) := by
    have hev : mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) =ᶠ[nhds (-Δq)]
        fun t : ℝ ↦ (1 - θ * t) ^ (-k) := by
      filter_upwards [eventually_lt_nhds (show -Δq < θ⁻¹ by linarith)] with t ht
      rw [TauCeti.Probability.mgf_id_gammaMeasure hk hr ht, div_inv_eq_mul, mul_comm t θ]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - θ * t) (-θ) (-Δq) := by
      simpa using ((hasDerivAt_id (-Δq)).const_mul θ).const_sub (1 : ℝ)
    have hcomp := hlin.rpow_const (p := -k) (Or.inl (by linarith : 1 - θ * (-Δq) ≠ 0))
    rw [hev.deriv_eq, hcomp.deriv]
    have h1 : 1 - θ * (-Δq) = 1 + Δq * θ := by ring
    have h2 : -k - 1 = -(k + 1) := by ring
    rw [h1, h2]
    ring
  rw [randLaplacePrivacyParam_def,
    TauCeti.Probability.integral_id_gammaMeasure hk hr, div_inv_eq_mul, hderiv,
    Real.rpow_neg hbase.le,
    show k * θ / (k * θ * ((1 + Δq * θ) ^ (k + 1))⁻¹) = (1 + Δq * θ) ^ (k + 1) by
      field_simp [hk.ne', hθ.ne', (Real.rpow_pos_of_pos hbase (k + 1)).ne'],
    Real.log_rpow hbase]

/-- **Theorem 4.9** (`gamadist`): the Randomized DP Laplace mechanism with Gamma-distributed
inverse scale $1/b \sim \Gamma(k, \theta)$ ($k, \theta > 0$) satisfies pure
$(k + 1) \ln(1 + \Delta q\,\theta)$-differential privacy for every query of sensitivity at most
$\Delta q \ge 0$. -/
theorem gamma_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {k θ Δq : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hΔq : 0 ≤ Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj
      (randLaplaceMechanism q (ProbabilityTheory.gammaMeasure k θ⁻¹))
      ((k + 1) * Real.log (1 + Δq * θ)) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk hr
  have hint_set : integrableExpSet id (ProbabilityTheory.gammaMeasure k θ⁻¹) = Set.Iio θ⁻¹ :=
    TauCeti.Probability.integrableExpSet_id_gammaMeasure hk hr
  rw [← gamma_randLaplacePrivacyParam_eq hk hθ hΔq]
  refine randLaplaceMechanism_isPureDP (TauCeti.Probability.ae_pos_gammaMeasure k θ⁻¹) hΔq ?_ ?_ hq
  · rw [hint_set, interior_Iio, Set.mem_Iio]; exact hr
  · rw [hint_set, interior_Iio, Set.mem_Iio]; linarith

/-- **Lemma 4.10** (`necsgama`): for every sensitivity $\Delta q > 0$, there exist Gamma parameters
$k, \theta > 0$ with $\theta < \Delta q^{-1}$ satisfying the necessary condition
$(k + 1) \ln(1 + \Delta q\,\theta) < \ln M_{\Gamma(k, \theta)}(\Delta q)$ of Theorem 4.6. -/
theorem gamma_satisfies_necessary_condition {Δq : ℝ} (hΔq : 0 < Δq) :
    ∃ k θ : ℝ, 0 < k ∧ 0 < θ ∧ θ < Δq⁻¹ ∧
      (k + 1) * Real.log (1 + Δq * θ) <
        Real.log (mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) Δq) := by
  refine ⟨2, (2 * Δq)⁻¹, by norm_num, inv_pos.mpr (by linarith),
    (inv_lt_inv₀ (by linarith : (0 : ℝ) < 2 * Δq) hΔq).mpr (by linarith), ?_⟩
  have hθ_inv : ((2 * Δq)⁻¹)⁻¹ = 2 * Δq := inv_inv _
  rw [hθ_inv, TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by linarith) (by linarith)]
  have harg1 : 1 + Δq * (2 * Δq)⁻¹ = 3 / 2 := by field_simp [hΔq.ne']; norm_num
  have harg2 : 1 - Δq / (2 * Δq) = 1 / 2 := by field_simp [hΔq.ne']; norm_num
  rw [harg1, harg2]
  have hpow1 : ((2 : ℝ) + 1) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hpow2 : Real.log ((1 / 2 : ℝ) ^ (-(2 : ℝ))) = Real.log 4 := by
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [hpow1, hpow2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end GammaDistribution

/-! ### Uniform inverse-scale distribution (Theorem 4.11 and Lemma 4.12) -/

section UniformDistribution

private lemma uniform_deriv_mgf_neg {a b Δq : ℝ} (hab : a < b) (hΔq : 0 < Δq) :
    deriv (mgf id (TauCeti.Probability.uniformMeasure a b)) (-Δq) =
      ((1 + a * Δq) * Real.exp (-(a * Δq)) - (1 + b * Δq) * Real.exp (-(b * Δq))) /
        ((b - a) * Δq ^ 2) := by
  have hev : mgf id (TauCeti.Probability.uniformMeasure a b) =ᶠ[nhds (-Δq)]
      fun t : ℝ ↦ (Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t) := by
    filter_upwards [eventually_lt_nhds (neg_lt_zero.mpr hΔq)] with t ht
    exact TauCeti.Probability.mgf_id_uniformMeasure hab ht.ne
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (t * b) - Real.exp (t * a))
      (Real.exp (-Δq * b) * b - Real.exp (-Δq * a) * a) (-Δq) := by
    have hb : HasDerivAt (fun t : ℝ ↦ t * b) b (-Δq) := by
      simpa using (hasDerivAt_id (-Δq)).mul_const b
    have ha : HasDerivAt (fun t : ℝ ↦ t * a) a (-Δq) := by
      simpa using (hasDerivAt_id (-Δq)).mul_const a
    exact ((Real.hasDerivAt_exp (-Δq * b)).comp (-Δq) hb).sub
      ((Real.hasDerivAt_exp (-Δq * a)).comp (-Δq) ha)
  have hden : HasDerivAt (fun t : ℝ ↦ (b - a) * t) (b - a) (-Δq) := by
    simpa using (hasDerivAt_id (-Δq)).const_mul (b - a)
  have hden_ne : (b - a) * (-Δq) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.ne') (neg_ne_zero.mpr hΔq.ne')
  have hquot : HasDerivAt (fun t : ℝ ↦ (Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t)) _
      (-Δq) := hnum.div hden hden_ne
  rw [hev.deriv_eq, hquot.deriv,
    show -Δq * b = -(b * Δq) by ring, show -Δq * a = -(a * Δq) by ring]
  field_simp [(sub_ne_zero.mpr hab.ne'), hΔq.ne']
  ring

private lemma uniform_denom_pos {a b Δq : ℝ} (ha : 0 ≤ a) (hab : a < b) (hΔq : 0 < Δq) :
    0 < (1 + a * Δq) * Real.exp (-(a * Δq)) - (1 + b * Δq) * Real.exp (-(b * Δq)) := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (-x)
  have hderiv : ∀ x ∈ Set.Icc (a * Δq) (b * Δq), HasDerivAt f (-x * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hlt : a * Δq < b * Δq := mul_lt_mul_of_pos_right hab hΔq
  have hex : ∃ c ∈ Set.Ioo (a * Δq) (b * Δq), -c * Real.exp (-c) =
      (f (b * Δq) - f (a * Δq)) / (b * Δq - a * Δq) :=
    exists_hasDerivAt_eq_slope f _ hlt (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  rcases hex with ⟨c, ⟨hc1, _⟩, hslope⟩
  have hc_pos : 0 < c := by nlinarith
  have hpos_diff : 0 < b * Δq - a * Δq := sub_pos.mpr hlt
  have hneg_slope : (f (b * Δq) - f (a * Δq)) / (b * Δq - a * Δq) < 0 := by
    rw [← hslope]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (Real.exp_pos (-c))
  have hdiff_neg : f (b * Δq) - f (a * Δq) < 0 :=
    ((div_neg_iff.mp hneg_slope).resolve_left (fun h ↦ by linarith [h.2])).1
  dsimp only [f] at hdiff_neg
  linarith

/-- Closed-form pure differential privacy parameter for the Uniform inverse-scale distribution
$1/b \sim U(a, b)$ ($0 \le a < b$, $\Delta q > 0$), with $\alpha = a\,\Delta q$ and
$\beta = b\,\Delta q$: $\varepsilon(U(a, b), \Delta q) = \ln\bigl[(\alpha^2 - \beta^2) /
(2((1 + \beta)e^{-\beta} - (1 + \alpha)e^{-\alpha}))\bigr]$. -/
theorem uniform_randLaplacePrivacyParam_eq {a b Δq : ℝ} (ha : 0 ≤ a) (hab : a < b) (hΔq : 0 < Δq) :
    randLaplacePrivacyParam (TauCeti.Probability.uniformMeasure a b) Δq =
      Real.log (((a * Δq) ^ 2 - (b * Δq) ^ 2) /
        (2 * ((1 + b * Δq) * Real.exp (-(b * Δq)) -
          (1 + a * Δq) * Real.exp (-(a * Δq))))) := by
  rw [randLaplacePrivacyParam_def, TauCeti.Probability.integral_id_uniformMeasure hab,
    uniform_deriv_mgf_neg hab hΔq]
  have hden := uniform_denom_pos ha hab hΔq
  congr 1
  rw [div_div_div_eq, div_eq_div_iff (by positivity) (by linarith)]
  ring

/-- **Theorem 4.11** (`uniformdist`): the Randomized DP Laplace mechanism with Uniform inverse scale
$1/b \sim U(a, b)$ ($0 \le a < b$) satisfies pure
$\ln\bigl[(\alpha^2 - \beta^2) / (2((1+\beta)e^{-\beta} - (1+\alpha)e^{-\alpha}))\bigr]$-DP
for every query of sensitivity at most $\Delta q > 0$. -/
theorem uniform_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {a b Δq : ℝ} (ha : 0 ≤ a) (hab : a < b) (hΔq : 0 < Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj
      (randLaplaceMechanism q (TauCeti.Probability.uniformMeasure a b))
      (Real.log (((a * Δq) ^ 2 - (b * Δq) ^ 2) /
        (2 * ((1 + b * Δq) * Real.exp (-(b * Δq)) -
          (1 + a * Δq) * Real.exp (-(a * Δq)))))) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hpos : ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure a b), 0 < u := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
    exact lt_of_le_of_lt ha hu.1
  have hint_set : integrableExpSet id (TauCeti.Probability.uniformMeasure a b) = Set.univ :=
    TauCeti.Probability.integrableExpSet_id_uniformMeasure
  rw [← uniform_randLaplacePrivacyParam_eq ha hab hΔq]
  refine randLaplaceMechanism_isPureDP hpos hΔq.le ?_ ?_ hq
  · rw [hint_set, interior_univ]; trivial
  · rw [hint_set, interior_univ]; trivial

private lemma exp_four_gt_fifty_three : (53 : ℝ) < Real.exp 4 := by
  have hpow : (2.7182818283 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

private lemma exp_neg_four_lt : Real.exp (-4) < 1 / 53 := by
  rw [Real.exp_neg]
  have h := (inv_lt_inv₀ (by linarith [exp_four_gt_fifty_three] : (0 : ℝ) < Real.exp 4)
    (by norm_num : (0 : ℝ) < 53)).mpr exp_four_gt_fifty_three
  simpa [one_div] using h

/-- **Lemma 4.12** (`necsuniform`): for every sensitivity $\Delta q > 0$, there exist $0 \le a < b$
such that $U(a, b)$ satisfies the necessary condition of Theorem 4.6. -/
theorem uniform_satisfies_necessary_condition {Δq : ℝ} (hΔq : 0 < Δq) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      randLaplacePrivacyParam (TauCeti.Probability.uniformMeasure a b) Δq <
        Real.log (mgf id (TauCeti.Probability.uniformMeasure a b) Δq) := by
  have hab : (0 : ℝ) < 4 / Δq := div_pos (by norm_num) hΔq
  refine ⟨0, 4 / Δq, le_rfl, hab, ?_⟩
  rw [uniform_randLaplacePrivacyParam_eq le_rfl hab hΔq,
    TauCeti.Probability.mgf_id_uniformMeasure hab hΔq.ne']
  have h4 : (4 / Δq) * Δq = 4 := div_mul_cancel₀ 4 hΔq.ne'
  have h4' : Δq * (4 / Δq) = 4 := mul_div_cancel₀ 4 hΔq.ne'
  have hsub : (4 / Δq - 0) * Δq = 4 := by rw [sub_zero, h4]
  simp only [zero_mul, h4, h4', hsub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, neg_zero, Real.exp_zero, one_mul, mul_zero]
  have hexp4 := exp_four_gt_fifty_three
  have hexp_neg4 := exp_neg_four_lt
  have hden_pos : 0 < 1 - 5 * Real.exp (-4) := by linarith
  have hratio_eq : (0 - (4 : ℝ) ^ 2) / (2 * ((1 + 4) * Real.exp (-4) - 1)) =
      8 / (1 - 5 * Real.exp (-4)) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [hratio_eq]
  have hlt9 : 8 / (1 - 5 * Real.exp (-4)) < 9 := by rw [div_lt_iff₀ hden_pos]; linarith
  exact Real.log_lt_log (div_pos (by norm_num) hden_pos) (by linarith)

end UniformDistribution

/-! ### Truncated Gaussian inverse-scale distribution (Theorem 4.13 and Lemma 4.14) -/

section TruncatedGaussianDistribution

/-- Standard normal probability density function $\phi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2 / 2}$. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Unfolding formula for `stdNormalPDF`. -/
lemma stdNormalPDF_def (x : ℝ) : stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

/-- Evaluation formula for `stdNormalPDF`. -/
@[simp, grind =]
lemma stdNormalPDF_apply (x : ℝ) : stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

/-- Standard normal cumulative distribution function $\Phi(x) = \int_{-\infty}^x \phi(t)\,dt$. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdNormalPDF t

/-- Unfolding formula for `stdNormalCDF`. -/
lemma stdNormalCDF_def (x : ℝ) : stdNormalCDF x = ∫ t in Set.Iic x, stdNormalPDF t := rfl

/-- Evaluation formula for `stdNormalCDF`. -/
@[simp, grind =]
lemma stdNormalCDF_apply (x : ℝ) : stdNormalCDF x = ∫ t in Set.Iic x, stdNormalPDF t := rfl

/-- Probability density function of the truncated normal distribution
$\mathcal{N}^T(\mu, \sigma, a, b)$ supported on $[a, b]$. -/
noncomputable def truncatedGaussianPDFReal (μ σ a b x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then
    stdNormalPDF ((x - μ) / σ) /
      (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))
  else 0

/-- Unfolding formula for `truncatedGaussianPDFReal`. -/
lemma truncatedGaussianPDFReal_def (μ σ a b x : ℝ) :
    truncatedGaussianPDFReal μ σ a b x =
      if x ∈ Set.Icc a b then
        stdNormalPDF ((x - μ) / σ) /
          (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))
      else 0 := rfl

/-- Evaluation formula for `truncatedGaussianPDFReal`. -/
@[simp, grind =]
lemma truncatedGaussianPDFReal_apply (μ σ a b x : ℝ) :
    truncatedGaussianPDFReal μ σ a b x =
      if x ∈ Set.Icc a b then
        stdNormalPDF ((x - μ) / σ) /
          (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))
      else 0 := rfl

/-- Probability measure of the truncated normal distribution $\mathcal{N}^T(\mu, \sigma, a, b)$
with Lebesgue density `truncatedGaussianPDFReal μ σ a b`. -/
noncomputable def truncatedGaussianMeasure (μ σ a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (truncatedGaussianPDFReal μ σ a b x)

/-- Unfolding formula for `truncatedGaussianMeasure`. -/
lemma truncatedGaussianMeasure_def (μ σ a b : ℝ) :
    truncatedGaussianMeasure μ σ a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (truncatedGaussianPDFReal μ σ a b x) := rfl

/-- Evaluation formula for `truncatedGaussianMeasure`. -/
@[simp, grind =]
lemma truncatedGaussianMeasure_apply (μ σ a b : ℝ) :
    truncatedGaussianMeasure μ σ a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (truncatedGaussianPDFReal μ σ a b x) := rfl

private lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma integrable_stdNormalPDF : Integrable stdNormalPDF :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  have hdef : stdNormalPDF =
      fun x : ℝ ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1)) :=
    ProbabilityTheory.gaussianPDFReal_def 0 1
  rw [hdef]; fun_prop

private lemma stdNormalCDF_sub_eq_intervalIntegral {α β : ℝ} (hαβ : α ≤ β) :
    stdNormalCDF β - stdNormalCDF α = ∫ t in α..β, stdNormalPDF t := by
  have hdisj : Disjoint (Set.Iic α) (Set.Ioc α β) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  rw [stdNormalCDF_def, stdNormalCDF_def, ← Set.Iic_union_Ioc_eq_Iic hαβ,
    setIntegral_union hdisj measurableSet_Ioc
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
    intervalIntegral.integral_of_le hαβ]
  ring

private lemma stdNormalCDF_lt_of_lt {α β : ℝ} (hαβ : α < β) :
    stdNormalCDF α < stdNormalCDF β := by
  have hsub : stdNormalCDF β - stdNormalCDF α = ∫ t in Set.Ioc α β, stdNormalPDF t := by
    rw [stdNormalCDF_sub_eq_intervalIntegral hαβ.le, intervalIntegral.integral_of_le hαβ.le]
  have hpos : 0 < ∫ t in Set.Ioc α β, stdNormalPDF t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ (stdNormalPDF_pos t).le)
      integrable_stdNormalPDF.integrableOn]
    have hsupp : Function.support stdNormalPDF = Set.univ := by
      ext t; exact ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ (stdNormalPDF_pos t).ne'⟩
    rw [hsupp, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
  linarith

private lemma truncatedGaussian_norm_pos {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    0 < σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  have hlt : (a - μ) / σ < (b - μ) / σ := div_lt_div_of_pos_right (sub_lt_sub_right hab μ) hσ
  exact mul_pos hσ (sub_pos.mpr (stdNormalCDF_lt_of_lt hlt))

private lemma integral_stdNormalPDF_shift_scale {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    ∫ x in a..b, stdNormalPDF ((x - μ) / σ) =
      σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  have hsub : (fun x : ℝ ↦ stdNormalPDF ((x - μ) / σ)) =
      fun x : ℝ ↦ stdNormalPDF (x / σ - μ / σ) := by
    ext x; congr 1; ring
  rw [hsub, intervalIntegral.integral_comp_div_sub (f := stdNormalPDF) hσ.ne' (μ / σ), smul_eq_mul,
    show a / σ - μ / σ = (a - μ) / σ by ring, show b / σ - μ / σ = (b - μ) / σ by ring,
    stdNormalCDF_sub_eq_intervalIntegral
      (div_le_div_of_nonneg_right (sub_le_sub_right hab μ) hσ.le)]

private lemma truncatedGaussianPDFReal_nonneg (μ σ a b x : ℝ) (hσ : 0 < σ) (hab : a < b) :
    0 ≤ truncatedGaussianPDFReal μ σ a b x := by
  rw [truncatedGaussianPDFReal_def]
  split_ifs
  · exact div_nonneg (stdNormalPDF_pos _).le (truncatedGaussian_norm_pos hσ hab).le
  · exact le_rfl

private lemma measurable_truncatedGaussianPDFReal (μ σ a b : ℝ) :
    Measurable (truncatedGaussianPDFReal μ σ a b) := by
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact (continuous_stdNormalPDF.comp (by fun_prop)).measurable.div_const _

private lemma integrable_truncatedGaussianPDFReal_mul {μ σ a b : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) :
    Integrable (fun x : ℝ ↦ truncatedGaussianPDFReal μ σ a b x * g x) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (stdNormalPDF ((x - μ) / σ) /
        (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))) * g x) (Set.Icc a b) :=
    ((continuous_stdNormalPDF.comp (by fun_prop)).div_const _).mul hg |>.continuousOn
  have heq : (Set.Icc a b).indicator
      (fun x : ℝ ↦ (stdNormalPDF ((x - μ) / σ) /
        (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))) * g x) =
      fun x : ℝ ↦ truncatedGaussianPDFReal μ σ a b x * g x := by
    ext x; simp [Set.indicator]
  rw [← heq]
  exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integral_truncatedGaussianMeasure_of_continuous {μ σ a b : ℝ}
    (hσ : 0 < σ) (hab : a < b) {g : ℝ → ℝ} (_hg : Continuous g) :
    ∫ x, g x ∂truncatedGaussianMeasure μ σ a b =
      (∫ x in a..b, stdNormalPDF ((x - μ) / σ) * g x) /
        (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ))) := by
  rw [truncatedGaussianMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_truncatedGaussianPDFReal μ σ a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦
      (ENNReal.ofReal (truncatedGaussianPDFReal μ σ a b x)).toReal • g x) =
      (Set.Icc a b).indicator (fun x : ℝ ↦
        (stdNormalPDF ((x - μ) / σ) /
          (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))) * g x) := by
    ext x
    rw [ENNReal.toReal_ofReal (truncatedGaussianPDFReal_nonneg μ σ a b x hσ hab), smul_eq_mul,
      truncatedGaussianPDFReal_def]
    split_ifs with hx
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [hcongr, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  simp_rw [div_mul_eq_mul_div]
  exact intervalIntegral.integral_div _ _

/-- **Probability measure property of the truncated Gaussian distribution** (`0 < σ`, `a < b`). -/
theorem isProbabilityMeasure_truncatedGaussianMeasure {μ σ a b : ℝ}
    (hσ : 0 < σ) (hab : a < b) :
    IsProbabilityMeasure (truncatedGaussianMeasure μ σ a b) where
  measure_univ := by
    rw [truncatedGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hint1 : Integrable (truncatedGaussianPDFReal μ σ a b) := by
      have h := integrable_truncatedGaussianPDFReal_mul (μ := μ) (σ := σ) (a := a) (b := b)
        (g := fun _ : ℝ ↦ (1 : ℝ)) continuous_const
      simpa only [mul_one] using h
    have hnn : 0 ≤ᵐ[volume] truncatedGaussianPDFReal μ σ a b :=
      Filter.Eventually.of_forall fun x ↦ truncatedGaussianPDFReal_nonneg μ σ a b x hσ hab
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn]
    have h1 : ∫ x, (1 : ℝ) ∂truncatedGaussianMeasure μ σ a b = 1 := by
      rw [integral_truncatedGaussianMeasure_of_continuous hσ hab continuous_const]
      simp only [mul_one]
      rw [integral_stdNormalPDF_shift_scale hσ hab.le,
        div_self (truncatedGaussian_norm_pos hσ hab).ne']
    have hint_eq : ∫ x, truncatedGaussianPDFReal μ σ a b x = 1 := by
      rw [truncatedGaussianMeasure_def,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_truncatedGaussianPDFReal μ σ a b).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      simpa only [ENNReal.toReal_ofReal (truncatedGaussianPDFReal_nonneg μ σ a b _ hσ hab),
        smul_eq_mul, mul_one] using h1
    rw [hint_eq, ENNReal.ofReal_one]

private lemma integrable_of_continuous_truncatedGaussianMeasure {μ σ a b : ℝ}
    (hσ : 0 < σ) (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (truncatedGaussianMeasure μ σ a b) := by
  rw [truncatedGaussianMeasure_def,
    integrable_withDensity_iff (measurable_truncatedGaussianPDFReal μ σ a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_truncatedGaussianPDFReal_mul (μ := μ) (σ := σ) (a := a) (b := b) hg).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (truncatedGaussianPDFReal_nonneg μ σ a b x hσ hab)]
  ring

private lemma ae_pos_truncatedGaussianMeasure {μ σ a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ x ∂truncatedGaussianMeasure μ σ a b, 0 < x := by
  have hcompl : truncatedGaussianMeasure μ σ a b (Set.Ioc a b)ᶜ = 0 := by
    rw [truncatedGaussianMeasure_def, withDensity_apply _ measurableSet_Ioc.compl]
    have hunion : (Set.Ioc a b)ᶜ = {a} ∪ (Set.Icc a b)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]
      grind
    rw [hunion, lintegral_union measurableSet_Icc.compl
        (Set.disjoint_singleton_left.mpr (by simp [hab.le])),
      lintegral_singleton, measure_singleton, mul_zero, zero_add,
      setLIntegral_congr_fun (g := fun _ : ℝ ↦ (0 : ℝ≥0∞)) measurableSet_Icc.compl
        (fun x hx ↦ by
          rw [truncatedGaussianPDFReal_def,
            ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hx hmem)), ENNReal.ofReal_zero]),
      lintegral_zero]
  have hmem : ∀ᵐ x ∂truncatedGaussianMeasure μ σ a b, x ∈ Set.Ioc a b := ae_iff.mpr hcompl
  filter_upwards [hmem] with x hx
  exact lt_of_le_of_lt ha hx.1

/-- **Expected value of the truncated Gaussian distribution** (`0 < σ`, `a < b`):
$\mathbb{E}[X] = \mu + \sigma \frac{\phi((a - \mu)/\sigma) - \phi((b - \mu)/\sigma)}
{\Phi((b - μ)/\sigma) - \Phi((a - μ)/\sigma)}$. -/
theorem integral_id_truncatedGaussianMeasure {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    ∫ x, x ∂truncatedGaussianMeasure μ σ a b =
      μ + σ * (stdNormalPDF ((a - μ) / σ) - stdNormalPDF ((b - μ) / σ)) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  rw [integral_truncatedGaussianMeasure_of_continuous hσ hab (g := fun x : ℝ ↦ x) continuous_id]
  have hsplit : (fun x : ℝ ↦ stdNormalPDF ((x - μ) / σ) * x) =
      fun x : ℝ ↦ μ * stdNormalPDF ((x - μ) / σ) +
        σ * (((x - μ) / σ) * stdNormalPDF ((x - μ) / σ)) := by
    ext x; field_simp [hσ.ne']; ring
  have hcont : Continuous (fun x : ℝ ↦ ((x - μ) / σ) * stdNormalPDF ((x - μ) / σ)) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (x - μ) / σ).mul
      (continuous_stdNormalPDF.comp (by fun_prop)))
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ μ * stdNormalPDF ((x - μ) / σ)) volume a b :=
    ((continuous_stdNormalPDF.comp (by fun_prop)).const_mul μ).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ σ * (((x - μ) / σ) * stdNormalPDF ((x - μ) / σ))) volume a b :=
    (hcont.const_mul σ).intervalIntegrable a b
  have hftc : ∫ x in a..b, ((x - μ) / σ) * stdNormalPDF ((x - μ) / σ) =
      (-σ * stdNormalPDF ((b - μ) / σ)) - (-σ * stdNormalPDF ((a - μ) / σ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -σ * stdNormalPDF ((x - μ) / σ)) (fun x _ ↦ ?_)
      (hcont.intervalIntegrable a b)
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - μ) / σ) σ⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const μ).div_const σ
    have hpdf : HasDerivAt stdNormalPDF (-((x - μ) / σ) * stdNormalPDF ((x - μ) / σ))
        ((x - μ) / σ) := by
      rw [show stdNormalPDF = gaussianPDFReal 0 1 from funext stdNormalPDF_def]
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 ((x - μ) / σ)
    refine ((hpdf.comp x hinner).const_mul (-σ)).congr_deriv ?_
    field_simp [hσ.ne']
  rw [hsplit, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_stdNormalPDF_shift_scale hσ hab.le, hftc]
  have hnorm := truncatedGaussian_norm_pos (μ := μ) hσ hab
  have hcdf_ne : stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ) ≠ 0 :=
    right_ne_zero_of_mul hnorm.ne'
  field_simp [hσ.ne', hcdf_ne]
  ring

/-- **Theorem 4.13** (`truncateddist`, privacy budget formula): for $0 < \sigma$ and $a < b$,
the Randomized DP Laplace privacy parameter for $1/b \sim \mathcal{N}^T(\mu, \sigma, a, b)$ is
$\ln\bigl[\mathbb{E}[X] / M'_{\mathcal{N}^T}(-\Delta q)\bigr]$. -/
theorem truncatedGaussian_randLaplacePrivacyParam_eq {μ σ a b Δq : ℝ}
    (hσ : 0 < σ) (hab : a < b) :
    randLaplacePrivacyParam (truncatedGaussianMeasure μ σ a b) Δq =
      Real.log ((μ + σ * (stdNormalPDF ((a - μ) / σ) - stdNormalPDF ((b - μ) / σ)) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ))) /
        deriv (mgf id (truncatedGaussianMeasure μ σ a b)) (-Δq)) := by
  rw [randLaplacePrivacyParam_def, integral_id_truncatedGaussianMeasure hσ hab]

/-- **Theorem 4.13** (`truncateddist`): the Randomized DP Laplace mechanism with truncated Gaussian
inverse scale $1/b \sim \mathcal{N}^T(\mu, \sigma, a, b)$ ($0 \le a < b$, $\sigma > 0$) satisfies
pure $\epsilon_{\mathcal{N}^T}$-differential privacy for every query of sensitivity at most
$\Delta q \ge 0$. -/
theorem truncatedGaussian_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {μ σ a b Δq : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (hab : a < b) (hΔq : 0 ≤ Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj
      (randLaplaceMechanism q (truncatedGaussianMeasure μ σ a b))
      (Real.log ((μ + σ * (stdNormalPDF ((a - μ) / σ) - stdNormalPDF ((b - μ) / σ)) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ))) /
        deriv (mgf id (truncatedGaussianMeasure μ σ a b)) (-Δq))) := by
  have _ : IsProbabilityMeasure (truncatedGaussianMeasure μ σ a b) :=
    isProbabilityMeasure_truncatedGaussianMeasure hσ hab
  have hint_set : integrableExpSet id (truncatedGaussianMeasure μ σ a b) = Set.univ := by
    ext t
    exact iff_of_true
      (integrable_of_continuous_truncatedGaussianMeasure hσ hab (by fun_prop)) trivial
  rw [← truncatedGaussian_randLaplacePrivacyParam_eq hσ hab]
  refine randLaplaceMechanism_isPureDP (ae_pos_truncatedGaussianMeasure ha hab) hΔq ?_ ?_ hq
  · rw [hint_set, interior_univ]; trivial
  · rw [hint_set, interior_univ]; trivial

private lemma truncatedGaussian_sandwich_uniform {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x) :
    Real.exp (-(1 / 200 : ℝ)) * (∫ x, g x ∂TauCeti.Probability.uniformMeasure 0 b) ≤
      ∫ x, g x ∂truncatedGaussianMeasure 0 (10 * b) 0 b ∧
    ∫ x, g x ∂truncatedGaussianMeasure 0 (10 * b) 0 b ≤
      (Real.exp (-(1 / 200 : ℝ)))⁻¹ * (∫ x, g x ∂TauCeti.Probability.uniformMeasure 0 b) := by
  let σ : ℝ := 10 * b
  have hσ : 0 < σ := by positivity
  let c : ℝ := Real.exp (-(1 / 200 : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  let K : ℝ := (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹
  have hK_pos : 0 < K := by positivity
  have hpdf_eq : ∀ x : ℝ, stdNormalPDF ((x - 0) / σ) = K * Real.exp (-(x / σ) ^ 2 / 2) := fun x ↦ by
    rw [stdNormalPDF_def, ProbabilityTheory.gaussianPDFReal_def]
    simp [K]
  have hexp_bounds : ∀ x ∈ Set.Icc (0 : ℝ) b,
      c ≤ Real.exp (-(x / σ) ^ 2 / 2) ∧ Real.exp (-(x / σ) ^ 2 / 2) ≤ 1 := by
    intro x hx
    have hx_div : 0 ≤ x / σ ∧ x / σ ≤ 1 / 10 := by
      refine ⟨div_nonneg hx.1 hσ.le, ?_⟩
      rw [div_le_div_iff₀ hσ (by norm_num)]
      dsimp only [σ]; linarith [hx.2]
    have hsq : (x / σ) ^ 2 ≤ 1 / 100 := by nlinarith
    refine ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_one_iff.mpr ?_⟩
    have : 0 ≤ (x / σ) ^ 2 := sq_nonneg _
    linarith
  have hI_bounds : ∀ {h : ℝ → ℝ}, Continuous h → (∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ h x) →
      c * (∫ x in (0 : ℝ)..b, h x) ≤ ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) * h x ∧
      ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) * h x ≤ ∫ x in (0 : ℝ)..b, h x := by
    intro h hh hh_nn
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_const_mul]
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(x / σ) ^ 2 / 2) * h x) :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / σ) ^ 2 / 2)).mul hh
      refine intervalIntegral.integral_mono_on hb.le (hh.const_mul c |>.intervalIntegrable 0 b)
        (hcont.intervalIntegrable 0 b) fun x hx ↦
        mul_le_mul_of_nonneg_right (hexp_bounds x hx).1 (hh_nn x hx)
    · have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(x / σ) ^ 2 / 2) * h x) :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / σ) ^ 2 / 2)).mul hh
      refine intervalIntegral.integral_mono_on hb.le (hcont.intervalIntegrable 0 b)
        (hh.intervalIntegrable 0 b) fun x hx ↦ ?_
      simpa using mul_le_mul_of_nonneg_right (hexp_bounds x hx).2 (hh_nn x hx)
  have hZ_eq : σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ)) =
      K * ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) := by
    rw [← integral_stdNormalPDF_shift_scale hσ hb.le]
    simp_rw [hpdf_eq]
    rw [intervalIntegral.integral_const_mul]
  have hZ_bounds : K * (c * b) ≤ σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ)) ∧
      σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ)) ≤ K * b := by
    have h1 := hI_bounds (h := fun _ ↦ 1) continuous_const (fun _ _ ↦ zero_le_one)
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    rw [hZ_eq]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 hK_pos.le, mul_le_mul_of_nonneg_left h1.2 hK_pos.le⟩
  have hnum_eq : ∫ x in (0 : ℝ)..b, stdNormalPDF ((x - 0) / σ) * g x =
      K * ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) * g x := by
    have : (fun x : ℝ ↦ stdNormalPDF ((x - 0) / σ) * g x) =
        fun x : ℝ ↦ K * (Real.exp (-(x / σ) ^ 2 / 2) * g x) := by
      ext x; rw [hpdf_eq]; ring
    rw [this, intervalIntegral.integral_const_mul]
  have hg_bounds := hI_bounds hg hg_nn
  have htrunc_eq := integral_truncatedGaussianMeasure_of_continuous (μ := 0) hσ hb hg
  have hunif_eq : ∫ x, g x ∂TauCeti.Probability.uniformMeasure 0 b =
      b⁻¹ * ∫ x in (0 : ℝ)..b, g x := by
    rw [TauCeti.Probability.integral_uniformMeasure hb.le g, sub_zero, smul_eq_mul]
  have hunif_nn : 0 ≤ ∫ x in (0 : ℝ)..b, g x :=
    intervalIntegral.integral_nonneg hb.le hg_nn
  have hZ_pos : 0 < σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ)) :=
    truncatedGaussian_norm_pos hσ hb
  rw [htrunc_eq, hnum_eq, hunif_eq]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hZ_pos]
    calc c * (b⁻¹ * ∫ x in (0 : ℝ)..b, g x) *
          (σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ)))
        ≤ c * (b⁻¹ * ∫ x in (0 : ℝ)..b, g x) * (K * b) :=
          mul_le_mul_of_nonneg_left hZ_bounds.2 (by positivity)
      _ = K * (c * ∫ x in (0 : ℝ)..b, g x) := by field_simp [hb.ne']
      _ ≤ K * ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) * g x :=
          mul_le_mul_of_nonneg_left hg_bounds.1 hK_pos.le
  · rw [div_le_iff₀ hZ_pos]
    calc K * ∫ x in (0 : ℝ)..b, Real.exp (-(x / σ) ^ 2 / 2) * g x
        ≤ K * ∫ x in (0 : ℝ)..b, g x := mul_le_mul_of_nonneg_left hg_bounds.2 hK_pos.le
      _ = c⁻¹ * (b⁻¹ * ∫ x in (0 : ℝ)..b, g x) * (K * (c * b)) := by
          field_simp [hb.ne', hc_pos.ne']
      _ ≤ c⁻¹ * (b⁻¹ * ∫ x in (0 : ℝ)..b, g x) *
            (σ * (stdNormalCDF ((b - 0) / σ) - stdNormalCDF ((0 - 0) / σ))) :=
          mul_le_mul_of_nonneg_left hZ_bounds.1 (by positivity)

/-- **Lemma 4.14** (`necstrunc`): for every sensitivity $\Delta q > 0$, there exist truncated
Gaussian parameters $\mu, \sigma, a, b$ with $\sigma > 0$ and $0 \le a < b$ satisfying the
necessary condition of Theorem 4.6. -/
theorem truncatedGaussian_satisfies_necessary_condition {Δq : ℝ} (hΔq : 0 < Δq) :
    ∃ μ σ a b : ℝ, 0 < σ ∧ 0 ≤ a ∧ a < b ∧
      randLaplacePrivacyParam (truncatedGaussianMeasure μ σ a b) Δq <
        Real.log (mgf id (truncatedGaussianMeasure μ σ a b) Δq) := by
  let b : ℝ := 4 / Δq
  have hb : 0 < b := div_pos (by norm_num) hΔq
  refine ⟨0, 10 * b, 0, b, by positivity, le_rfl, hb, ?_⟩
  set ν : Measure ℝ := truncatedGaussianMeasure 0 (10 * b) 0 b
  set νU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 b
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_truncatedGaussianMeasure (by positivity) hb
  set c : ℝ := Real.exp (-(1 / 200 : ℝ))
  have hc_ge : (199 / 200 : ℝ) ≤ c := by
    have := Real.add_one_le_exp (-(1 / 200 : ℝ)); linarith
  have hc_pos : 0 < c := Real.exp_pos _
  have hmean : ∫ x, x ∂ν ≤ c⁻¹ * (b / 2) := by
    have h := (truncatedGaussian_sandwich_uniform hb (g := fun x : ℝ ↦ x) continuous_id
      fun x hx ↦ hx.1).2
    rwa [TauCeti.Probability.integral_id_uniformMeasure hb, zero_add] at h
  have hint_set : integrableExpSet id ν = Set.univ := by
    ext t
    exact iff_of_true (integrable_of_continuous_truncatedGaussianMeasure (by positivity) hb
      (by fun_prop)) trivial
  have hderiv_eq : deriv (mgf id ν) (-Δq) = ∫ x, x * Real.exp (-Δq * x) ∂ν :=
    ProbabilityTheory.deriv_mgf (X := id) (by rw [hint_set, interior_univ]; trivial)
  have hderivU_eq : ∫ x, x * Real.exp (-Δq * x) ∂νU = deriv (mgf id νU) (-Δq) :=
    (ProbabilityTheory.deriv_mgf (X := id)
      (by rw [TauCeti.Probability.integrableExpSet_id_uniformMeasure, interior_univ]; trivial)).symm
  have hbΔ : b * Δq = 4 := div_mul_cancel₀ 4 hΔq.ne'
  have hderivU_val : deriv (mgf id νU) (-Δq) = (1 - 5 * Real.exp (-4)) / (b * Δq ^ 2) := by
    rw [uniform_deriv_mgf_neg hb hΔq]; simp [hbΔ]; ring
  have hderiv_lb : c * ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2)) ≤ deriv (mgf id ν) (-Δq) := by
    have h := (truncatedGaussian_sandwich_uniform hb (g := fun x : ℝ ↦ x * Real.exp (-Δq * x))
      (by fun_prop) (fun x hx ↦ mul_nonneg hx.1 (Real.exp_nonneg _))).1
    rw [hderiv_eq]; rwa [hderivU_eq, hderivU_val] at h
  have hmgfU_val : mgf id νU Δq = (Real.exp 4 - 1) / 4 := by
    rw [TauCeti.Probability.mgf_id_uniformMeasure hb hΔq.ne', sub_zero, hbΔ,
      show Δq * b = 4 by linarith, mul_zero, Real.exp_zero]
  have hmgf_lb : c * ((Real.exp 4 - 1) / 4) ≤ mgf id ν Δq := by
    have h := (truncatedGaussian_sandwich_uniform hb (g := fun x : ℝ ↦ Real.exp (Δq * x))
      (by fun_prop) (fun _ _ ↦ Real.exp_nonneg _)).1
    change c * mgf id νU Δq ≤ mgf id ν Δq at h
    rwa [hmgfU_val] at h
  have hexp4 := exp_four_gt_fifty_three
  have hexp_neg4 := exp_neg_four_lt
  have hdenU_pos : 0 < 1 - 5 * Real.exp (-4) := by linarith
  have hderiv_pos : 0 < deriv (mgf id ν) (-Δq) := by
    have : 0 < c * ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2)) := by positivity
    linarith
  have hmean_pos : 0 < ∫ x, x ∂ν := by
    rw [integral_id_truncatedGaussianMeasure (by positivity) hb]
    have hcdf_pos : 0 < stdNormalCDF ((b - 0) / (10 * b)) - stdNormalCDF ((0 - 0) / (10 * b)) :=
      pos_of_mul_pos_right (truncatedGaussian_norm_pos (μ := 0) (by positivity) hb) (by positivity)
    have hpdf_lt : stdNormalPDF ((b - 0) / (10 * b)) < stdNormalPDF ((0 - 0) / (10 * b)) := by
      rw [stdNormalPDF_def, stdNormalPDF_def, ProbabilityTheory.gaussianPDFReal_def]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      have : 0 < ((b - 0) / (10 * b)) ^ 2 := sq_pos_of_pos (by positivity)
      simp at this; simp; linarith
    rw [zero_add]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hpdf_lt)) hcdf_pos
  have hratio_lt10 : (∫ x, x ∂ν) / deriv (mgf id ν) (-Δq) < 10 := by
    rw [div_lt_iff₀ hderiv_pos]
    have h3 : (b / 2) = 8 / (1 - 5 * Real.exp (-4)) * ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2)) := by
      have hb_eq : b ^ 2 * Δq ^ 2 = 16 := by linear_combination (b * Δq + 4) * hbΔ
      field_simp [hb.ne', hΔq.ne', hdenU_pos.ne']
      linarith
    have h4 : c⁻¹ * (8 / (1 - 5 * Real.exp (-4))) < 10 * c := by
      have hc_inv : c⁻¹ ≤ 200 / 199 := by rw [inv_le_comm₀ hc_pos (by norm_num)]; linarith
      have h8 : 8 / (1 - 5 * Real.exp (-4)) < 9 := by rw [div_lt_iff₀ hdenU_pos]; linarith
      nlinarith
    calc ∫ x, x ∂ν ≤ c⁻¹ * (b / 2) := hmean
      _ = (c⁻¹ * (8 / (1 - 5 * Real.exp (-4)))) *
            ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2)) := by rw [h3]; ring
      _ < (10 * c) * ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2)) :=
          mul_lt_mul_of_pos_right h4 (by positivity)
      _ = 10 * (c * ((1 - 5 * Real.exp (-4)) / (b * Δq ^ 2))) := by ring
      _ ≤ 10 * deriv (mgf id ν) (-Δq) := mul_le_mul_of_nonneg_left hderiv_lb (by norm_num)
  have hmgf_gt12 : (12 : ℝ) < mgf id ν Δq := by nlinarith
  rw [randLaplacePrivacyParam_def]
  exact Real.log_lt_log (div_pos hmean_pos hderiv_pos) (by linarith)

end TruncatedGaussianDistribution

end Papers.arxiv_2209_01468

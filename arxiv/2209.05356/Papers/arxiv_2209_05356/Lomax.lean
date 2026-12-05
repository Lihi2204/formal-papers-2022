module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwei Liu, Yuxuan Zhang, "The E-Bayesian
   Estimation and its E-MSE of Lomax distribution under different loss functions",
   arXiv:2209.05356 (v1), https://arxiv.org/abs/2209.05356. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Lomax Distribution and Maximum Likelihood Estimation

This module formalizes Section 1 and Equation (5.1) of Kaiwei Liu and Yuxuan Zhang,
*The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions*
(`arXiv:2209.05356v1`). It defines the Lomax probability density function, cumulative distribution
function, reliability (survival) function, hazard rate function, inverse CDF, and canonical
probability measure obtained by shifting `TauCeti.Probability.paretoMeasure lam α` by `-lam`, and
proves the expectation, variance, likelihood factorization, score derivative, and global maximum
likelihood estimation theorems.

## Main declarations

* `Papers.arxiv_2209_05356.lomaxPDFReal`, `lomaxCDF`, `lomaxReliability`, `lomaxHazardRate`,
  `lomaxInvCDF`: real-valued density, CDF, survival, hazard, and quantile functions of
  $\mathrm{Lomax}(\alpha, \lambda)$.
* `Papers.arxiv_2209_05356.lomaxMeasure`: canonical probability measure on `ℝ` defined as the
  location shift `(paretoMeasure lam α).map (fun x ↦ x - lam)`.
* `Papers.arxiv_2209_05356.integral_id_lomaxMeasure` and `variance_id_lomaxMeasure`: mean
  $\lambda / (\alpha - 1)$ for $\alpha > 1$ and variance
  $\alpha \lambda^2 / ((\alpha - 1)^2 (\alpha - 2))$ for $\alpha > 2$.
* `Papers.arxiv_2209_05356.lomaxStat`, `lomaxLikelihood`, `lomaxLogLikelihood`, and
  `lomaxMLE`: sufficient statistic $T = \sum_{i=1}^n \ln(1 + x_i / \lambda)$, likelihood,
  score derivative, and unique global MLE $\hat{\alpha}_{ML} = n / T$.

## Source correspondence

* `EBLS.tex`: Equations (1.1)–(1.12), Section 1.1, and Eq. (5.1).

## Formalization Notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2209_05356

/-- Real-valued probability density function of the Lomax distribution with shape `α` and
scale `lam`, vanishing for `x ≤ 0`. -/
@[expose] def lomaxPDFReal (α lam x : ℝ) : ℝ :=
  if 0 < x then (α / lam) * (1 + x / lam) ^ (-(α + 1)) else 0

/-- Untagged unfolding lemma for `lomaxPDFReal`. -/
theorem lomaxPDFReal_def (α lam x : ℝ) :
    lomaxPDFReal α lam x = if 0 < x then (α / lam) * (1 + x / lam) ^ (-(α + 1)) else 0 :=
  rfl

@[simp]
theorem lomaxPDFReal_of_pos {α lam x : ℝ} (hx : 0 < x) :
    lomaxPDFReal α lam x = (α / lam) * (1 + x / lam) ^ (-(α + 1)) := by
  simp [lomaxPDFReal_def, hx]

@[simp]
theorem lomaxPDFReal_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    lomaxPDFReal α lam x = 0 := by
  simp [lomaxPDFReal_def, not_lt.mpr hx]

theorem lomaxPDFReal_nonneg {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ lomaxPDFReal α lam x := by
  rw [lomaxPDFReal_def]
  split_ifs with hx
  · exact mul_nonneg (div_nonneg hα hlam) (rpow_nonneg (by positivity) _)
  · exact le_rfl

/-- Cumulative distribution function of $\mathrm{Lomax}(\alpha, \lambda)$ for `x > 0`
(and `0` for `x ≤ 0`). -/
@[expose] def lomaxCDF (α lam x : ℝ) : ℝ :=
  if 0 < x then 1 - (1 + x / lam) ^ (-α) else 0

/-- Untagged unfolding lemma for `lomaxCDF`. -/
theorem lomaxCDF_def (α lam x : ℝ) :
    lomaxCDF α lam x = if 0 < x then 1 - (1 + x / lam) ^ (-α) else 0 :=
  rfl

@[simp]
theorem lomaxCDF_of_pos {α lam x : ℝ} (hx : 0 < x) :
    lomaxCDF α lam x = 1 - (1 + x / lam) ^ (-α) := by
  simp [lomaxCDF_def, hx]

@[simp]
theorem lomaxCDF_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    lomaxCDF α lam x = 0 := by
  simp [lomaxCDF_def, not_lt.mpr hx]

/-- Reliability (survival) function $R(t) = (1 + t / \lambda)^{-\alpha}$ of
$\mathrm{Lomax}(\alpha, \lambda)$ for `t > 0` (and `1` for `t ≤ 0`). -/
@[expose] def lomaxReliability (α lam t : ℝ) : ℝ :=
  if 0 < t then (1 + t / lam) ^ (-α) else 1

/-- Untagged unfolding lemma for `lomaxReliability`. -/
theorem lomaxReliability_def (α lam t : ℝ) :
    lomaxReliability α lam t = if 0 < t then (1 + t / lam) ^ (-α) else 1 :=
  rfl

@[simp]
theorem lomaxReliability_of_pos {α lam t : ℝ} (ht : 0 < t) :
    lomaxReliability α lam t = (1 + t / lam) ^ (-α) := by
  simp [lomaxReliability_def, ht]

@[simp]
theorem lomaxReliability_of_nonpos {α lam t : ℝ} (ht : t ≤ 0) :
    lomaxReliability α lam t = 1 := by
  simp [lomaxReliability_def, not_lt.mpr ht]

/-- Hazard rate function $h(t) = (\alpha / \lambda) (1 + t / \lambda)^{-1}$ of
$\mathrm{Lomax}(\alpha, \lambda)$ for `t > 0`. -/
@[expose] def lomaxHazardRate (α lam t : ℝ) : ℝ :=
  if 0 < t then (α / lam) * (1 + t / lam) ^ (-1 : ℝ) else 0

/-- Untagged unfolding lemma for `lomaxHazardRate`. -/
theorem lomaxHazardRate_def (α lam t : ℝ) :
    lomaxHazardRate α lam t = if 0 < t then (α / lam) * (1 + t / lam) ^ (-1 : ℝ) else 0 :=
  rfl

@[simp]
theorem lomaxHazardRate_of_pos {α lam t : ℝ} (ht : 0 < t) :
    lomaxHazardRate α lam t = (α / lam) * (1 + t / lam) ^ (-1 : ℝ) := by
  simp [lomaxHazardRate_def, ht]

/-- Relationship $h(t) = f(t) / R(t)$ between the Lomax hazard rate, PDF, and reliability
function for `lam > 0` and `t > 0`. -/
theorem lomaxHazardRate_eq_pdf_div_reliability {α lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) :
    lomaxHazardRate α lam t = lomaxPDFReal α lam t / lomaxReliability α lam t := by
  rw [lomaxHazardRate_of_pos ht, lomaxPDFReal_of_pos ht, lomaxReliability_of_pos ht]
  have hbase : 0 < 1 + t / lam := by positivity
  rw [mul_div_assoc, ← rpow_sub hbase]
  ring_nf

/-- Inverse CDF (quantile function) $X(u) = [(1 - u)^{-1/\alpha} - 1] \lambda$ of
$\mathrm{Lomax}(\alpha, \lambda)$ for $u \in (0, 1)$. -/
@[expose] def lomaxInvCDF (α lam u : ℝ) : ℝ :=
  ((1 - u) ^ (-(1 / α)) - 1) * lam

/-- Untagged unfolding lemma for `lomaxInvCDF`. -/
theorem lomaxInvCDF_def (α lam u : ℝ) :
    lomaxInvCDF α lam u = ((1 - u) ^ (-(1 / α)) - 1) * lam :=
  rfl

/-- Right-inverse property $F(X(u); \alpha, \lambda) = u$ for $\alpha > 0$, $\lambda > 0$,
and $u \in (0, 1)$. -/
theorem lomaxCDF_lomaxInvCDF {α lam u : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u < 1) :
    lomaxCDF α lam (lomaxInvCDF α lam u) = u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hpow_gt : 1 < (1 - u) ^ (-(1 / α)) := by
    rw [rpow_neg h1u.le, one_lt_inv₀ (rpow_pos_of_pos h1u _)]
    exact rpow_lt_one h1u.le (sub_lt_self 1 hu0) (by positivity)
  have hx : 0 < lomaxInvCDF α lam u := by
    rw [lomaxInvCDF_def]
    exact mul_pos (sub_pos.mpr hpow_gt) hlam
  rw [lomaxCDF_of_pos hx, lomaxInvCDF_def]
  have hbase : 1 + ((1 - u) ^ (-(1 / α)) - 1) * lam / lam = (1 - u) ^ (-(1 / α)) := by
    field_simp [hlam.ne']
    ring
  rw [hbase, ← rpow_mul h1u.le]
  have hexp : -(1 / α) * -α = 1 := by field_simp [hα.ne']
  rw [hexp, rpow_one]
  ring

/-- Left-inverse property $X(F(x; \alpha, \lambda)) = x$ for $\alpha > 0$, $\lambda > 0$,
and $x > 0$. -/
theorem lomaxInvCDF_lomaxCDF {α lam x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    lomaxInvCDF α lam (lomaxCDF α lam x) = x := by
  have hbase : 0 < 1 + x / lam := by positivity
  rw [lomaxCDF_of_pos hx, lomaxInvCDF_def]
  have hsub : 1 - (1 - (1 + x / lam) ^ (-α)) = (1 + x / lam) ^ (-α) := by ring
  rw [hsub, ← rpow_mul hbase.le]
  have hexp : -α * -(1 / α) = 1 := by field_simp [hα.ne']
  rw [hexp, rpow_one]
  field_simp [hlam.ne']
  ring

/-- Canonical Lomax probability measure on `ℝ` with shape `α` and scale `lam`, obtained by
shifting `TauCeti.Probability.paretoMeasure lam α` by `-lam`. -/
@[expose] def lomaxMeasure (α lam : ℝ) : Measure ℝ :=
  (paretoMeasure lam α).map (fun x ↦ x - lam)

/-- Untagged unfolding lemma for `lomaxMeasure`. -/
theorem lomaxMeasure_def (α lam : ℝ) :
    lomaxMeasure α lam = (paretoMeasure lam α).map (fun x ↦ x - lam) :=
  rfl

/-- `lomaxMeasure α lam` is a probability measure whenever `0 < α` and `0 < lam`. -/
theorem isProbabilityMeasure_lomaxMeasure {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsProbabilityMeasure (lomaxMeasure α lam) := by
  rw [lomaxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (isProbabilityMeasure_paretoMeasure hlam hα)

/-- The CDF of `lomaxMeasure α lam` equals `lomaxCDF α lam` everywhere on `ℝ`. -/
theorem cdf_lomaxMeasure_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (x : ℝ) :
    cdf (lomaxMeasure α lam) x = lomaxCDF α lam x := by
  have _ := isProbabilityMeasure_lomaxMeasure hα hlam
  have _ := isProbabilityMeasure_paretoMeasure hlam hα
  rw [cdf_eq_real, lomaxMeasure_def, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun y : ℝ ↦ y - lam) ⁻¹' Iic x = Iic (x + lam) := by
    ext y
    simp
  rw [hpre, ← Measure.real, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hlam hα (x + lam)]
  by_cases hx : 0 < x
  · have hlt : ¬ x + lam < lam := by linarith
    simp only [hlt, ↓reduceIte, lomaxCDF_of_pos hx]
    have hbase : 0 < 1 + x / lam := by positivity
    have hdiv : lam / (x + lam) = (1 + x / lam)⁻¹ := by
      field_simp [hlam.ne']
      ring
    rw [hdiv, inv_rpow hbase.le, rpow_neg hbase.le]
  · push Not at hx
    rw [lomaxCDF_of_nonpos hx]
    split_ifs with hlt
    · rfl
    · have hx0 : x = 0 := le_antisymm hx (by linarith)
      simp [hx0, hlam.ne']

/-- The survival function of `lomaxMeasure α lam` equals `lomaxReliability α lam` everywhere. -/
theorem survivalFun_lomaxMeasure_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (t : ℝ) :
    survivalFun (lomaxMeasure α lam) t = lomaxReliability α lam t := by
  rw [survivalFun_def, cdf_lomaxMeasure_eq hα hlam t]
  by_cases ht : 0 < t
  · rw [lomaxCDF_of_pos ht, lomaxReliability_of_pos ht]
    ring
  · push Not at ht
    rw [lomaxCDF_of_nonpos ht, lomaxReliability_of_nonpos ht]
    ring

/-- Expectation $\mathbb{E}[X] = \lambda / (\alpha - 1)$ for
$X \sim \mathrm{Lomax}(\alpha, \lambda)$ with $\alpha > 1$ and $\lambda > 0$. -/
theorem integral_id_lomaxMeasure {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    ∫ x, x ∂lomaxMeasure α lam = lam / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have _ := isProbabilityMeasure_paretoMeasure hlam hα0
  have hint : Integrable (fun x : ℝ ↦ x) (paretoMeasure lam α) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff hlam hα0).mpr hα
  change ∫ x, id x ∂lomaxMeasure α lam = lam / (α - 1)
  rw [lomaxMeasure_def, integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [integral_sub hint (integrable_const lam),
    TauCeti.Probability.integral_id_paretoMeasure hlam hα, integral_const]
  simp
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  field_simp [hne]
  ring

/-- Variance $\mathrm{Var}(X) = \alpha \lambda^2 / ((\alpha - 1)^2 (\alpha - 2))$ for
$X \sim \mathrm{Lomax}(\alpha, \lambda)$ with $\alpha > 2$ and $\lambda > 0$. -/
theorem variance_id_lomaxMeasure {α lam : ℝ} (hα : 2 < α) (hlam : 0 < lam) :
    variance id (lomaxMeasure α lam) = α * lam ^ 2 / ((α - 1) ^ 2 * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have _ := isProbabilityMeasure_paretoMeasure hlam hα0
  rw [lomaxMeasure_def, variance_map measurable_id.aemeasurable (by fun_prop)]
  have hcomp : id ∘ (fun x : ℝ ↦ x - lam) = fun x : ℝ ↦ id x + (-lam) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hcomp, variance_add_const measurable_id.aestronglyMeasurable (-lam),
    TauCeti.Probability.variance_id_paretoMeasure hlam hα]

/-- Sufficient statistic $T(x, \lambda) = \sum_{i=1}^n \ln(1 + x_i / \lambda)$ for a sample
`x : Fin n → ℝ`. -/
@[expose] def lomaxStat {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (1 + x i / lam)

/-- Untagged unfolding lemma for `lomaxStat`. -/
theorem lomaxStat_def {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    lomaxStat x lam = ∑ i : Fin n, Real.log (1 + x i / lam) :=
  rfl

theorem lomaxStat_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < lomaxStat x lam := by
  rw [lomaxStat_def]
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Finset.sum_pos (fun i _ ↦ Real.log_pos ?_) Finset.univ_nonempty
  have hdiv : 0 < x i / lam := div_pos (hx i) hlam
  linarith

/-- Joint likelihood function $L(x \mid \alpha) = \prod_{i=1}^n f(x_i; \alpha, \lambda)$ for a
positive sample `x : Fin n → ℝ`. -/
@[expose] def lomaxLikelihood {n : ℕ} (x : Fin n → ℝ) (lam α : ℝ) : ℝ :=
  ∏ i : Fin n, lomaxPDFReal α lam (x i)

/-- Untagged unfolding lemma for `lomaxLikelihood`. -/
theorem lomaxLikelihood_def {n : ℕ} (x : Fin n → ℝ) (lam α : ℝ) :
    lomaxLikelihood x lam α = ∏ i : Fin n, lomaxPDFReal α lam (x i) :=
  rfl

/-- Factorization of the Lomax likelihood function in terms of the sufficient statistic
$T = \sum_{i=1}^n \ln(1 + x_i / \lambda)$. -/
theorem lomaxLikelihood_eq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    lomaxLikelihood x lam α =
      (α / lam) ^ n * Real.exp (-α * lomaxStat x lam) * ∏ i : Fin n, (1 + x i / lam)⁻¹ := by
  rw [lomaxLikelihood_def, lomaxStat_def]
  have hterm : ∀ i : Fin n, lomaxPDFReal α lam (x i) =
      (α / lam) * Real.exp (-α * Real.log (1 + x i / lam)) * (1 + x i / lam)⁻¹ := by
    intro i
    have hxi : 0 < x i := hx i
    rw [lomaxPDFReal_of_pos hxi]
    have hbase : 0 < 1 + x i / lam := by positivity
    have hexp : -(α + 1) = -α + (-1 : ℝ) := by ring
    rw [hexp, rpow_add hbase, rpow_neg_one, rpow_def_of_pos hbase]
    have hmul : Real.log (1 + x i / lam) * -α = -α * Real.log (1 + x i / lam) := by ring
    rw [hmul]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.mul_sum]

/-- Log-likelihood function $\ln L(x \mid \alpha) = n \ln \alpha - n \ln \lambda - (\alpha + 1) T$
for $\alpha > 0$. -/
@[expose] def lomaxLogLikelihood {n : ℕ} (x : Fin n → ℝ) (lam α : ℝ) : ℝ :=
  (n : ℝ) * Real.log α - (n : ℝ) * Real.log lam - (α + 1) * lomaxStat x lam

/-- Untagged unfolding lemma for `lomaxLogLikelihood`. -/
theorem lomaxLogLikelihood_def {n : ℕ} (x : Fin n → ℝ) (lam α : ℝ) :
    lomaxLogLikelihood x lam α =
      (n : ℝ) * Real.log α - (n : ℝ) * Real.log lam - (α + 1) * lomaxStat x lam :=
  rfl

theorem real_log_lomaxLikelihood {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    Real.log (lomaxLikelihood x lam α) = lomaxLogLikelihood x lam α := by
  rw [lomaxLikelihood_eq hx hlam α, lomaxLogLikelihood_def, lomaxStat_def]
  have h1 : 0 < (α / lam) ^ n := pow_pos (div_pos hα hlam) n
  have h2 : 0 < Real.exp (-α * ∑ i : Fin n, Real.log (1 + x i / lam)) := Real.exp_pos _
  have h3 : 0 < ∏ i : Fin n, (1 + x i / lam)⁻¹ := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hxi : 0 < x i := hx i
    positivity
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_pow, Real.log_div hα.ne' hlam.ne', Real.log_exp,
    Real.log_prod fun i _ ↦ by have hxi : 0 < x i := hx i; positivity]
  simp only [Real.log_inv, Finset.sum_neg_distrib]
  ring

/-- Derivative $\frac{\partial}{\partial \alpha} \ln L(x \mid \alpha) = \frac{n}{\alpha} - T$
at any $\alpha > 0$. -/
theorem hasDerivAt_lomaxLogLikelihood {n : ℕ} (x : Fin n → ℝ) (lam : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasDerivAt (lomaxLogLikelihood x lam) ((n : ℝ) / α - lomaxStat x lam) α := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.log t - (n : ℝ) * Real.log lam)
      ((n : ℝ) * α⁻¹) α :=
    ((Real.hasDerivAt_log hα.ne').const_mul (n : ℝ)).sub_const _
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t + 1) * lomaxStat x lam) (1 * lomaxStat x lam) α :=
    ((hasDerivAt_id α).add_const (1 : ℝ)).mul_const (lomaxStat x lam)
  convert hd1.sub hd2 using 1
  · ext t
    simp only [Pi.sub_apply]
    rw [lomaxLogLikelihood_def]
  · ring

/-- Maximum likelihood estimator $\hat{\alpha}_{ML} = n / T$ of the Lomax shape parameter. -/
@[expose] def lomaxMLE {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (n : ℝ) / lomaxStat x lam

/-- Untagged unfolding lemma for `lomaxMLE`. -/
theorem lomaxMLE_def {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    lomaxMLE x lam = (n : ℝ) / lomaxStat x lam :=
  rfl

/-- First-order stationarity of the log-likelihood at $\hat{\alpha}_{ML} = n / T$. -/
theorem deriv_lomaxLogLikelihood_lomaxMLE {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam : ℝ} (hlam : 0 < lam) :
    deriv (lomaxLogLikelihood x lam) (lomaxMLE x lam) = 0 := by
  have hT : 0 < lomaxStat x lam := lomaxStat_pos hn hx hlam
  have hMLE : 0 < lomaxMLE x lam := div_pos (Nat.cast_pos.mpr hn) hT
  rw [(hasDerivAt_lomaxLogLikelihood x lam hMLE).deriv, lomaxMLE_def]
  field_simp [hT.ne']
  ring

/-- Global optimality of $\hat{\alpha}_{ML} = n / T$: for every $\alpha > 0$,
$\ln L(x \mid \alpha) \le \ln L(x \mid \hat{\alpha}_{ML})$. -/
theorem lomaxLogLikelihood_le_lomaxMLE {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    lomaxLogLikelihood x lam α ≤ lomaxLogLikelihood x lam (lomaxMLE x lam) := by
  have hT : 0 < lomaxStat x lam := lomaxStat_pos hn hx hlam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMLE : 0 < lomaxMLE x lam := div_pos hn_pos hT
  have hratio : 0 < α / lomaxMLE x lam := div_pos hα hMLE
  have hlog_le : Real.log (α / lomaxMLE x lam) ≤ α / lomaxMLE x lam - 1 :=
    Real.log_le_sub_one_of_pos hratio
  have hdiff : lomaxLogLikelihood x lam α - lomaxLogLikelihood x lam (lomaxMLE x lam) =
      (n : ℝ) * (Real.log (α / lomaxMLE x lam) - (α / lomaxMLE x lam - 1)) := by
    rw [lomaxLogLikelihood_def, lomaxLogLikelihood_def, Real.log_div hα.ne' hMLE.ne', lomaxMLE_def]
    field_simp [hT.ne', hn_pos.ne']
    ring
  linarith [mul_nonpos_of_nonneg_of_nonpos hn_pos.le (sub_nonpos.mpr hlog_le)]

end Papers.arxiv_2209_05356

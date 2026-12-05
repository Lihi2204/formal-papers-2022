module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15634.AgeStructuredPDE
public import Papers.arxiv_2205_15634.RenewalAndIdentifiability

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-Cohort Dirac Approximation and Uniform Load Convergence

Early-stage constant-$(\tau, S_0)$ Volterra reduction, exponential cohort age distributions
approximating a Dirac mass at age $0$, uniform convergence of the exponential-cohort infectious
load $f_\kappa$, and the $\nu = 0$ half-line counterexample (`arXiv:2205.15634v2`, Section 4.1–4.2):

* **Early-stage constant-$(\tau, S_0)$ Volterra equation**: `IsEarlyStageVolterraSolution` and its
  equivalence `isEarlyStageVolterraSolution_singleCohort_iff` with `IsLinearRenewalSolution`.
* **Exponential cohort density and Dirac mass at $a = 0$**: `expCohortDensity`
  $i_0(a) = I_0 \kappa e^{-\kappa a}$, nonnegativity, half-line integrability, total mass $I_0$,
  mean $1/\kappa$, variance $1/\kappa^2$, standard deviation $1/\kappa$, interval integrals,
  $\kappa \to \infty$ limits, and weak convergence against bounded continuous test functions to
  `ENNReal.ofReal I₀ • Measure.dirac 0`.
* **Exponential-cohort load $f_\kappa$, uniform limits, and $\nu = 0$ counterexample**:
  `expCohortLoad`, `abs_expCohortLoad_le`, compact-interval uniform convergence on $[t_0, T]$ for
  arbitrary $\nu \in \mathbb{R}$, global uniform convergence on $[t_0, \infty)$ under $\nu > 0$ or
  uniform continuity of $\beta$ ($\nu \ge 0$), and the globally continuous $[0, 1]$-valued profile
  `narrowingTentInfectiousness` disproving uniform convergence on $[t_0, \infty)$ at $\nu = 0$.

## Main declarations

`IsEarlyStageVolterraSolution`, `isEarlyStageVolterraSolution_singleCohort_iff`,
`expCohortDensity`, `expCohortDensity_nonneg`, `integrableOn_expCohortDensity_Ici`,
`setIntegral_expCohortDensity_Ici`, `mean_expCohortDensity`, `variance_expCohortDensity`,
`stdDev_expCohortDensity`, `intervalIntegral_expCohortDensity`,
`tendsto_intervalIntegral_expCohortDensity_of_pos`,
`tendsto_intervalIntegral_expCohortDensity_zero`, `tendsto_integral_expCohortDensity_mul`,
`tendsto_integral_expCohortDensity_dirac`, `expCohortLoad`,
`expCohortLoad_eq_initialInfectiousLoad`, `abs_expCohortLoad_le`,
`tendstoUniformlyOn_expCohortLoad_Icc`, `tendsto_expCohortLoad`,
`tendstoUniformlyOn_expCohortLoad_Ici`, `tendsto_sSup_expCohortLoad_sub`,
`tendstoUniformlyOn_expCohortLoad_Ici_of_uniformContinuousOn`, `narrowingTentInfectiousness`,
`continuous_narrowingTentInfectiousness`, `continuousOn_narrowingTentInfectiousness`,
`isAdmissibleInfectiousness_narrowingTentInfectiousness`,
`not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu`, `not_tendsto_sSup_expCohortLoad_sub_zero_nu`,
`counterexample_lemma4_1_zero_nu`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`,
lines 558–662):
* Equation `\label{4.1}` (lines 560–564) and connection to `\label{4.5}`–`\label{4.6}`:
  `IsEarlyStageVolterraSolution`, `isEarlyStageVolterraSolution_singleCohort_iff`.
* Subsection 4.1 Dirac mass approximation (lines 565–594): `expCohortDensity`,
  `mean_expCohortDensity`, `variance_expCohortDensity`, `stdDev_expCohortDensity`,
  `intervalIntegral_expCohortDensity`, `tendsto_intervalIntegral_expCohortDensity_of_pos`,
  `tendsto_intervalIntegral_expCohortDensity_zero`, `tendsto_integral_expCohortDensity_dirac`.
* Subsection 4.2 load $f_\kappa$ and Lemma 4.1 (`\label{LE4.1}`, lines 603–662): `expCohortLoad`,
  `tendstoUniformlyOn_expCohortLoad_Icc`, `tendstoUniformlyOn_expCohortLoad_Ici`,
  `tendsto_sSup_expCohortLoad_sub`, `tendstoUniformlyOn_expCohortLoad_Ici_of_uniformContinuousOn`,
  `narrowingTentInfectiousness`, `not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu`,
  `not_tendsto_sSup_expCohortLoad_sub_zero_nu`, `counterexample_lemma4_1_zero_nu`.

## Formalization Notes

* **Subsection 4.2, Lemma 4.1 (`\label{LE4.1}`, `arXiv:2205.15634v2`, lines 614–661) — statement
  discrepancy on $[t_0, \infty)$ at $\nu = 0$**: Under Section 2's standing parameter domain
  (`\label{2.2}`, line 411: $\nu \ge 0$, $S_0 \ge 0$) and Assumption 2.1 (`\label{ASS2.1}`, lines
  424–430), Lemma 4.1 asserts global uniform convergence
  $\lim_{\kappa \to +\infty} \sup_{t \ge t_0} |f_\kappa(t) - I_0 e^{-\nu(t - t_0)} \beta(t - t_0)|
  = 0$ (line 620) whenever $\beta$ is continuous. Line 634 of the proof selects $t_1 > t_0$ with
  $I_0 e^{-\nu(t - t_0)} \sup_{a \ge 0} \beta(a) \le \varepsilon / 4$ for all $t \ge t_1$, which
  implicitly requires $\nu > 0$. At $\nu = 0$, the globally continuous $[0, 1]$-valued profile
  `narrowingTentInfectiousness` (vanishing at every integer $n$ and equal to $1$ on
  $[n + 1/(n + 2), n + 1/2]$) satisfies all standing assumptions and continuity of $\beta$, yet at
  $t = t_0 + \lceil \kappa \rceil$ yields $|f_\kappa(t) - I_0 \beta(t - t_0)| \ge
  |I_0|(e^{-1} - e^{-2}) > 0$ for all $\kappa \ge 4$ and $I_0 \ne 0$
  (`not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu`,
  `not_tendsto_sSup_expCohortLoad_sub_zero_nu`, `counterexample_lemma4_1_zero_nu`). Uniform
  convergence holds on every compact interval $[t_0, T]$ for all $\nu \in \mathbb{R}$
  (`tendstoUniformlyOn_expCohortLoad_Icc`); global uniform convergence on $[t_0, \infty)$ holds
  under $\nu > 0$ (`tendstoUniformlyOn_expCohortLoad_Ici`, `tendsto_sSup_expCohortLoad_sub`) or
  under uniform continuity of $\beta$ on $[0, \infty)$ with $\nu \ge 0$
  (`tendstoUniformlyOn_expCohortLoad_Ici_of_uniformContinuousOn`).
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Early-Stage Constant-$(\tau, S_0)$ Volterra Equation -/

section EarlyStage

/-- Early-stage constant-$(\tau, S_0)$ linear Volterra epidemic equation on $[t_0, \infty)$:
$N(t) = \tau S_0 (\Lambda(t) + \int_0^{t - t_0} \beta(a) e^{-\nu a} N(t - a)\,da)$ for all
$t \ge t_0$. -/
def IsEarlyStageVolterraSolution (t₀ τ S₀ ν : ℝ) (β Λ N : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, N t = τ * S₀ * (Λ t + ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a))

/-- Definitional expansion of `IsEarlyStageVolterraSolution`. -/
theorem isEarlyStageVolterraSolution_def (t₀ τ S₀ ν : ℝ) (β Λ N : ℝ → ℝ) :
    IsEarlyStageVolterraSolution t₀ τ S₀ ν β Λ N =
      (∀ t ≥ t₀,
        N t = τ * S₀ * (Λ t + ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a))) := by rfl

@[simp, grind =]
theorem isEarlyStageVolterraSolution_iff {t₀ τ S₀ ν : ℝ} {β Λ N : ℝ → ℝ} :
    IsEarlyStageVolterraSolution t₀ τ S₀ ν β Λ N ↔
      ∀ t ≥ t₀,
        N t = τ * S₀ * (Λ t + ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a)) := by rfl

/-- Equivalence between the early-stage constant-$(\tau, S_0)$ Volterra equation with single-cohort
load $\Lambda(t) = I_0 \Gamma(t - t_0)$ and the forward linear renewal equation driven by
`dailyReproduction τ S₀ ν β`. -/
theorem isEarlyStageVolterraSolution_singleCohort_iff {t₀ τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ} :
    IsEarlyStageVolterraSolution t₀ τ S₀ ν β (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N ↔
      IsLinearRenewalSolution t₀ I₀ (dailyReproduction τ S₀ ν β) N := by
  rw [isEarlyStageVolterraSolution_iff, isLinearRenewalSolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [mul_add, ← intervalIntegral.integral_const_mul, reproductionKernel_apply,
    dailyReproduction_apply]
  have hconv : (∫ a in 0..(t - t₀), (τ * S₀) * (β a * Real.exp (-ν * a) * N (t - a))) =
      ∫ a in 0..(t - t₀), dailyReproduction τ S₀ ν β a * N (t - a) :=
    intervalIntegral.integral_congr fun a _ ↦ by rw [dailyReproduction_apply]; ring
  rw [hconv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end EarlyStage

/-! ### 2. Exponential Cohort Density and Approximation of a Dirac Mass at $0$ -/

section ExpCohortDirac

/-- Exponential cohort age distribution $i_0(a) = I_0 \kappa e^{-\kappa a}$ approximating a single
cohort of size $I_0$ concentrated at age of infection $a = 0$. -/
def expCohortDensity (I₀ κ a : ℝ) : ℝ := I₀ * κ * Real.exp (-κ * a)

/-- Function-level definitional equation for `expCohortDensity`. -/
theorem expCohortDensity_def (I₀ κ : ℝ) :
    expCohortDensity I₀ κ = fun a ↦ I₀ * κ * Real.exp (-κ * a) := by rfl

@[simp, grind =]
theorem expCohortDensity_apply (I₀ κ a : ℝ) :
    expCohortDensity I₀ κ a = I₀ * κ * Real.exp (-κ * a) := by rfl

/-- Pointwise nonnegativity of `expCohortDensity I₀ κ a` when $I_0 \ge 0$ and $\kappa \ge 0$. -/
theorem expCohortDensity_nonneg {I₀ κ : ℝ} (hI₀ : 0 ≤ I₀) (hκ : 0 ≤ κ) (a : ℝ) :
    0 ≤ expCohortDensity I₀ κ a := by
  rw [expCohortDensity_apply]; positivity

private lemma integrableOn_expCohortDensity_Ici_from (I₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    IntegrableOn (expCohortDensity I₀ κ) (Set.Ici c) := by
  rw [expCohortDensity_def]
  exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) c).congr_set_ae
    Ioi_ae_eq_Ici.symm).const_mul (I₀ * κ)

/-- Half-line integrability of `expCohortDensity I₀ κ` on $[0, \infty)$ when $\kappa > 0$. -/
theorem integrableOn_expCohortDensity_Ici (I₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (expCohortDensity I₀ κ) (Set.Ici 0) :=
  integrableOn_expCohortDensity_Ici_from I₀ hκ 0

private lemma setIntegral_expCohortDensity_Ici_from (I₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ∫ a in Set.Ici c, expCohortDensity I₀ κ a = I₀ * Real.exp (-κ * c) := by
  rw [integral_Ici_eq_integral_Ioi]
  have heq : (fun a : ℝ ↦ expCohortDensity I₀ κ a) = fun a ↦ (I₀ * κ) * Real.exp (-κ * a) :=
    funext fun a ↦ by rw [expCohortDensity_apply]
  rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hκ) c]
  have hκ_ne : κ ≠ 0 := hκ.ne'
  field_simp [hκ_ne]

/-- Total mass identity $\int_0^\infty I_0 \kappa e^{-\kappa a}\,da = I_0$ for $\kappa > 0$. -/
theorem setIntegral_expCohortDensity_Ici (I₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∫ a in Set.Ici 0, expCohortDensity I₀ κ a = I₀ := by
  simpa using setIntegral_expCohortDensity_Ici_from I₀ hκ 0

private lemma tendsto_pow_mul_exp_neg_mul_atTop {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Tendsto (fun a : ℝ ↦ a ^ n * Real.exp (-κ * a)) atTop (𝓝 0) := by
  have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hκ)).const_mul (1 / κ ^ n)
  rw [mul_zero] at hmul
  refine hmul.congr fun a ↦ ?_
  have hκn : κ ^ n ≠ 0 := pow_ne_zero n hκ.ne'
  dsimp only [Function.comp_apply, id_eq]
  rw [mul_pow, neg_mul, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hκn, one_mul]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun κ : ℝ ↦ Real.exp (-κ * c)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).congr
    fun κ ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring

private lemma intervalIntegrable_abs_of_integrableOn_Ici {f : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hf : IntegrableOn f (Set.Ici 0)) : IntervalIntegrable (fun a ↦ |f a|) volume 0 η := by
  rw [intervalIntegrable_iff, uIoc_of_le hη]
  exact (hf.mono_set fun _ (hx : _ ∈ Set.Ioc 0 η) ↦ hx.1.le).abs

/-- Mean of the unit-mass exponential cohort density:
$\int_0^\infty a \kappa e^{-\kappa a}\,da = 1 / \kappa$ for $\kappa > 0$. -/
theorem mean_expCohortDensity {κ : ℝ} (hκ : 0 < κ) :
    ∫ a in Set.Ici 0, a * expCohortDensity 1 κ a = 1 / κ := by
  rw [integral_Ici_eq_integral_Ioi]
  let g : ℝ → ℝ := fun a ↦ (-a - 1 / κ) * Real.exp (-κ * a)
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hderiv : ∀ a ∈ Set.Ici (0 : ℝ), HasDerivAt g (a * expCohortDensity 1 κ a) a := fun a _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -κ * x) (-κ) a := by
      simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-κ)
    convert (((hasDerivAt_id' a).neg).sub_const (1 / κ)).mul hl.exp using 1
    rw [expCohortDensity_apply]; dsimp only [Pi.neg_apply]; field_simp [hκ_ne]; ring
  have hnonneg : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ a * expCohortDensity 1 κ a := fun a ha ↦
    mul_nonneg ha.out.le (expCohortDensity_nonneg zero_le_one hκ.le a)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hsum := ((tendsto_pow_mul_exp_neg_mul_atTop hκ 1).add
      ((tendsto_pow_mul_exp_neg_mul_atTop hκ 0).const_mul (1 / κ))).neg
    simp only [pow_one, pow_zero, one_mul, mul_zero, add_zero, neg_zero] at hsum
    exact hsum.congr fun a ↦ by dsimp [g]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  dsimp [g]; simp

/-- Variance of the unit-mass exponential cohort density:
$\int_0^\infty (a - 1 / \kappa)^2 \kappa e^{-\kappa a}\,da = 1 / \kappa^2$ for $\kappa > 0$. -/
theorem variance_expCohortDensity {κ : ℝ} (hκ : 0 < κ) :
    ∫ a in Set.Ici 0, (a - 1 / κ) ^ 2 * expCohortDensity 1 κ a = 1 / κ ^ 2 := by
  rw [integral_Ici_eq_integral_Ioi]
  let g : ℝ → ℝ := fun a ↦ (-a ^ 2 - 1 / κ ^ 2) * Real.exp (-κ * a)
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((a - 1 / κ) ^ 2 * expCohortDensity 1 κ a) a := fun a _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -κ * x) (-κ) a := by
      simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-κ)
    convert (((hasDerivAt_pow 2 a).neg).sub_const (1 / κ ^ 2)).mul hl.exp using 1
    rw [expCohortDensity_apply]; dsimp only [Pi.neg_apply]; field_simp [hκ_ne]; ring
  have hnonneg : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ (a - 1 / κ) ^ 2 * expCohortDensity 1 κ a :=
    fun a _ ↦ mul_nonneg (sq_nonneg _) (expCohortDensity_nonneg zero_le_one hκ.le a)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hsum := ((tendsto_pow_mul_exp_neg_mul_atTop hκ 2).add
      ((tendsto_pow_mul_exp_neg_mul_atTop hκ 0).const_mul (1 / κ ^ 2))).neg
    simp only [pow_zero, one_mul, mul_zero, add_zero, neg_zero] at hsum
    exact hsum.congr fun a ↦ by dsimp [g]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  dsimp [g]; simp

/-- Standard deviation of the unit-mass exponential cohort density:
$\sqrt{\int_0^\infty (a - 1 / \kappa)^2 \kappa e^{-\kappa a}\,da} = 1 / \kappa$ for $\kappa > 0$. -/
theorem stdDev_expCohortDensity {κ : ℝ} (hκ : 0 < κ) :
    Real.sqrt (∫ a in Set.Ici 0, (a - 1 / κ) ^ 2 * expCohortDensity 1 κ a) = 1 / κ := by
  rw [variance_expCohortDensity hκ, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hκ.le]

/-- Closed-form interval integral of `expCohortDensity`:
$\int_{a_1}^{a_2} I_0 \kappa e^{-\kappa a}\,da = I_0 (e^{-\kappa a_1} - e^{-\kappa a_2})$. -/
theorem intervalIntegral_expCohortDensity (I₀ κ a₁ a₂ : ℝ) :
    ∫ a in a₁..a₂, expCohortDensity I₀ κ a =
      I₀ * (Real.exp (-κ * a₁) - Real.exp (-κ * a₂)) := by
  have hderiv : ∀ a ∈ uIcc a₁ a₂,
      HasDerivAt (fun x : ℝ ↦ -I₀ * Real.exp (-κ * x)) (expCohortDensity I₀ κ a) a := fun a _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -κ * x) (-κ) a := by
      simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-κ)
    convert hl.exp.const_mul (-I₀) using 1
    rw [expCohortDensity_apply]; ring
  have hint : IntervalIntegrable (expCohortDensity I₀ κ) volume a₁ a₂ :=
    Continuous.intervalIntegrable (by rw [expCohortDensity_def]; fun_prop) a₁ a₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Away from age $0$ ($0 < a_1 < a_2$), the cohort mass on $[a_1, a_2]$ vanishes as
$\kappa \to \infty$. -/
theorem tendsto_intervalIntegral_expCohortDensity_of_pos (I₀ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : a₁ < a₂) :
    Tendsto (fun κ ↦ ∫ a in a₁..a₂, expCohortDensity I₀ κ a) atTop (𝓝 0) := by
  have heq : (fun κ ↦ ∫ a in a₁..a₂, expCohortDensity I₀ κ a) =
      fun κ ↦ I₀ * (Real.exp (-κ * a₁) - Real.exp (-κ * a₂)) :=
    funext fun κ ↦ intervalIntegral_expCohortDensity I₀ κ a₁ a₂
  rw [heq]
  simpa using ((tendsto_exp_neg_mul_atTop ha₁).sub
    (tendsto_exp_neg_mul_atTop (ha₁.trans ha₂))).const_mul I₀

/-- Including age $0$ ($0 < a_2$), the cohort mass on $[0, a_2]$ converges to $I_0$ as
$\kappa \to \infty$. -/
theorem tendsto_intervalIntegral_expCohortDensity_zero (I₀ : ℝ) {a₂ : ℝ} (ha₂ : 0 < a₂) :
    Tendsto (fun κ ↦ ∫ a in 0..a₂, expCohortDensity I₀ κ a) atTop (𝓝 I₀) := by
  have heq : (fun κ ↦ ∫ a in 0..a₂, expCohortDensity I₀ κ a) =
      fun κ ↦ I₀ * (1 - Real.exp (-κ * a₂)) :=
    funext fun κ ↦ by rw [intervalIntegral_expCohortDensity, mul_zero, Real.exp_zero]
  rw [heq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_neg_mul_atTop ha₂)).const_mul I₀

private lemma integrableOn_bounded_mul_expCohortDensity (I₀ : ℝ) {φ : ℝ → ℝ} {κ M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ici 0)))
    (hφ_bdd : ∀ a ≥ 0, |φ a| ≤ M) (hκ : 0 < κ) :
    IntegrableOn (fun a ↦ φ a * expCohortDensity I₀ κ a) (Set.Ici 0) := by
  have hexp := (integrableOn_expCohortDensity_Ici |I₀| hκ).const_mul (max M 0)
  refine hexp.mono' (hφ_meas.mul (integrableOn_expCohortDensity_Ici I₀ hκ).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
  rw [Real.norm_eq_abs, abs_mul, expCohortDensity_apply, expCohortDensity_apply, abs_mul, abs_mul,
    abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((hφ_bdd a ha).trans (le_max_left M 0))
    (mul_nonneg (mul_nonneg (abs_nonneg _) hκ.le) (Real.exp_nonneg _))

/-- Test-function limit of `expCohortDensity`: for any bounded continuous $\varphi$ on $[0, \infty)$
and any $I_0 \in \mathbb{R}$, $\int_0^\infty \varphi(a)\,i_{0,\kappa}(a)\,da \to I_0 \varphi(0)$ as
$\kappa \to \infty$. -/
theorem tendsto_integral_expCohortDensity_mul (I₀ : ℝ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_bdd : Bornology.IsBounded (φ '' Set.Ici 0)) :
    Tendsto (fun κ ↦ ∫ a in Set.Ici 0, φ a * expCohortDensity I₀ κ a) atTop (𝓝 (I₀ * φ 0)) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hφ_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hφ_le : ∀ a ≥ 0, |φ a| ≤ M := fun a ha ↦
    (Real.norm_eq_abs (φ a) ▸ hM₀ (φ a) ⟨a, ha, rfl⟩).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := |I₀| + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp
    (hφ_cont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)) (ε / (2 * C)) (by positivity)
  let η : ℝ := δ₀ / 2
  have hη_pos : 0 < η := half_pos hδ₀_pos
  have htail_lim : Tendsto (fun κ : ℝ ↦ (2 * M * |I₀|) * Real.exp (-κ * η)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hη_pos).const_mul (2 * M * |I₀|)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  refine ⟨max K₁ 1, fun κ hκ_ge ↦ ?_⟩
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one ((le_max_right K₁ 1).trans hκ_ge)
  have hint_φ := integrableOn_bounded_mul_expCohortDensity I₀
    (hφ_cont.aestronglyMeasurable measurableSet_Ici) hφ_le hκ
  have hint_c := (integrableOn_expCohortDensity_Ici I₀ hκ).const_mul (φ 0)
  have hc_eq : (∫ a in Set.Ici 0, φ 0 * expCohortDensity I₀ κ a) = I₀ * φ 0 := by
    rw [MeasureTheory.integral_const_mul, setIntegral_expCohortDensity_Ici I₀ hκ, mul_comm]
  rw [Real.dist_eq, ← hc_eq, ← MeasureTheory.integral_sub hint_φ hint_c]
  have hsub_int : IntegrableOn (fun a ↦ (φ a - φ 0) * expCohortDensity I₀ κ a) (Set.Ici 0) :=
    (hint_φ.sub hint_c).congr_fun (fun a _ ↦ (sub_mul (φ a) (φ 0) _).symm) measurableSet_Ici
  have hrew : (∫ a in Set.Ici 0,
      (φ a * expCohortDensity I₀ κ a - φ 0 * expCohortDensity I₀ κ a)) =
      ∫ a in Set.Ici 0, (φ a - φ 0) * expCohortDensity I₀ κ a :=
    setIntegral_congr_fun measurableSet_Ici fun a _ ↦ (sub_mul _ _ _).symm
  rw [hrew, setIntegral_Ici_eq_intervalIntegral_add_Ici hη_pos.le hsub_int]
  have hnear : |∫ a in 0..η, (φ a - φ 0) * expCohortDensity I₀ κ a| ≤ ε / 2 := by
    have hdom_i : IntervalIntegrable
        (fun a ↦ (ε / (2 * C)) * expCohortDensity |I₀| κ a) volume 0 η :=
      Continuous.intervalIntegrable (by rw [expCohortDensity_def]; fun_prop) 0 η
    have hlhs_i := intervalIntegrable_abs_of_integrableOn_Ici hη_pos.le hsub_int
    have hn : |∫ a in 0..η, (φ a - φ 0) * expCohortDensity I₀ κ a| ≤
        ∫ a in 0..η, |(φ a - φ 0) * expCohortDensity I₀ κ a| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun a ↦ (φ a - φ 0) * expCohortDensity I₀ κ a) hη_pos.le
    have hmono := intervalIntegral.integral_mono_on hη_pos.le hlhs_i hdom_i fun a ha ↦ by
      have ha_lt : dist a 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ha.1]; dsimp [η] at ha; linarith [ha.2]
      have hlt := hδ₀ (mem_Ici.mpr ha.1) ha_lt
      rw [Real.dist_eq] at hlt
      rw [abs_mul, expCohortDensity_apply, expCohortDensity_apply, abs_mul, abs_mul,
        abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hlt.le
        (mul_nonneg (mul_nonneg (abs_nonneg _) hκ.le) (Real.exp_nonneg _))
    rw [intervalIntegral.integral_const_mul, intervalIntegral_expCohortDensity, mul_zero,
      Real.exp_zero] at hmono
    refine hn.trans (hmono.trans ?_)
    have hexp_le : |I₀| * (1 - Real.exp (-κ * η)) ≤ C :=
      (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self 1 (Real.exp_pos _).le)).trans
        (by dsimp [C]; linarith)
    calc ε / (2 * C) * (|I₀| * (1 - Real.exp (-κ * η)))
        ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have hfar : |∫ a in Set.Ici η, (φ a - φ 0) * expCohortDensity I₀ κ a| < ε / 2 := by
    have hdom_f := (integrableOn_expCohortDensity_Ici_from |I₀| hκ η).const_mul (2 * M)
    have hn : |∫ a in Set.Ici η, (φ a - φ 0) * expCohortDensity I₀ κ a| ≤
        ∫ a in Set.Ici η, ‖(φ a - φ 0) * expCohortDensity I₀ κ a‖ := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ici η)) (fun a ↦ (φ a - φ 0) * expCohortDensity I₀ κ a)
    have hmono := setIntegral_mono_on (hsub_int.mono_set (Ici_subset_Ici.mpr hη_pos.le)).norm
      hdom_f measurableSet_Ici fun a ha ↦ by
        have ha0 : 0 ≤ a := hη_pos.le.trans (mem_Ici.mp ha)
        have hφ_diff : |φ a - φ 0| ≤ 2 * M :=
          (abs_sub (φ a) (φ 0)).trans (by linarith [hφ_le a ha0, hφ_le 0 le_rfl])
        rw [Real.norm_eq_abs, abs_mul, expCohortDensity_apply, expCohortDensity_apply, abs_mul,
          abs_mul, abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hφ_diff
          (mul_nonneg (mul_nonneg (abs_nonneg _) hκ.le) (Real.exp_nonneg _))
    rw [MeasureTheory.integral_const_mul, setIntegral_expCohortDensity_Ici_from |I₀| hκ η,
      ← mul_assoc] at hmono
    have hk1 := hK₁ κ ((le_max_left K₁ 1).trans hκ_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hM_nn) (abs_nonneg _)) (Real.exp_nonneg _))] at hk1
    exact lt_of_le_of_lt (hn.trans hmono) hk1
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- Weak convergence of `expCohortDensity I₀ κ` ($I_0 \ge 0$) against bounded continuous test
functions on $[0, \infty)$ to the scaled Dirac measure `ENNReal.ofReal I₀ • Measure.dirac 0`. -/
theorem tendsto_integral_expCohortDensity_dirac {I₀ : ℝ} (hI₀ : 0 ≤ I₀) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_bdd : Bornology.IsBounded (φ '' Set.Ici 0)) :
    Tendsto (fun κ ↦ ∫ a in Set.Ici 0, φ a * expCohortDensity I₀ κ a) atTop
      (𝓝 (∫ a, φ a ∂(ENNReal.ofReal I₀ • Measure.dirac 0))) := by
  rw [MeasureTheory.integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hI₀, smul_eq_mul]
  exact tendsto_integral_expCohortDensity_mul I₀ hφ_cont hφ_bdd

end ExpCohortDirac

/-! ### 3. Exponential-Cohort Load $f_\kappa$, Uniform Limits, and $\nu = 0$ Counterexample -/

section ExpCohortLoad

/-- Initial infectious load $f_\kappa(t) = I_0 e^{-\nu(t - t_0)} \int_0^\infty \beta(a + (t - t_0))
\kappa e^{-\kappa a}\,da$ generated by `expCohortDensity I₀ κ`. -/
def expCohortLoad (t₀ ν I₀ : ℝ) (β : ℝ → ℝ) (κ t : ℝ) : ℝ :=
  I₀ * Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, β (a + (t - t₀)) * (κ * Real.exp (-κ * a))

/-- Function-level definitional equation for `expCohortLoad`. -/
theorem expCohortLoad_def (t₀ ν I₀ : ℝ) (β : ℝ → ℝ) :
    expCohortLoad t₀ ν I₀ β = fun κ t ↦
      I₀ * Real.exp (-ν * (t - t₀)) *
        ∫ a in Set.Ici 0, β (a + (t - t₀)) * (κ * Real.exp (-κ * a)) := by rfl

@[simp, grind =]
theorem expCohortLoad_apply (t₀ ν I₀ : ℝ) (β : ℝ → ℝ) (κ t : ℝ) :
    expCohortLoad t₀ ν I₀ β κ t =
      I₀ * Real.exp (-ν * (t - t₀)) *
        ∫ a in Set.Ici 0, β (a + (t - t₀)) * (κ * Real.exp (-κ * a)) := by rfl

/-- Exact bridge identifying `expCohortLoad t₀ ν I₀ β κ` with `initialInfectiousLoad` evaluated on
`expCohortDensity I₀ κ`. -/
theorem expCohortLoad_eq_initialInfectiousLoad (t₀ ν I₀ : ℝ) (β : ℝ → ℝ) (κ t : ℝ) :
    expCohortLoad t₀ ν I₀ β κ t = initialInfectiousLoad t₀ ν β (expCohortDensity I₀ κ) t := by
  rw [initialInfectiousLoad_eq_integral_Ici_zero, expCohortLoad_apply]
  have heq : (fun a : ℝ ↦ β (a + (t - t₀)) * expCohortDensity I₀ κ a) =
      fun a ↦ I₀ * (β (a + (t - t₀)) * (κ * Real.exp (-κ * a))) :=
    funext fun a ↦ by rw [expCohortDensity_apply]; ring
  rw [heq, MeasureTheory.integral_const_mul]; ring

/-- Uniform magnitude bound $|f_\kappa(t)| \le |I_0|$ for $\nu \ge 0$, admissible $\beta$,
$\kappa > 0$, and $t \ge t_0$. -/
theorem abs_expCohortLoad_le {t₀ ν I₀ κ t : ℝ} {β : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β) (hκ : 0 < κ) (ht : t ≥ t₀) :
    |expCohortLoad t₀ ν I₀ β κ t| ≤ |I₀| := by
  have hint_nn : 0 ≤ ∫ a in Set.Ici 0, β (a + (t - t₀)) * (κ * Real.exp (-κ * a)) :=
    setIntegral_nonneg measurableSet_Ici fun a ha ↦ mul_nonneg
      (hβ.nonneg (add_nonneg (mem_Ici.mp ha) (sub_nonneg.mpr ht)))
      (mul_nonneg hκ.le (Real.exp_nonneg _))
  have hexp_abs : |expCohortLoad t₀ ν I₀ β κ t| =
      initialInfectiousLoad t₀ ν β (expCohortDensity |I₀| κ) t := by
    rw [expCohortLoad_apply, ← expCohortLoad_eq_initialInfectiousLoad, expCohortLoad_apply,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hint_nn]
  rw [hexp_abs]
  have hle := initialInfectiousLoad_le (ν := ν) hβ (integrableOn_expCohortDensity_Ici |I₀| hκ) ht
  have habs : (∫ a in Set.Ici 0, |expCohortDensity |I₀| κ a|) = |I₀| := by
    rw [setIntegral_congr_fun measurableSet_Ici fun a _ ↦
      abs_of_nonneg (expCohortDensity_nonneg (abs_nonneg _) hκ.le a),
      setIntegral_expCohortDensity_Ici |I₀| hκ]
  rw [habs] at hle
  have hexp_le1 : Real.exp (-ν * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr ht))
  exact hle.trans (mul_le_of_le_one_left (abs_nonneg _) hexp_le1)

private lemma integrableOn_shifted_beta_mul_exp {β : ℝ → ℝ} (hβ : IsAdmissibleInfectiousness β)
    {s κ : ℝ} (hs : 0 ≤ s) (hκ : 0 < κ) :
    IntegrableOn (fun a ↦ β (a + s) * (κ * Real.exp (-κ * a))) (Set.Ici 0) := by
  have hmeas_ind := hβ.measurable_indicator.comp (measurable_id.add_const s)
  have hexp : IntegrableOn (fun a : ℝ ↦ κ * Real.exp (-κ * a)) (Set.Ici 0) := by
    simpa [expCohortDensity_def] using integrableOn_expCohortDensity_Ici 1 hκ
  have hmeas : AEStronglyMeasurable (fun a ↦ β (a + s) * (κ * Real.exp (-κ * a)))
      (volume.restrict (Set.Ici 0)) := by
    refine (hmeas_ind.aestronglyMeasurable.mul hexp.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    have has : a + s ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici] at ha ⊢; linarith
    simp [has]
  refine hexp.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
  have has : 0 ≤ a + s := by dsimp [Set.Ici] at ha; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ.nonneg has),
    abs_of_pos (mul_pos hκ (Real.exp_pos _))]
  exact mul_le_of_le_one_left (mul_nonneg hκ.le (Real.exp_nonneg _)) (hβ.le_one has)

private lemma abs_expCohortLoad_sub_le {t₀ ν I₀ κ η δ t : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (ht : t ≥ t₀) (hκ : 0 < κ) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hmod : ∀ a ∈ Set.Icc 0 η, |β (a + (t - t₀)) - β (t - t₀)| ≤ δ) :
    |expCohortLoad t₀ ν I₀ β κ t - I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)| ≤
      |I₀| * Real.exp (-ν * (t - t₀)) * (δ + Real.exp (-κ * η)) := by
  have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have hint1 := integrableOn_shifted_beta_mul_exp hβ hs hκ
  have hexp1 : IntegrableOn (fun a : ℝ ↦ κ * Real.exp (-κ * a)) (Set.Ici 0) := by
    simpa [expCohortDensity_def] using integrableOn_expCohortDensity_Ici 1 hκ
  have hint2 := hexp1.const_mul (β (t - t₀))
  have hunit : ∫ a in Set.Ici 0, κ * Real.exp (-κ * a) = 1 := by
    simpa [expCohortDensity_def] using setIntegral_expCohortDensity_Ici 1 hκ
  have hdiff_eq : expCohortLoad t₀ ν I₀ β κ t - I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀) =
      I₀ * Real.exp (-ν * (t - t₀)) *
        ∫ a in Set.Ici 0, (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a)) := by
    rw [expCohortLoad_apply]
    have hconst : β (t - t₀) = ∫ a in Set.Ici 0, β (t - t₀) * (κ * Real.exp (-κ * a)) := by
      rw [MeasureTheory.integral_const_mul, hunit, mul_one]
    conv_lhs => rw [hconst]
    rw [← mul_sub, ← MeasureTheory.integral_sub hint1 hint2]; congr 1
    exact setIntegral_congr_fun measurableSet_Ici fun a _ ↦ (sub_mul _ _ _).symm
  have hsub_int : IntegrableOn
      (fun a ↦ (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))) (Set.Ici 0) :=
    (hint1.sub hint2).congr_fun (fun a _ ↦ (sub_mul _ _ _).symm) measurableSet_Ici
  rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    setIntegral_Ici_eq_intervalIntegral_add_Ici hη.le hsub_int]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
  · have hn : |∫ a in 0..η, (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))| ≤
        ∫ a in 0..η, |(β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun a ↦ (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))) hη.le
    have hdom_i : IntervalIntegrable (fun a ↦ δ * expCohortDensity 1 κ a) volume 0 η :=
      Continuous.intervalIntegrable (by rw [expCohortDensity_def]; fun_prop) 0 η
    have hlhs_i := intervalIntegrable_abs_of_integrableOn_Ici hη.le hsub_int
    have hmono := intervalIntegral.integral_mono_on hη.le hlhs_i hdom_i fun a ha ↦ by
      rw [abs_mul, abs_of_pos (mul_pos hκ (Real.exp_pos _)), expCohortDensity_apply, one_mul]
      exact mul_le_mul_of_nonneg_right (hmod a ha) (mul_nonneg hκ.le (Real.exp_nonneg _))
    rw [intervalIntegral.integral_const_mul, intervalIntegral_expCohortDensity, one_mul, mul_zero,
      Real.exp_zero] at hmono
    exact hn.trans (hmono.trans (mul_le_of_le_one_right hδ (sub_le_self 1 (Real.exp_pos _).le)))
  · have hn : |∫ a in Set.Ici η, (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))| ≤
        ∫ a in Set.Ici η, ‖(β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a))‖ := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ici η))
        (fun a ↦ (β (a + (t - t₀)) - β (t - t₀)) * (κ * Real.exp (-κ * a)))
    have hmono := setIntegral_mono_on (hsub_int.mono_set (Ici_subset_Ici.mpr hη.le)).norm
      (integrableOn_expCohortDensity_Ici_from 1 hκ η) measurableSet_Ici fun a ha ↦ by
        have has : 0 ≤ a + (t - t₀) := by linarith [mem_Ici.mp ha, hs, hη.le]
        have hβ1 : |β (a + (t - t₀)) - β (t - t₀)| ≤ 1 := abs_le.mpr
          ⟨by linarith [hβ.nonneg has, hβ.le_one hs], by linarith [hβ.le_one has, hβ.nonneg hs]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hκ (Real.exp_pos _)),
          expCohortDensity_apply, one_mul]
        exact mul_le_of_le_one_left (mul_nonneg hκ.le (Real.exp_nonneg _)) hβ1
    rw [setIntegral_expCohortDensity_Ici_from 1 hκ η, one_mul] at hmono
    exact hn.trans hmono

private lemma tendstoUniformlyOn_expCohortLoad_of_modulus {t₀ ν I₀ : ℝ} {S : Set ℝ} {β : ℝ → ℝ}
    (hS : S ⊆ Set.Ici t₀) (hβ : IsAdmissibleInfectiousness β)
    {C : ℝ} (hC_pos : 0 < C) (hC_le : ∀ t ∈ S, |I₀| * Real.exp (-ν * (t - t₀)) ≤ C)
    (hmod_ex : ∀ δ > 0, ∃ η > 0, ∀ t ∈ S, ∀ a ∈ Set.Icc 0 η,
      |β (a + (t - t₀)) - β (t - t₀)| ≤ δ) :
    TendstoUniformlyOn (expCohortLoad t₀ ν I₀ β)
      (fun t ↦ I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hmod⟩ := hmod_ex (ε / (2 * C)) (by positivity)
  have htail : Tendsto (fun κ : ℝ ↦ C * Real.exp (-κ * η)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hη_pos).const_mul C
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]
  refine ⟨max K₁ 1, fun κ hκ_ge t ht ↦ ?_⟩
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one ((le_max_right K₁ 1).trans hκ_ge)
  have hbd := abs_expCohortLoad_sub_le (ν := ν) (I₀ := I₀) hβ (hS ht) hκ hη_pos
    (by positivity) (hmod t ht)
  have hk1 := hK₁ κ ((le_max_left K₁ 1).trans hκ_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le (Real.exp_nonneg _))] at hk1
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt hbd ?_
  calc |I₀| * Real.exp (-ν * (t - t₀)) * (ε / (2 * C) + Real.exp (-κ * η))
      ≤ C * (ε / (2 * C) + Real.exp (-κ * η)) :=
        mul_le_mul_of_nonneg_right (hC_le t ht) (by positivity)
    _ = ε / 2 + C * Real.exp (-κ * η) := by rw [mul_add]; congr 1; field_simp [hC_pos.ne']
    _ < ε := by linarith

/-- Compact-interval uniform convergence of `expCohortLoad`: for arbitrary $t_0, T, \nu, I_0 \in
\mathbb{R}$ (with no positivity assumption on $\nu$) and any continuous admissible profile $\beta$
on $[0, \infty)$, $f_\kappa(t) \to I_0 e^{-\nu(t - t_0)} \beta(t - t_0)$ uniformly on $[t_0, T]$ as
$\kappa \to \infty$. -/
theorem tendstoUniformlyOn_expCohortLoad_Icc (t₀ T ν I₀ : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    TendstoUniformlyOn (expCohortLoad t₀ ν I₀ β)
      (fun t ↦ I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)) atTop (Set.Icc t₀ T) := by
  have hcont_exp : ContinuousOn (fun t ↦ |I₀| * Real.exp (-ν * (t - t₀))) (Set.Icc t₀ T) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_exp
  let C : ℝ := max B₀ 0 + 1
  have huc : UniformContinuousOn β (Set.Icc 0 (max (T - t₀) 0 + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hβ_cont.mono Icc_subset_Ici_self)
  refine tendstoUniformlyOn_expCohortLoad_of_modulus Icc_subset_Ici_self hβ
    (show 0 < C by positivity) (fun t ht ↦ ?_) (fun δ hδ ↦ ?_)
  · have h := hB₀ t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))] at h
    exact h.trans ((le_max_left B₀ 0).trans (by dsimp [C]; linarith))
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
    refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀_pos) zero_lt_one, fun t ht a ha ↦ ?_⟩
    have ha_le1 : a ≤ 1 := ha.2.trans (min_le_right _ _)
    have hs_le : t - t₀ ≤ max (T - t₀) 0 := (sub_le_sub_right ht.2 t₀).trans (le_max_left _ _)
    have hd_lt : dist (a + (t - t₀)) (t - t₀) < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_right, abs_of_nonneg ha.1]
      exact lt_of_le_of_lt (ha.2.trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
    have hlt := hδ₀ (a + (t - t₀)) ⟨by linarith [ha.1, ht.1], by linarith⟩
      (t - t₀) ⟨sub_nonneg.mpr ht.1, by linarith⟩ hd_lt
    rw [Real.dist_eq] at hlt
    exact hlt.le

/-- Pointwise convergence of `expCohortLoad` at any $t \ge t_0$ for arbitrary $\nu, I_0 \in
\mathbb{R}$ and continuous admissible $\beta$. -/
theorem tendsto_expCohortLoad (ν I₀ : ℝ) {t₀ t : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0)) (ht : t ≥ t₀) :
    Tendsto (fun κ ↦ expCohortLoad t₀ ν I₀ β κ t) atTop
      (𝓝 (I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀))) :=
  (tendstoUniformlyOn_expCohortLoad_Icc t₀ t ν I₀ hβ hβ_cont).tendsto_at ⟨ht, le_rfl⟩

/-- Global uniform convergence of `expCohortLoad` on $[t_0, \infty)$ under positive removal rate
$\nu > 0$ and continuous admissible $\beta$. -/
theorem tendstoUniformlyOn_expCohortLoad_Ici (t₀ I₀ : ℝ) {ν : ℝ} {β : ℝ → ℝ}
    (hν : 0 < ν) (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    TendstoUniformlyOn (expCohortLoad t₀ ν I₀ β)
      (fun t ↦ I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)) atTop (Set.Ici t₀) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdamp : Tendsto (fun s : ℝ ↦ (|I₀| + 1) * Real.exp (-s * ν)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hν).const_mul (|I₀| + 1)
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp hdamp) (ε / 3) (by positivity)
  let T : ℝ := t₀ + max S₁ 0
  have hIcc := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_expCohortLoad_Icc t₀ T ν I₀ hβ hβ_cont) ε hε
  filter_upwards [hIcc, Ici_mem_atTop (1 : ℝ)] with κ hκ_Icc hκ_ge1 t ht
  rcases le_or_gt t T with ht_le | ht_gt
  · exact hκ_Icc t ⟨ht, ht_le⟩
  · have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
    have hmod : ∀ a ∈ Set.Icc (0 : ℝ) 1, |β (a + (t - t₀)) - β (t - t₀)| ≤ 1 := fun a ha ↦ by
      have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
      have has : 0 ≤ a + (t - t₀) := add_nonneg ha.1 hs
      exact abs_le.mpr ⟨by linarith [hβ.nonneg has, hβ.le_one hs],
        by linarith [hβ.le_one has, hβ.nonneg hs]⟩
    have hbd := abs_expCohortLoad_sub_le (ν := ν) (I₀ := I₀) hβ ht hκ zero_lt_one zero_le_one hmod
    have hs_ge : S₁ ≤ t - t₀ := by dsimp [T] at ht_gt; linarith [le_max_left S₁ 0]
    have hS₁_lt := hS₁ (t - t₀) hs_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
      show -(t - t₀) * ν = -ν * (t - t₀) by ring] at hS₁_lt
    have hexp_le1 : Real.exp (-κ * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt hbd ?_
    calc |I₀| * Real.exp (-ν * (t - t₀)) * (1 + Real.exp (-κ * 1))
        ≤ (|I₀| + 1) * Real.exp (-ν * (t - t₀)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
            (by linarith) (by positivity) (by positivity)
      _ < (ε / 3) * 2 := mul_lt_mul_of_pos_right hS₁_lt zero_lt_two
      _ < ε := by linarith

/-- Explicit supremum-norm limit on $[t_0, \infty)$ under $\nu > 0$:
$\lim_{\kappa \to \infty} \sup_{t \ge t_0} |f_\kappa(t) - I_0 e^{-\nu(t - t_0)} \beta(t - t_0)|
= 0$. -/
theorem tendsto_sSup_expCohortLoad_sub (t₀ I₀ : ℝ) {ν : ℝ} {β : ℝ → ℝ}
    (hν : 0 < ν) (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    Tendsto
      (fun κ ↦ sSup
        ((fun t ↦ |expCohortLoad t₀ ν I₀ β κ t - I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)|) ''
          Set.Ici t₀))
      atTop (𝓝 0) := by
  have huni := tendstoUniformlyOn_expCohortLoad_Ici t₀ I₀ hν hβ hβ_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)] with κ hκ
  let d : ℝ → ℝ :=
    fun t ↦ |expCohortLoad t₀ ν I₀ β κ t - I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)|
  have hbdd : BddAbove (d '' Set.Ici t₀) := ⟨ε / 2, by
    rintro _ ⟨t, ht, rfl⟩
    have hlt := hκ t ht; rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le⟩
  have h0_le : 0 ≤ sSup (d '' Set.Ici t₀) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨t₀, le_rfl, rfl⟩)
  have hsup_le : sSup (d '' Set.Ici t₀) ≤ ε / 2 := csSup_le ⟨d t₀, t₀, le_rfl, rfl⟩ (by
    rintro _ ⟨t, ht, rfl⟩
    have hlt := hκ t ht; rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]; linarith

/-- Global uniform convergence of `expCohortLoad` on $[t_0, \infty)$ for all $\nu \ge 0$ when
$\beta$ is uniformly continuous on $[0, \infty)$. -/
theorem tendstoUniformlyOn_expCohortLoad_Ici_of_uniformContinuousOn (t₀ I₀ : ℝ) {ν : ℝ} {β : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hβ_uc : UniformContinuousOn β (Set.Ici 0)) :
    TendstoUniformlyOn (expCohortLoad t₀ ν I₀ β)
      (fun t ↦ I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀)) atTop (Set.Ici t₀) := by
  refine tendstoUniformlyOn_expCohortLoad_of_modulus Subset.rfl hβ
    (show 0 < |I₀| + 1 by positivity) (fun t ht ↦ ?_) (fun δ hδ ↦ ?_)
  · have hexp_le1 : Real.exp (-ν * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr ht))
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le1).trans (by linarith)
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hβ_uc δ hδ
    refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun t ht a ha ↦ ?_⟩
    have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hd_lt : dist (a + (t - t₀)) (t - t₀) < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_right, abs_of_nonneg ha.1]
      exact lt_of_le_of_lt ha.2 (half_lt_self hδ₀_pos)
    have hlt := hδ₀ (a + (t - t₀)) (add_nonneg ha.1 hs) (t - t₀) hs hd_lt
    rw [Real.dist_eq] at hlt
    exact hlt.le

/-- Globally continuous $[0, 1]$-valued infectiousness profile with narrowing tents on $[n, n + 1]$:
vanishes on $(-\infty, 0]$ and at every integer $n \in \mathbb{N}$, and equals $1$ on
$[n + 1 / (n + 2), n + 1 / 2]$. -/
def narrowingTentInfectiousness (a : ℝ) : ℝ :=
  if a < 0 then 0 else
    let n : ℕ := ⌊a⌋₊
    min 1 (min (((n : ℝ) + 2) * (a - n)) (2 * (1 - (a - n))))

/-- Function-level definitional equation for `narrowingTentInfectiousness`. -/
theorem narrowingTentInfectiousness_def :
    narrowingTentInfectiousness = fun a ↦ if a < 0 then 0 else
      let n : ℕ := ⌊a⌋₊
      min 1 (min (((n : ℝ) + 2) * (a - n)) (2 * (1 - (a - n)))) := by rfl

@[simp, grind =]
theorem narrowingTentInfectiousness_apply (a : ℝ) :
    narrowingTentInfectiousness a = if a < 0 then 0 else
      let n : ℕ := ⌊a⌋₊
      min 1 (min (((n : ℝ) + 2) * (a - n)) (2 * (1 - (a - n)))) := by rfl

private def tentPiece (n : ℕ) (a : ℝ) : ℝ :=
  max 0 (min 1 (min (((n : ℝ) + 2) * (a - n)) (2 * (1 - (a - n)))))

private lemma continuous_tentPiece (n : ℕ) : Continuous (tentPiece n) := by
  unfold tentPiece; fun_prop

private lemma tentPiece_eq_zero_of_le (n : ℕ) {a : ℝ} (ha : a ≤ n) : tentPiece n a = 0 := by
  unfold tentPiece
  have hle : ((n : ℝ) + 2) * (a - n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ha)
  exact max_eq_left ((min_le_right 1 _).trans ((min_le_left _ _).trans hle))

private lemma tentPiece_eq_zero_of_ge (n : ℕ) {a : ℝ} (ha : (n : ℝ) + 1 ≤ a) :
    tentPiece n a = 0 := by
  unfold tentPiece
  exact max_eq_left ((min_le_right 1 _).trans ((min_le_right _ _).trans (by linarith)))

private lemma narrowingTentInfectiousness_nat (n : ℕ) :
    narrowingTentInfectiousness (n : ℝ) = 0 := by
  rw [narrowingTentInfectiousness_apply]; split_ifs with h <;> simp

private lemma narrowingTentInfectiousness_eq_tentPiece_on_Icc (n : ℕ) {a : ℝ}
    (ha : a ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    narrowingTentInfectiousness a = tentPiece n a := by
  rcases eq_or_lt_of_le ha.2 with rfl | hlt
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      narrowingTentInfectiousness_nat (n + 1)]
    exact (tentPiece_eq_zero_of_ge n (by push_cast; linarith)).symm
  · have ha_nn : 0 ≤ a := (Nat.cast_nonneg n).trans ha.1
    have hfl : ⌊a⌋₊ = n := (Nat.floor_eq_iff ha_nn).mpr ⟨ha.1, hlt⟩
    rw [narrowingTentInfectiousness_apply]
    split_ifs with hneg
    · linarith
    · rw [hfl]; unfold tentPiece
      have h1 : 0 ≤ ((n : ℝ) + 2) * (a - n) := mul_nonneg (by positivity) (sub_nonneg.mpr ha.1)
      exact (max_eq_right (le_min zero_le_one (le_min h1 (by linarith)))).symm

/-- Global continuity of `narrowingTentInfectiousness` on all of $\mathbb{R}$. -/
theorem continuous_narrowingTentInfectiousness : Continuous narrowingTentInfectiousness := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · refine (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) x).congr ?_
    filter_upwards [Iio_mem_nhds hx_neg] with a ha
    rw [narrowingTentInfectiousness_apply]; split_ifs with h
    · rfl
    · exact False.elim (h (mem_Iio.mp ha))
  · refine ((continuous_tentPiece 0).continuousAt).congr ?_
    filter_upwards [Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · rw [narrowingTentInfectiousness_apply, tentPiece_eq_zero_of_le 0 (by simpa using ha_neg.le)]
      split_ifs with h
      · rfl
      · linarith
    · exact (narrowingTentInfectiousness_eq_tentPiece_on_Icc 0
        ⟨by simpa using ha_nn, by simpa using ha⟩).symm
  · let m : ℕ := ⌊x⌋₊
    have hmx : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hxm1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases eq_or_lt_of_le hmx with h_eq | h_gt
    · have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, Nat.cast_zero] at h_eq; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hx_k : x = (k : ℝ) + 1 := by rw [← h_eq, hk]; push_cast; ring
      have hmem : x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 2) := ⟨by linarith, by linarith⟩
      refine (((continuous_tentPiece k).add (continuous_tentPiece (k + 1))).continuousAt).congr ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with a ha
      dsimp only [Pi.add_apply]; symm
      rcases le_or_gt a ((k : ℝ) + 1) with ha_le | ha_gt
      · rw [narrowingTentInfectiousness_eq_tentPiece_on_Icc k ⟨ha.1.le, ha_le⟩,
          tentPiece_eq_zero_of_le (k + 1) (by push_cast; linarith), add_zero]
      · rw [narrowingTentInfectiousness_eq_tentPiece_on_Icc (k + 1)
          ⟨by push_cast; linarith, by push_cast; linarith [ha.2]⟩,
          tentPiece_eq_zero_of_ge k ha_gt.le, zero_add]
    · refine ((continuous_tentPiece m).continuousAt).congr ?_
      filter_upwards [Ioo_mem_nhds h_gt hxm1] with a ha
      exact (narrowingTentInfectiousness_eq_tentPiece_on_Icc m ⟨ha.1.le, ha.2.le⟩).symm

/-- Continuity of `narrowingTentInfectiousness` on $[0, \infty)$. -/
theorem continuousOn_narrowingTentInfectiousness :
    ContinuousOn narrowingTentInfectiousness (Set.Ici 0) :=
  continuous_narrowingTentInfectiousness.continuousOn

/-- Admissibility of `narrowingTentInfectiousness` (`Measurable` indicator and $[0, 1]$ bounds). -/
theorem isAdmissibleInfectiousness_narrowingTentInfectiousness :
    IsAdmissibleInfectiousness narrowingTentInfectiousness := by
  refine isAdmissibleInfectiousness_of_continuousOn continuousOn_narrowingTentInfectiousness ?_
  intro a ha
  rw [narrowingTentInfectiousness_eq_tentPiece_on_Icc ⌊a⌋₊
    ⟨Nat.floor_le ha, (Nat.lt_floor_add_one a).le⟩]
  unfold tentPiece
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma narrowingTentInfectiousness_eq_one_on_plateau (n : ℕ) {r : ℝ}
    (hr₁ : 1 / ((n : ℝ) + 2) ≤ r) (hr₂ : r ≤ 1 / 2) :
    narrowingTentInfectiousness (r + n) = 1 := by
  have hr0 : 0 ≤ r := (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)).trans hr₁
  rw [narrowingTentInfectiousness_eq_tentPiece_on_Icc n ⟨by linarith, by linarith⟩]
  unfold tentPiece
  rw [add_sub_cancel_right]
  have h1 : 1 ≤ ((n : ℝ) + 2) * r := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mp hr₁
    linarith
  rw [min_eq_left (le_min h1 (by linarith)), max_eq_right zero_le_one]

private lemma exists_ge_abs_expCohortLoad_sub_zero_nu (t₀ I₀ : ℝ) {κ : ℝ} (hκ4 : 4 ≤ κ) :
    ∃ t ≥ t₀,
      |I₀| * (Real.exp (-1) - Real.exp (-2)) ≤
        |expCohortLoad t₀ 0 I₀ narrowingTentInfectiousness κ t -
          I₀ * Real.exp (-0 * (t - t₀)) * narrowingTentInfectiousness (t - t₀)| := by
  have hκ : 0 < κ := by linarith
  have hκ_ne : κ ≠ 0 := hκ.ne'
  let n : ℕ := ⌈κ⌉₊
  refine ⟨t₀ + n, le_add_of_nonneg_right (Nat.cast_nonneg n), ?_⟩
  have hsub : t₀ + (n : ℝ) - t₀ = n := add_sub_cancel_left t₀ n
  rw [hsub, narrowingTentInfectiousness_nat n, mul_zero, sub_zero, expCohortLoad_apply, hsub,
    neg_zero, zero_mul, Real.exp_zero, mul_one, abs_mul]
  have hint := integrableOn_shifted_beta_mul_exp
    isAdmissibleInfectiousness_narrowingTentInfectiousness (Nat.cast_nonneg n) hκ
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      fun a ↦ narrowingTentInfectiousness (a + n) * (κ * Real.exp (-κ * a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    exact mul_nonneg (isAdmissibleInfectiousness_narrowingTentInfectiousness.nonneg
      (add_nonneg (mem_Ici.mp ha) (Nat.cast_nonneg n))) (mul_nonneg hκ.le (Real.exp_nonneg _))
  rw [abs_of_nonneg (integral_nonneg_of_ae hnn_ae)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg I₀)
  have hsub_set : Set.Icc (1 / κ) (2 / κ) ⊆ Set.Ici (0 : ℝ) :=
    fun _ ha ↦ (div_nonneg zero_le_one hκ.le).trans ha.1
  have hmono := setIntegral_mono_set hint hnn_ae hsub_set.eventuallySubset
  have hcongr : (∫ a in Set.Icc (1 / κ) (2 / κ),
      narrowingTentInfectiousness (a + n) * (κ * Real.exp (-κ * a))) =
      ∫ a in (1 / κ)..(2 / κ), expCohortDensity 1 κ a := by
    have hle12 : 1 / κ ≤ 2 / κ := div_le_div_of_nonneg_right (by norm_num) hκ.le
    rw [integral_of_le hle12, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun a ha ↦ ?_
    have hn_ge : κ ≤ (n : ℝ) + 2 := by have hc := Nat.le_ceil κ; linarith
    have hr₁ : 1 / ((n : ℝ) + 2) ≤ a :=
      ((one_div_le_one_div (by positivity) hκ).mpr hn_ge).trans ha.1
    have hr₂ : a ≤ 1 / 2 := ha.2.trans (by rw [div_le_div_iff₀ hκ zero_lt_two]; linarith)
    rw [narrowingTentInfectiousness_eq_one_on_plateau n hr₁ hr₂, expCohortDensity_apply, one_mul,
      one_mul]
  rw [hcongr, intervalIntegral_expCohortDensity, one_mul,
    show -κ * (1 / κ) = -1 by field_simp [hκ_ne],
    show -κ * (2 / κ) = -2 by field_simp [hκ_ne]] at hmono
  exact hmono

/-- Counterexample on $[t_0, \infty)$ at $\nu = 0$: for `narrowingTentInfectiousness` and any
$I_0 \ne 0$, `expCohortLoad t₀ 0 I₀ narrowingTentInfectiousness` does not converge uniformly on
$[t_0, \infty)$ as $\kappa \to \infty$. -/
theorem not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu (t₀ : ℝ) {I₀ : ℝ} (hI₀ : I₀ ≠ 0) :
    ¬ TendstoUniformlyOn (expCohortLoad t₀ 0 I₀ narrowingTentInfectiousness)
      (fun t ↦ I₀ * Real.exp (-0 * (t - t₀)) * narrowingTentInfectiousness (t - t₀))
      atTop (Set.Ici t₀) := by
  intro huni
  let c : ℝ := |I₀| * (Real.exp (-1) - Real.exp (-2))
  have hc_pos : 0 < c :=
    mul_pos (abs_pos.mpr hI₀) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp huni c hc_pos)
  obtain ⟨t, ht, hge⟩ := exists_ge_abs_expCohortLoad_sub_zero_nu t₀ I₀ (le_max_right K 4)
  have hlt := hK (max K 4) (le_max_left K 4) t ht
  rw [Real.dist_eq, abs_sub_comm] at hlt
  exact not_lt_of_ge hge hlt

/-- Supremum-norm counterexample on $[t_0, \infty)$ at $\nu = 0$: for any $I_0 \ne 0$,
$\sup_{t \ge t_0} |f_\kappa(t) - I_0 e^{-0(t - t_0)} \beta(t - t_0)|$ does not converge to $0$ as
$\kappa \to \infty$ for $\beta = \mathrm{narrowingTentInfectiousness}$. -/
theorem not_tendsto_sSup_expCohortLoad_sub_zero_nu (t₀ : ℝ) {I₀ : ℝ} (hI₀ : I₀ ≠ 0) :
    ¬ Tendsto
      (fun κ ↦ sSup
        ((fun t ↦ |expCohortLoad t₀ 0 I₀ narrowingTentInfectiousness κ t -
            I₀ * Real.exp (-0 * (t - t₀)) * narrowingTentInfectiousness (t - t₀)|) '' Set.Ici t₀))
      atTop (𝓝 0) := by
  intro hlim
  let c : ℝ := |I₀| * (Real.exp (-1) - Real.exp (-2))
  have hc_pos : 0 < c :=
    mul_pos (abs_pos.mpr hI₀) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) c hc_pos
  let κ : ℝ := max K 4
  have hκ4 : 4 ≤ κ := le_max_right K 4
  have hκ : 0 < κ := by linarith
  let d : ℝ → ℝ := fun t ↦
    |expCohortLoad t₀ 0 I₀ narrowingTentInfectiousness κ t -
      I₀ * Real.exp (-0 * (t - t₀)) * narrowingTentInfectiousness (t - t₀)|
  have hbdd : BddAbove (d '' Set.Ici t₀) := by
    refine ⟨2 * |I₀|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := abs_expCohortLoad_le (I₀ := I₀) le_rfl
      isAdmissibleInfectiousness_narrowingTentInfectiousness hκ ht
    have h2 : |I₀ * Real.exp (-0 * (t - t₀)) * narrowingTentInfectiousness (t - t₀)| ≤ |I₀| := by
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one, abs_mul,
        abs_of_nonneg (isAdmissibleInfectiousness_narrowingTentInfectiousness.nonneg
          (sub_nonneg.mpr ht))]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (isAdmissibleInfectiousness_narrowingTentInfectiousness.le_one (sub_nonneg.mpr ht))
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨t, ht, hge⟩ := exists_ge_abs_expCohortLoad_sub_zero_nu t₀ I₀ hκ4
  have hcsup : c ≤ sSup (d '' Set.Ici t₀) := hge.trans (le_csSup hbdd ⟨t, ht, rfl⟩)
  have hlt := hK κ (le_max_left K 4)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_pos.le.trans hcsup)] at hlt
  exact not_lt_of_ge hcsup hlt

/-- Positive-parameter specialization ($t_0 = 0, S_0 = 1, I_0 = 1, \nu = 0, \tau \equiv 1,
\beta = \mathrm{narrowingTentInfectiousness}$) satisfying every standing assumption of the model and
continuity of $\beta$, while disproving global uniform convergence on $[0, \infty)$. -/
theorem counterexample_lemma4_1_zero_nu :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ IsAdmissibleTransmission 0 (fun _ ↦ (1 : ℝ)) ∧
    IsAdmissibleInfectiousness narrowingTentInfectiousness ∧
    ContinuousOn narrowingTentInfectiousness (Set.Ici 0) ∧
    ¬ TendstoUniformlyOn (expCohortLoad 0 0 1 narrowingTentInfectiousness)
        (fun t ↦ 1 * Real.exp (-0 * (t - 0)) * narrowingTentInfectiousness (t - 0))
        atTop (Set.Ici 0) ∧
    ¬ Tendsto (fun κ ↦ sSup ((fun t ↦ |expCohortLoad 0 0 1 narrowingTentInfectiousness κ t -
        1 * Real.exp (-0 * (t - 0)) * narrowingTentInfectiousness (t - 0)|) '' Set.Ici 0))
        atTop (𝓝 0) :=
  ⟨zero_lt_one, le_rfl, isAdmissibleTransmission_const 0 zero_le_one,
    isAdmissibleInfectiousness_narrowingTentInfectiousness,
    continuousOn_narrowingTentInfectiousness,
    not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu 0 one_ne_zero,
    not_tendsto_sSup_expCohortLoad_sub_zero_nu 0 one_ne_zero⟩

end ExpCohortLoad

end Papers.arxiv_2205_15634

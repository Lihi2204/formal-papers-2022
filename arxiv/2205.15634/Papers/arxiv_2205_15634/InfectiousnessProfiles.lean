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

public import Papers.arxiv_2205_15634.DiscreteDayByDay
public import Papers.arxiv_2205_15634.InverseReproduction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2205_15634.EulerLotkaTail

/-!
# Benchmark Infectiousness Profiles, Cohort-Size Reconstruction Invariance, and IBM Expectation

This module formalizes the concrete age-of-infection profiles, transmission calibration formulas,
forward-reconstruction cohort-size invariance properties, exponential infectious-duration
expectation identity, and end-to-end single-cohort nonlinear Volterra pipelines from Sections 7, 8,
and Appendix B of Demongeot, Griette, Maday, and Magal (`arXiv:2205.15634v2`):

* **Shifted gamma infectiousness profile (Example 1)**:
  `shiftedGammaInfectiousness`
  $\beta(a) = \beta_0 (a - a_0)^+ e^{-\beta_1 (a - a_0)^+}$, latency, strict positivity, sharp
  peak $\beta_0 / (\beta_1 e)$ at $a_0 + 1 / \beta_1$, admissibility $\beta_0 \le \beta_1 e$,
  closed-form Laplace integral $\beta_0 e^{-\nu a_0} / (\beta_1 + \nu)^2$, and calibrated
  benchmark `example1Infectiousness` (`example1CalibratedTau`).
* **Biphasic ("V"-fever) infectiousness profile (Example 2)**:
  `biphasicInfectiousness`
  $\beta(a) = 2 q \{(a - a_0)(1 - q(a - a_0))\}^+ + 4 q \{(a - p a_0)(1 - q(a - p a_0))\}^+$,
  finite horizon $\max(a_0 + 1 / q, p a_0 + 1 / q)$, disjoint two-wave geometry when
  $a_0 + 1 / q \le p a_0$, and `example2Infectiousness`
  (`example2CalibratedTau`).
* **Cohort-size forward-reconstruction invariance and first-generation IBM expectation**:
  `generationNeumannFlow_eq_of_inverseReproduction`,
  `discreteSingleCohortLinearFlow_discreteReconstructedR0_eq`,
  `setIntegral_exp_duration_survival`, and
  `expected_secondary_cases_exp_duration`.
* **End-to-end single-cohort nonlinear Volterra benchmark pipelines**:
  `example1_singleCohort_pipeline` and
  `example2_singleCohort_pipeline`.

## Main declarations

`shiftedGammaInfectiousness`, `shiftedGammaInfectiousness_of_le`,
`shiftedGammaInfectiousness_of_ge`, `shiftedGammaInfectiousness_nonneg`,
`shiftedGammaInfectiousness_pos`,
`continuous_shiftedGammaInfectiousness`, `shiftedGammaInfectiousness_le_peak`,
`shiftedGammaInfectiousness_peak`, `isAdmissibleInfectiousness_shiftedGamma`,
`integral_reproductionKernel_shiftedGamma`, `setIntegral_reproductionKernel_shiftedGamma`,
`example1Infectiousness`, `example1CalibratedTau`, `basicReproductionNumber_example1`,
`biphasicInfectiousness`, `continuous_biphasicInfectiousness`, `biphasicInfectiousness_nonneg`,
`biphasicInfectiousness_eq_zero_of_ge`, `biphasicInfectiousness_of_le`,
`biphasicInfectiousness_eq_zero_of_mem_trough`, `biphasicInfectiousness_first_peak`,
`biphasicInfectiousness_le_half_of_le`, `biphasicInfectiousness_second_peak`,
`biphasicInfectiousness_le_one`, `isAdmissibleInfectiousness_biphasic`,
`integral_reproductionKernel_biphasic_pos`, `example2Infectiousness`, `example2CalibratedTau`,
`basicReproductionNumber_example2`, `eqOn_generationNeumannFlow_of_isInverseReproductionSolution`,
`generationNeumannFlow_eq_of_inverseReproduction`,
`eqOn_discreteSingleCohortLinearFlow_discreteReconstructedR0`,
`discreteSingleCohortLinearFlow_discreteReconstructedR0_eq`, `setIntegral_exp_duration_survival`,
`expected_secondary_cases_exp_duration`, `example1_singleCohort_pipeline`,
`example2_singleCohort_pipeline`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`):
* `\label{Section7}`, calibration formula for $\tau$ (lines 970–977) and Example 1 `\label{7.2}`
  (lines 1111–1126): `shiftedGammaInfectiousness`, `shiftedGammaInfectiousness_le_peak`,
  `shiftedGammaInfectiousness_peak`, `isAdmissibleInfectiousness_shiftedGamma`,
  `integral_reproductionKernel_shiftedGamma`, `setIntegral_reproductionKernel_shiftedGamma`,
  `example1Infectiousness`, `example1CalibratedTau`, `basicReproductionNumber_example1`,
  `example1_singleCohort_pipeline`.
* `\label{Section7}`, Example 2 `\label{7.3}` (lines 1238–1256): `biphasicInfectiousness`,
  `biphasicInfectiousness_eq_zero_of_ge`, `biphasicInfectiousness_eq_zero_of_mem_trough`,
  `biphasicInfectiousness_first_peak`, `biphasicInfectiousness_second_peak`,
  `biphasicInfectiousness_le_one`, `isAdmissibleInfectiousness_biphasic`,
  `integral_reproductionKernel_biphasic_pos`, `example2Infectiousness`, `example2CalibratedTau`,
  `basicReproductionNumber_example2`, `example2_singleCohort_pipeline`.
* `\label{Section8}`, `\label{Fig42}` and `\label{Fig43}` forward-reconstruction cohort-size
  invariance (lines 1396, 1404): `eqOn_generationNeumannFlow_of_isInverseReproductionSolution`,
  `generationNeumannFlow_eq_of_inverseReproduction`,
  `eqOn_discreteSingleCohortLinearFlow_discreteReconstructedR0`,
  `discreteSingleCohortLinearFlow_discreteReconstructedR0_eq`.
* `\label{AppendixB}`, Individual-Based Model exponential infectious duration and first-generation
  secondary cases (lines 1134–1154, 1456–1462): `setIntegral_exp_duration_survival`,
  `expected_secondary_cases_exp_duration`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Shifted Gamma Infectiousness Profile (Example 1) -/

section ShiftedGamma

/-- Shifted gamma-like infectiousness profile
$\beta(a) = \beta_0 \max(a - a_0, 0) e^{-\beta_1 \max(a - a_0, 0)}$ with latency $a_0$, scale
$\beta_0$, and exponential decay rate $\beta_1$. -/
def shiftedGammaInfectiousness (β₀ β₁ a₀ a : ℝ) : ℝ :=
  β₀ * max (a - a₀) 0 * Real.exp (-β₁ * max (a - a₀) 0)

/-- Function-level definitional equation for `shiftedGammaInfectiousness`. -/
theorem shiftedGammaInfectiousness_def (β₀ β₁ a₀ : ℝ) :
    shiftedGammaInfectiousness β₀ β₁ a₀ =
      fun a ↦ β₀ * max (a - a₀) 0 * Real.exp (-β₁ * max (a - a₀) 0) := by rfl

@[simp, grind =] theorem shiftedGammaInfectiousness_apply (β₀ β₁ a₀ a : ℝ) :
    shiftedGammaInfectiousness β₀ β₁ a₀ a =
      β₀ * max (a - a₀) 0 * Real.exp (-β₁ * max (a - a₀) 0) := by rfl

/-- During the latent period $a \le a_0$, `shiftedGammaInfectiousness` vanishes identically. -/
theorem shiftedGammaInfectiousness_of_le {β₀ β₁ a₀ a : ℝ} (ha : a ≤ a₀) :
    shiftedGammaInfectiousness β₀ β₁ a₀ a = 0 := by
  rw [shiftedGammaInfectiousness_apply, max_eq_right (sub_nonpos.mpr ha)]; ring

/-- Above the latency threshold $a \ge a_0$, `shiftedGammaInfectiousness` simplifies to
$\beta_0 (a - a_0) e^{-\beta_1 (a - a_0)}$. -/
theorem shiftedGammaInfectiousness_of_ge {β₀ β₁ a₀ a : ℝ} (ha : a₀ ≤ a) :
    shiftedGammaInfectiousness β₀ β₁ a₀ a = β₀ * (a - a₀) * Real.exp (-β₁ * (a - a₀)) := by
  rw [shiftedGammaInfectiousness_apply, max_eq_left (sub_nonneg.mpr ha)]

/-- Nonnegativity of `shiftedGammaInfectiousness` whenever $\beta_0 \ge 0$. -/
theorem shiftedGammaInfectiousness_nonneg {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (β₁ a₀ a : ℝ) :
    0 ≤ shiftedGammaInfectiousness β₀ β₁ a₀ a := by
  rw [shiftedGammaInfectiousness_apply]
  exact mul_nonneg (mul_nonneg hβ₀ (le_max_right _ _)) (Real.exp_nonneg _)

/-- Strict positivity of `shiftedGammaInfectiousness` for $\beta_0 > 0$ and $a > a_0$. -/
theorem shiftedGammaInfectiousness_pos {β₀ : ℝ} (hβ₀ : 0 < β₀) (β₁ : ℝ) {a₀ a : ℝ} (ha : a₀ < a) :
    0 < shiftedGammaInfectiousness β₀ β₁ a₀ a := by
  rw [shiftedGammaInfectiousness_of_ge ha.le]
  exact mul_pos (mul_pos hβ₀ (sub_pos.mpr ha)) (Real.exp_pos _)

/-- Global continuity of `shiftedGammaInfectiousness` on $\mathbb{R}$. -/
theorem continuous_shiftedGammaInfectiousness (β₀ β₁ a₀ : ℝ) :
    Continuous (shiftedGammaInfectiousness β₀ β₁ a₀) := by
  rw [shiftedGammaInfectiousness_def]; fun_prop

/-- Sharp global upper bound $\beta(a) \le \beta_0 / (\beta_1 e)$ for `shiftedGammaInfectiousness`
when $\beta_0 \ge 0$ and $\beta_1 > 0$. -/
theorem shiftedGammaInfectiousness_le_peak {β₀ β₁ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁) (a₀ a : ℝ) :
    shiftedGammaInfectiousness β₀ β₁ a₀ a ≤ β₀ / (β₁ * Real.exp 1) := by
  rw [shiftedGammaInfectiousness_apply, le_div_iff₀ (mul_pos hβ₁ (Real.exp_pos 1))]
  set u := max (a - a₀) 0
  have h1 : β₁ * u ≤ Real.exp (β₁ * u - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (β₁ * u - 1)
  have h2 : β₁ * u * Real.exp (1 - β₁ * u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, show (β₁ * u - 1) + (1 - β₁ * u) = 0 by ring, Real.exp_zero])
  have hexp : Real.exp (1 - β₁ * u) = Real.exp 1 * Real.exp (-β₁ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc β₀ * u * Real.exp (-β₁ * u) * (β₁ * Real.exp 1)
      = β₀ * (β₁ * u * Real.exp (1 - β₁ * u)) := by rw [hexp]; ring
    _ ≤ β₀ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hβ₀

/-- Attainment of the peak value $\beta_0 / (\beta_1 e)$ by `shiftedGammaInfectiousness` at
infection age $a = a_0 + 1 / \beta_1$ when $\beta_1 > 0$. -/
theorem shiftedGammaInfectiousness_peak (β₀ : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (a₀ : ℝ) :
    shiftedGammaInfectiousness β₀ β₁ a₀ (a₀ + 1 / β₁) = β₀ / (β₁ * Real.exp 1) := by
  rw [shiftedGammaInfectiousness_of_ge (le_add_of_nonneg_right (by positivity)),
    add_sub_cancel_left, show -β₁ * (1 / β₁) = -1 by field_simp [hβ₁.ne'], Real.exp_neg]
  field_simp [hβ₁.ne', (Real.exp_pos 1).ne']

/-- Admissibility of `shiftedGammaInfectiousness` whenever $\beta_0 \ge 0$, $\beta_1 > 0$, and
$\beta_0 \le \beta_1 e$. -/
theorem isAdmissibleInfectiousness_shiftedGamma {β₀ β₁ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁)
    (hle : β₀ ≤ β₁ * Real.exp 1) (a₀ : ℝ) :
    IsAdmissibleInfectiousness (shiftedGammaInfectiousness β₀ β₁ a₀) :=
  isAdmissibleInfectiousness_of_continuousOn
    (continuous_shiftedGammaInfectiousness β₀ β₁ a₀).continuousOn fun a _ ↦
      ⟨shiftedGammaInfectiousness_nonneg hβ₀ β₁ a₀ a,
        (shiftedGammaInfectiousness_le_peak hβ₀ hβ₁ a₀ a).trans
          ((div_le_one (mul_pos hβ₁ (Real.exp_pos 1))).mpr hle)⟩

private lemma integral_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi 0, u * Real.exp (-c * u) = 1 / c ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ -(u / c + 1 / c ^ 2) * Real.exp (-c * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u * Real.exp (-c * u)) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x / c + 1 / c ^ 2)) (-(1 / c)) u :=
      (((hasDerivAt_id' u).div_const c).add_const (1 / c ^ 2)).neg
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c * Real.exp (-c * u)) u := by
      have hl : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) u := by
        simpa only [mul_one] using (hasDerivAt_id' u).const_mul (-c)
      convert hl.exp using 1; ring
    convert hd1.mul hd2 using 1; field_simp [hc.ne']; ring
  have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ u * Real.exp (-c * u) :=
    fun u hu ↦ mul_nonneg hu.out.le (Real.exp_nonneg _)
  have hscale : Tendsto (fun u : ℝ ↦ c * u) atTop atTop := Filter.tendsto_id.const_mul_atTop hc
  have ht1 : Tendsto (fun u : ℝ ↦ (c * u) * Real.exp (-(c * u))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  have ht2 : Tendsto (fun u : ℝ ↦ Real.exp (-(c * u))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have htend : Tendsto g atTop (𝓝 0) := by
    have hrew : g = fun u : ℝ ↦
        -(1 / c ^ 2) * ((c * u) * Real.exp (-(c * u)) + Real.exp (-(c * u))) := by
      ext u; dsimp only [g]; rw [show -(c * u) = -c * u by ring]; field_simp [hc.ne']
    rw [hrew]
    have h0 := (ht1.add ht2).const_mul (-(1 / c ^ 2))
    rwa [zero_add, mul_zero] at h0
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; dsimp only [g]; simp

/-- Exact closed-form Laplace integral of `shiftedGammaInfectiousness` on $[0, \infty)$: for
$a_0 \ge 0$ and $\beta_1 + \nu > 0$,
$\int_0^\infty \beta(a) e^{-\nu a}\,da = \beta_0 e^{-\nu a_0} / (\beta_1 + \nu)^2$. -/
theorem integral_reproductionKernel_shiftedGamma (β₀ : ℝ) {β₁ ν a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hβν : 0 < β₁ + ν) :
    ∫ a in Set.Ici 0, shiftedGammaInfectiousness β₀ β₁ a₀ a * Real.exp (-ν * a) =
      β₀ * Real.exp (-ν * a₀) / (β₁ + ν) ^ 2 := by
  let f : ℝ → ℝ := fun a ↦ shiftedGammaInfectiousness β₀ β₁ a₀ a * Real.exp (-ν * a)
  have hind : (Set.Ici (0 : ℝ)).indicator f = (Set.Ici a₀).indicator f := by
    ext a
    by_cases ha : a ∈ Set.Ici a₀
    · rw [Set.indicator_of_mem (ha₀.trans ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha]
      by_cases ha0 : a ∈ Set.Ici (0 : ℝ)
      · dsimp only [f]
        rw [Set.indicator_of_mem ha0, shiftedGammaInfectiousness_of_le (le_of_not_ge ha), zero_mul]
      · rw [Set.indicator_of_notMem ha0]
  have hcut : (∫ a in Set.Ici 0, f a) = ∫ a in Set.Ici a₀, f a := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_indicator measurableSet_Ici, hind]
  change (∫ a in Set.Ici 0, f a) = _; rw [hcut, setIntegral_Ici_add_right]
  have hcongr : Set.EqOn (fun u ↦ f (u + a₀))
      (fun u ↦ (β₀ * Real.exp (-ν * a₀)) * (u * Real.exp (-(β₁ + ν) * u))) (Set.Ici 0) :=
    fun u hu ↦ by
      dsimp only [f]
      rw [shiftedGammaInfectiousness_of_ge (le_add_of_nonneg_left hu), add_sub_cancel_right]
      have hexp : Real.exp (-β₁ * u) * Real.exp (-ν * (u + a₀)) =
          Real.exp (-ν * a₀) * Real.exp (-(β₁ + ν) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (β₀ * u) * hexp
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, MeasureTheory.integral_const_mul,
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_Ioi_mul_exp_neg_mul hβν]; ring

/-- Closed-form half-line integral of `reproductionKernel ν (shiftedGammaInfectiousness β₀ β₁ a₀)`
for $a_0 \ge 0$ and $\beta_1 + \nu > 0$. -/
theorem setIntegral_reproductionKernel_shiftedGamma (β₀ : ℝ) {β₁ ν a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hβν : 0 < β₁ + ν) :
    ∫ a in Set.Ici 0, reproductionKernel ν (shiftedGammaInfectiousness β₀ β₁ a₀) a =
      β₀ * Real.exp (-ν * a₀) / (β₁ + ν) ^ 2 := by
  simp_rw [reproductionKernel_apply, mul_comm (Real.exp _)]
  exact integral_reproductionKernel_shiftedGamma β₀ ha₀ hβν

/-- Benchmark shifted-gamma infectiousness profile with $\beta_0 = e / 2$, $\beta_1 = 1 / 2$, and
latency $a_0 = 3$ days. -/
def example1Infectiousness : ℝ → ℝ := shiftedGammaInfectiousness (Real.exp 1 / 2) (1 / 2) 3

/-- Definitional expansion of `example1Infectiousness`. -/
theorem example1Infectiousness_def :
    example1Infectiousness = shiftedGammaInfectiousness (Real.exp 1 / 2) (1 / 2) 3 := by rfl

@[simp, grind =] theorem example1Infectiousness_apply (a : ℝ) :
    example1Infectiousness a = shiftedGammaInfectiousness (Real.exp 1 / 2) (1 / 2) 3 a := by rfl

/-- Global continuity of `example1Infectiousness`. -/
theorem continuous_example1Infectiousness : Continuous example1Infectiousness :=
  continuous_shiftedGammaInfectiousness (Real.exp 1 / 2) (1 / 2) 3

/-- Admissibility of `example1Infectiousness` as an `[0, 1]`-valued infectiousness profile. -/
theorem isAdmissibleInfectiousness_example1 :
    IsAdmissibleInfectiousness example1Infectiousness := by
  rw [example1Infectiousness_def]
  exact isAdmissibleInfectiousness_shiftedGamma (by positivity) (by norm_num) (by linarith) 3

/-- Latency of `example1Infectiousness`: $\beta(a) = 0$ for all $a \le 3$. -/
theorem example1Infectiousness_of_le {a : ℝ} (ha : a ≤ 3) : example1Infectiousness a = 0 :=
  shiftedGammaInfectiousness_of_le ha

/-- Strict positivity of `example1Infectiousness` for all $a > 3$. -/
theorem example1Infectiousness_pos {a : ℝ} (ha : 3 < a) : 0 < example1Infectiousness a :=
  shiftedGammaInfectiousness_pos (by positivity) (1 / 2) ha

/-- Unit peak value `example1Infectiousness 5 = 1` attained at infection age $a = 5$ days. -/
theorem example1Infectiousness_five : example1Infectiousness 5 = 1 := by
  rw [example1Infectiousness_apply, show (5 : ℝ) = 3 + 1 / (1 / 2 : ℝ) by norm_num,
    shiftedGammaInfectiousness_peak _ (by norm_num) 3]; field_simp [(Real.exp_pos 1).ne']

/-- Closed-form survival-weighted integral of `example1Infectiousness` at removal rate
$\nu = 1 / 9$. -/
theorem integral_reproductionKernel_example1 :
    ∫ a in Set.Ici 0, example1Infectiousness a * Real.exp (-(1 / 9) * a) =
      (162 / 121) * Real.exp (2 / 3) := by
  rw [example1Infectiousness_def,
    integral_reproductionKernel_shiftedGamma (Real.exp 1 / 2) (by norm_num) (by norm_num)]
  have hexp : Real.exp 1 * Real.exp (-(1 / 9 : ℝ) * 3) = Real.exp (2 / 3) := by
    rw [← Real.exp_add]; congr 1; norm_num
  calc Real.exp 1 / 2 * Real.exp (-(1 / 9 : ℝ) * 3) / (1 / 2 + 1 / 9) ^ 2
      = (162 / 121) * (Real.exp 1 * Real.exp (-(1 / 9 : ℝ) * 3)) := by ring
    _ = (162 / 121) * Real.exp (2 / 3) := by rw [hexp]

/-- Calibrated transmission rate $\tau$ for `example1Infectiousness` at $S_0 = 10^7$,
$\nu = 1 / 9$, and target basic reproduction number $R_0 = 11 / 10$. -/
def example1CalibratedTau : ℝ :=
  (11 / 10) / ((10 : ℝ) ^ 7 * ∫ a in Set.Ici 0, example1Infectiousness a * Real.exp (-(1 / 9) * a))

/-- Definitional expansion of `example1CalibratedTau`. -/
theorem example1CalibratedTau_def : example1CalibratedTau = (11 / 10) /
    ((10 : ℝ) ^ 7 * ∫ a in Set.Ici 0, example1Infectiousness a * Real.exp (-(1 / 9) * a)) := by rfl

/-- Exact closed-form evaluation of `example1CalibratedTau`. -/
theorem example1CalibratedTau_eq :
    example1CalibratedTau = (1331 / (162 * (10 : ℝ) ^ 8)) * Real.exp (-(2 / 3)) := by
  rw [example1CalibratedTau_def, integral_reproductionKernel_example1, Real.exp_neg]
  field_simp [(Real.exp_pos (2 / 3 : ℝ)).ne']; norm_num

/-- Strict positivity of the calibrated transmission rate `example1CalibratedTau`. -/
theorem example1CalibratedTau_pos : 0 < example1CalibratedTau := by
  rw [example1CalibratedTau_eq]; positivity

/-- Exact calibration identity $R_0 = 11 / 10$ for `example1Infectiousness` at
$\tau = \mathrm{example1CalibratedTau}$, $S_0 = 10^7$, and $\nu = 1 / 9$. -/
theorem basicReproductionNumber_example1 :
    basicReproductionNumber
      (dailyReproduction example1CalibratedTau (10 ^ 7) (1 / 9) example1Infectiousness) =
      11 / 10 := by
  rw [example1CalibratedTau_def]
  refine basicReproductionNumber_dailyReproduction_calibrated (by norm_num) ?_
  rw [integral_reproductionKernel_example1]; positivity

end ShiftedGamma

/-! ### 2. Biphasic Infectiousness Profile (Example 2) -/

section Biphasic

private def quadWave (c q a : ℝ) : ℝ := 4 * q * max ((a - c) * (1 - q * (a - c))) 0

private lemma quadWave_nonneg {q : ℝ} (hq : 0 ≤ q) (c a : ℝ) : 0 ≤ quadWave c q a :=
  mul_nonneg (by linarith) (le_max_right _ _)

private lemma quadWave_of_le {c q a : ℝ} (hq : 0 ≤ q) (ha : a ≤ c) : quadWave c q a = 0 := by
  dsimp only [quadWave]
  rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (by nlinarith)), mul_zero]

private lemma quadWave_of_ge {c q a : ℝ} (hq : 0 < q) (ha : c + 1 / q ≤ a) :
    quadWave c q a = 0 := by
  dsimp only [quadWave]
  have h1 : 0 ≤ a - c := by linarith [show 0 < 1 / q by positivity]
  have hqac : 1 ≤ q * (a - c) := by
    have hmul : q * (1 / q) ≤ q * (a - c) := mul_le_mul_of_nonneg_left (by linarith) hq.le
    rwa [mul_one_div_cancel hq.ne'] at hmul
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)), mul_zero]

private lemma quadWave_peak {q : ℝ} (hq : 0 < q) (c : ℝ) : quadWave c q (c + 1 / (2 * q)) = 1 := by
  dsimp only [quadWave]
  have hval : (1 / (2 * q)) * (1 - q * (1 / (2 * q))) = 1 / (4 * q) := by field_simp [hq.ne']; ring
  rw [add_sub_cancel_left, hval, max_eq_left (by positivity)]; field_simp [hq.ne']

private lemma quadWave_le_one (q c a : ℝ) : quadWave c q a ≤ 1 := by
  dsimp only [quadWave]
  rcases max_choice ((a - c) * (1 - q * (a - c))) 0 with hmax | hmax
  · rw [hmax, show 4 * q * ((a - c) * (1 - q * (a - c))) = 1 - (2 * q * (a - c) - 1) ^ 2 by ring]
    linarith [sq_nonneg (2 * q * (a - c) - 1)]
  · rw [hmax, mul_zero]; exact zero_le_one

/-- Biphasic ("V"-fever) infectiousness profile consisting of two quadratic waves starting at
infection ages $a_0$ and $p a_0$, each of duration $1 / q$:
$\beta(a) = \frac{1}{2} (4 q) \max((a - a_0)(1 - q(a - a_0)), 0)
+ 4 q \max((a - p a_0)(1 - q(a - p a_0)), 0)$. -/
def biphasicInfectiousness (a₀ p q a : ℝ) : ℝ :=
  (1 / 2) * (4 * q) * max ((a - a₀) * (1 - q * (a - a₀))) 0 +
    4 * q * max ((a - p * a₀) * (1 - q * (a - p * a₀))) 0

/-- Function-level definitional equation for `biphasicInfectiousness`. -/
theorem biphasicInfectiousness_def (a₀ p q : ℝ) :
    biphasicInfectiousness a₀ p q = fun a ↦
      (1 / 2) * (4 * q) * max ((a - a₀) * (1 - q * (a - a₀))) 0 +
        4 * q * max ((a - p * a₀) * (1 - q * (a - p * a₀))) 0 := by rfl

@[simp, grind =] theorem biphasicInfectiousness_apply (a₀ p q a : ℝ) :
    biphasicInfectiousness a₀ p q a =
      (1 / 2) * (4 * q) * max ((a - a₀) * (1 - q * (a - a₀))) 0 +
        4 * q * max ((a - p * a₀) * (1 - q * (a - p * a₀))) 0 := by rfl

private lemma biphasicInfectiousness_eq_quadWave (a₀ p q a : ℝ) :
    biphasicInfectiousness a₀ p q a = (1 / 2) * quadWave a₀ q a + quadWave (p * a₀) q a := by
  rw [biphasicInfectiousness_apply]; dsimp only [quadWave]; ring

/-- Global continuity of `biphasicInfectiousness` on $\mathbb{R}$. -/
theorem continuous_biphasicInfectiousness (a₀ p q : ℝ) :
    Continuous (biphasicInfectiousness a₀ p q) := by
  rw [biphasicInfectiousness_def]; fun_prop

/-- Nonnegativity of `biphasicInfectiousness` whenever $q \ge 0$. -/
theorem biphasicInfectiousness_nonneg {q : ℝ} (hq : 0 ≤ q) (a₀ p a : ℝ) :
    0 ≤ biphasicInfectiousness a₀ p q a := by
  rw [biphasicInfectiousness_eq_quadWave]
  exact add_nonneg (mul_nonneg (by norm_num) (quadWave_nonneg hq a₀ a))
    (quadWave_nonneg hq (p * a₀) a)

/-- Finite infectiousness horizon for `biphasicInfectiousness`: when $q > 0$, $\beta(a) = 0$ for
all infection ages $a \ge \max(a_0 + 1 / q, p a_0 + 1 / q)$. -/
theorem biphasicInfectiousness_eq_zero_of_ge {a₀ p q a : ℝ} (hq : 0 < q)
    (ha : a ≥ max (a₀ + 1 / q) (p * a₀ + 1 / q)) :
    biphasicInfectiousness a₀ p q a = 0 := by
  rw [biphasicInfectiousness_eq_quadWave, quadWave_of_ge hq ((le_max_left _ _).trans ha),
    quadWave_of_ge hq ((le_max_right _ _).trans ha)]; ring

/-- Latency of `biphasicInfectiousness` in the disjoint-wave regime ($q > 0$,
$a_0 + 1 / q \le p a_0$): $\beta(a) = 0$ for all $a \le a_0$. -/
theorem biphasicInfectiousness_of_le {a₀ p q a : ℝ} (hq : 0 < q) (hp : a₀ + 1 / q ≤ p * a₀)
    (ha : a ≤ a₀) : biphasicInfectiousness a₀ p q a = 0 := by
  have hap : a ≤ p * a₀ := by linarith [show 0 < 1 / q by positivity]
  rw [biphasicInfectiousness_eq_quadWave, quadWave_of_le hq.le ha, quadWave_of_le hq.le hap]; ring

/-- Vanishing of `biphasicInfectiousness` across the inter-wave trough $[a_0 + 1 / q, p a_0]$ when
$q > 0$. -/
theorem biphasicInfectiousness_eq_zero_of_mem_trough {a₀ p q a : ℝ} (hq : 0 < q)
    (ha : a ∈ Set.Icc (a₀ + 1 / q) (p * a₀)) : biphasicInfectiousness a₀ p q a = 0 := by
  rw [biphasicInfectiousness_eq_quadWave, quadWave_of_ge hq ha.1, quadWave_of_le hq.le ha.2]; ring

/-- First-wave local peak `biphasicInfectiousness a₀ p q (a₀ + 1 / (2 * q)) = 1 / 2` in the
disjoint-wave regime ($q > 0$, $a_0 + 1 / q \le p a_0$). -/
theorem biphasicInfectiousness_first_peak {a₀ p q : ℝ} (hq : 0 < q) (hp : a₀ + 1 / q ≤ p * a₀) :
    biphasicInfectiousness a₀ p q (a₀ + 1 / (2 * q)) = 1 / 2 := by
  have hle : a₀ + 1 / (2 * q) ≤ p * a₀ := by
    have hpos : 0 < 1 / q := by positivity
    linarith [show 1 / (2 * q) = (1 / 2) * (1 / q) by ring]
  rw [biphasicInfectiousness_eq_quadWave, quadWave_peak hq a₀, quadWave_of_le hq.le hle]; ring

/-- Upper bound `biphasicInfectiousness a₀ p q a ≤ 1 / 2` on $(-\infty, p a_0]$ ($q \ge 0$). -/
theorem biphasicInfectiousness_le_half_of_le {a₀ p q a : ℝ} (hq : 0 ≤ q) (ha : a ≤ p * a₀) :
    biphasicInfectiousness a₀ p q a ≤ 1 / 2 := by
  rw [biphasicInfectiousness_eq_quadWave, quadWave_of_le hq ha, add_zero]
  linarith [quadWave_le_one q a₀ a]

/-- Second-wave global peak `biphasicInfectiousness a₀ p q (p * a₀ + 1 / (2 * q)) = 1` in the
disjoint-wave regime ($q > 0$, $a_0 + 1 / q \le p a_0$). -/
theorem biphasicInfectiousness_second_peak {a₀ p q : ℝ} (hq : 0 < q) (hp : a₀ + 1 / q ≤ p * a₀) :
    biphasicInfectiousness a₀ p q (p * a₀ + 1 / (2 * q)) = 1 := by
  have hge : a₀ + 1 / q ≤ p * a₀ + 1 / (2 * q) := hp.trans (le_add_of_nonneg_right (by positivity))
  rw [biphasicInfectiousness_eq_quadWave, quadWave_of_ge hq hge, quadWave_peak hq (p * a₀)]; ring

/-- Global upper bound `biphasicInfectiousness a₀ p q a ≤ 1` in the disjoint-wave regime
($q > 0$, $a_0 + 1 / q \le p a_0$). -/
theorem biphasicInfectiousness_le_one {a₀ p q : ℝ} (hq : 0 < q) (hp : a₀ + 1 / q ≤ p * a₀)
    (a : ℝ) : biphasicInfectiousness a₀ p q a ≤ 1 := by
  by_cases ha : a ≤ p * a₀
  · exact (biphasicInfectiousness_le_half_of_le hq.le ha).trans (by norm_num)
  · push Not at ha
    rw [biphasicInfectiousness_eq_quadWave, quadWave_of_ge hq (hp.trans ha.le), mul_zero, zero_add]
    exact quadWave_le_one q (p * a₀) a

/-- Admissibility of `biphasicInfectiousness` in the disjoint-wave regime ($q > 0$,
$a_0 + 1 / q \le p a_0$). -/
theorem isAdmissibleInfectiousness_biphasic {a₀ p q : ℝ} (hq : 0 < q) (hp : a₀ + 1 / q ≤ p * a₀) :
    IsAdmissibleInfectiousness (biphasicInfectiousness a₀ p q) :=
  isAdmissibleInfectiousness_of_continuousOn
    (continuous_biphasicInfectiousness a₀ p q).continuousOn fun a _ ↦
      ⟨biphasicInfectiousness_nonneg hq.le a₀ p a, biphasicInfectiousness_le_one hq hp a⟩

/-- Strict positivity of the survival-weighted half-line integral
$\int_0^\infty \beta(a) e^{-\nu a}\,da > 0$ for `biphasicInfectiousness` whenever $a_0 \ge 0$ and
$q > 0$. -/
theorem integral_reproductionKernel_biphasic_pos {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (p : ℝ) {q : ℝ}
    (hq : 0 < q) (ν : ℝ) :
    0 < ∫ a in Set.Ici 0, biphasicInfectiousness a₀ p q a * Real.exp (-ν * a) := by
  set b := max (a₀ + 1 / q) (p * a₀ + 1 / q)
  have h1q : 0 < 1 / q := by positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsupp : ∀ a ≥ b, biphasicInfectiousness a₀ p q a * Real.exp (-ν * a) = 0 := fun a ha ↦ by
    rw [biphasicInfectiousness_eq_zero_of_ge hq ha, zero_mul]
  have hfin : (∫ a in Set.Ici 0, biphasicInfectiousness a₀ p q a * Real.exp (-ν * a)) =
      ∫ a in 0..b, biphasicInfectiousness a₀ p q a * Real.exp (-ν * a) := by
    simpa only [basicReproductionNumber_apply] using
      basicReproductionNumber_eq_intervalIntegral_of_support_le hb_pos.le hsupp
  rw [hfin]
  refine intervalIntegral.integral_pos hb_pos
    ((continuous_biphasicInfectiousness a₀ p q).mul
      (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-ν * a))).continuousOn
    (fun a _ ↦ mul_nonneg (biphasicInfectiousness_nonneg hq.le a₀ p a) (Real.exp_nonneg _)) ?_
  refine ⟨a₀ + 1 / (2 * q), ⟨by positivity, ?_⟩, ?_⟩
  · refine (?_ : a₀ + 1 / (2 * q) ≤ a₀ + 1 / q).trans (le_max_left _ _)
    linarith [show 1 / (2 * q) = (1 / 2) * (1 / q) by ring]
  · refine mul_pos ?_ (Real.exp_pos _)
    rw [biphasicInfectiousness_eq_quadWave, quadWave_peak hq a₀]
    linarith [quadWave_nonneg hq.le (p * a₀) (a₀ + 1 / (2 * q))]

/-- Benchmark biphasic infectiousness profile with $a_0 = 3$ days, $p = 5 / 2$, and $q = 3 / 10$. -/
def example2Infectiousness : ℝ → ℝ := biphasicInfectiousness 3 (5 / 2) (3 / 10)

/-- Definitional expansion of `example2Infectiousness`. -/
theorem example2Infectiousness_def :
    example2Infectiousness = biphasicInfectiousness 3 (5 / 2) (3 / 10) := by rfl

@[simp, grind =] theorem example2Infectiousness_apply (a : ℝ) :
    example2Infectiousness a = biphasicInfectiousness 3 (5 / 2) (3 / 10) a := by rfl

/-- Global continuity of `example2Infectiousness`. -/
theorem continuous_example2Infectiousness : Continuous example2Infectiousness :=
  continuous_biphasicInfectiousness 3 (5 / 2) (3 / 10)

/-- Admissibility of `example2Infectiousness` as an `[0, 1]`-valued infectiousness profile. -/
theorem isAdmissibleInfectiousness_example2 :
    IsAdmissibleInfectiousness example2Infectiousness := by
  rw [example2Infectiousness_def]
  exact isAdmissibleInfectiousness_biphasic (by norm_num) (by norm_num)

/-- Latency of `example2Infectiousness`: $\beta(a) = 0$ for all $a \le 3$. -/
theorem example2Infectiousness_of_le {a : ℝ} (ha : a ≤ 3) : example2Infectiousness a = 0 :=
  biphasicInfectiousness_of_le (by norm_num) (by norm_num) ha

/-- Inter-wave trough of `example2Infectiousness`: $\beta(a) = 0$ for all $a \in [19 / 3, 15 / 2]$.
-/
theorem example2Infectiousness_eq_zero_of_mem_trough {a : ℝ} (ha : a ∈ Set.Icc (19 / 3) (15 / 2)) :
    example2Infectiousness a = 0 := by
  rw [example2Infectiousness_apply]
  exact biphasicInfectiousness_eq_zero_of_mem_trough (by norm_num)
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- Finite infectiousness horizon of `example2Infectiousness`: $\beta(a) = 0$ for all
$a \in [65 / 6, \infty)$. -/
theorem example2Infectiousness_eq_zero_of_mem_Ici {a : ℝ} (ha : a ∈ Set.Ici (65 / 6)) :
    example2Infectiousness a = 0 := by
  rw [example2Infectiousness_apply]
  refine biphasicInfectiousness_eq_zero_of_ge (by norm_num) ?_
  rwa [show max ((3 : ℝ) + 1 / (3 / 10)) ((5 / 2) * 3 + 1 / (3 / 10)) = 65 / 6 by norm_num]

/-- First-wave local peak `example2Infectiousness (14 / 3) = 1 / 2`. -/
theorem example2Infectiousness_first_peak : example2Infectiousness (14 / 3) = 1 / 2 := by
  rw [example2Infectiousness_apply, show (14 / 3 : ℝ) = 3 + 1 / (2 * (3 / 10)) by norm_num]
  exact biphasicInfectiousness_first_peak (by norm_num) (by norm_num)

/-- Second-wave global peak `example2Infectiousness (55 / 6) = 1`. -/
theorem example2Infectiousness_second_peak : example2Infectiousness (55 / 6) = 1 := by
  rw [example2Infectiousness_apply,
    show (55 / 6 : ℝ) = (5 / 2) * 3 + 1 / (2 * (3 / 10)) by norm_num]
  exact biphasicInfectiousness_second_peak (by norm_num) (by norm_num)

/-- Calibrated transmission rate $\tau$ for `example2Infectiousness` at $S_0 = 10^7$,
$\nu = 1 / 9$, and target basic reproduction number $R_0 = 11 / 10$. -/
def example2CalibratedTau : ℝ :=
  (11 / 10) / ((10 : ℝ) ^ 7 * ∫ a in Set.Ici 0, example2Infectiousness a * Real.exp (-(1 / 9) * a))

/-- Definitional expansion of `example2CalibratedTau`. -/
theorem example2CalibratedTau_def : example2CalibratedTau = (11 / 10) /
    ((10 : ℝ) ^ 7 * ∫ a in Set.Ici 0, example2Infectiousness a * Real.exp (-(1 / 9) * a)) := by rfl

/-- Strict positivity of the calibrated transmission rate `example2CalibratedTau`. -/
theorem example2CalibratedTau_pos : 0 < example2CalibratedTau := by
  rw [example2CalibratedTau_def]
  have hint : 0 < ∫ a in Set.Ici 0, example2Infectiousness a * Real.exp (-(1 / 9) * a) := by
    rw [example2Infectiousness_def]
    exact integral_reproductionKernel_biphasic_pos (by norm_num) (5 / 2) (by norm_num) (1 / 9)
  positivity

/-- Exact calibration identity $R_0 = 11 / 10$ for `example2Infectiousness` at
$\tau = \mathrm{example2CalibratedTau}$, $S_0 = 10^7$, and $\nu = 1 / 9$. -/
theorem basicReproductionNumber_example2 :
    basicReproductionNumber
      (dailyReproduction example2CalibratedTau (10 ^ 7) (1 / 9) example2Infectiousness) =
      11 / 10 := by
  rw [example2CalibratedTau_def]
  refine basicReproductionNumber_dailyReproduction_calibrated (by norm_num) ?_
  have hint : 0 < ∫ a in Set.Ici 0, example2Infectiousness a * Real.exp (-(1 / 9) * a) := by
    rw [example2Infectiousness_def]
    exact integral_reproductionKernel_biphasic_pos (by norm_num) (5 / 2) (by norm_num) (1 / 9)
  exact hint.ne'

end Biphasic

/-! ### 3. Forward-Reconstruction Cohort-Size Invariance and IBM First-Generation Expectation -/

section InvarianceAndIBM

/-- Exact continuous-time forward reconstruction of a locally bounded measurable incidence flow
$N$ on $[t_0, \infty)$ from any locally bounded measurable daily reproduction kernel $R_0$ solving
`IsInverseReproductionSolution t₀ I₀ N R₀` with $I_0 \ne 0$. -/
theorem eqOn_generationNeumannFlow_of_isInverseReproductionSolution {t₀ I₀ : ℝ} {N R₀ : ℝ → ℝ}
    (hI₀ : I₀ ≠ 0) (hR₀m : Measurable ((Set.Ici (0 : ℝ)).indicator R₀))
    (hR₀b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₀ a| ≤ M)
    (hNm : Measurable ((Set.Ici (0 : ℝ)).indicator (fun s ↦ N (s + t₀))))
    (hNb : ∀ T ≥ t₀, ∃ B ≥ 0, ∀ t ∈ Set.Icc t₀ T, |N t| ≤ B)
    (hsol : IsInverseReproductionSolution t₀ I₀ N R₀) :
    Set.EqOn (generationNeumannFlow t₀ I₀ R₀) N (Set.Ici t₀) :=
  (eqOn_generationNeumannFlow_of_isLinearRenewalSolution hR₀m hR₀b hNm hNb
    ((isLinearRenewalSolution_iff_isInverseReproductionSolution hI₀).mpr hsol)).symm

/-- Cohort-size invariance of continuous-time forward incidence reconstruction: if $R_1$ and $R_2$
are locally bounded measurable kernels on $[0, \infty)$ reconstructed from the same locally bounded
measurable incidence flow $N$ on $[t_0, \infty)$ under two nonzero assumed cohort sizes $I_1 \ne 0$
and $I_2 \ne 0$, then both forward Neumann generation flows reproduce $N$ identically on
$[t_0, \infty)$ and hence coincide with each other on $[t_0, \infty)$. -/
theorem generationNeumannFlow_eq_of_inverseReproduction {t₀ I₁ I₂ : ℝ} {N R₁ R₂ : ℝ → ℝ}
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0)
    (hR₁m : Measurable ((Set.Ici (0 : ℝ)).indicator R₁))
    (hR₁b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₁ a| ≤ M)
    (hR₂m : Measurable ((Set.Ici (0 : ℝ)).indicator R₂))
    (hR₂b : ∀ T ≥ 0, ∃ M ≥ 0, ∀ a ∈ Set.Icc 0 T, |R₂ a| ≤ M)
    (hNm : Measurable ((Set.Ici (0 : ℝ)).indicator (fun s ↦ N (s + t₀))))
    (hNb : ∀ T ≥ t₀, ∃ B ≥ 0, ∀ t ∈ Set.Icc t₀ T, |N t| ≤ B)
    (hsol₁ : IsInverseReproductionSolution t₀ I₁ N R₁)
    (hsol₂ : IsInverseReproductionSolution t₀ I₂ N R₂) :
    Set.EqOn (generationNeumannFlow t₀ I₁ R₁) N (Set.Ici t₀) ∧
      Set.EqOn (generationNeumannFlow t₀ I₁ R₁) (generationNeumannFlow t₀ I₂ R₂) (Set.Ici t₀) := by
  have heq₁ := eqOn_generationNeumannFlow_of_isInverseReproductionSolution hI₁ hR₁m hR₁b hNm hNb
    hsol₁
  have heq₂ := eqOn_generationNeumannFlow_of_isInverseReproductionSolution hI₂ hR₂m hR₂b hNm hNb
    hsol₂
  exact ⟨heq₁, heq₁.trans heq₂.symm⟩

/-- Exact discrete-time forward reconstruction of daily incidence $N$ on
$\{t \in \mathbb{Z} \mid t \ge t_0\}$ from `discreteReconstructedR0 t₀ I₀ N` whenever $I_0 \ne 0$
and $I_0 + N(t_0) \ne 0$. -/
theorem eqOn_discreteSingleCohortLinearFlow_discreteReconstructedR0 {t₀ : ℤ} {I₀ : ℝ} {N : ℤ → ℝ}
    (hI₀ : I₀ ≠ 0) (hIN : I₀ + N t₀ ≠ 0) :
    Set.EqOn (discreteSingleCohortLinearFlow t₀ I₀ (discreteReconstructedR0 t₀ I₀ N)) N
      (Set.Ici t₀) := by
  have hlin_N : IsDiscreteSingleCohortLinear t₀ I₀ (discreteReconstructedR0 t₀ I₀ N) N :=
    (isDiscreteSingleCohortLinear_iff_isDiscreteReproductionSolution hI₀).mpr
      (isDiscreteReproductionSolution_discreteReconstructedR0 t₀ hI₀ hIN)
  exact (isDiscreteSingleCohortLinear_discreteSingleCohortLinearFlow t₀ I₀
    (discreteReconstructedR0 t₀ I₀ N)).eqOn_Ici hlin_N

/-- Cohort-size invariance of discrete day-by-day forward incidence reconstruction: for any two
assumed initial cohort sizes $I_1, I_2$ satisfying $I_1 \ne 0$, $I_1 + N(t_0) \ne 0$, $I_2 \ne 0$,
and $I_2 + N(t_0) \ne 0$, the forward linear flows generated by the corresponding reconstructed
reproduction sequences both equal $N$ on $\{t \in \mathbb{Z} \mid t \ge t_0\}$ and coincide with
each other. -/
theorem discreteSingleCohortLinearFlow_discreteReconstructedR0_eq {t₀ : ℤ} {I₁ I₂ : ℝ} {N : ℤ → ℝ}
    (hI₁ : I₁ ≠ 0) (hIN₁ : I₁ + N t₀ ≠ 0) (hI₂ : I₂ ≠ 0) (hIN₂ : I₂ + N t₀ ≠ 0) :
    Set.EqOn (discreteSingleCohortLinearFlow t₀ I₁ (discreteReconstructedR0 t₀ I₁ N)) N
        (Set.Ici t₀) ∧
      Set.EqOn (discreteSingleCohortLinearFlow t₀ I₁ (discreteReconstructedR0 t₀ I₁ N))
        (discreteSingleCohortLinearFlow t₀ I₂ (discreteReconstructedR0 t₀ I₂ N)) (Set.Ici t₀) := by
  have heq₁ := eqOn_discreteSingleCohortLinearFlow_discreteReconstructedR0 hI₁ hIN₁
  have heq₂ := eqOn_discreteSingleCohortLinearFlow_discreteReconstructedR0 hI₂ hIN₂
  exact ⟨heq₁, heq₁.trans heq₂.symm⟩

/-- Survival probability identity for an exponentially distributed infectious duration of rate
$\nu > 0$: $\int_a^\infty \nu e^{-\nu \ell}\,d\ell = e^{-\nu a}$. -/
theorem setIntegral_exp_duration_survival {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    ∫ ℓ in Set.Ici a, ν * Real.exp (-ν * ℓ) = Real.exp (-ν * a) := by
  rw [MeasureTheory.integral_const_mul, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hν) a]; field_simp [hν.ne']

/-- Expected number of first-generation secondary cases produced by a single newly infected
individual in a population of $S_0$ susceptibles when the infectious duration $\ell$ follows an
exponential law with density $\nu e^{-\nu \ell}$ ($\nu > 0$):
$\int_0^\infty \nu e^{-\nu \ell} \bigl(\int_0^\ell \tau S_0 \beta(a)\,da\bigr)\,d\ell
= R_0(\mathrm{dailyReproduction}\, \tau\, S_0\, \nu\, \beta)$. -/
theorem expected_secondary_cases_exp_duration {ν : ℝ} (hν : 0 < ν) (τ S₀ : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) :
    ∫ ℓ in Set.Ici 0, (ν * Real.exp (-ν * ℓ)) * (∫ a in 0..ℓ, τ * S₀ * β a) =
      basicReproductionNumber (dailyReproduction τ S₀ ν β) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let K : ℝ → ℝ → ℝ := fun ℓ a ↦
    D.indicator (fun q ↦ (ν * Real.exp (-ν * q.1)) * (Set.Ici (0 : ℝ)).indicator β q.2) (ℓ, a)
  have hKm : Measurable (Function.uncurry K) :=
    (((measurable_const.mul (measurable_const.mul measurable_fst).exp).mul
      (hβ.measurable_indicator.comp measurable_snd))).indicator hDm
  let g : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-(ν / 2) * x))
  have hg_int : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(ν / 2) < 0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (ν * g p.1) * g p.2) (volume.prod volume) :=
    (hg_int.const_mul ν).mul_prod hg_int
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine hdom.mono' hKm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨ℓ, a⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair]
    by_cases hp : (ℓ, a) ∈ D
    · have ha0 : 0 ≤ a := hp.1.le
      have hℓ0 : 0 ≤ ℓ := ha0.trans hp.2
      dsimp only [K, g]
      simp only [Set.indicator_of_mem hp, Set.indicator_of_mem (show a ∈ Set.Ici (0 : ℝ) from ha0),
        Set.indicator_of_mem (show ℓ ∈ Set.Ici (0 : ℝ) from hℓ0), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hν.le (Real.exp_nonneg _)) (hβ.nonneg ha0))]
      have hexp : Real.exp (-ν * ℓ) ≤ Real.exp (-(ν / 2) * ℓ) * Real.exp (-(ν / 2) * a) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hp.2])
      have h1 : ν * Real.exp (-ν * ℓ) * β a ≤ ν * Real.exp (-ν * ℓ) :=
        mul_le_of_le_one_right (mul_nonneg hν.le (Real.exp_nonneg _)) (hβ.le_one ha0)
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp hν.le).trans_eq (by ring))
    · dsimp only [K, g]; rw [Set.indicator_of_notMem hp, norm_zero]
      have hg_nn : ∀ x : ℝ, 0 ≤ (Set.Ici (0 : ℝ)).indicator (fun y ↦ Real.exp (-(ν / 2) * y)) x :=
        fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
      exact mul_nonneg (mul_nonneg hν.le (hg_nn ℓ)) (hg_nn a)
  have hLHS : (∫ ℓ in Set.Ici 0, (ν * Real.exp (-ν * ℓ)) * ∫ a in 0..ℓ, β a) =
      ∫ ℓ, ∫ a, K ℓ a := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
    by_cases hℓ : ℓ ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hℓ, intervalIntegral.integral_of_le hℓ,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      by_cases ha : a ∈ Set.Ioc 0 ℓ
      · have hp : (ℓ, a) ∈ D := ⟨ha.1, ha.2⟩
        dsimp only [K]; rw [Set.indicator_of_mem ha, Set.indicator_of_mem hp,
          Set.indicator_of_mem (show a ∈ Set.Ici (0 : ℝ) from ha.1.le)]
      · have hp : (ℓ, a) ∉ D := ha
        dsimp only [K]; rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hp]
    · rw [Set.indicator_of_notMem hℓ]; symm
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a ↦ by
        have hp : (ℓ, a) ∉ D := fun hh ↦ hℓ (hh.1.le.trans hh.2)
        dsimp only [K]; rw [Set.indicator_of_notMem hp]; rfl)
  have hRHS : (∫ a, ∫ ℓ, K ℓ a) = ∫ a in Set.Ici 0, β a * Real.exp (-ν * a) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ha, ← setIntegral_exp_duration_survival hν a,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ici]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
      by_cases hℓ : ℓ ∈ Set.Ici a
      · have hp : (ℓ, a) ∈ D := ⟨ha, hℓ⟩
        dsimp only [K]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem hℓ,
          Set.indicator_of_mem (show a ∈ Set.Ici (0 : ℝ) from ha.out.le), mul_comm]
      · have hp : (ℓ, a) ∉ D := fun hh ↦ hℓ hh.2
        dsimp only [K]; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hℓ]
    · rw [Set.indicator_of_notMem ha]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ℓ ↦ by
        have hp : (ℓ, a) ∉ D := fun hh ↦ ha hh.1
        dsimp only [K]; rw [Set.indicator_of_notMem hp]; rfl)
  have hcore : (∫ ℓ in Set.Ici 0, (ν * Real.exp (-ν * ℓ)) * ∫ a in 0..ℓ, β a) =
      ∫ a in Set.Ici 0, β a * Real.exp (-ν * a) := by
    rw [hLHS, MeasureTheory.integral_integral_swap hK_int, hRHS]
  have hpull : (∫ ℓ in Set.Ici 0, (ν * Real.exp (-ν * ℓ)) * ∫ a in 0..ℓ, τ * S₀ * β a) =
      τ * S₀ * ∫ ℓ in Set.Ici 0, (ν * Real.exp (-ν * ℓ)) * ∫ a in 0..ℓ, β a := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun ℓ _ ↦ ?_
    rw [show (∫ a in 0..ℓ, τ * S₀ * β a) = (τ * S₀) * ∫ a in 0..ℓ, β a by
      simpa only [mul_assoc] using intervalIntegral.integral_const_mul (τ * S₀) β]; ring
  rw [hpull, hcore, basicReproductionNumber_dailyReproduction]

end InvarianceAndIBM

/-! ### 4. End-to-End Single-Cohort Nonlinear Volterra Benchmark Pipelines -/

section BenchmarkPipelines

private lemma singleCohort_benchmark_core {τ₀ : ℝ} {β : ℝ → ℝ} (hτ₀ : 0 < τ₀)
    (hβ : IsAdmissibleInfectiousness β) (hβc : Continuous β) :
    ∃ N : ℝ → ℝ,
      IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ τ₀) β
        (fun t ↦ 10 * reproductionKernel (1 / 9) β (t - 0)) N ∧
      (∀ t ≥ 0, 0 ≤ N t) ∧
      (∀ t ≥ 0, 0 < susceptibleFromFlow 0 (10 ^ 7) N t ∧
        susceptibleFromFlow 0 (10 ^ 7) N t ≤ 10 ^ 7) ∧
      (∀ N', IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ τ₀) β
          (fun t ↦ 10 * reproductionKernel (1 / 9) β (t - 0)) N' → Set.EqOn N' N (Set.Ici 0)) ∧
      IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ τ₀) N
        (reproductionKernel (1 / 9) β) ∧
      ∀ Γ : ℝ → ℝ, ContinuousOn Γ (Set.Ici 0) →
        IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ τ₀) N Γ → ∀ a ≥ 0,
          Γ a = reproductionKernel (1 / 9) β a ∧ β a = Real.exp ((1 / 9) * a) * Γ a := by
  have hτ : IsAdmissibleTransmission 0 (fun _ ↦ τ₀) := isAdmissibleTransmission_const 0 hτ₀.le
  have hΛ_cont : ContinuousOn (fun t ↦ 10 * reproductionKernel (1 / 9) β (t - 0)) (Set.Ici 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 10 * (Real.exp (-(1 / 9) * (t - 0)) * β (t - 0))) :=
      continuous_const.mul ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-(1 / 9) * (t - 0))).mul (hβc.comp (continuous_id.sub continuous_const)))
    exact hcont.continuousOn.congr fun t _ ↦ by rw [reproductionKernel_apply]
  have hΛ_nn : ∀ t ≥ 0, 0 ≤ 10 * reproductionKernel (1 / 9) β (t - 0) := fun t ht ↦
    mul_nonneg (by norm_num) (reproductionKernel_nonneg (1 / 9) hβ (sub_nonneg.mpr ht))
  obtain ⟨N, hsol, hN_nn, hS_bdd, huniq⟩ :=
    exists_isVolterraEpidemicSolution (S₀ := (10 : ℝ) ^ 7) (ν := 1 / 9)
      hτ hβ (by norm_num) (by norm_num) hΛ_cont hΛ_nn
  obtain ⟨hS_pos, hΓ_inv, hΓ_uniq⟩ := reproductionKernel_unique_of_singleCohortVolterra
    (by norm_num) (by norm_num) (by norm_num) hτ (fun _ _ ↦ hτ₀) hβ hβc.continuousOn hsol
  exact ⟨N, hsol, hN_nn, fun t ht ↦ ⟨hS_pos t ht, (hS_bdd t ht).2⟩, huniq, hΓ_inv, hΓ_uniq⟩

/-- End-to-end single-cohort nonlinear Volterra pipeline for `example1Infectiousness`
($t_0 = 0$, $S_0 = 10^7$, $I_0 = 10$, $\nu = 1 / 9$, $\tau = \mathrm{example1CalibratedTau}$,
$R_0 = 11 / 10$): global existence and uniqueness of a continuous nonnegative incidence flow $N$ on
$[0, \infty)$, strict positivity and conservation bound $0 < S(t) \le 10^7$, nonlinear inverse
Volterra solvability by `reproductionKernel (1 / 9) example1Infectiousness`, and exact round-trip
recovery of both the survival-weighted kernel $\Gamma$ and `example1Infectiousness`. -/
theorem example1_singleCohort_pipeline :
    ∃ N : ℝ → ℝ,
      IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ example1CalibratedTau)
        example1Infectiousness
        (fun t ↦ 10 * reproductionKernel (1 / 9) example1Infectiousness (t - 0)) N ∧
      (∀ t ≥ 0, 0 ≤ N t) ∧
      (∀ t ≥ 0, 0 < susceptibleFromFlow 0 (10 ^ 7) N t ∧
        susceptibleFromFlow 0 (10 ^ 7) N t ≤ 10 ^ 7) ∧
      (∀ N', IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ example1CalibratedTau)
          example1Infectiousness
          (fun t ↦ 10 * reproductionKernel (1 / 9) example1Infectiousness (t - 0)) N' →
        Set.EqOn N' N (Set.Ici 0)) ∧
      IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ example1CalibratedTau) N
        (reproductionKernel (1 / 9) example1Infectiousness) ∧
      (∀ Γ : ℝ → ℝ, ContinuousOn Γ (Set.Ici 0) →
        IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ example1CalibratedTau) N Γ →
        ∀ a ≥ 0, Γ a = reproductionKernel (1 / 9) example1Infectiousness a ∧
          example1Infectiousness a = Real.exp ((1 / 9) * a) * Γ a) ∧
      basicReproductionNumber
        (dailyReproduction example1CalibratedTau (10 ^ 7) (1 / 9) example1Infectiousness) =
        11 / 10 := by
  obtain ⟨N, hsol, hN_nn, hS, huniq, hΓ_inv, hΓ_uniq⟩ :=
    singleCohort_benchmark_core example1CalibratedTau_pos isAdmissibleInfectiousness_example1
      continuous_example1Infectiousness
  exact ⟨N, hsol, hN_nn, hS, huniq, hΓ_inv, hΓ_uniq, basicReproductionNumber_example1⟩

/-- End-to-end single-cohort nonlinear Volterra pipeline for `example2Infectiousness`
($t_0 = 0$, $S_0 = 10^7$, $I_0 = 10$, $\nu = 1 / 9$, $\tau = \mathrm{example2CalibratedTau}$,
$R_0 = 11 / 10$, finite horizon $a_+ = 65 / 6$): global existence and uniqueness of a continuous
nonnegative incidence flow $N$ on $[0, \infty)$, strict positivity and conservation bound
$0 < S(t) \le 10^7$, nonlinear inverse Volterra solvability and round-trip recovery of both
`reproductionKernel (1 / 9) example2Infectiousness` and `example2Infectiousness`, the initial-data
independent finite-horizon tail renewal equation on $[65 / 6, \infty)$, and basic reproduction
number $11 / 10$. -/
theorem example2_singleCohort_pipeline :
    ∃ N : ℝ → ℝ,
      IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ example2CalibratedTau)
        example2Infectiousness
        (fun t ↦ 10 * reproductionKernel (1 / 9) example2Infectiousness (t - 0)) N ∧
      (∀ t ≥ 0, 0 ≤ N t) ∧
      (∀ t ≥ 0, 0 < susceptibleFromFlow 0 (10 ^ 7) N t ∧
        susceptibleFromFlow 0 (10 ^ 7) N t ≤ 10 ^ 7) ∧
      (∀ N', IsVolterraEpidemicSolution 0 (10 ^ 7) (1 / 9) (fun _ ↦ example2CalibratedTau)
          example2Infectiousness
          (fun t ↦ 10 * reproductionKernel (1 / 9) example2Infectiousness (t - 0)) N' →
        Set.EqOn N' N (Set.Ici 0)) ∧
      IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ example2CalibratedTau) N
        (reproductionKernel (1 / 9) example2Infectiousness) ∧
      (∀ Γ : ℝ → ℝ, ContinuousOn Γ (Set.Ici 0) →
        IsNonlinearInverseKernelSolution 0 (10 ^ 7) 10 (fun _ ↦ example2CalibratedTau) N Γ →
        ∀ a ≥ 0, Γ a = reproductionKernel (1 / 9) example2Infectiousness a ∧
          example2Infectiousness a = Real.exp ((1 / 9) * a) * Γ a) ∧
      (∀ t ≥ 65 / 6, N t = example2CalibratedTau * susceptibleFromFlow 0 (10 ^ 7) N t *
        ∫ a in 0..(65 / 6), reproductionKernel (1 / 9) example2Infectiousness a * N (t - a)) ∧
      basicReproductionNumber
        (dailyReproduction example2CalibratedTau (10 ^ 7) (1 / 9) example2Infectiousness) =
        11 / 10 := by
  obtain ⟨N, hsol, hN_nn, hS, huniq, hΓ_inv, hΓ_uniq⟩ :=
    singleCohort_benchmark_core example2CalibratedTau_pos isAdmissibleInfectiousness_example2
      continuous_example2Infectiousness
  have hsupp_Γ : ∀ a ≥ (65 / 6 : ℝ),
      reproductionKernel (1 / 9) example2Infectiousness a = 0 := fun a ha ↦ by
    rw [reproductionKernel_apply, example2Infectiousness_eq_zero_of_mem_Ici ha, mul_zero]
  have htail : ∀ t ≥ (65 / 6 : ℝ), N t =
      example2CalibratedTau * susceptibleFromFlow 0 (10 ^ 7) N t *
        ∫ a in 0..(65 / 6), reproductionKernel (1 / 9) example2Infectiousness a * N (t - a) :=
    fun t ht ↦ (nonlinearInverse_tail_eq_of_support_le (by norm_num) hsupp_Γ (by norm_num) hΓ_inv
      (by linarith) example2CalibratedTau_pos.ne' (hS t (by linarith)).1.ne').2
  exact ⟨N, hsol, hN_nn, hS, huniq, hΓ_inv, hΓ_uniq, htail, basicReproductionNumber_example2⟩

end BenchmarkPipelines

end Papers.arxiv_2205_15634

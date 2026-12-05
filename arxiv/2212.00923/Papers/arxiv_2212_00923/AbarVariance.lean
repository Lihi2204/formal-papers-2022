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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2212_00923.AbarMean
public import Papers.arxiv_2212_00923.AbarPlus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Density

/-!
# The Abar Second Moment and Variance: Closed Forms and Parameter Asymptotics

This module formalizes Section II, Eqs. (7) and (8), the asymptotic regimes `a / σ → 0` and
`a / σ → ∞`, and Section III.C, Eqs. (17) and (18) (the Abar+ mean and variance
`4 * a^2 * σ^2 + 6 * σ^4`) (`AzimiPDF_arXiv.tex`) of `arXiv:2212.00923v6`.

For parameters `a ≥ 0` and `σ > 0`, a random variable `Y` distributed according to
`abarMeasure a σ` has closed-form second moment and variance:
- Second moment (Eq. (7)):
  `E_{a,σ}[Y^2] = ∫_0^∞ y^2 f_{a,σ}(y) dy = 3 σ^2 + a^2`,
  derived for `a > 0` by substituting `t = (y ∓ a) / (√2 σ)` into the two Gaussian tail integrals
  `∫_{-a/(√2 σ)}^∞ ((√2 σ t + a)^3 / (√π a)) e^{-t^2} dt`
  `- ∫_{a/(√2 σ)}^∞ ((√2 σ t - a)^3 / (√π a)) e^{-t^2} dt`.
  By the squaring pushforward `abarMeasure_map_sq`, `3 σ^2 + a^2` is also the mean of
  `abarPlusMeasure a σ`.
- Variance (Eq. (8)):
  `Var_{a,σ}(Y) = E_{a,σ}[Y^2] - E_{a,σ}[Y]^2 = 3 σ^2 + a^2 - abarMean a σ ^ 2`,
  which expands for `a > 0` to the four-term formula in Eq. (8), converges to
  `(3 - 8 / π) σ^2` as `a → 0`, and satisfies
  `Var_{a,σ}(Y) - (3 σ^2 + a^2 - (a + σ^2 / a)^2) → 0` and `Var_{a,σ}(Y) → σ^2` as `a → ∞`.

## Main declarations

- `Papers.«arxiv-2212.00923».integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi`,
  `Papers.«arxiv-2212.00923».integral_Ioi_zero_sq_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integral_sq_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integrable_sq_abarMeasure`,
  `Papers.«arxiv-2212.00923».memLp_id_two_abarMeasure`,
  `Papers.«arxiv-2212.00923».integral_sq_abarMeasure`,
  `Papers.«arxiv-2212.00923».integral_id_abarPlusMeasure`: second moment
  `E_{a,σ}[Y^2] = 3 σ^2 + a^2` and its Gaussian substitution derivation (Eq. (7)).
- `Papers.«arxiv-2212.00923».abarVariance`,
  `Papers.«arxiv-2212.00923».abarVariance_of_ne_zero`,
  `Papers.«arxiv-2212.00923».abarVariance_of_pos`,
  `Papers.«arxiv-2212.00923».abarVariance_zero_left`,
  `Papers.«arxiv-2212.00923».variance_id_abarMeasure`,
  `Papers.«arxiv-2212.00923».abarVariance_nonneg`: closed-form variance of the Abar distribution
  (Eq. (8)).
- `Papers.«arxiv-2212.00923».tendsto_abarVariance_zero`,
  `Papers.«arxiv-2212.00923».three_mul_sq_add_sq_sub_add_div_sq`,
  `Papers.«arxiv-2212.00923».tendsto_abarVariance_sub_atTop`,
  `Papers.«arxiv-2212.00923».tendsto_abarVariance_atTop`: `a → 0` and `a → ∞` asymptotics of the
  Abar variance.
- `Papers.«arxiv-2212.00923».integral_pow_four_abarMeasure`,
  `Papers.«arxiv-2212.00923».integral_sq_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».abarPlusVariance`,
  `Papers.«arxiv-2212.00923».variance_id_abarPlusMeasure`: fourth moment of `abarMeasure`, second
  moment of `abarPlusMeasure`, and closed-form variance `4 * a^2 * σ^2 + 6 * σ^4` of
  `abarPlusMeasure` (Eq. (18)).

## Source correspondence

- Section II, Eq. (7) (`AzimiPDF_arXiv.tex`):
  `integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi`, `integral_Ioi_zero_sq_mul_abarPDFReal`,
  `integral_sq_mul_abarPDFReal`, `integral_sq_abarMeasure`, `integral_id_abarPlusMeasure`.
- Section II, Eq. (8) and variance asymptotics (`AzimiPDF_arXiv.tex`):
  `abarVariance`, `abarVariance_of_pos`, `variance_id_abarMeasure`, `abarVariance_zero_left`,
  `tendsto_abarVariance_zero`, `three_mul_sq_add_sq_sub_add_div_sq`,
  `tendsto_abarVariance_sub_atTop`, `tendsto_abarVariance_atTop`.
- Section III.C, Eqs. (17)–(18) (`AzimiPDF_arXiv.tex`):
  `integral_id_abarPlusMeasure`, `integral_sq_abarPlusMeasure`, `abarPlusVariance`,
  `variance_id_abarPlusMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-! ### Section 1: Second moment of the Abar distribution (Eq. (7)) -/

private theorem tendsto_self_atTop : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id

private theorem hasDerivAt_neg_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * t)) t := by
  have h := ((hasDerivAt_id t).fun_pow 2).const_mul (-1 : ℝ)
  simpa [neg_one_mul] using h

private theorem hasDerivAt_quartic_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        (3 / 2 : ℝ) * ((√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2)) -
          (u ^ 3 / 2) * exp (-u ^ 2))
      (t ^ 4 * exp (-t ^ 2)) t := by
  have h1 := (hasDerivAt_sq_mul_exp_neg_sq_antideriv t).const_mul (3 / 2 : ℝ)
  have h2 := (((hasDerivAt_id t).fun_pow 3).div_const 2).mul (hasDerivAt_neg_sq t).exp
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

private theorem tendsto_sq_mul_exp_neg_sq_antideriv_atTop :
    Tendsto
      (fun u : ℝ ↦ (√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2))
      atTop (𝓝 (√π / 4)) := by
  have ha : Tendsto (fun u : ℝ ↦ (√π / 4) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 4)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 4)
  have hb : Tendsto (fun u : ℝ ↦ (u / 2) * exp (-u ^ 2)) atTop (𝓝 0) := by
    have hmul := tendsto_id_mul_exp_neg_sq_atTop.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hmul
    exact hmul.congr fun u ↦ by ring
  simpa using ha.sub hb

private theorem tendsto_quartic_mul_exp_neg_sq_antideriv_atTop :
    Tendsto
      (fun u : ℝ ↦
        (3 / 2 : ℝ) * ((√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2)) -
          (u ^ 3 / 2) * exp (-u ^ 2))
      atTop (𝓝 (3 * √π / 8)) := by
  have h1 := tendsto_sq_mul_exp_neg_sq_antideriv_atTop
  have h2 : Tendsto (fun u : ℝ ↦ (u ^ 3 / 2) * exp (-u ^ 2)) atTop (𝓝 0) := by
    have hmul := (tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hmul
    exact hmul.congr fun u ↦ by ring
  have htot := (h1.const_mul (3 / 2 : ℝ)).sub h2
  convert htot using 2
  ring

/-- Antiderivative combination used in Eq. (7) for `t ↦ (√2 σ t + b)^3 * exp (-t^2)`. -/
def secondMomentCubicAntideriv (σ b t : ℝ) : ℝ :=
  2 * √2 * σ ^ 3 * (-(exp (-t ^ 2) / 2) * (t ^ 2 + 1)) +
    6 * σ ^ 2 * b * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) +
    3 * √2 * σ * b ^ 2 * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
    b ^ 3 * ((√π / 2) * (1 - TauCeti.Real.erfc t))

/-- Derivative of `secondMomentCubicAntideriv σ b` is
`t ↦ (√2 * σ * t + b)^3 * exp (-t^2)`. -/
theorem hasDerivAt_secondMomentCubicAntideriv (σ b t : ℝ) :
    HasDerivAt (secondMomentCubicAntideriv σ b)
      ((√2 * σ * t + b) ^ 3 * exp (-t ^ 2)) t := by
  unfold secondMomentCubicAntideriv
  have h1 := (hasDerivAt_cube_mul_exp_neg_sq_antideriv t).const_mul (2 * √2 * σ ^ 3)
  have h2 := (hasDerivAt_sq_mul_exp_neg_sq_antideriv t).const_mul (6 * σ ^ 2 * b)
  have h3 := (hasDerivAt_mul_exp_neg_sq_antideriv t).const_mul (3 * √2 * σ * b ^ 2)
  have h4 := (hasDerivAt_erfc_antideriv t).const_mul (b ^ 3)
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc
    2 * √2 * σ ^ 3 * (t ^ 3 * exp (-t ^ 2)) +
        6 * σ ^ 2 * b * (t ^ 2 * exp (-t ^ 2)) +
        3 * √2 * σ * b ^ 2 * (t * exp (-t ^ 2)) +
        b ^ 3 * exp (-t ^ 2) =
      (√2 ^ 2 * √2 * σ ^ 3 * t ^ 3 + 3 * √2 ^ 2 * σ ^ 2 * b * t ^ 2 +
        3 * √2 * σ * b ^ 2 * t + b ^ 3) * exp (-t ^ 2) := by
        rw [h2sq]
        ring
    _ = (√2 * σ * t + b) ^ 3 * exp (-t ^ 2) := by ring

/-- The cubic Gaussian integrand `t ↦ (√2 * σ * t + b)^3 * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_secondMomentCubicIntegrand (σ b : ℝ) :
    Integrable (fun t : ℝ ↦ (√2 * σ * t + b) ^ 3 * exp (-t ^ 2)) := by
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrew : (fun t : ℝ ↦ (√2 * σ * t + b) ^ 3 * exp (-t ^ 2)) =
      fun t : ℝ ↦
        (2 * √2 * σ ^ 3) * (t ^ 3 * exp (-t ^ 2)) +
          (6 * σ ^ 2 * b) * (t ^ 2 * exp (-t ^ 2)) +
          (3 * √2 * σ * b ^ 2) * (t * exp (-t ^ 2)) +
          b ^ 3 * exp (-t ^ 2) := by
    ext t
    calc
      (√2 * σ * t + b) ^ 3 * exp (-t ^ 2) =
        (√2 ^ 2 * √2 * σ ^ 3 * t ^ 3 + 3 * √2 ^ 2 * σ ^ 2 * b * t ^ 2 +
          3 * √2 * σ * b ^ 2 * t + b ^ 3) * exp (-t ^ 2) := by ring
      _ = (2 * √2 * σ ^ 3) * (t ^ 3 * exp (-t ^ 2)) +
          (6 * σ ^ 2 * b) * (t ^ 2 * exp (-t ^ 2)) +
          (3 * √2 * σ * b ^ 2) * (t * exp (-t ^ 2)) +
          b ^ 3 * exp (-t ^ 2) := by
        rw [h2sq]
        ring
  rw [hrew]
  exact (((integrable_cube_mul_exp_neg_sq.const_mul _).add
    (integrable_sq_mul_exp_neg_sq.const_mul _)).add
    (integrable_mul_exp_neg_sq.const_mul _)).add
    (integrable_exp_neg_sq.const_mul _)

/-- As `t → ∞`, `secondMomentCubicAntideriv σ b t` converges to
`(√π / 2) * (3 * σ^2 * b + b^3)`. -/
theorem tendsto_secondMomentCubicAntideriv_atTop (σ b : ℝ) :
    Tendsto (secondMomentCubicAntideriv σ b) atTop
      (𝓝 ((√π / 2) * (3 * σ ^ 2 * b + b ^ 3))) := by
  unfold secondMomentCubicAntideriv
  have h1 := tendsto_sq_add_one_mul_exp_neg_sq_atTop.const_mul (2 * √2 * σ ^ 3)
  have h2 := tendsto_sq_mul_exp_neg_sq_antideriv_atTop
  have h3 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have h4 : Tendsto (fun u : ℝ ↦ (√π / 2) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 2)
  have htot := (((h1.add (h2.const_mul (6 * σ ^ 2 * b))).add
    (h3.const_mul (3 * √2 * σ * b ^ 2))).add (h4.const_mul (b ^ 3)))
  convert htot using 2
  ring

private theorem secondMoment_term_rewrite {σ : ℝ} (hσ : 0 < σ) (b y : ℝ) :
    (1 / (√2 * σ)) * ((√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 3 *
      exp (-((y - b) / (√2 * σ)) ^ 2)) =
      (y ^ 3 / (√2 * σ)) * exp (-(y - b) ^ 2 / (2 * σ ^ 2)) := by
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  have hsq : -((y - b) / (√2 * σ)) ^ 2 = -(y - b) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hlin, hsq]
  ring

private theorem secondMoment_term_nonneg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    ∀ y ∈ Ioi (0 : ℝ),
      0 ≤ (√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 3 * exp (-((y - b) / (√2 * σ)) ^ 2) := by
  intro y (hy : 0 < y)
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  rw [hlin]
  positivity

private theorem secondMoment_zero_term_rewrite {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    √(2 / π) * (y ^ 4 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2)) =
      (8 * σ ^ 2 / √π) *
        ((1 / (√2 * σ)) * ((y / (√2 * σ)) ^ 4 * exp (-(y / (√2 * σ)) ^ 2))) := by
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hσne : σ ≠ 0 := hσ.ne'
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq : -(y / (√2 * σ)) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, h2sq]
    ring
  have hquar : (y / (√2 * σ)) ^ 4 = y ^ 4 / (4 * σ ^ 4) := by
    rw [div_pow, mul_pow]
    have hc4 : √2 ^ 4 = 4 := by
      calc
        √2 ^ 4 = (√2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [h2sq]; norm_num
    rw [hc4]
  rw [hsq, hquar, Real.sqrt_div zero_le_two]
  field_simp
  linear_combination 4 * y ^ 4 * h2sq

/-- Gaussian substitution decomposition of the Abar second-moment integral (Section II, Eq. (7),
`AzimiPDF_arXiv.tex`): for `a ≠ 0` and `σ > 0`,
`∫_0^∞ y^2 f_{a,σ}(y) dy = ∫_{-a/(√2 σ)}^∞ ((√2 σ t + a)^3 / (√π a)) e^{-t^2} dt`
`- ∫_{a/(√2 σ)}^∞ ((√2 σ t - a)^3 / (√π a)) e^{-t^2} dt`. -/
theorem integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), y ^ 2 * abarPDFReal a σ y) =
      (∫ t in Ioi (-a / (√2 * σ)), ((√2 * σ * t + a) ^ 3 / (√π * a)) * exp (-t ^ 2)) -
        (∫ t in Ioi (a / (√2 * σ)), ((√2 * σ * t - a) ^ 3 / (√π * a)) * exp (-t ^ 2)) := by
  have hpos := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
    (hasDerivAt_secondMomentCubicAntideriv σ a) (integrable_secondMomentCubicIntegrand σ a)
    (tendsto_secondMomentCubicAntideriv_atTop σ a) (secondMoment_term_nonneg hσ a)
  have hneg := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
    (hasDerivAt_secondMomentCubicAntideriv σ (-a)) (integrable_secondMomentCubicIntegrand σ (-a))
    (tendsto_secondMomentCubicAntideriv_atTop σ (-a)) (secondMoment_term_nonneg hσ (-a))
  have hint1 : IntegrableOn
      (fun y : ℝ ↦ (y ^ 3 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
    hpos.1.congr_fun (fun y _ ↦ secondMoment_term_rewrite hσ a y) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ (y ^ 3 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
    refine hneg.1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simpa [sub_neg_eq_add] using secondMoment_term_rewrite hσ (-a) y
  have hcongr : EqOn (fun y : ℝ ↦ y ^ 2 * abarPDFReal a σ y)
      (fun y : ℝ ↦ (1 / (√π * a)) *
        ((y ^ 3 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
          (y ^ 3 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [abarPDFReal_of_ne_zero ha hσ hy.le, Real.sqrt_mul zero_le_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint2]
  have heq1 : (∫ y in Ioi (0 : ℝ), (y ^ 3 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi (-a / (√2 * σ)), (√2 * σ * t + a) ^ 3 * exp (-t ^ 2) := by
    rw [← hpos.2.1]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (secondMoment_term_rewrite hσ a y).symm
  have heq2 : (∫ y in Ioi (0 : ℝ), (y ^ 3 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi (a / (√2 * σ)), (√2 * σ * t - a) ^ 3 * exp (-t ^ 2) := by
    have hlim : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
    have hsub := hneg.2.1
    rw [hlim] at hsub
    have hrew_t : (fun t : ℝ ↦ (√2 * σ * t + -a) ^ 3 * exp (-t ^ 2)) =
        fun t : ℝ ↦ (√2 * σ * t - a) ^ 3 * exp (-t ^ 2) := by
      ext t
      ring
    rw [hrew_t] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simpa [sub_neg_eq_add] using (secondMoment_term_rewrite hσ (-a) y).symm
  rw [heq1, heq2, mul_sub]
  congr 1 <;>
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y^2 * abarPDFReal a σ y` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_abarPDFReal_Ioi {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2 * abarPDFReal a σ y) (Ioi 0) := by
  by_cases hσ : 0 < σ
  swap
  · refine integrableOn_zero.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [abarPDFReal_of_scale_nonpos (not_lt.mp hσ)]
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_quartic_mul_exp_neg_sq_antideriv (integrable_pow_mul_exp_neg_sq 4)
      tendsto_quartic_mul_exp_neg_sq_antideriv_atTop
      (fun y (hy : 0 < y) ↦ by positivity)).1
    have hmul : IntegrableOn
        (fun y : ℝ ↦ (8 * σ ^ 2 / √π) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 4 * exp (-((y - 0) / (√2 * σ)) ^ 2))))
        (Ioi 0) := h0.const_mul (8 * σ ^ 2 / √π)
    refine hmul.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← secondMoment_zero_term_rewrite hσ y]
    ring
  · have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_secondMomentCubicAntideriv σ a) (integrable_secondMomentCubicIntegrand σ a)
      (tendsto_secondMomentCubicAntideriv_atTop σ a) (secondMoment_term_nonneg hσ a)).1
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_secondMomentCubicAntideriv σ (-a)) (integrable_secondMomentCubicIntegrand σ (-a))
      (tendsto_secondMomentCubicAntideriv_atTop σ (-a)) (secondMoment_term_nonneg hσ (-a))).1
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 3 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
      hpos.congr_fun (fun y _ ↦ secondMoment_term_rewrite hσ a y) measurableSet_Ioi
    have hint2 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 3 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
      refine hneg.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simpa [sub_neg_eq_add] using secondMoment_term_rewrite hσ (-a) y
    have hcomb : IntegrableOn
        (fun y : ℝ ↦ (1 / (√π * a)) *
          ((y ^ 3 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
            (y ^ 3 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))))
        (Ioi 0) := (hint1.sub hint2).const_mul (1 / (√π * a))
    refine hcomb.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abarPDFReal_of_ne_zero ha0 hσ hy.le, Real.sqrt_mul zero_le_two]
    ring

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y^2 * abarPDFReal a σ y` is integrable over `ℝ`. -/
theorem integrable_sq_mul_abarPDFReal {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2 * abarPDFReal a σ y) := by
  have hIic : IntegrableOn (fun y : ℝ ↦ y ^ 2 * abarPDFReal a σ y) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    simp [abarPDFReal_of_nonpos hy]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union (integrableOn_sq_mul_abarPDFReal_Ioi ha σ)

/-- The squaring function `y ↦ y^2` is integrable under `abarMeasure a σ` for all `a ≥ 0` and
`σ ∈ ℝ`. -/
theorem integrable_sq_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (abarMeasure a σ) := by
  have hwd : abarMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPDFReal a σ y) := by
    rw [abarMeasure_def]
    congr 1
    ext y
    exact abarPDF_def a σ y
  rw [hwd,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_abarPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPDFReal_nonneg ha σ))]
  refine (integrable_sq_mul_abarPDFReal ha σ).congr (.of_forall fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  ring

/-- The identity function belongs to `L^2(abarMeasure a σ)` for all `a ≥ 0` and `σ ∈ ℝ`. -/
theorem memLp_id_two_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    MemLp id 2 (abarMeasure a σ) :=
  (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr
    (integrable_sq_abarMeasure ha σ)

/-- Over `(0, ∞)`, `∫ y in Ioi 0, y^2 * abarPDFReal a σ y = 3 * σ^2 + a^2` for all `a ≥ 0` and
`σ > 0` (Section II, Eq. (7)). -/
theorem integral_Ioi_zero_sq_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), y ^ 2 * abarPDFReal a σ y) = 3 * σ ^ 2 + a ^ 2 := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_quartic_mul_exp_neg_sq_antideriv (integrable_pow_mul_exp_neg_sq 4)
      tendsto_quartic_mul_exp_neg_sq_antideriv_atTop
      (fun y (hy : 0 < y) ↦ by positivity)
    have hcongr : EqOn (fun y : ℝ ↦ y ^ 2 * abarPDFReal 0 σ y)
        (fun y : ℝ ↦ (8 * σ ^ 2 / √π) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 4 *
            exp (-((y - 0) / (√2 * σ)) ^ 2)))) (Ioi 0) := by
      intro y (hy : 0 < y)
      dsimp only
      rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← secondMoment_zero_term_rewrite hσ y]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      h0.2.1, h0.2.2]
    simp only [neg_zero, zero_div, TauCeti.Real.erfc_zero, sub_self, mul_zero, zero_mul,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
    ring
  · rw [integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi ha0 hσ]
    have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_secondMomentCubicAntideriv σ a) (integrable_secondMomentCubicIntegrand σ a)
      (tendsto_secondMomentCubicAntideriv_atTop σ a) (secondMoment_term_nonneg hσ a)).2.2
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_secondMomentCubicAntideriv σ (-a)) (integrable_secondMomentCubicIntegrand σ (-a))
      (tendsto_secondMomentCubicAntideriv_atTop σ (-a)) (secondMoment_term_nonneg hσ (-a))).2.2
    have hrew1 :
        (∫ t in Ioi (-a / (√2 * σ)), ((√2 * σ * t + a) ^ 3 / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-a / (√2 * σ)), (√2 * σ * t + a) ^ 3 * exp (-t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    have hrew2 :
        (∫ t in Ioi (a / (√2 * σ)), ((√2 * σ * t - a) ^ 3 / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-(-a) / (√2 * σ)),
            (√2 * σ * t + -a) ^ 3 * exp (-t ^ 2) := by
      have hlim : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
      rw [hlim, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hrew1, hrew2, hpos, hneg]
    unfold secondMomentCubicAntideriv
    have harg : -a / (√2 * σ) = -(a / (√2 * σ)) := neg_div _ _
    have harg2 : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
    rw [harg, harg2, TauCeti.Real.erfc_neg, neg_sq]
    field_simp
    ring

/-- Over `ℝ`, `∫ y, y^2 * abarPDFReal a σ y = 3 * σ^2 + a^2` for all `a ≥ 0` and `σ > 0`
(Section II, Eq. (7)). -/
theorem integral_sq_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ^ 2 * abarPDFReal a σ y) = 3 * σ ^ 2 + a ^ 2 := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), y ^ 2 * abarPDFReal a σ y = 0 := fun y hy ↦ by
    rw [abarPDFReal_of_nonpos (not_lt.mp hy), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_sq_mul_abarPDFReal ha hσ]

/-- The second moment `∫ y, y^2 ∂(abarMeasure a σ)` equals `3 * σ^2 + a^2` for all `a ≥ 0` and
`σ > 0` (Section II, Eq. (7)). -/
theorem integral_sq_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ^ 2 ∂abarMeasure a σ) = 3 * σ ^ 2 + a ^ 2 := by
  have hwd : abarMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPDFReal a σ y) := by
    rw [abarMeasure_def]
    congr 1
    ext y
    exact abarPDF_def a σ y
  rw [hwd,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_abarPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPDFReal_nonneg ha σ))]
  simp_rw [smul_eq_mul, mul_comm (abarPDFReal a σ _)]
  exact integral_sq_mul_abarPDFReal ha hσ

/-- By the squaring pushforward `abarMeasure_map_sq`, the mean of `abarPlusMeasure a σ` is
`3 * σ^2 + a^2` for all `a ≥ 0` and `σ > 0`. -/
theorem integral_id_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ∂abarPlusMeasure a σ) = 3 * σ ^ 2 + a ^ 2 := by
  rw [← abarMeasure_map_sq ha hσ,
    integral_map (by fun_prop : AEMeasurable (fun y : ℝ ↦ y ^ 2) _)
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y) _),
    integral_sq_abarMeasure ha hσ]

/-! ### Section 2: Variance of the Abar distribution and asymptotics (Eq. (8)) -/

/-- The closed-form variance `Var_{a,σ}(Y) = E_{a,σ}[Y^2] - E_{a,σ}[Y]^2` of the Abar distribution
(Section II, Eq. (8)). Outside `0 < σ` it vanishes. -/
def abarVariance (a σ : ℝ) : ℝ :=
  if 0 < σ then 3 * σ ^ 2 + a ^ 2 - abarMean a σ ^ 2 else 0

/-- Defining formula for `abarVariance`. -/
theorem abarVariance_def (a σ : ℝ) :
    abarVariance a σ = if 0 < σ then 3 * σ ^ 2 + a ^ 2 - abarMean a σ ^ 2 else 0 := by
  rw [abarVariance]

/-- For `σ > 0`, `abarVariance a σ = 3 * σ^2 + a^2 - abarMean a σ ^ 2`. -/
theorem abarVariance_of_scale_pos {a σ : ℝ} (hσ : 0 < σ) :
    abarVariance a σ = 3 * σ ^ 2 + a ^ 2 - abarMean a σ ^ 2 := by
  simp [abarVariance, hσ]

/-- For `a ≠ 0` and `σ > 0`, `abarVariance a σ` expands to the four-term formula in Section II,
Eq. (8) (`AzimiPDF_arXiv.tex`). -/
theorem abarVariance_of_ne_zero {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) :
    abarVariance a σ =
      3 * σ ^ 2 + a ^ 2 -
        (a + σ ^ 2 / a) ^ 2 * (1 - TauCeti.Real.erfc (a / (√2 * σ))) ^ 2 -
        (2 / π) * σ ^ 2 * exp (-a ^ 2 / σ ^ 2) -
        2 * √(2 / π) * σ * (a + σ ^ 2 / a) *
          (1 - TauCeti.Real.erfc (a / (√2 * σ))) * exp (-a ^ 2 / (2 * σ ^ 2)) := by
  rw [abarVariance_of_scale_pos hσ, abarMean_of_ne_zero ha hσ]
  have hsqrt_sq : √(2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hexp_sq : exp (-a ^ 2 / (2 * σ ^ 2)) ^ 2 = exp (-a ^ 2 / σ ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    3 * σ ^ 2 + a ^ 2 -
        ((a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
          √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2))) ^ 2 =
      3 * σ ^ 2 + a ^ 2 -
        (a + σ ^ 2 / a) ^ 2 * (1 - TauCeti.Real.erfc (a / (√2 * σ))) ^ 2 -
        √(2 / π) ^ 2 * σ ^ 2 * exp (-a ^ 2 / (2 * σ ^ 2)) ^ 2 -
        2 * √(2 / π) * σ * (a + σ ^ 2 / a) *
          (1 - TauCeti.Real.erfc (a / (√2 * σ))) * exp (-a ^ 2 / (2 * σ ^ 2)) := by ring
    _ = 3 * σ ^ 2 + a ^ 2 -
        (a + σ ^ 2 / a) ^ 2 * (1 - TauCeti.Real.erfc (a / (√2 * σ))) ^ 2 -
        (2 / π) * σ ^ 2 * exp (-a ^ 2 / σ ^ 2) -
        2 * √(2 / π) * σ * (a + σ ^ 2 / a) *
          (1 - TauCeti.Real.erfc (a / (√2 * σ))) * exp (-a ^ 2 / (2 * σ ^ 2)) := by
      rw [hsqrt_sq, hexp_sq]

/-- For `a > 0` and `σ > 0`, `abarVariance a σ` is given by Eq. (8). -/
theorem abarVariance_of_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    abarVariance a σ =
      3 * σ ^ 2 + a ^ 2 -
        (a + σ ^ 2 / a) ^ 2 * (1 - TauCeti.Real.erfc (a / (√2 * σ))) ^ 2 -
        (2 / π) * σ ^ 2 * exp (-a ^ 2 / σ ^ 2) -
        2 * √(2 / π) * σ * (a + σ ^ 2 / a) *
          (1 - TauCeti.Real.erfc (a / (√2 * σ))) * exp (-a ^ 2 / (2 * σ ^ 2)) :=
  abarVariance_of_ne_zero ha.ne' hσ

/-- At `a = 0` and `σ > 0`, `abarVariance 0 σ = (3 - 8 / π) * σ^2` (`AzimiPDF_arXiv.tex`). -/
@[simp]
theorem abarVariance_zero_left {σ : ℝ} (hσ : 0 < σ) :
    abarVariance 0 σ = (3 - 8 / π) * σ ^ 2 := by
  rw [abarVariance_of_scale_pos hσ, abarMean_zero_left hσ]
  have hsqrt_sq : √(2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  calc
    3 * σ ^ 2 + 0 ^ 2 - (2 * √(2 / π) * σ) ^ 2 =
      (3 - 4 * √(2 / π) ^ 2) * σ ^ 2 := by ring
    _ = (3 - 8 / π) * σ ^ 2 := by
      rw [hsqrt_sq]
      ring

/-- The variance `variance id (abarMeasure a σ)` equals `abarVariance a σ` for all `a ≥ 0` and
`σ > 0` (Section II, Eq. (8)). -/
theorem variance_id_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    variance id (abarMeasure a σ) = abarVariance a σ := by
  let _ := isProbabilityMeasure_abarMeasure ha hσ
  rw [variance_eq_sub (memLp_id_two_abarMeasure ha σ), abarVariance_of_scale_pos hσ,
    ← integral_sq_abarMeasure ha hσ, ← integral_id_abarMeasure ha hσ]
  rfl

/-- `abarVariance a σ` is nonnegative for all `a ≥ 0` and `σ ∈ ℝ`. -/
theorem abarVariance_nonneg {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) : 0 ≤ abarVariance a σ := by
  by_cases hσ : 0 < σ
  · rw [← variance_id_abarMeasure ha hσ]
    exact variance_nonneg id (abarMeasure a σ)
  · simp [abarVariance, hσ]

/-- As `a → 0`, `abarVariance a σ` converges to `(3 - 8 / π) * σ^2 = abarVariance 0 σ`
(`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarVariance_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun a : ℝ ↦ abarVariance a σ) (𝓝 0) (𝓝 ((3 - 8 / π) * σ ^ 2)) := by
  have h1 : Tendsto (fun a : ℝ ↦ 3 * σ ^ 2 + a ^ 2) (𝓝 0) (𝓝 (3 * σ ^ 2 + 0 ^ 2)) :=
    ((continuous_const.add (continuous_pow 2)).tendsto 0)
  have h2 : Tendsto (fun a : ℝ ↦ abarMean a σ ^ 2) (𝓝 0) (𝓝 ((2 * √(2 / π) * σ) ^ 2)) :=
    (tendsto_abarMean_zero hσ).pow 2
  have hsub := h1.sub h2
  have htarget : 3 * σ ^ 2 + 0 ^ 2 - (2 * √(2 / π) * σ) ^ 2 = (3 - 8 / π) * σ ^ 2 := by
    have hsqrt_sq : √(2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
    calc
      3 * σ ^ 2 + 0 ^ 2 - (2 * √(2 / π) * σ) ^ 2 =
        (3 - 4 * √(2 / π) ^ 2) * σ ^ 2 := by ring
      _ = (3 - 8 / π) * σ ^ 2 := by
        rw [hsqrt_sq]
        ring
  rw [htarget] at hsub
  refine hsub.congr fun a ↦ (abarVariance_of_scale_pos hσ).symm

/-- Algebraic identity for the large-`a` expansion of the variance (`AzimiPDF_arXiv.tex`):
for `a ≠ 0`, `3 * σ^2 + a^2 - (a + σ^2 / a)^2 = σ^2 * (1 - σ^2 / a^2)`. -/
theorem three_mul_sq_add_sq_sub_add_div_sq {a : ℝ} (ha : a ≠ 0) (σ : ℝ) :
    3 * σ ^ 2 + a ^ 2 - (a + σ ^ 2 / a) ^ 2 = σ ^ 2 * (1 - σ ^ 2 / a ^ 2) := by
  field_simp
  ring

/-- As `a → ∞`, `abarVariance a σ - (3 * σ^2 + a^2 - (a + σ^2 / a)^2) → 0`
(`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarVariance_sub_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun a : ℝ ↦ abarVariance a σ - (3 * σ ^ 2 + a ^ 2 - (a + σ ^ 2 / a) ^ 2))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun a : ℝ ↦ a / (√2 * σ)) atTop atTop :=
    tendsto_self_atTop.atTop_div_const (by positivity)
  have hd1 : Tendsto
      (fun a : ℝ ↦ σ ^ 2 * TauCeti.Real.erfc (a / (√2 * σ)))
      atTop (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hlin).const_mul (σ ^ 2)
  have hd3 : Tendsto
      (fun a : ℝ ↦ √(2 / π) * (√2 * σ ^ 2) *
        ((a / (√2 * σ)) * exp (-(a / (√2 * σ)) ^ 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_id_mul_exp_neg_sq_atTop.comp hlin).const_mul (√(2 / π) * (√2 * σ ^ 2))
  have hm1 : Tendsto
      (fun a : ℝ ↦ a * (abarMean a σ - (a + σ ^ 2 / a)))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun a : ℝ ↦ (√2 * σ) ^ 2 * ((a / (√2 * σ)) ^ 2 * TauCeti.Real.erfc (a / (√2 * σ))))
        atTop (𝓝 0) := by
      have hpow := tendsto_pow_mul_erfc_atTop 2
      simpa using (hpow.comp hlin).const_mul ((√2 * σ) ^ 2)
    have hcomb := (hd3.sub h1).sub hd1
    rw [sub_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    rw [abarMean_of_pos ha hσ]
    have hane : a ≠ 0 := ha.ne'
    have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hσne : σ ≠ 0 := hσ.ne'
    have hsq : -(a / (√2 * σ)) ^ 2 = -a ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hsq]
    field_simp
    ring
  have hm2 : Tendsto
      (fun a : ℝ ↦ (σ ^ 2 / a) * (abarMean a σ - (a + σ ^ 2 / a)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ σ ^ 2 / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_self_atTop
    simpa using h1.mul (tendsto_abarMean_sub_add_div_atTop hσ)
  have hm_sq : Tendsto
      (fun a : ℝ ↦ (abarMean a σ - (a + σ ^ 2 / a)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_abarMean_sub_add_div_atTop hσ).pow 2
  have htot := (((hm1.add hm2).const_mul (-2 : ℝ)).sub hm_sq)
  rw [add_zero, mul_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [abarVariance_of_scale_pos hσ]
  ring

/-- As `a → ∞`, the Abar variance `abarVariance a σ` converges to `σ^2`
(`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarVariance_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun a : ℝ ↦ abarVariance a σ) atTop (𝓝 (σ ^ 2)) := by
  have h1 := tendsto_abarVariance_sub_atTop hσ
  have h2 : Tendsto (fun a : ℝ ↦ σ ^ 2 * (1 - σ ^ 2 / a ^ 2)) atTop (𝓝 (σ ^ 2)) := by
    have hdiv : Tendsto (fun a : ℝ ↦ σ ^ 2 / a ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hsub : Tendsto (fun a : ℝ ↦ 1 - σ ^ 2 / a ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hsub.const_mul (σ ^ 2)
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [three_mul_sq_add_sq_sub_add_div_sq ha.ne' σ]
  ring

/-! ### Section 3: Fourth moment of `abarMeasure` and variance of `abarPlusMeasure` (Eq. (18)) -/

private theorem hasDerivAt_fifth_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(exp (-u ^ 2) / 2) * (u ^ 4 + 2 * u ^ 2 + 2))
      (t ^ 5 * exp (-t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(exp (-u ^ 2) / 2)) (t * exp (-t ^ 2)) t := by
    convert hasDerivAt_mul_exp_neg_sq_antideriv t using 1
    ext u
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 + 2 * u ^ 2 + 2) (4 * t ^ 3 + 4 * t) t := by
    refine ((((hasDerivAt_id t).fun_pow 4).add
      (((hasDerivAt_id t).fun_pow 2).const_mul 2)).add
      (hasDerivAt_const t (2 : ℝ))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, add_zero]
    ring
  refine (h1.mul h2).congr_deriv ?_
  ring

private theorem tendsto_fifth_mul_exp_neg_sq_antideriv_atTop :
    Tendsto (fun u : ℝ ↦ -(exp (-u ^ 2) / 2) * (u ^ 4 + 2 * u ^ 2 + 2)) atTop (𝓝 0) := by
  have hsum := ((tendsto_pow_mul_exp_neg_sq_atTop 4).add
    ((tendsto_pow_mul_exp_neg_sq_atTop 2).const_mul 2)).add
    (tendsto_exp_neg_sq_atTop.const_mul 2)
  simp only [mul_zero, add_zero] at hsum
  have hmul := hsum.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at hmul
  refine hmul.congr fun u ↦ ?_
  ring

private theorem hasDerivAt_sixth_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        (5 / 2 : ℝ) *
          ((3 / 2 : ℝ) * ((√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2)) -
            (u ^ 3 / 2) * exp (-u ^ 2)) -
          (u ^ 5 / 2) * exp (-u ^ 2))
      (t ^ 6 * exp (-t ^ 2)) t := by
  have h1 := (hasDerivAt_quartic_mul_exp_neg_sq_antideriv t).const_mul (5 / 2 : ℝ)
  have h2 := (((hasDerivAt_id t).fun_pow 5).div_const 2).mul (hasDerivAt_neg_sq t).exp
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

private theorem tendsto_sixth_mul_exp_neg_sq_antideriv_atTop :
    Tendsto
      (fun u : ℝ ↦
        (5 / 2 : ℝ) *
          ((3 / 2 : ℝ) * ((√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2)) -
            (u ^ 3 / 2) * exp (-u ^ 2)) -
          (u ^ 5 / 2) * exp (-u ^ 2))
      atTop (𝓝 (15 * √π / 16)) := by
  have h1 := tendsto_quartic_mul_exp_neg_sq_antideriv_atTop.const_mul (5 / 2 : ℝ)
  have h2 : Tendsto (fun u : ℝ ↦ (u ^ 5 / 2) * exp (-u ^ 2)) atTop (𝓝 0) := by
    have hmul := (tendsto_pow_mul_exp_neg_sq_atTop 5).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hmul
    exact hmul.congr fun u ↦ by ring
  have htot := h1.sub h2
  convert htot using 2
  ring

private def fourthMomentQuinticAntideriv (σ b t : ℝ) : ℝ :=
  4 * √2 * σ ^ 5 * (-(exp (-t ^ 2) / 2) * (t ^ 4 + 2 * t ^ 2 + 2)) +
    20 * σ ^ 4 * b *
      ((3 / 2 : ℝ) * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) -
        (t ^ 3 / 2) * exp (-t ^ 2)) +
    20 * √2 * σ ^ 3 * b ^ 2 * (-(exp (-t ^ 2) / 2) * (t ^ 2 + 1)) +
    20 * σ ^ 2 * b ^ 3 * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) +
    5 * √2 * σ * b ^ 4 * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
    b ^ 5 * ((√π / 2) * (1 - TauCeti.Real.erfc t))

private theorem hasDerivAt_fourthMomentQuinticAntideriv (σ b t : ℝ) :
    HasDerivAt (fourthMomentQuinticAntideriv σ b)
      ((√2 * σ * t + b) ^ 5 * exp (-t ^ 2)) t := by
  unfold fourthMomentQuinticAntideriv
  have h5 := (hasDerivAt_fifth_mul_exp_neg_sq_antideriv t).const_mul (4 * √2 * σ ^ 5)
  have h4 := (hasDerivAt_quartic_mul_exp_neg_sq_antideriv t).const_mul (20 * σ ^ 4 * b)
  have h3 := (hasDerivAt_cube_mul_exp_neg_sq_antideriv t).const_mul (20 * √2 * σ ^ 3 * b ^ 2)
  have h2 := (hasDerivAt_sq_mul_exp_neg_sq_antideriv t).const_mul (20 * σ ^ 2 * b ^ 3)
  have h1 := (hasDerivAt_mul_exp_neg_sq_antideriv t).const_mul (5 * √2 * σ * b ^ 4)
  have h0 := (hasDerivAt_erfc_antideriv t).const_mul (b ^ 5)
  refine (((((h5.add h4).add h3).add h2).add h1).add h0).congr_deriv ?_
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc
    4 * √2 * σ ^ 5 * (t ^ 5 * exp (-t ^ 2)) +
        20 * σ ^ 4 * b * (t ^ 4 * exp (-t ^ 2)) +
        20 * √2 * σ ^ 3 * b ^ 2 * (t ^ 3 * exp (-t ^ 2)) +
        20 * σ ^ 2 * b ^ 3 * (t ^ 2 * exp (-t ^ 2)) +
        5 * √2 * σ * b ^ 4 * (t * exp (-t ^ 2)) +
        b ^ 5 * exp (-t ^ 2) =
      (√2 ^ 2 * √2 ^ 2 * √2 * σ ^ 5 * t ^ 5 + 5 * √2 ^ 2 * √2 ^ 2 * σ ^ 4 * b * t ^ 4 +
        10 * √2 ^ 2 * √2 * σ ^ 3 * b ^ 2 * t ^ 3 + 10 * √2 ^ 2 * σ ^ 2 * b ^ 3 * t ^ 2 +
        5 * √2 * σ * b ^ 4 * t + b ^ 5) * exp (-t ^ 2) := by
        rw [h2sq]
        ring
    _ = (√2 * σ * t + b) ^ 5 * exp (-t ^ 2) := by ring

private theorem integrable_fourthMomentQuinticIntegrand (σ b : ℝ) :
    Integrable (fun t : ℝ ↦ (√2 * σ * t + b) ^ 5 * exp (-t ^ 2)) := by
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrew : (fun t : ℝ ↦ (√2 * σ * t + b) ^ 5 * exp (-t ^ 2)) =
      fun t : ℝ ↦
        (4 * √2 * σ ^ 5) * (t ^ 5 * exp (-t ^ 2)) +
          (20 * σ ^ 4 * b) * (t ^ 4 * exp (-t ^ 2)) +
          (20 * √2 * σ ^ 3 * b ^ 2) * (t ^ 3 * exp (-t ^ 2)) +
          (20 * σ ^ 2 * b ^ 3) * (t ^ 2 * exp (-t ^ 2)) +
          (5 * √2 * σ * b ^ 4) * (t * exp (-t ^ 2)) +
          b ^ 5 * exp (-t ^ 2) := by
    ext t
    calc
      (√2 * σ * t + b) ^ 5 * exp (-t ^ 2) =
        (√2 ^ 2 * √2 ^ 2 * √2 * σ ^ 5 * t ^ 5 + 5 * √2 ^ 2 * √2 ^ 2 * σ ^ 4 * b * t ^ 4 +
          10 * √2 ^ 2 * √2 * σ ^ 3 * b ^ 2 * t ^ 3 + 10 * √2 ^ 2 * σ ^ 2 * b ^ 3 * t ^ 2 +
          5 * √2 * σ * b ^ 4 * t + b ^ 5) * exp (-t ^ 2) := by ring
      _ = (4 * √2 * σ ^ 5) * (t ^ 5 * exp (-t ^ 2)) +
          (20 * σ ^ 4 * b) * (t ^ 4 * exp (-t ^ 2)) +
          (20 * √2 * σ ^ 3 * b ^ 2) * (t ^ 3 * exp (-t ^ 2)) +
          (20 * σ ^ 2 * b ^ 3) * (t ^ 2 * exp (-t ^ 2)) +
          (5 * √2 * σ * b ^ 4) * (t * exp (-t ^ 2)) +
          b ^ 5 * exp (-t ^ 2) := by
        rw [h2sq]
        ring
  rw [hrew]
  exact ((((((integrable_pow_mul_exp_neg_sq 5).const_mul _).add
    ((integrable_pow_mul_exp_neg_sq 4).const_mul _)).add
    (integrable_cube_mul_exp_neg_sq.const_mul _)).add
    (integrable_sq_mul_exp_neg_sq.const_mul _)).add
    (integrable_mul_exp_neg_sq.const_mul _)).add
    (integrable_exp_neg_sq.const_mul _)

private theorem tendsto_fourthMomentQuinticAntideriv_atTop (σ b : ℝ) :
    Tendsto (fourthMomentQuinticAntideriv σ b) atTop
      (𝓝 ((√π / 2) * (15 * σ ^ 4 * b + 10 * σ ^ 2 * b ^ 3 + b ^ 5))) := by
  unfold fourthMomentQuinticAntideriv
  have h5 := tendsto_fifth_mul_exp_neg_sq_antideriv_atTop.const_mul (4 * √2 * σ ^ 5)
  have h4 := tendsto_quartic_mul_exp_neg_sq_antideriv_atTop.const_mul (20 * σ ^ 4 * b)
  have h3 := tendsto_sq_add_one_mul_exp_neg_sq_atTop.const_mul (20 * √2 * σ ^ 3 * b ^ 2)
  have h2 := tendsto_sq_mul_exp_neg_sq_antideriv_atTop
  have h1 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have h0 : Tendsto (fun u : ℝ ↦ (√π / 2) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 2)
  have htot := (((((h5.add h4).add h3).add (h2.const_mul (20 * σ ^ 2 * b ^ 3))).add
    (h1.const_mul (5 * √2 * σ * b ^ 4))).add (h0.const_mul (b ^ 5)))
  convert htot using 2
  ring

private theorem fourthMoment_term_rewrite {σ : ℝ} (hσ : 0 < σ) (b y : ℝ) :
    (1 / (√2 * σ)) * ((√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 5 *
      exp (-((y - b) / (√2 * σ)) ^ 2)) =
      (y ^ 5 / (√2 * σ)) * exp (-(y - b) ^ 2 / (2 * σ ^ 2)) := by
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  have hsq : -((y - b) / (√2 * σ)) ^ 2 = -(y - b) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hlin, hsq]
  ring

private theorem fourthMoment_term_nonneg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    ∀ y ∈ Ioi (0 : ℝ),
      0 ≤ (√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 5 * exp (-((y - b) / (√2 * σ)) ^ 2) := by
  intro y (hy : 0 < y)
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  rw [hlin]
  positivity

private theorem fourthMoment_zero_term_rewrite {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    √(2 / π) * (y ^ 6 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2)) =
      (16 * σ ^ 4 / √π) *
        ((1 / (√2 * σ)) * ((y / (√2 * σ)) ^ 6 * exp (-(y / (√2 * σ)) ^ 2))) := by
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hσne : σ ≠ 0 := hσ.ne'
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq : -(y / (√2 * σ)) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, h2sq]
    ring
  have hsix : (y / (√2 * σ)) ^ 6 = y ^ 6 / (8 * σ ^ 6) := by
    rw [div_pow, mul_pow]
    have hc6 : √2 ^ 6 = 8 := by
      calc
        √2 ^ 6 = (√2 ^ 2) ^ 3 := by ring
        _ = 8 := by rw [h2sq]; norm_num
    rw [hc6]
  rw [hsq, hsix, Real.sqrt_div zero_le_two]
  field_simp
  linear_combination 8 * y ^ 6 * h2sq

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y^4 * abarPDFReal a σ y` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_four_mul_abarPDFReal_Ioi {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ 4 * abarPDFReal a σ y) (Ioi 0) := by
  by_cases hσ : 0 < σ
  swap
  · refine integrableOn_zero.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [abarPDFReal_of_scale_nonpos (not_lt.mp hσ)]
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_sixth_mul_exp_neg_sq_antideriv (integrable_pow_mul_exp_neg_sq 6)
      tendsto_sixth_mul_exp_neg_sq_antideriv_atTop
      (fun y (hy : 0 < y) ↦ by positivity)).1
    have hmul : IntegrableOn
        (fun y : ℝ ↦ (16 * σ ^ 4 / √π) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 6 * exp (-((y - 0) / (√2 * σ)) ^ 2))))
        (Ioi 0) := h0.const_mul (16 * σ ^ 4 / √π)
    refine hmul.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← fourthMoment_zero_term_rewrite hσ y]
    ring
  · have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_fourthMomentQuinticAntideriv σ a) (integrable_fourthMomentQuinticIntegrand σ a)
      (tendsto_fourthMomentQuinticAntideriv_atTop σ a) (fourthMoment_term_nonneg hσ a)).1
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_fourthMomentQuinticAntideriv σ (-a))
      (integrable_fourthMomentQuinticIntegrand σ (-a))
      (tendsto_fourthMomentQuinticAntideriv_atTop σ (-a)) (fourthMoment_term_nonneg hσ (-a))).1
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 5 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
      hpos.congr_fun (fun y _ ↦ fourthMoment_term_rewrite hσ a y) measurableSet_Ioi
    have hint2 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 5 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
      refine hneg.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simpa [sub_neg_eq_add] using fourthMoment_term_rewrite hσ (-a) y
    have hcomb : IntegrableOn
        (fun y : ℝ ↦ (1 / (√π * a)) *
          ((y ^ 5 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
            (y ^ 5 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))))
        (Ioi 0) := (hint1.sub hint2).const_mul (1 / (√π * a))
    refine hcomb.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abarPDFReal_of_ne_zero ha0 hσ hy.le, Real.sqrt_mul zero_le_two]
    ring

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y^4 * abarPDFReal a σ y` is integrable over `ℝ`. -/
theorem integrable_pow_four_mul_abarPDFReal {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 4 * abarPDFReal a σ y) := by
  have hIic : IntegrableOn (fun y : ℝ ↦ y ^ 4 * abarPDFReal a σ y) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    simp [abarPDFReal_of_nonpos hy]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union (integrableOn_pow_four_mul_abarPDFReal_Ioi ha σ)

/-- The fourth-power function `y ↦ y^4` is integrable under `abarMeasure a σ` for all `a ≥ 0` and
`σ ∈ ℝ`. -/
theorem integrable_pow_four_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 4) (abarMeasure a σ) := by
  have hwd : abarMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPDFReal a σ y) := by
    rw [abarMeasure_def]
    congr 1
    ext y
    exact abarPDF_def a σ y
  rw [hwd,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_abarPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPDFReal_nonneg ha σ))]
  refine (integrable_pow_four_mul_abarPDFReal ha σ).congr (.of_forall fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  ring

/-- Over `(0, ∞)`, `∫ y in Ioi 0, y^4 * abarPDFReal a σ y = a^4 + 10 * a^2 * σ^2 + 15 * σ^4`
for all `a ≥ 0` and `σ > 0`. -/
theorem integral_Ioi_zero_pow_four_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), y ^ 4 * abarPDFReal a σ y) =
      a ^ 4 + 10 * a ^ 2 * σ ^ 2 + 15 * σ ^ 4 := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_sixth_mul_exp_neg_sq_antideriv (integrable_pow_mul_exp_neg_sq 6)
      tendsto_sixth_mul_exp_neg_sq_antideriv_atTop
      (fun y (hy : 0 < y) ↦ by positivity)
    have hcongr : EqOn (fun y : ℝ ↦ y ^ 4 * abarPDFReal 0 σ y)
        (fun y : ℝ ↦ (16 * σ ^ 4 / √π) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 6 *
            exp (-((y - 0) / (√2 * σ)) ^ 2)))) (Ioi 0) := by
      intro y (hy : 0 < y)
      dsimp only
      rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← fourthMoment_zero_term_rewrite hσ y]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      h0.2.1, h0.2.2]
    simp only [neg_zero, zero_div, TauCeti.Real.erfc_zero, sub_self, mul_zero, zero_mul,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    field_simp
    ring
  · have hpos := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_fourthMomentQuinticAntideriv σ a) (integrable_fourthMomentQuinticIntegrand σ a)
      (tendsto_fourthMomentQuinticAntideriv_atTop σ a) (fourthMoment_term_nonneg hσ a)
    have hneg := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_fourthMomentQuinticAntideriv σ (-a))
      (integrable_fourthMomentQuinticIntegrand σ (-a))
      (tendsto_fourthMomentQuinticAntideriv_atTop σ (-a)) (fourthMoment_term_nonneg hσ (-a))
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 5 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
      hpos.1.congr_fun (fun y _ ↦ fourthMoment_term_rewrite hσ a y) measurableSet_Ioi
    have hint2 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 5 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
      refine hneg.1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simpa [sub_neg_eq_add] using fourthMoment_term_rewrite hσ (-a) y
    have hcongr : EqOn (fun y : ℝ ↦ y ^ 4 * abarPDFReal a σ y)
        (fun y : ℝ ↦ (1 / (√π * a)) *
          ((y ^ 5 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
            (y ^ 5 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) := by
      intro y (hy : 0 < y)
      dsimp only
      rw [abarPDFReal_of_ne_zero ha0 hσ hy.le, Real.sqrt_mul zero_le_two]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_sub hint1 hint2]
    have heq1 : (∫ y in Ioi (0 : ℝ), (y ^ 5 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) =
        (√π / 2) * (15 * σ ^ 4 * a + 10 * σ ^ 2 * a ^ 3 + a ^ 5) -
          fourthMomentQuinticAntideriv σ a (-a / (√2 * σ)) := by
      rw [← hpos.2.2, ← hpos.2.1]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦
        (fourthMoment_term_rewrite hσ a y).symm
    have heq2 : (∫ y in Ioi (0 : ℝ), (y ^ 5 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) =
        (√π / 2) * (15 * σ ^ 4 * (-a) + 10 * σ ^ 2 * (-a) ^ 3 + (-a) ^ 5) -
          fourthMomentQuinticAntideriv σ (-a) (-(-a) / (√2 * σ)) := by
      rw [← hneg.2.2, ← hneg.2.1]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simpa [sub_neg_eq_add] using (fourthMoment_term_rewrite hσ (-a) y).symm
    rw [heq1, heq2]
    unfold fourthMomentQuinticAntideriv
    have harg : -a / (√2 * σ) = -(a / (√2 * σ)) := neg_div _ _
    have harg2 : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
    rw [harg, harg2, TauCeti.Real.erfc_neg, neg_sq]
    field_simp
    ring

/-- Over `ℝ`, `∫ y, y^4 * abarPDFReal a σ y = a^4 + 10 * a^2 * σ^2 + 15 * σ^4` for all `a ≥ 0`
and `σ > 0`. -/
theorem integral_pow_four_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ^ 4 * abarPDFReal a σ y) = a ^ 4 + 10 * a ^ 2 * σ ^ 2 + 15 * σ ^ 4 := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), y ^ 4 * abarPDFReal a σ y = 0 := fun y hy ↦ by
    rw [abarPDFReal_of_nonpos (not_lt.mp hy), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_pow_four_mul_abarPDFReal ha hσ]

/-- The fourth moment `∫ y, y^4 ∂(abarMeasure a σ)` equals `a^4 + 10 * a^2 * σ^2 + 15 * σ^4`
for all `a ≥ 0` and `σ > 0`. -/
theorem integral_pow_four_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ^ 4 ∂abarMeasure a σ) = a ^ 4 + 10 * a ^ 2 * σ ^ 2 + 15 * σ ^ 4 := by
  have hwd : abarMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPDFReal a σ y) := by
    rw [abarMeasure_def]
    congr 1
    ext y
    exact abarPDF_def a σ y
  rw [hwd,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_abarPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPDFReal_nonneg ha σ))]
  simp_rw [smul_eq_mul, mul_comm (abarPDFReal a σ _)]
  exact integral_pow_four_mul_abarPDFReal ha hσ

/-- The squaring function `y ↦ y^2` is integrable under `abarPlusMeasure a σ` for all `a ≥ 0` and
`σ > 0`. -/
theorem integrable_sq_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (abarPlusMeasure a σ) := by
  rw [← abarMeasure_map_sq ha hσ,
    integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) _)
      (by fun_prop : AEMeasurable (fun y : ℝ ↦ y ^ 2) _)]
  refine (integrable_pow_four_abarMeasure ha σ).congr (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  ring

/-- The identity function belongs to `L^2(abarPlusMeasure a σ)` for all `a ≥ 0` and `σ > 0`. -/
theorem memLp_id_two_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    MemLp id 2 (abarPlusMeasure a σ) :=
  (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr
    (integrable_sq_abarPlusMeasure ha hσ)

/-- The second moment `∫ y, y^2 ∂(abarPlusMeasure a σ)` equals
`a^4 + 10 * a^2 * σ^2 + 15 * σ^4` for all `a ≥ 0` and `σ > 0`. -/
theorem integral_sq_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ^ 2 ∂abarPlusMeasure a σ) = a ^ 4 + 10 * a ^ 2 * σ ^ 2 + 15 * σ ^ 4 := by
  rw [← abarMeasure_map_sq ha hσ,
    integral_map (by fun_prop : AEMeasurable (fun y : ℝ ↦ y ^ 2) _)
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) _)]
  have hpow : (fun y : ℝ ↦ (y ^ 2) ^ 2) = fun y : ℝ ↦ y ^ 4 := by
    ext y
    ring
  rw [hpow, integral_pow_four_abarMeasure ha hσ]

/-- The closed-form variance `Var_{a,σ}^+{Y} = 4 * a^2 * σ^2 + 6 * σ^4` of the Abar+
distribution (Section III.C, Eq. (18), `AzimiPDF_arXiv.tex`). Outside `0 < σ` it vanishes. -/
def abarPlusVariance (a σ : ℝ) : ℝ :=
  if 0 < σ then 4 * a ^ 2 * σ ^ 2 + 6 * σ ^ 4 else 0

/-- Defining formula for `abarPlusVariance`. -/
theorem abarPlusVariance_def (a σ : ℝ) :
    abarPlusVariance a σ = if 0 < σ then 4 * a ^ 2 * σ ^ 2 + 6 * σ ^ 4 else 0 := by
  rw [abarPlusVariance]

/-- For `σ > 0`, `abarPlusVariance a σ = 4 * a^2 * σ^2 + 6 * σ^4`. -/
theorem abarPlusVariance_of_scale_pos {a σ : ℝ} (hσ : 0 < σ) :
    abarPlusVariance a σ = 4 * a ^ 2 * σ ^ 2 + 6 * σ ^ 4 := by
  simp [abarPlusVariance, hσ]

/-- The variance `variance id (abarPlusMeasure a σ)` equals `abarPlusVariance a σ`
(`4 * a^2 * σ^2 + 6 * σ^4`) for all `a ≥ 0` and `σ > 0` (Section III.C, Eq. (18)). -/
theorem variance_id_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    variance id (abarPlusMeasure a σ) = abarPlusVariance a σ := by
  let _ := isProbabilityMeasure_abarPlusMeasure ha hσ
  rw [variance_eq_sub (memLp_id_two_abarPlusMeasure ha hσ), abarPlusVariance_of_scale_pos hσ]
  change (∫ y : ℝ, y ^ 2 ∂abarPlusMeasure a σ) - (∫ y : ℝ, y ∂abarPlusMeasure a σ) ^ 2 =
    4 * a ^ 2 * σ ^ 2 + 6 * σ ^ 4
  rw [integral_sq_abarPlusMeasure ha hσ, integral_id_abarPlusMeasure ha hσ]
  ring

end Papers.arxiv_2212_00923

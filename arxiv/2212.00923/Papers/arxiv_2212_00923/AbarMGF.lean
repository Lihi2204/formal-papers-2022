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

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2212_00923.AbarMean

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Density

/-!
# The Abar Moment-Generating Function

This module formalizes Section II, Eq. (9) (`AzimiPDF_arXiv.tex`) of
`arXiv:2212.00923v6`: the closed-form moment-generating function (MGF)
`M_{a,σ}(s) = E_{a,σ}[exp (s Y)]` of the Abar distribution for all `s ∈ ℝ`, its derivation by
completing the square in the Gaussian exponents and substituting `t = (y - (a + s σ^2)) / (√2 σ)`
and `t = (y + (a - s σ^2)) / (√2 σ)`, and its specialization at `a = 0` and `s = 0`.

For `a > 0`, `σ > 0`, and `s ∈ ℝ`, Eq. (9) gives
`M_{a,σ}(s) = exp (s (a + s σ^2 / 2)) *`
`  ((σ / (√(2π) a)) * exp (-(a + s σ^2)^2 / (2 σ^2))`
`    + ((a + s σ^2) / (2 a)) * (2 - erfc ((a + s σ^2) / (√2 σ))))`
`- exp (-s (a - s σ^2 / 2)) *`
`  ((σ / (√(2π) a)) * exp (-(a - s σ^2)^2 / (2 σ^2))`
`    - ((a - s σ^2) / (2 a)) * erfc ((a - s σ^2) / (√2 σ)))`.

## Main declarations

- `Papers.«arxiv-2212.00923».mgf_exponent_sub_eq`,
  `Papers.«arxiv-2212.00923».mgf_exponent_add_eq`: completing-the-square identities in Eq. (9)
  (`AzimiPDF_arXiv.tex`).
- `Papers.«arxiv-2212.00923».abarMGF`,
  `Papers.«arxiv-2212.00923».abarMGF_of_ne_zero`,
  `Papers.«arxiv-2212.00923».abarMGF_of_pos`,
  `Papers.«arxiv-2212.00923».abarMGF_zero_left`,
  `Papers.«arxiv-2212.00923».abarMGF_zero_right`: closed-form moment-generating function of the
  Abar distribution.
- `Papers.«arxiv-2212.00923».integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi`: Gaussian
  substitution decomposition in Eq. (9) (`AzimiPDF_arXiv.tex`).
- `Papers.«arxiv-2212.00923».integrable_exp_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integrable_exp_mul_abarMeasure`,
  `Papers.«arxiv-2212.00923».integrableExpSet_id_abarMeasure`: exponential integrability on all of
  `ℝ`.
- `Papers.«arxiv-2212.00923».integral_Ioi_zero_exp_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integral_exp_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».mgf_id_abarMeasure`: proof that `mgf id (abarMeasure a σ) s` equals
  `abarMGF a σ s` for all `a ≥ 0`, `σ > 0`, and `s ∈ ℝ`.

## Source correspondence

- Section II, Eq. (9) (`AzimiPDF_arXiv.tex`): `mgf_exponent_sub_eq`,
  `mgf_exponent_add_eq`, `abarMGF`, `abarMGF_of_pos`,
  `integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi`, `integral_exp_mul_abarPDFReal`,
  `mgf_id_abarMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-! ### Section 1: Completing the square and Gaussian tail antiderivative for the MGF -/

/-- Completing the square for the first exponent in Eq. (9) (`AzimiPDF_arXiv.tex`):
for `σ ≠ 0`,
`s * y - (y - a)^2 / (2 * σ^2) = -(y - (a + s * σ^2))^2 / (2 * σ^2) + s * (a + s * σ^2 / 2)`. -/
theorem mgf_exponent_sub_eq {σ : ℝ} (hσ : σ ≠ 0) (a s y : ℝ) :
    s * y - (y - a) ^ 2 / (2 * σ ^ 2) =
      -(y - (a + s * σ ^ 2)) ^ 2 / (2 * σ ^ 2) + s * (a + s * σ ^ 2 / 2) := by
  field_simp
  ring

/-- Completing the square for the second exponent in Eq. (9) (`AzimiPDF_arXiv.tex`):
for `σ ≠ 0`,
`s * y - (y + a)^2 / (2 * σ^2) = -(y + (a - s * σ^2))^2 / (2 * σ^2) - s * (a - s * σ^2 / 2)`. -/
theorem mgf_exponent_add_eq {σ : ℝ} (hσ : σ ≠ 0) (a s y : ℝ) :
    s * y - (y + a) ^ 2 / (2 * σ ^ 2) =
      -(y + (a - s * σ ^ 2)) ^ 2 / (2 * σ ^ 2) - s * (a - s * σ ^ 2 / 2) := by
  field_simp
  ring

/-- Antiderivative combination used in Eq. (9) for `t ↦ (√2 σ t + b) * exp (-t^2)`. -/
def mgfLinearAntideriv (σ b t : ℝ) : ℝ :=
  √2 * σ * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
    b * ((√π / 2) * (1 - TauCeti.Real.erfc t))

/-- Derivative of `mgfLinearAntideriv σ b` is `t ↦ (√2 * σ * t + b) * exp (-t^2)`. -/
theorem hasDerivAt_mgfLinearAntideriv (σ b t : ℝ) :
    HasDerivAt (mgfLinearAntideriv σ b) ((√2 * σ * t + b) * exp (-t ^ 2)) t := by
  unfold mgfLinearAntideriv
  have h1 := (hasDerivAt_mul_exp_neg_sq_antideriv t).const_mul (√2 * σ)
  have h2 := (hasDerivAt_erfc_antideriv t).const_mul b
  refine (h1.add h2).congr_deriv ?_
  ring

/-- The linear Gaussian integrand `t ↦ (√2 * σ * t + b) * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_mgfLinearIntegrand (σ b : ℝ) :
    Integrable (fun t : ℝ ↦ (√2 * σ * t + b) * exp (-t ^ 2)) := by
  have hrew : (fun t : ℝ ↦ (√2 * σ * t + b) * exp (-t ^ 2)) =
      fun t : ℝ ↦ (√2 * σ) * (t * exp (-t ^ 2)) + b * exp (-t ^ 2) := by
    ext t
    ring
  rw [hrew]
  exact (integrable_mul_exp_neg_sq.const_mul _).add (integrable_exp_neg_sq.const_mul _)

/-- As `t → ∞`, `mgfLinearAntideriv σ b t` converges to `(√π / 2) * b`. -/
theorem tendsto_mgfLinearAntideriv_atTop (σ b : ℝ) :
    Tendsto (mgfLinearAntideriv σ b) atTop (𝓝 ((√π / 2) * b)) := by
  unfold mgfLinearAntideriv
  have h1 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have h2 : Tendsto (fun u : ℝ ↦ (√π / 2) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 2)
  have htot := (h1.const_mul (√2 * σ)).add (h2.const_mul b)
  convert htot using 2
  ring

private theorem mgf_term_rewrite {σ : ℝ} (hσ : 0 < σ) (b y : ℝ) :
    (1 / (√2 * σ)) * ((√2 * σ * ((y - b) / (√2 * σ)) + b) *
      exp (-((y - b) / (√2 * σ)) ^ 2)) =
      (y / (√2 * σ)) * exp (-(y - b) ^ 2 / (2 * σ ^ 2)) := by
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  have hsq : -((y - b) / (√2 * σ)) ^ 2 = -(y - b) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hlin, hsq]
  ring

private theorem mgf_term_nonneg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    ∀ y ∈ Ioi (0 : ℝ),
      0 ≤ (√2 * σ * ((y - b) / (√2 * σ)) + b) * exp (-((y - b) / (√2 * σ)) ^ 2) := by
  intro y (hy : 0 < y)
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  rw [hlin]
  positivity

/-! ### Section 2: Closed-form MGF of the Abar distribution (Eq. (9)) -/

/-- The closed-form moment-generating function `M_{a,σ}(s) = E_{a,σ}[exp (s Y)]` of the Abar
distribution (Section II, Eq. (9), `AzimiPDF_arXiv.tex`). At `a = 0` it takes the
three-degree central chi MGF value
`(1 + s^2 * σ^2) * exp (s^2 * σ^2 / 2) * (2 - erfc (s * σ / √2)) + √(2 / π) * s * σ`, and outside
`0 < σ` it vanishes. -/
def abarMGF (a σ s : ℝ) : ℝ :=
  if 0 < σ then
    if a = 0 then
      (1 + s ^ 2 * σ ^ 2) * exp (s ^ 2 * σ ^ 2 / 2) *
        (2 - TauCeti.Real.erfc (s * σ / √2)) +
        √(2 / π) * s * σ
    else
      exp (s * (a + s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a + s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) +
          ((a + s * σ ^ 2) / (2 * a)) *
            (2 - TauCeti.Real.erfc ((a + s * σ ^ 2) / (√2 * σ)))) -
      exp (-s * (a - s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) -
          ((a - s * σ ^ 2) / (2 * a)) *
            TauCeti.Real.erfc ((a - s * σ ^ 2) / (√2 * σ)))
  else 0

/-- Defining formula for `abarMGF`. -/
theorem abarMGF_def (a σ s : ℝ) :
    abarMGF a σ s =
      if 0 < σ then
        if a = 0 then
          (1 + s ^ 2 * σ ^ 2) * exp (s ^ 2 * σ ^ 2 / 2) *
            (2 - TauCeti.Real.erfc (s * σ / √2)) +
            √(2 / π) * s * σ
        else
          exp (s * (a + s * σ ^ 2 / 2)) *
            ((σ / (√(2 * π) * a)) * exp (-(a + s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) +
              ((a + s * σ ^ 2) / (2 * a)) *
                (2 - TauCeti.Real.erfc ((a + s * σ ^ 2) / (√2 * σ)))) -
          exp (-s * (a - s * σ ^ 2 / 2)) *
            ((σ / (√(2 * π) * a)) * exp (-(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) -
              ((a - s * σ ^ 2) / (2 * a)) *
                TauCeti.Real.erfc ((a - s * σ ^ 2) / (√2 * σ)))
      else 0 := by
  rw [abarMGF]

/-- For `a ≠ 0` and `σ > 0`, `abarMGF a σ s` is given by Eq. (9). -/
theorem abarMGF_of_ne_zero {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (s : ℝ) :
    abarMGF a σ s =
      exp (s * (a + s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a + s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) +
          ((a + s * σ ^ 2) / (2 * a)) *
            (2 - TauCeti.Real.erfc ((a + s * σ ^ 2) / (√2 * σ)))) -
      exp (-s * (a - s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) -
          ((a - s * σ ^ 2) / (2 * a)) *
            TauCeti.Real.erfc ((a - s * σ ^ 2) / (√2 * σ))) := by
  simp [abarMGF, ha, hσ]

/-- For `a > 0` and `σ > 0`, `abarMGF a σ s` is given by Eq. (9). -/
theorem abarMGF_of_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (s : ℝ) :
    abarMGF a σ s =
      exp (s * (a + s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a + s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) +
          ((a + s * σ ^ 2) / (2 * a)) *
            (2 - TauCeti.Real.erfc ((a + s * σ ^ 2) / (√2 * σ)))) -
      exp (-s * (a - s * σ ^ 2 / 2)) *
        ((σ / (√(2 * π) * a)) * exp (-(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) -
          ((a - s * σ ^ 2) / (2 * a)) *
            TauCeti.Real.erfc ((a - s * σ ^ 2) / (√2 * σ))) :=
  abarMGF_of_ne_zero ha.ne' hσ s

/-- At `a = 0` and `σ > 0`, `abarMGF 0 σ s` specializes to the three-degree central chi MGF. -/
@[simp]
theorem abarMGF_zero_left {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    abarMGF 0 σ s =
      (1 + s ^ 2 * σ ^ 2) * exp (s ^ 2 * σ ^ 2 / 2) *
        (2 - TauCeti.Real.erfc (s * σ / √2)) +
        √(2 / π) * s * σ := by
  simp [abarMGF, hσ]

/-- At `s = 0` and `σ > 0`, `abarMGF a σ 0 = 1`. -/
@[simp]
theorem abarMGF_zero_right (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    abarMGF a σ 0 = 1 := by
  by_cases ha : a = 0
  · subst ha
    simp [abarMGF, hσ]
    norm_num
  · rw [abarMGF_of_ne_zero ha hσ 0]
    simp only [zero_mul, zero_div, add_zero, sub_zero, Real.exp_zero, one_mul, neg_zero]
    have hane : a ≠ 0 := ha
    field_simp
    ring

/-- Gaussian substitution decomposition of the Abar MGF integral (Section II, Eq. (9),
`AzimiPDF_arXiv.tex`): for `a ≠ 0`, `σ > 0`, and `s ∈ ℝ`,
`∫_0^∞ e^{s y} f_{a,σ}(y) dy`
`= exp (s (a + s σ^2 / 2)) *`
`  ∫_{-(a + s σ^2)/(√2 σ)}^∞ ((√2 σ t + (a + s σ^2)) / (√π a)) e^{-t^2} dt`
`- exp (-s (a - s σ^2 / 2)) *`
`  ∫_{(a - s σ^2)/(√2 σ)}^∞ ((√2 σ t - (a - s σ^2)) / (√π a)) e^{-t^2} dt`. -/
theorem integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ)
    (s : ℝ) :
    (∫ y in Ioi (0 : ℝ), exp (s * y) * abarPDFReal a σ y) =
      exp (s * (a + s * σ ^ 2 / 2)) *
        (∫ t in Ioi (-(a + s * σ ^ 2) / (√2 * σ)),
          ((√2 * σ * t + (a + s * σ ^ 2)) / (√π * a)) * exp (-t ^ 2)) -
      exp (-s * (a - s * σ ^ 2 / 2)) *
        (∫ t in Ioi ((a - s * σ ^ 2) / (√2 * σ)),
          ((√2 * σ * t - (a - s * σ ^ 2)) / (√π * a)) * exp (-t ^ 2)) := by
  set b₁ : ℝ := a + s * σ ^ 2
  set b₂ : ℝ := -(a - s * σ ^ 2)
  have hpos := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₁
    (hasDerivAt_mgfLinearAntideriv σ b₁) (integrable_mgfLinearIntegrand σ b₁)
    (tendsto_mgfLinearAntideriv_atTop σ b₁) (mgf_term_nonneg hσ b₁)
  have hneg := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₂
    (hasDerivAt_mgfLinearAntideriv σ b₂) (integrable_mgfLinearIntegrand σ b₂)
    (tendsto_mgfLinearAntideriv_atTop σ b₂) (mgf_term_nonneg hσ b₂)
  have hint1 : IntegrableOn
      (fun y : ℝ ↦ exp (s * (a + s * σ ^ 2 / 2)) *
        ((y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) :=
    (hpos.1.congr_fun (fun y _ ↦ mgf_term_rewrite hσ b₁ y) measurableSet_Ioi).const_mul _
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ exp (-s * (a - s * σ ^ 2 / 2)) *
        ((y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) :=
    (hneg.1.congr_fun (fun y _ ↦ mgf_term_rewrite hσ b₂ y) measurableSet_Ioi).const_mul _
  have hcongr : EqOn (fun y : ℝ ↦ exp (s * y) * abarPDFReal a σ y)
      (fun y : ℝ ↦ (1 / (√π * a)) *
        (exp (s * (a + s * σ ^ 2 / 2)) *
          ((y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2))) -
        exp (-s * (a - s * σ ^ 2 / 2)) *
          ((y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2))))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [abarPDFReal_of_ne_zero ha hσ hy.le, Real.sqrt_mul zero_le_two]
    have he1 : exp (s * y) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) =
        exp (s * (a + s * σ ^ 2 / 2)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h := mgf_exponent_sub_eq hσ.ne' a s y
      dsimp only [b₁]
      linear_combination h
    have he2 : exp (s * y) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)) =
        exp (-s * (a - s * σ ^ 2 / 2)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h := mgf_exponent_add_eq hσ.ne' a s y
      have hb2 : y - b₂ = y + (a - s * σ ^ 2) := by dsimp [b₂]; ring
      rw [hb2]
      linear_combination h
    calc
      exp (s * y) *
          (y / (√2 * √π * σ * a) *
            (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) =
        (1 / (√π * a)) *
          ((y / (√2 * σ)) * (exp (s * y) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) -
            (y / (√2 * σ)) * (exp (s * y) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) := by ring
      _ = (1 / (√π * a)) *
          (exp (s * (a + s * σ ^ 2 / 2)) *
            ((y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2))) -
          exp (-s * (a - s * σ ^ 2 / 2)) *
            ((y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)))) := by
        rw [he1, he2]
        ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
  have heq1 : (∫ y in Ioi (0 : ℝ), (y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi (-b₁ / (√2 * σ)), (√2 * σ * t + b₁) * exp (-t ^ 2) := by
    rw [← hpos.2.1]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (mgf_term_rewrite hσ b₁ y).symm
  have heq2 : (∫ y in Ioi (0 : ℝ), (y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi ((a - s * σ ^ 2) / (√2 * σ)),
        (√2 * σ * t - (a - s * σ ^ 2)) * exp (-t ^ 2) := by
    have hlim : -b₂ / (√2 * σ) = (a - s * σ ^ 2) / (√2 * σ) := by dsimp [b₂]; ring
    have hsub := hneg.2.1
    rw [hlim] at hsub
    have hrew_t : (fun t : ℝ ↦ (√2 * σ * t + b₂) * exp (-t ^ 2)) =
        fun t : ℝ ↦ (√2 * σ * t - (a - s * σ ^ 2)) * exp (-t ^ 2) := by
      ext t
      dsimp [b₂]
      ring
    rw [hrew_t] at hsub
    rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (mgf_term_rewrite hσ b₂ y).symm
  rw [heq1, heq2, mul_sub]
  congr 1
  · rw [← mul_assoc, mul_comm (1 / (√π * a)), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [b₁]
    ring
  · rw [← mul_assoc, mul_comm (1 / (√π * a)), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring

private def mgfZeroQuadAntideriv (σ b t : ℝ) : ℝ :=
  2 * σ ^ 2 * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) +
    2 * √2 * σ * b * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
    b ^ 2 * ((√π / 2) * (1 - TauCeti.Real.erfc t))

private theorem hasDerivAt_mgfZeroQuadAntideriv (σ b t : ℝ) :
    HasDerivAt (mgfZeroQuadAntideriv σ b) ((√2 * σ * t + b) ^ 2 * exp (-t ^ 2)) t := by
  unfold mgfZeroQuadAntideriv
  have h1 := (hasDerivAt_sq_mul_exp_neg_sq_antideriv t).const_mul (2 * σ ^ 2)
  have h2 := (hasDerivAt_mul_exp_neg_sq_antideriv t).const_mul (2 * √2 * σ * b)
  have h3 := (hasDerivAt_erfc_antideriv t).const_mul (b ^ 2)
  refine ((h1.add h2).add h3).congr_deriv ?_
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc
    2 * σ ^ 2 * (t ^ 2 * exp (-t ^ 2)) +
        2 * √2 * σ * b * (t * exp (-t ^ 2)) +
        b ^ 2 * exp (-t ^ 2) =
      (√2 ^ 2 * σ ^ 2 * t ^ 2 + 2 * √2 * σ * b * t + b ^ 2) * exp (-t ^ 2) := by
        rw [h2sq]
        ring
    _ = (√2 * σ * t + b) ^ 2 * exp (-t ^ 2) := by ring

private theorem tendsto_mgfZeroQuadAntideriv_atTop (σ b : ℝ) :
    Tendsto (mgfZeroQuadAntideriv σ b) atTop (𝓝 ((√π / 2) * (σ ^ 2 + b ^ 2))) := by
  unfold mgfZeroQuadAntideriv
  have h1 : Tendsto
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
  have h2 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have h3 : Tendsto (fun u : ℝ ↦ (√π / 2) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 2)
  have htot := ((h1.const_mul (2 * σ ^ 2)).add (h2.const_mul (2 * √2 * σ * b))).add
    (h3.const_mul (b ^ 2))
  convert htot using 2
  ring

private theorem mgf_zero_term_rewrite {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) :
    exp (s * y) * (√(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))) =
      (2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2)) *
        ((1 / (√2 * σ)) *
          ((√2 * σ * ((y - s * σ ^ 2) / (√2 * σ)) + s * σ ^ 2) ^ 2 *
            exp (-((y - s * σ ^ 2) / (√2 * σ)) ^ 2))) := by
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hσne : σ ≠ 0 := hσ.ne'
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlin : √2 * σ * ((y - s * σ ^ 2) / (√2 * σ)) + s * σ ^ 2 = y := by
    have h2σ : √2 * σ ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  have hsq : -((y - s * σ ^ 2) / (√2 * σ)) ^ 2 = -(y - s * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, h2sq]
    ring
  have hexp : exp (s * y) * exp (-y ^ 2 / (2 * σ ^ 2)) =
      exp (s ^ 2 * σ ^ 2 / 2) * exp (-(y - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hlin, hsq, Real.sqrt_div zero_le_two]
  calc
    exp (s * y) * (√2 / √π * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))) =
      (√2 / (√π * σ ^ 3)) * y ^ 2 * (exp (s * y) * exp (-y ^ 2 / (2 * σ ^ 2))) := by ring
    _ = (√2 / (√π * σ ^ 3)) * y ^ 2 *
        (exp (s ^ 2 * σ ^ 2 / 2) * exp (-(y - s * σ ^ 2) ^ 2 / (2 * σ ^ 2))) := by rw [hexp]
    _ = 2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2) *
        (1 / (√2 * σ) * (y ^ 2 * exp (-(y - s * σ ^ 2) ^ 2 / (2 * σ ^ 2)))) := by
      field_simp
      linear_combination y ^ 2 * h2sq

/-- For all `a ≥ 0`, `σ ∈ ℝ`, and `s ∈ ℝ`, `y ↦ exp (s * y) * abarPDFReal a σ y` is integrable
on `(0, ∞)`. -/
theorem integrableOn_exp_mul_abarPDFReal_Ioi {a : ℝ} (ha : 0 ≤ a) (σ s : ℝ) :
    IntegrableOn (fun y : ℝ ↦ exp (s * y) * abarPDFReal a σ y) (Ioi 0) := by
  by_cases hσ : 0 < σ
  swap
  · refine integrableOn_zero.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [abarPDFReal_of_scale_nonpos (not_lt.mp hσ)]
  by_cases ha0 : a = 0
  · subst ha0
    set b : ℝ := s * σ ^ 2
    have h0 := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b
      (hasDerivAt_mgfZeroQuadAntideriv σ b) (integrable_meanQuadIntegrand σ b)
      (tendsto_mgfZeroQuadAntideriv_atTop σ b) (fun y _ ↦ by positivity)).1
    have hmul : IntegrableOn
        (fun y : ℝ ↦ (2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2)) *
          ((1 / (√2 * σ)) *
            ((√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 2 *
              exp (-((y - b) / (√2 * σ)) ^ 2)))) (Ioi 0) :=
      h0.const_mul (2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2))
    refine hmul.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only [b]
    rw [abarPDFReal_zero_left hσ hy.le, ← mgf_zero_term_rewrite hσ s y]
  · set b₁ : ℝ := a + s * σ ^ 2
    set b₂ : ℝ := -(a - s * σ ^ 2)
    have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₁
      (hasDerivAt_mgfLinearAntideriv σ b₁) (integrable_mgfLinearIntegrand σ b₁)
      (tendsto_mgfLinearAntideriv_atTop σ b₁) (mgf_term_nonneg hσ b₁)).1
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₂
      (hasDerivAt_mgfLinearAntideriv σ b₂) (integrable_mgfLinearIntegrand σ b₂)
      (tendsto_mgfLinearAntideriv_atTop σ b₂) (mgf_term_nonneg hσ b₂)).1
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ exp (s * (a + s * σ ^ 2 / 2)) *
          ((y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) :=
      (hpos.congr_fun (fun y _ ↦ mgf_term_rewrite hσ b₁ y) measurableSet_Ioi).const_mul _
    have hint2 : IntegrableOn
        (fun y : ℝ ↦ exp (-s * (a - s * σ ^ 2 / 2)) *
          ((y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) :=
      (hneg.congr_fun (fun y _ ↦ mgf_term_rewrite hσ b₂ y) measurableSet_Ioi).const_mul _
    have hcomb : IntegrableOn
        (fun y : ℝ ↦ (1 / (√π * a)) *
          (exp (s * (a + s * σ ^ 2 / 2)) *
            ((y / (√2 * σ)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2))) -
          exp (-s * (a - s * σ ^ 2 / 2)) *
            ((y / (√2 * σ)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2))))) (Ioi 0) :=
      (hint1.sub hint2).const_mul (1 / (√π * a))
    refine hcomb.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abarPDFReal_of_ne_zero ha0 hσ hy.le, Real.sqrt_mul zero_le_two]
    have he1 : exp (s * y) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) =
        exp (s * (a + s * σ ^ 2 / 2)) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h := mgf_exponent_sub_eq hσ.ne' a s y
      dsimp only [b₁]
      linear_combination h
    have he2 : exp (s * y) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)) =
        exp (-s * (a - s * σ ^ 2 / 2)) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h := mgf_exponent_add_eq hσ.ne' a s y
      have hb2 : y - b₂ = y + (a - s * σ ^ 2) := by dsimp [b₂]; ring
      rw [hb2]
      linear_combination h
    calc
      1 / (√π * a) *
          (exp (s * (a + s * σ ^ 2 / 2)) *
            (y / (√2 * σ) * exp (-(y - b₁) ^ 2 / (2 * σ ^ 2))) -
          exp (-s * (a - s * σ ^ 2 / 2)) *
            (y / (√2 * σ) * exp (-(y - b₂) ^ 2 / (2 * σ ^ 2)))) =
        1 / (√π * a) *
          ((y / (√2 * σ)) * (exp (s * y) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) -
            (y / (√2 * σ)) * (exp (s * y) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) := by
        rw [he1, he2]
        ring
      _ = exp (s * y) *
          (y / (√2 * √π * σ * a) *
            (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) := by ring

/-- For all `a ≥ 0`, `σ ∈ ℝ`, and `s ∈ ℝ`, `y ↦ exp (s * y) * abarPDFReal a σ y` is integrable
over `ℝ`. -/
theorem integrable_exp_mul_abarPDFReal {a : ℝ} (ha : 0 ≤ a) (σ s : ℝ) :
    Integrable (fun y : ℝ ↦ exp (s * y) * abarPDFReal a σ y) := by
  have hIic : IntegrableOn (fun y : ℝ ↦ exp (s * y) * abarPDFReal a σ y) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    simp [abarPDFReal_of_nonpos hy]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union (integrableOn_exp_mul_abarPDFReal_Ioi ha σ s)

/-- For all `a ≥ 0`, `σ ∈ ℝ`, and `s ∈ ℝ`, `y ↦ exp (s * y)` is integrable under
`abarMeasure a σ`. -/
theorem integrable_exp_mul_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ s : ℝ) :
    Integrable (fun y : ℝ ↦ exp (s * y)) (abarMeasure a σ) := by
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
  refine (integrable_exp_mul_abarPDFReal ha σ s).congr (.of_forall fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  ring

/-- The exponential integrability domain `integrableExpSet id (abarMeasure a σ)` is all of `ℝ`
(`Set.univ`) for `a ≥ 0`. -/
@[simp]
theorem integrableExpSet_id_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    integrableExpSet id (abarMeasure a σ) = Set.univ := by
  ext s
  simp only [integrableExpSet, mem_ofPred_eq, id_eq, mem_univ, iff_true]
  exact integrable_exp_mul_abarMeasure ha σ s

/-- Over `(0, ∞)`, `∫ y in Ioi 0, exp (s * y) * abarPDFReal a σ y = abarMGF a σ s` for all `a ≥ 0`,
`σ > 0`, and `s ∈ ℝ` (Section II, Eq. (9)). -/
theorem integral_Ioi_zero_exp_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (s : ℝ) :
    (∫ y in Ioi (0 : ℝ), exp (s * y) * abarPDFReal a σ y) = abarMGF a σ s := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  by_cases ha0 : a = 0
  · subst ha0
    rw [abarMGF_zero_left hσ s]
    set b : ℝ := s * σ ^ 2
    have h0 := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b
      (hasDerivAt_meanQuadAntideriv σ b) (integrable_meanQuadIntegrand σ b)
      (tendsto_meanQuadAntideriv_atTop σ b) (fun y _ ↦ by positivity)
    have hcongr : EqOn (fun y : ℝ ↦ exp (s * y) * abarPDFReal 0 σ y)
        (fun y : ℝ ↦ (2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2)) *
          ((1 / (√2 * σ)) *
            ((√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 2 *
              exp (-((y - b) / (√2 * σ)) ^ 2)))) (Ioi 0) := by
      intro y (hy : 0 < y)
      dsimp only [b]
      rw [abarPDFReal_zero_left hσ hy.le, ← mgf_zero_term_rewrite hσ s y]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      h0.2.1, h0.2.2, meanQuadAntideriv_def]
    have hb_div : -b / (√2 * σ) = -(s * σ / √2) := by
      dsimp [b]
      field_simp
    have hb_sq : -(s * σ / √2) ^ 2 = -(s ^ 2 * σ ^ 2 / 2) := by
      rw [div_pow, h2sq]
      ring
    rw [hb_div, TauCeti.Real.erfc_neg, neg_sq, hb_sq]
    have h2inv : (√2)⁻¹ = √2 / 2 := by
      field_simp
      linear_combination -h2sq
    have hquad_eval :
        (√π / 2) * (σ ^ 2 + b ^ 2) -
          (2 * σ ^ 2 *
              ((√π / 4) * (1 - (2 - TauCeti.Real.erfc (s * σ / √2))) -
                (-(s * σ / √2) / 2) * exp (-(s ^ 2 * σ ^ 2 / 2))) +
            2 * √2 * σ * b * (-(1 / 2 : ℝ) * exp (-(s ^ 2 * σ ^ 2 / 2))) +
            b ^ 2 * ((√π / 2) * (1 - (2 - TauCeti.Real.erfc (s * σ / √2))))) =
          (√π / 2) * (σ ^ 2 + s ^ 2 * σ ^ 4) * (2 - TauCeti.Real.erfc (s * σ / √2)) +
            (√2 / 2) * s * σ ^ 3 * exp (-(s ^ 2 * σ ^ 2 / 2)) := by
      dsimp [b]
      have hdiv2 : -(s * σ / √2) / 2 = -(s * σ * (√2)⁻¹) / 2 := by ring
      rw [hdiv2, h2inv]
      ring
    rw [hquad_eval]
    have hexp_cancel : exp (s ^ 2 * σ ^ 2 / 2) * exp (-(s ^ 2 * σ ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hc1 : (2 / (√π * σ ^ 2)) * ((√π / 2) * (σ ^ 2 + s ^ 2 * σ ^ 4)) = 1 + s ^ 2 * σ ^ 2 := by
      field_simp
    have hc2 : (2 / (√π * σ ^ 2)) * ((√2 / 2) * s * σ ^ 3) = √(2 / π) * s * σ := by
      rw [Real.sqrt_div zero_le_two]
      field_simp
    calc
      2 * exp (s ^ 2 * σ ^ 2 / 2) / (√π * σ ^ 2) *
          ((√π / 2) * (σ ^ 2 + s ^ 2 * σ ^ 4) * (2 - TauCeti.Real.erfc (s * σ / √2)) +
            (√2 / 2) * s * σ ^ 3 * exp (-(s ^ 2 * σ ^ 2 / 2))) =
        ((2 / (√π * σ ^ 2)) * ((√π / 2) * (σ ^ 2 + s ^ 2 * σ ^ 4))) *
            exp (s ^ 2 * σ ^ 2 / 2) * (2 - TauCeti.Real.erfc (s * σ / √2)) +
          ((2 / (√π * σ ^ 2)) * ((√2 / 2) * s * σ ^ 3)) *
            (exp (s ^ 2 * σ ^ 2 / 2) * exp (-(s ^ 2 * σ ^ 2 / 2))) := by ring
      _ = (1 + s ^ 2 * σ ^ 2) * exp (s ^ 2 * σ ^ 2 / 2) *
            (2 - TauCeti.Real.erfc (s * σ / √2)) +
          √(2 / π) * s * σ := by
        rw [hc1, hc2, hexp_cancel, mul_one]
  · rw [integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi ha0 hσ s,
      abarMGF_of_ne_zero ha0 hσ s]
    set b₁ : ℝ := a + s * σ ^ 2
    set b₂ : ℝ := -(a - s * σ ^ 2)
    have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₁
      (hasDerivAt_mgfLinearAntideriv σ b₁) (integrable_mgfLinearIntegrand σ b₁)
      (tendsto_mgfLinearAntideriv_atTop σ b₁) (mgf_term_nonneg hσ b₁)).2.2
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ b₂
      (hasDerivAt_mgfLinearAntideriv σ b₂) (integrable_mgfLinearIntegrand σ b₂)
      (tendsto_mgfLinearAntideriv_atTop σ b₂) (mgf_term_nonneg hσ b₂)).2.2
    have hrew1 :
        (∫ t in Ioi (-b₁ / (√2 * σ)), ((√2 * σ * t + b₁) / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-b₁ / (√2 * σ)), (√2 * σ * t + b₁) * exp (-t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    have hrew2 :
        (∫ t in Ioi ((a - s * σ ^ 2) / (√2 * σ)),
          ((√2 * σ * t - (a - s * σ ^ 2)) / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-b₂ / (√2 * σ)), (√2 * σ * t + b₂) * exp (-t ^ 2) := by
      have hlim : -b₂ / (√2 * σ) = (a - s * σ ^ 2) / (√2 * σ) := by dsimp [b₂]; ring
      rw [hlim, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [b₂]
      ring
    change exp (s * (a + s * σ ^ 2 / 2)) *
        (∫ t in Ioi (-b₁ / (√2 * σ)), ((√2 * σ * t + b₁) / (√π * a)) * exp (-t ^ 2)) -
      exp (-s * (a - s * σ ^ 2 / 2)) *
        (∫ t in Ioi ((a - s * σ ^ 2) / (√2 * σ)),
          ((√2 * σ * t - (a - s * σ ^ 2)) / (√π * a)) * exp (-t ^ 2)) = _
    rw [hrew1, hrew2, hpos, hneg]
    unfold mgfLinearAntideriv
    have harg1 : -b₁ / (√2 * σ) = -(b₁ / (√2 * σ)) := neg_div _ _
    have harg2 : -b₂ / (√2 * σ) = (a - s * σ ^ 2) / (√2 * σ) := by dsimp [b₂]; ring
    have hsq1 : -(b₁ / (√2 * σ)) ^ 2 = -b₁ ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, h2sq]
      ring
    have hsq2 : -((a - s * σ ^ 2) / (√2 * σ)) ^ 2 = -(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, h2sq]
      ring
    rw [harg1, harg2, TauCeti.Real.erfc_neg, neg_sq, hsq1, hsq2]
    have hpref1 : (1 / (√π * a)) * (√2 * σ / 2) = σ / (√(2 * π) * a) := by
      rw [Real.sqrt_mul zero_le_two]
      field_simp
      linear_combination h2sq
    have hpref2 : (1 / (√π * a)) * (√π / 2) = 1 / (2 * a) := by
      field_simp
    dsimp [b₁, b₂]
    linear_combination
      (exp (s * (a + s * σ ^ 2 / 2)) * exp (-(a + s * σ ^ 2) ^ 2 / (2 * σ ^ 2)) -
        exp (-s * (a - s * σ ^ 2 / 2)) * exp (-(a - s * σ ^ 2) ^ 2 / (2 * σ ^ 2))) * hpref1 +
      (exp (s * (a + s * σ ^ 2 / 2)) * (a + s * σ ^ 2) *
          (2 - TauCeti.Real.erfc ((a + s * σ ^ 2) / (√2 * σ))) +
        exp (-s * (a - s * σ ^ 2 / 2)) * (a - s * σ ^ 2) *
          TauCeti.Real.erfc ((a - s * σ ^ 2) / (√2 * σ))) * hpref2

/-- Over `ℝ`, `∫ y, exp (s * y) * abarPDFReal a σ y = abarMGF a σ s` for all `a ≥ 0`, `σ > 0`,
and `s ∈ ℝ` (Section II, Eq. (9)). -/
theorem integral_exp_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (s : ℝ) :
    (∫ y : ℝ, exp (s * y) * abarPDFReal a σ y) = abarMGF a σ s := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), exp (s * y) * abarPDFReal a σ y = 0 := fun y hy ↦ by
    rw [abarPDFReal_of_nonpos (not_lt.mp hy), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_exp_mul_abarPDFReal ha hσ s]

/-- The moment-generating function `mgf id (abarMeasure a σ) s` equals `abarMGF a σ s` for all
`a ≥ 0`, `σ > 0`, and `s ∈ ℝ` (Section II, Eq. (9)). -/
theorem mgf_id_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (s : ℝ) :
    mgf id (abarMeasure a σ) s = abarMGF a σ s := by
  have hwd : abarMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPDFReal a σ y) := by
    rw [abarMeasure_def]
    congr 1
    ext y
    exact abarPDF_def a σ y
  rw [mgf, hwd,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_abarPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPDFReal_nonneg ha σ))]
  simp_rw [id_eq, smul_eq_mul, mul_comm (abarPDFReal a σ _)]
  exact integral_exp_mul_abarPDFReal ha hσ s

end Papers.arxiv_2212_00923

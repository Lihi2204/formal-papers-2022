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

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2212_00923.AbarCDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# The Abar+ Probability Distribution: Density, Special Cases, Limits, CDF, and MGF

This module formalizes Section III.C (Application 3, Eqs. `\label{abar+}` (14), `\label{abar+cdf}`
(15), (16), and (19)) of `arXiv:2212.00923v6`: the probability density function (PDF)
`f_{a,σ}^+(y)` of the Abar+
distribution, its hyperbolic-sine representation, its Jacobian relation to the Abar density,
the `a → 0` L'Hôpital limit and `Gamma(3 / 2, 1 / (2 σ^2))` specialization, the `a → ∞` all-zero
limit, the cumulative distribution function `F_{a,σ}(√y)`, the squaring/square-root measure
pushforward relations between `abarMeasure` and `abarPlusMeasure`, and the moment-generating
function of `abarPlusMeasure`.

## Main declarations

- `Papers.«arxiv-2212.00923».abarPlusPDFReal`, `Papers.«arxiv-2212.00923».abarPlusPDF`,
  `Papers.«arxiv-2212.00923».abarPlusMeasure`: real density, `ℝ≥0∞`-valued density, and measure of
  the Abar+ distribution.
- `Papers.«arxiv-2212.00923».abarPlusPDFReal_of_pos`,
  `Papers.«arxiv-2212.00923».abarPlusPDFReal_eq_sinh`,
  `Papers.«arxiv-2212.00923».abarPlusPDFReal_eq_abarPDFReal_div`: exponential-difference,
  hyperbolic-sine, and Jacobian representations of the Abar+ PDF.
- `Papers.«arxiv-2212.00923».tendsto_lhopital_abarPlusPDFReal_zero_left`,
  `Papers.«arxiv-2212.00923».tendsto_abarPlusPDFReal_zero_left`,
  `Papers.«arxiv-2212.00923».abarPlusPDFReal_zero_left_eq_gammaPDFReal`,
  `Papers.«arxiv-2212.00923».abarPlusMeasure_zero_left_eq_gammaMeasure`: the `a → 0` L'Hôpital
  limit and identification with `Gamma(3 / 2, 1 / (2 σ^2))`.
- `Papers.«arxiv-2212.00923».tendsto_abarPlusPDFReal_atTop`,
  `Papers.«arxiv-2212.00923».abarPlusPDFReal_le`,
  `Papers.«arxiv-2212.00923».tendstoUniformly_abarPlusPDFReal_atTop`: pointwise and uniform
  convergence to `0` on `ℝ` as `a → ∞`.
- `Papers.«arxiv-2212.00923».hasDerivAt_abarCDFReal_sqrt`,
  `Papers.«arxiv-2212.00923».integral_Ioi_abarPlusPDFReal`,
  `Papers.«arxiv-2212.00923».integral_abarPlusPDFReal_eq_one`,
  `Papers.«arxiv-2212.00923».isProbabilityMeasure_abarPlusMeasure`,
  `Papers.«arxiv-2212.00923».cdf_abarPlusMeasure_eq`: chain-rule derivative of `F_{a,σ}(√y)`,
  normalization, and CDF of the Abar+ distribution.
- `Papers.«arxiv-2212.00923».abarMeasure_map_sq`,
  `Papers.«arxiv-2212.00923».abarPlusMeasure_map_sqrt`,
  `Papers.«arxiv-2212.00923».mgf_id_abarPlusMeasure`: measure pushforward identities between
  `abarMeasure` and `abarPlusMeasure`, and the moment-generating function of `abarPlusMeasure`.

## Source correspondence

- Section III.C, Theorem 2, Eq. `\label{abar+}` (Eq. (14), `AzimiPDF_arXiv.tex`):
  `abarPlusPDFReal`, `abarPlusPDFReal_of_pos`, `abarPlusPDFReal_eq_sinh`.
- Section III.C, proof of Theorem 2, Eq. `\label{abar+cdf}` (Eq. (15), `AzimiPDF_arXiv.tex`):
  `abarPlusPDFReal_eq_abarPDFReal_div`, `hasDerivAt_abarCDFReal_sqrt`,
  `integral_Ioi_abarPlusPDFReal`, `cdf_abarPlusMeasure_eq`, `abarMeasure_map_sq`,
  `abarPlusMeasure_map_sqrt`.
- Section III.C, Eq. (16) and `a = 0` Gamma limit (`AzimiPDF_arXiv.tex`):
  `abarPlusPDFReal_zero_left`, `tendsto_lhopital_abarPlusPDFReal_zero_left`,
  `tendsto_abarPlusPDFReal_zero_left`, `abarPlusPDFReal_zero_left_eq_gammaPDFReal`,
  `abarPlusMeasure_zero_left_eq_gammaMeasure`.
- Section III.C, `a → ∞` limit (`AzimiPDF_arXiv.tex`): `tendsto_abarPlusPDFReal_atTop`,
  `abarPlusPDFReal_le`, `tendstoUniformly_abarPlusPDFReal_atTop`.
- Section III.C, Eq. (19) (MGF, `AzimiPDF_arXiv.tex`): `mgf_id_abarPlusMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-! ### Section 1: The Abar+ probability density function -/

/-- The real-valued probability density function `f_{a,σ}^+(y)` of the Abar+ distribution with
location-norm parameter `a ≥ 0` and scale parameter `σ > 0` on `[0, ∞)` (Section III.C, Eqs. (14)
and (16)). At `a = 0` it takes the continuous limiting Gamma density value
`(√y / (√(2π) σ^3)) * exp (-y / (2 σ^2))`, and outside `0 < σ ∧ 0 ≤ y` it vanishes. -/
def abarPlusPDFReal (a σ y : ℝ) : ℝ :=
  if 0 < σ ∧ 0 ≤ y then
    if a = 0 then
      (√y / (√(2 * π) * σ ^ 3)) * exp (-y / (2 * σ ^ 2))
    else
      (1 / (2 * √(2 * π) * a * σ)) *
        (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2)))
  else 0

/-- Defining formula for `abarPlusPDFReal`. -/
theorem abarPlusPDFReal_def (a σ y : ℝ) :
    abarPlusPDFReal a σ y =
      if 0 < σ ∧ 0 ≤ y then
        if a = 0 then
          (√y / (√(2 * π) * σ ^ 3)) * exp (-y / (2 * σ ^ 2))
        else
          (1 / (2 * √(2 * π) * a * σ)) *
            (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2)))
      else 0 := by
  rw [abarPlusPDFReal]

/-- The `ℝ≥0∞`-valued probability density function of the Abar+ distribution. -/
def abarPlusPDF (a σ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (abarPlusPDFReal a σ y)

/-- Defining formula for `abarPlusPDF`. -/
theorem abarPlusPDF_def (a σ y : ℝ) :
    abarPlusPDF a σ y = ENNReal.ofReal (abarPlusPDFReal a σ y) := by
  rw [abarPlusPDF]

/-- The Abar+ measure on `ℝ` with parameters `a` and `σ`, defined as Lebesgue measure weighted by
`abarPlusPDF a σ`. -/
def abarPlusMeasure (a σ : ℝ) : Measure ℝ :=
  volume.withDensity (abarPlusPDF a σ)

/-- Defining formula for `abarPlusMeasure`. -/
theorem abarPlusMeasure_def (a σ : ℝ) :
    abarPlusMeasure a σ = volume.withDensity (abarPlusPDF a σ) := by
  rw [abarPlusMeasure]

/-- For `a ≠ 0`, `σ > 0`, and `y ≥ 0`, the Abar+ density is given by its exponential-difference
formula (Eq. `\label{abar+}`). -/
theorem abarPlusPDFReal_of_ne_zero {a σ y : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPlusPDFReal a σ y =
      (1 / (2 * √(2 * π) * a * σ)) *
        (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) := by
  simp [abarPlusPDFReal, ha, hσ, hy]

/-- For `a > 0`, `σ > 0`, and `y ≥ 0`, the Abar+ density is given by its exponential-difference
closed form (Eq. `\label{abar+}`). -/
theorem abarPlusPDFReal_of_pos {a σ y : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPlusPDFReal a σ y =
      (1 / (2 * √(2 * π) * a * σ)) *
        (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) :=
  abarPlusPDFReal_of_ne_zero ha.ne' hσ hy

/-- At `a = 0`, `σ > 0`, and `y ≥ 0`, the Abar+ density specializes to Eq. (16):
`f_{0,σ}^+(y) = (√y / (√(2π) σ^3)) * exp (-y / (2 σ^2))`. -/
@[simp]
theorem abarPlusPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPlusPDFReal 0 σ y = (√y / (√(2 * π) * σ ^ 3)) * exp (-y / (2 * σ ^ 2)) := by
  simp [abarPlusPDFReal, hσ, hy]

/-- The Abar+ density vanishes at `y = 0` for all parameter values. -/
@[simp]
theorem abarPlusPDFReal_zero_right (a σ : ℝ) : abarPlusPDFReal a σ 0 = 0 := by
  by_cases hσ : 0 < σ
  · by_cases ha : a = 0 <;> simp [abarPlusPDFReal, hσ, ha]
  · simp [abarPlusPDFReal, hσ]

/-- The Abar+ density vanishes on the negative half-line `y < 0`. -/
@[simp]
theorem abarPlusPDFReal_of_neg {a σ y : ℝ} (hy : y < 0) : abarPlusPDFReal a σ y = 0 := by
  simp [abarPlusPDFReal, not_le.mpr hy]

/-- The Abar+ density vanishes on the nonpositive half-line `y ≤ 0`. -/
theorem abarPlusPDFReal_of_nonpos {a σ y : ℝ} (hy : y ≤ 0) : abarPlusPDFReal a σ y = 0 := by
  rcases hy.lt_or_eq with hlt | rfl
  · exact abarPlusPDFReal_of_neg hlt
  · exact abarPlusPDFReal_zero_right a σ

/-- The Abar+ density vanishes when the scale parameter is nonpositive (`σ ≤ 0`). -/
@[simp]
theorem abarPlusPDFReal_of_scale_nonpos {a σ y : ℝ} (hσ : σ ≤ 0) : abarPlusPDFReal a σ y = 0 := by
  simp [abarPlusPDFReal, not_lt.mpr hσ]

/-- The `ℝ≥0∞`-valued Abar+ density vanishes on the nonpositive half-line `y ≤ 0`. -/
theorem abarPlusPDF_of_nonpos {a σ y : ℝ} (hy : y ≤ 0) : abarPlusPDF a σ y = 0 := by
  simp [abarPlusPDF, abarPlusPDFReal_of_nonpos hy]

/-- The hyperbolic-sine representation of the Abar+ density for `a ≠ 0`, `σ > 0`, and `y ≥ 0`
(Eq. `\label{abar+}`, second form):
`f_{a,σ}^+(y) = (1 / (√(2π) a σ)) * exp (-(a^2 + y) / (2 σ^2)) * sinh (a √y / σ^2)`. -/
theorem abarPlusPDFReal_eq_sinh {a σ y : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPlusPDFReal a σ y =
      (1 / (√(2 * π) * a * σ)) * exp (-(a ^ 2 + y) / (2 * σ ^ 2)) *
        sinh (a * √y / σ ^ 2) := by
  rw [abarPlusPDFReal_of_ne_zero ha hσ hy, Real.sinh_eq]
  have hy_sq : √y ^ 2 = y := Real.sq_sqrt hy
  have h1 : -(a - √y) ^ 2 / (2 * σ ^ 2) = -(a ^ 2 + y) / (2 * σ ^ 2) + a * √y / σ ^ 2 := by
    calc
      -(a - √y) ^ 2 / (2 * σ ^ 2) = -(a ^ 2 - 2 * a * √y + √y ^ 2) / (2 * σ ^ 2) := by ring
      _ = -(a ^ 2 - 2 * a * √y + y) / (2 * σ ^ 2) := by rw [hy_sq]
      _ = -(a ^ 2 + y) / (2 * σ ^ 2) + a * √y / σ ^ 2 := by field_simp; ring
  have h2 : -(a + √y) ^ 2 / (2 * σ ^ 2) = -(a ^ 2 + y) / (2 * σ ^ 2) + -(a * √y / σ ^ 2) := by
    calc
      -(a + √y) ^ 2 / (2 * σ ^ 2) = -(a ^ 2 + 2 * a * √y + √y ^ 2) / (2 * σ ^ 2) := by ring
      _ = -(a ^ 2 + 2 * a * √y + y) / (2 * σ ^ 2) := by rw [hy_sq]
      _ = -(a ^ 2 + y) / (2 * σ ^ 2) + -(a * √y / σ ^ 2) := by field_simp; ring
  rw [h1, h2, Real.exp_add, Real.exp_add, ← mul_sub]
  ring

/-- The Jacobian relation between the Abar+ density and the Abar density on `(0, ∞)`:
`f_{a,σ}^+(y) = f_{a,σ}(√y) / (2 √y)`. -/
theorem abarPlusPDFReal_eq_abarPDFReal_div {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    abarPlusPDFReal a σ y = abarPDFReal a σ √y / (2 * √y) := by
  have hsqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy
  have hsqrt_ne : √y ≠ 0 := hsqrt_pos.ne'
  have hsq : √y ^ 2 = y := Real.sq_sqrt hy.le
  by_cases ha : a = 0
  · subst ha
    rw [abarPlusPDFReal_zero_left hσ hy.le, abarPDFReal_zero_left hσ hsqrt_pos.le, hsq,
      Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    nlinarith [h2sq]
  · rw [abarPlusPDFReal_of_ne_zero ha hσ hy.le, abarPDFReal_of_ne_zero ha hσ hsqrt_pos.le]
    have hsub : (√y - a) ^ 2 = (a - √y) ^ 2 := by ring
    have hadd : (√y + a) ^ 2 = (a + √y) ^ 2 := by ring
    rw [hsub, hadd]
    field_simp

/-- The Abar+ density is nonnegative for all `a ≥ 0` and all `σ, y ∈ ℝ`. -/
theorem abarPlusPDFReal_nonneg {a : ℝ} (ha : 0 ≤ a) (σ y : ℝ) :
    0 ≤ abarPlusPDFReal a σ y := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [abarPlusPDFReal_of_scale_nonpos hσ]
  rcases le_or_gt y 0 with hy | hy
  · rw [abarPlusPDFReal_of_nonpos hy]
  rw [abarPlusPDFReal_eq_abarPDFReal_div hσ hy]
  exact div_nonneg (abarPDFReal_nonneg ha σ √y) (by positivity)

/-- For `a ≥ 0`, `σ > 0`, and `y > 0`, the Abar+ density is strictly positive. -/
theorem abarPlusPDFReal_pos {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 < y) :
    0 < abarPlusPDFReal a σ y := by
  rw [abarPlusPDFReal_eq_abarPDFReal_div hσ hy]
  exact div_pos (abarPDFReal_pos ha hσ (Real.sqrt_pos.mpr hy)) (by positivity)

/-- Converting `abarPlusPDF a σ y` back to `ℝ` recovers `abarPlusPDFReal a σ y` when `a ≥ 0`. -/
@[simp]
theorem toReal_abarPlusPDF {a : ℝ} (ha : 0 ≤ a) (σ y : ℝ) :
    (abarPlusPDF a σ y).toReal = abarPlusPDFReal a σ y :=
  ENNReal.toReal_ofReal (abarPlusPDFReal_nonneg ha σ y)

/-- The real Abar+ density is measurable in `y`. -/
@[fun_prop]
theorem measurable_abarPlusPDFReal (a σ : ℝ) : Measurable (abarPlusPDFReal a σ) := by
  unfold abarPlusPDFReal
  refine Measurable.ite (by measurability) ?_ measurable_const
  by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> fun_prop

/-- The `ℝ≥0∞`-valued Abar+ density is measurable in `y`. -/
@[fun_prop]
theorem measurable_abarPlusPDF (a σ : ℝ) : Measurable (abarPlusPDF a σ) :=
  (measurable_abarPlusPDFReal a σ).ennreal_ofReal

/-! ### Section 2: Parameter limits (`a → 0`, Gamma specialization, and `a → ∞`) -/

/-- The L'Hôpital differentiated expression in Eq. (16) converges as `a → 0` to
`abarPlusPDFReal 0 σ y = (√y / (√(2π) σ^3)) * exp (-y / (2 σ^2))`. -/
theorem tendsto_lhopital_abarPlusPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    Tendsto
      (fun a : ℝ ↦
        (-(1 / σ ^ 2) * (a - √y) * exp (-(a - √y) ^ 2 / (2 * σ ^ 2))) /
          (2 * √(2 * π) * σ) +
        ((1 / σ ^ 2) * (a + √y) * exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) /
          (2 * √(2 * π) * σ))
      (𝓝 0) (𝓝 (abarPlusPDFReal 0 σ y)) := by
  rw [abarPlusPDFReal_zero_left hσ hy]
  have hcont : Continuous
      (fun a : ℝ ↦
        (-(1 / σ ^ 2) * (a - √y) * exp (-(a - √y) ^ 2 / (2 * σ ^ 2))) /
          (2 * √(2 * π) * σ) +
        ((1 / σ ^ 2) * (a + √y) * exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) /
          (2 * √(2 * π) * σ)) := by fun_prop
  convert hcont.tendsto 0 using 2
  have hsq : √y ^ 2 = y := Real.sq_sqrt hy
  have h1 : -(0 - √y) ^ 2 / (2 * σ ^ 2) = -y / (2 * σ ^ 2) := by
    rw [zero_sub, neg_sq, hsq]
  have h2 : -(0 + √y) ^ 2 / (2 * σ ^ 2) = -y / (2 * σ ^ 2) := by
    rw [zero_add, hsq]
  rw [h1, h2]
  ring

/-- As `a → 0`, the Abar+ density `abarPlusPDFReal a σ y` converges to `abarPlusPDFReal 0 σ y`. -/
theorem tendsto_abarPlusPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    Tendsto (fun a : ℝ ↦ abarPlusPDFReal a σ y) (𝓝 0) (𝓝 (abarPlusPDFReal 0 σ y)) := by
  rcases hy.eq_or_lt' with rfl | hy_pos
  · simp only [abarPlusPDFReal_zero_right, tendsto_const_nhds]
  · have hlim := (tendsto_abarPDFReal_zero_left hσ (Real.sqrt_nonneg y)).div_const (2 * √y)
    simpa only [← abarPlusPDFReal_eq_abarPDFReal_div hσ hy_pos] using hlim

/-- At `a = 0`, the Abar+ density coincides with the Gamma density
`ProbabilityTheory.gammaPDFReal (3 / 2) (1 / (2 * σ ^ 2))` of shape `3 / 2` and rate
`1 / (2 σ^2)` (scale `2 σ^2`, Section III.C, `AzimiPDF_arXiv.tex`). -/
theorem abarPlusPDFReal_zero_left_eq_gammaPDFReal {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPlusPDFReal 0 σ y = ProbabilityTheory.gammaPDFReal (3 / 2) (1 / (2 * σ ^ 2)) y := by
  rw [abarPlusPDFReal_zero_left hσ hy, ProbabilityTheory.gammaPDFReal, ite_eq_left hy]
  have h3 : (3 : ℝ) / 2 = 1 / 2 + 1 := by ring
  have hGamma : Real.Gamma ((3 : ℝ) / 2) = √π / 2 := by
    rw [h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hy_rpow : y ^ ((3 : ℝ) / 2 - 1) = √y := by
    have he : (3 : ℝ) / 2 - 1 = 1 / 2 := by ring
    rw [he, ← Real.sqrt_eq_rpow]
  have hr_rpow : (1 / (2 * σ ^ 2)) ^ ((3 : ℝ) / 2) = 1 / (2 * √2 * σ ^ 3) := by
    have hpos : 0 < 1 / (2 * σ ^ 2) := by positivity
    have he : (3 : ℝ) / 2 = 1 + 1 / 2 := by ring
    rw [he, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hσ.le]
    ring
  have hexp : -(1 / (2 * σ ^ 2) * y) = -y / (2 * σ ^ 2) := by ring
  rw [hGamma, hy_rpow, hr_rpow, hexp, Real.sqrt_mul zero_le_two]
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- At `a = 0` and `σ > 0`, `abarPlusMeasure 0 σ` equals the Gamma measure
`ProbabilityTheory.gammaMeasure (3 / 2) (1 / (2 * σ ^ 2))`. -/
theorem abarPlusMeasure_zero_left_eq_gammaMeasure {σ : ℝ} (hσ : 0 < σ) :
    abarPlusMeasure 0 σ = ProbabilityTheory.gammaMeasure (3 / 2) (1 / (2 * σ ^ 2)) := by
  rw [abarPlusMeasure_def, ProbabilityTheory.gammaMeasure]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  rcases lt_or_ge y 0 with hy | hy
  · rw [abarPlusPDF_of_nonpos hy.le, ProbabilityTheory.gammaPDF_of_neg hy]
  · rw [abarPlusPDF_def, ProbabilityTheory.gammaPDF,
      abarPlusPDFReal_zero_left_eq_gammaPDFReal hσ hy]

private theorem tendsto_self_atTop : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id

/-- As `a → ∞`, the Abar+ density `abarPlusPDFReal a σ y` converges pointwise to `0` for every
`σ, y ∈ ℝ` (Section III.C, `AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarPlusPDFReal_atTop (σ y : ℝ) :
    Tendsto (fun a : ℝ ↦ abarPlusPDFReal a σ y) atTop (𝓝 0) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp only [abarPlusPDFReal_of_scale_nonpos hσ, tendsto_const_nhds]
  rcases le_or_gt y 0 with hy | hy
  · simp only [abarPlusPDFReal_of_nonpos hy, tendsto_const_nhds]
  have h1 : Tendsto (fun a : ℝ ↦ -(a - √y) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hlin : Tendsto (fun a : ℝ ↦ a - √y) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-√y) tendsto_self_atTop
    have hsq : Tendsto (fun a : ℝ ↦ (a - √y) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  have h2 : Tendsto (fun a : ℝ ↦ -(a + √y) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hlin : Tendsto (fun a : ℝ ↦ a + √y) atTop atTop :=
      tendsto_atTop_add_const_right atTop (√y) tendsto_self_atTop
    have hsq : Tendsto (fun a : ℝ ↦ (a + √y) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  have hexp1 : Tendsto (fun a : ℝ ↦ exp (-(a - √y) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have hexp2 : Tendsto (fun a : ℝ ↦ exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have hfac : Tendsto (fun a : ℝ ↦ 1 / (2 * √(2 * π) * a * σ)) atTop (𝓝 0) := by
    have hrew : (fun a : ℝ ↦ 1 / (2 * √(2 * π) * a * σ)) =
        fun a : ℝ ↦ (1 / (2 * √(2 * π) * σ)) / a := by
      ext a
      ring
    rw [hrew]
    exact tendsto_const_nhds.div_atTop tendsto_self_atTop
  have hprod : Tendsto
      (fun a : ℝ ↦
        (1 / (2 * √(2 * π) * a * σ)) *
          (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2))))
      atTop (𝓝 0) := by
    simpa using hfac.mul (hexp1.sub hexp2)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (abarPlusPDFReal_of_pos ha hσ hy.le).symm

/-- Uniform upper bound for the Abar+ density: for all `a > 0`, `σ > 0`, and `y ∈ ℝ`,
`abarPlusPDFReal a σ y ≤ 1 / (2 * √(2 * π) * a * σ)`. -/
theorem abarPlusPDFReal_le {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (y : ℝ) :
    abarPlusPDFReal a σ y ≤ 1 / (2 * √(2 * π) * a * σ) := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [abarPlusPDFReal_of_neg hy]
    positivity
  · rw [abarPlusPDFReal_of_pos ha hσ hy]
    have hle1 : exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hnn2 : 0 ≤ exp (-(a + √y) ^ 2 / (2 * σ ^ 2)) := Real.exp_nonneg _
    have hdiff : exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
      linarith
    calc
      1 / (2 * √(2 * π) * a * σ) *
          (exp (-(a - √y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + √y) ^ 2 / (2 * σ ^ 2))) ≤
        1 / (2 * √(2 * π) * a * σ) * 1 :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 1 / (2 * √(2 * π) * a * σ) := mul_one _

/-- As `a → ∞`, `abarPlusPDFReal a σ` converges uniformly on `ℝ` to the all-zero function for
every `σ > 0` (Section III.C, `AzimiPDF_arXiv.tex`). -/
theorem tendstoUniformly_abarPlusPDFReal_atTop {σ : ℝ} (hσ : 0 < σ) :
    TendstoUniformly (fun a y ↦ abarPlusPDFReal a σ y) (fun _ ↦ 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (1 / (2 * √(2 * π) * σ * ε)))] with a ha y
  have ha_pos : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have ha_gt : 1 / (2 * √(2 * π) * σ * ε) < a := lt_of_le_of_lt (le_max_right _ _) ha
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (abarPlusPDFReal_nonneg ha_pos.le σ y)]
  refine (abarPlusPDFReal_le ha_pos hσ y).trans_lt ?_
  have h2π : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * √(2 * π) * σ * ε)).mp ha_gt
  nlinarith

/-! ### Section 3: Cumulative distribution function and measure normalization -/

/-- On `(0, ∞)`, the derivative of `y ↦ abarCDFReal a σ √y` is `abarPlusPDFReal a σ y`
(proof of Theorem 2, Eq. `\label{abar+cdf}`). -/
theorem hasDerivAt_abarCDFReal_sqrt {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ abarCDFReal a σ √t) (abarPlusPDFReal a σ y) y := by
  have hsqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy
  have hd := (hasDerivAt_abarCDFReal (a := a) hσ hsqrt_pos).comp y
    ((hasDerivAt_id y).sqrt hy.ne')
  refine hd.congr_deriv ?_
  rw [id_eq, abarPlusPDFReal_eq_abarPDFReal_div hσ hy]
  ring

/-- As `y → ∞`, `abarCDFReal a σ √y` tends to `1`. -/
theorem tendsto_abarCDFReal_sqrt_atTop {a σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ abarCDFReal a σ √y) atTop (𝓝 1) :=
  (tendsto_abarCDFReal_atTop hσ).comp Real.tendsto_sqrt_atTop

/-- Over `(y, ∞)` for `y ≥ 0`, the Abar+ density integrates to `1 - abarCDFReal a σ √y`. -/
theorem integral_Ioi_abarPlusPDFReal {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    (∫ t in Ioi y, abarPlusPDFReal a σ t) = 1 - abarCDFReal a σ √y := by
  rcases hy.eq_or_lt' with rfl | hy_pos
  · have hcont : ContinuousOn (fun t : ℝ ↦ abarCDFReal a σ √t) (Ici 0) := by
      have hc : ContinuousOn (abarCDFReal a σ) (Ici 0) := fun x hx ↦
        (hasDerivWithinAt_abarCDFReal_Ici hσ hx).continuousWithinAt
      exact hc.comp Real.continuous_sqrt.continuousOn (fun x _ ↦ Real.sqrt_nonneg x)
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ abarCDFReal a σ √u) (abarPlusPDFReal a σ t) t :=
      fun t ht ↦ hasDerivAt_abarCDFReal_sqrt hσ ht
    have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ abarPlusPDFReal a σ t :=
      fun t _ ↦ abarPlusPDFReal_nonneg ha σ t
    exact integral_Ioi_of_hasDerivAt_of_nonneg (hcont 0 (mem_Ici.mpr le_rfl)) hderiv hnn
      (tendsto_abarCDFReal_sqrt_atTop hσ)
  · have hderiv : ∀ t ∈ Ici y,
        HasDerivAt (fun u : ℝ ↦ abarCDFReal a σ √u) (abarPlusPDFReal a σ t) t :=
      fun t (ht : y ≤ t) ↦ hasDerivAt_abarCDFReal_sqrt hσ (hy_pos.trans_le ht)
    have hnn : ∀ t ∈ Ioi y, 0 ≤ abarPlusPDFReal a σ t :=
      fun t _ ↦ abarPlusPDFReal_nonneg ha σ t
    exact integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn
      (tendsto_abarCDFReal_sqrt_atTop hσ)

/-- The Abar+ density is integrable over `ℝ` for all `a ≥ 0`. -/
theorem integrable_abarPlusPDFReal {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (abarPlusPDFReal a σ) := by
  by_cases hσ : 0 < σ
  swap
  · have hzero : abarPlusPDFReal a σ = 0 :=
      funext fun _ ↦ abarPlusPDFReal_of_scale_nonpos (not_lt.mp hσ)
    rw [hzero]
    exact integrable_zero _ _ _
  have hcont : ContinuousOn (fun t : ℝ ↦ abarCDFReal a σ √t) (Ici 0) := by
    have hc : ContinuousOn (abarCDFReal a σ) (Ici 0) := fun x hx ↦
      (hasDerivWithinAt_abarCDFReal_Ici hσ hx).continuousWithinAt
    exact hc.comp Real.continuous_sqrt.continuousOn (fun x _ ↦ Real.sqrt_nonneg x)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ abarCDFReal a σ √u) (abarPlusPDFReal a σ t) t :=
    fun t ht ↦ hasDerivAt_abarCDFReal_sqrt hσ ht
  have hIoi : IntegrableOn (abarPlusPDFReal a σ) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hcont 0 (mem_Ici.mpr le_rfl)) hderiv
      (fun t _ ↦ abarPlusPDFReal_nonneg ha σ t) (tendsto_abarCDFReal_sqrt_atTop hσ)
  have hIic : IntegrableOn (abarPlusPDFReal a σ) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    exact (abarPlusPDFReal_of_nonpos ht).symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The Abar+ density integrates to `1` over `(0, ∞)` for `a ≥ 0` and `σ > 0`. -/
theorem integral_Ioi_zero_abarPlusPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), abarPlusPDFReal a σ y) = 1 := by
  simpa using integral_Ioi_abarPlusPDFReal ha hσ le_rfl

/-- The Abar+ density integrates to `1` over `ℝ` for `a ≥ 0` and `σ > 0`, confirming that
`abarPlusPDFReal a σ` is a valid probability density function. -/
theorem integral_abarPlusPDFReal_eq_one {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, abarPlusPDFReal a σ y) = 1 := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), abarPlusPDFReal a σ y = 0 := fun y hy ↦
    abarPlusPDFReal_of_nonpos (not_lt.mp hy)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_abarPlusPDFReal ha hσ]

/-- Over `[0, y]`, the Abar+ density integrates to `abarCDFReal a σ √y`. -/
theorem intervalIntegral_zero_abarPlusPDFReal {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    (∫ t in (0 : ℝ)..y, abarPlusPDFReal a σ t) = abarCDFReal a σ √y := by
  have hInt : Integrable (abarPlusPDFReal a σ) := integrable_abarPlusPDFReal ha σ
  have hsplit : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hy).symm
  have hdisj : Disjoint (Ioc 0 y) (Ioi y) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
  have hunion := setIntegral_union hdisj measurableSet_Ioi hInt.integrableOn hInt.integrableOn
  rw [← hsplit, integral_Ioi_zero_abarPlusPDFReal ha hσ,
    integral_Ioi_abarPlusPDFReal ha hσ hy] at hunion
  rw [intervalIntegral.integral_of_le hy]
  linarith

/-- For `a ≥ 0` and `σ > 0`, `abarPlusMeasure a σ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    IsProbabilityMeasure (abarPlusMeasure a σ) := by
  constructor
  rw [abarPlusMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_abarPlusPDFReal ha σ)
    (ae_of_all _ (abarPlusPDFReal_nonneg ha σ))
  simp_rw [← abarPlusPDF_def] at h
  rw [← h, integral_abarPlusPDFReal_eq_one ha hσ, ENNReal.ofReal_one]

/-- The cumulative distribution function `ProbabilityTheory.cdf (abarPlusMeasure a σ)` equals
`abarCDFReal a σ √y` everywhere on `ℝ` for `a ≥ 0` and `σ > 0` (Eq. `\label{abar+cdf}`). -/
theorem cdf_abarPlusMeasure_eq {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (y : ℝ) :
    cdf (abarPlusMeasure a σ) y = abarCDFReal a σ √y := by
  let _ := isProbabilityMeasure_abarPlusMeasure ha hσ
  have hwd : abarPlusMeasure a σ =
      volume.withDensity fun x ↦ ENNReal.ofReal (abarPlusPDFReal a σ x) := by
    rw [abarPlusMeasure_def]
    rfl
  have hreal : (volume.withDensity fun x ↦ ENNReal.ofReal (abarPlusPDFReal a σ x)).real (Iic y) =
      ∫ x in Iic y, abarPlusPDFReal a σ x := by
    rw [Measure.real_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_abarPlusPDFReal ha σ).integrableOn
        (ae_restrict_of_ae (ae_of_all _ (abarPlusPDFReal_nonneg ha σ))),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
        abarPlusPDFReal_nonneg ha σ x)]
  rw [cdf_eq_real, hwd, hreal]
  rcases lt_or_ge y 0 with hy | hy
  · rw [Real.sqrt_eq_zero_of_nonpos hy.le, abarCDFReal_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact abarPlusPDFReal_of_nonpos ((mem_Iic.mp ht).trans hy.le)
  · have hsplit : Iic y = Iio (0 : ℝ) ∪ Icc 0 y := (Iio_union_Icc_eq_Iic hy).symm
    have hdisj : Disjoint (Iio (0 : ℝ)) (Icc 0 y) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht1 ht2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Icc
      (integrable_abarPlusPDFReal ha σ).integrableOn
      (integrable_abarPlusPDFReal ha σ).integrableOn]
    have hzero : (∫ t in Iio (0 : ℝ), abarPlusPDFReal a σ t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ abarPlusPDFReal_of_neg ht
    rw [hzero, zero_add, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, intervalIntegral_zero_abarPlusPDFReal ha hσ hy]

/-! ### Section 4: Squaring/square-root pushforwards and moment-generating function -/

/-- Pushing `abarMeasure a σ` forward under `y ↦ y ^ 2` yields `abarPlusMeasure a σ`. -/
theorem abarMeasure_map_sq {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (abarMeasure a σ).map (fun y : ℝ ↦ y ^ 2) = abarPlusMeasure a σ := by
  have hsource : abarMeasure a σ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (2 * t) * abarPlusPDF a σ (t ^ 2)) := by
    rw [abarMeasure_def, ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      have hjac := abarPlusPDFReal_eq_abarPDFReal_div (a := a) hσ ht2
      rw [Real.sqrt_sq ht.le] at hjac
      have hmul : abarPDFReal a σ t = 2 * t * abarPlusPDFReal a σ (t ^ 2) := by
        have htne : 2 * t ≠ 0 := by positivity
        linarith [(div_eq_iff htne).mp hjac.symm]
      rw [indicator_of_mem (mem_Ioi.mpr ht), abarPDF_def, abarPlusPDF_def, hmul,
        ENNReal.ofReal_mul' (abarPlusPDFReal_nonneg ha σ (t ^ 2))]
    · simp [ht, abarPDF_of_nonpos (not_lt.mp ht)]
  have htarget : abarPlusMeasure a σ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (abarPlusPDF a σ) := by
    rw [abarPlusMeasure_def, ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · simp [hy]
    · simp [hy, abarPlusPDF_of_nonpos (not_lt.mp hy)]
  rw [hsource, htarget, TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi]

/-- Pushing `abarPlusMeasure a σ` forward under `Real.sqrt` recovers `abarMeasure a σ`. -/
theorem abarPlusMeasure_map_sqrt {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (abarPlusMeasure a σ).map Real.sqrt = abarMeasure a σ := by
  rw [← abarMeasure_map_sq ha hσ, Measure.map_map (by fun_prop) (by fun_prop)]
  have hsource : abarMeasure a σ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (abarPDF a σ) := by
    rw [abarMeasure_def, ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · simp [hy]
    · simp [hy, abarPDF_of_nonpos (not_lt.mp hy)]
  have hae : ∀ᵐ y ∂abarMeasure a σ, (Real.sqrt ∘ fun t : ℝ ↦ t ^ 2) y = id y := by
    rw [hsource]
    have hmem : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), y ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hmem] with y hy
    exact Real.sqrt_sq (mem_Ioi.mp hy).le
  exact (Measure.map_congr hae).trans Measure.map_id

/-- Pointwise exponential-tilting identity for `abarPlusPDFReal`: for `t < 1 / (2 σ^2)` and
`c = 1 - 2 σ^2 t > 0`, multiplying `abarPlusPDFReal a σ y` by `exp (t * y)` produces a constant
multiple of `abarPlusPDFReal (a / c) (σ / √c) y`. -/
theorem exp_mul_abarPlusPDFReal {a σ t : ℝ} (hσ : 0 < σ) (ht : t < 1 / (2 * σ ^ 2)) (y : ℝ) :
    exp (t * y) * abarPlusPDFReal a σ y =
      (1 - 2 * σ ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
        exp (a ^ 2 * t / (1 - 2 * σ ^ 2 * t)) *
        abarPlusPDFReal (a / (1 - 2 * σ ^ 2 * t)) (σ / √(1 - 2 * σ ^ 2 * t)) y := by
  set c : ℝ := 1 - 2 * σ ^ 2 * t
  have hc : 0 < c := by
    have h1 : 2 * σ ^ 2 * t < 1 := (lt_div_iff₀' (by positivity)).mp ht
    linarith
  have hc_ne : c ≠ 0 := hc.ne'
  have hsqrt_c : 0 < √c := Real.sqrt_pos.mpr hc
  have hsqrt_c_ne : √c ≠ 0 := hsqrt_c.ne'
  have hsq_c : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hσc : 0 < σ / √c := div_pos hσ hsqrt_c
  have hrpow : c ^ (-(3 / 2 : ℝ)) = 1 / (c * √c) := by
    have he : -(3 / 2 : ℝ) = -(1 + 1 / 2 : ℝ) := by ring
    rw [he, Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  rcases lt_or_ge y 0 with hy | hy
  · simp [abarPlusPDFReal_of_neg hy]
  set u : ℝ := √y
  have hy_sq : u ^ 2 = y := Real.sq_sqrt hy
  have hty : t * y = t * u ^ 2 := by rw [hy_sq]
  by_cases ha : a = 0
  · subst ha
    simp only [zero_div, zero_pow two_ne_zero, zero_mul, Real.exp_zero, mul_one,
      abarPlusPDFReal_zero_left hσ hy, abarPlusPDFReal_zero_left hσc hy]
    have hexp : t * y + -y / (2 * σ ^ 2) = -y / (2 * (σ / √c) ^ 2) := by
      rw [div_pow, hsq_c]
      have : 2 * σ ^ 2 * t = 1 - c := by ring
      field_simp
      nlinarith [this]
    have hcub : (σ / √c) ^ 3 = σ ^ 3 / (c * √c) := by
      rw [div_pow]
      have hc3 : √c ^ 3 = c * √c := by
        calc
          √c ^ 3 = √c ^ 2 * √c := by ring
          _ = c * √c := by rw [hsq_c]
      rw [hc3]
    calc
      exp (t * y) * (u / (√(2 * π) * σ ^ 3) * exp (-y / (2 * σ ^ 2))) =
          (u / (√(2 * π) * σ ^ 3)) * (exp (t * y) * exp (-y / (2 * σ ^ 2))) := by ring
      _ = (u / (√(2 * π) * σ ^ 3)) * exp (-y / (2 * (σ / √c) ^ 2)) := by
          rw [← Real.exp_add, hexp]
      _ = c ^ (-(3 / 2 : ℝ)) *
          (u / (√(2 * π) * (σ / √c) ^ 3) * exp (-y / (2 * (σ / √c) ^ 2))) := by
          rw [hrpow, hcub]
          field_simp
  · have hac : a / c ≠ 0 := div_ne_zero ha hc_ne
    rw [abarPlusPDFReal_of_ne_zero ha hσ hy, abarPlusPDFReal_of_ne_zero hac hσc hy]
    have h2cst : 2 * σ ^ 2 * t = 1 - c := by ring
    have hexp1 : t * y + -(a - u) ^ 2 / (2 * σ ^ 2) =
        a ^ 2 * t / c + -(a / c - u) ^ 2 / (2 * (σ / √c) ^ 2) := by
      rw [hty, div_pow, hsq_c]
      field_simp
      linear_combination (-(a ^ 2) - c * u ^ 2) * h2cst
    have hexp2 : t * y + -(a + u) ^ 2 / (2 * σ ^ 2) =
        a ^ 2 * t / c + -(a / c + u) ^ 2 / (2 * (σ / √c) ^ 2) := by
      rw [hty, div_pow, hsq_c]
      field_simp
      linear_combination (-(a ^ 2) - c * u ^ 2) * h2cst
    have hpref : 1 / (2 * √(2 * π) * a * σ) =
        c ^ (-(3 / 2 : ℝ)) * (1 / (2 * √(2 * π) * (a / c) * (σ / √c))) := by
      rw [hrpow]
      field_simp
    calc
      exp (t * y) *
          (1 / (2 * √(2 * π) * a * σ) *
            (exp (-(a - u) ^ 2 / (2 * σ ^ 2)) - exp (-(a + u) ^ 2 / (2 * σ ^ 2)))) =
        (1 / (2 * √(2 * π) * a * σ)) *
          (exp (t * y + -(a - u) ^ 2 / (2 * σ ^ 2)) -
            exp (t * y + -(a + u) ^ 2 / (2 * σ ^ 2))) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ = c ^ (-(3 / 2 : ℝ)) * exp (a ^ 2 * t / c) *
          (1 / (2 * √(2 * π) * (a / c) * (σ / √c)) *
            (exp (-(a / c - u) ^ 2 / (2 * (σ / √c) ^ 2)) -
              exp (-(a / c + u) ^ 2 / (2 * (σ / √c) ^ 2)))) := by
        rw [hexp1, hexp2, Real.exp_add, Real.exp_add, hpref]
        ring

/-- For `a ≥ 0`, `σ > 0`, and `t < 1 / (2 σ^2)`, `y ↦ exp (t * y)` is integrable under
`abarPlusMeasure a σ`. -/
theorem integrable_exp_mul_abarPlusMeasure {a σ t : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (ht : t < 1 / (2 * σ ^ 2)) :
    Integrable (fun y : ℝ ↦ exp (t * y)) (abarPlusMeasure a σ) := by
  have hc : 0 < 1 - 2 * σ ^ 2 * t := by
    have h1 : 2 * σ ^ 2 * t < 1 := (lt_div_iff₀' (by positivity)).mp ht
    linarith
  have hwd : abarPlusMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPlusPDFReal a σ y) := by
    rw [abarPlusMeasure_def]
    rfl
  rw [hwd,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_abarPlusPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPlusPDFReal_nonneg ha σ))]
  have hfun : (fun y : ℝ ↦ abarPlusPDFReal a σ y • exp (t * y)) =
      fun y : ℝ ↦
        ((1 - 2 * σ ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
          exp (a ^ 2 * t / (1 - 2 * σ ^ 2 * t))) *
          abarPlusPDFReal (a / (1 - 2 * σ ^ 2 * t)) (σ / √(1 - 2 * σ ^ 2 * t)) y := by
    ext y
    rw [smul_eq_mul, mul_comm, exp_mul_abarPlusPDFReal hσ ht y]
  rw [hfun]
  exact (integrable_abarPlusPDFReal (div_nonneg ha hc.le) _).const_mul _

/-- For `a ≥ 0` and `σ > 0`, `0` lies in the interior of
`integrableExpSet id (abarPlusMeasure a σ)`. -/
theorem zero_mem_interior_integrableExpSet_abarPlusMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (0 : ℝ) ∈ interior (integrableExpSet id (abarPlusMeasure a σ)) := by
  refine mem_interior.mpr ⟨Iio (1 / (2 * σ ^ 2)), ?_, isOpen_Iio, mem_Iio.mpr (by positivity)⟩
  intro t ht
  simpa only [integrableExpSet, mem_ofPred_eq, id_eq] using
    integrable_exp_mul_abarPlusMeasure ha hσ ht

/-- The moment-generating function of `abarPlusMeasure a σ` for `a ≥ 0`, `σ > 0`, and
`t < 1 / (2 σ^2)` is `(1 - 2 σ^2 t)^(-3/2) * exp (a^2 t / (1 - 2 σ^2 t))`. -/
theorem mgf_id_abarPlusMeasure {a σ t : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (ht : t < 1 / (2 * σ ^ 2)) :
    mgf id (abarPlusMeasure a σ) t =
      (1 - 2 * σ ^ 2 * t) ^ (-(3 / 2 : ℝ)) * exp (a ^ 2 * t / (1 - 2 * σ ^ 2 * t)) := by
  have hc : 0 < 1 - 2 * σ ^ 2 * t := by
    have h1 : 2 * σ ^ 2 * t < 1 := (lt_div_iff₀' (by positivity)).mp ht
    linarith
  have hσc : 0 < σ / √(1 - 2 * σ ^ 2 * t) := div_pos hσ (Real.sqrt_pos.mpr hc)
  have hwd : abarPlusMeasure a σ =
      volume.withDensity fun y ↦ ENNReal.ofReal (abarPlusPDFReal a σ y) := by
    rw [abarPlusMeasure_def]
    rfl
  rw [mgf, hwd,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_abarPlusPDFReal a σ).aemeasurable
      (ae_of_all _ (abarPlusPDFReal_nonneg ha σ))]
  have hfun : (fun y : ℝ ↦ abarPlusPDFReal a σ y • exp (t * id y)) =
      fun y : ℝ ↦
        ((1 - 2 * σ ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
          exp (a ^ 2 * t / (1 - 2 * σ ^ 2 * t))) *
          abarPlusPDFReal (a / (1 - 2 * σ ^ 2 * t)) (σ / √(1 - 2 * σ ^ 2 * t)) y := by
    ext y
    rw [id_eq, smul_eq_mul, mul_comm, exp_mul_abarPlusPDFReal hσ ht y]
  rw [hfun, integral_const_mul, integral_abarPlusPDFReal_eq_one (div_nonneg ha hc.le) hσc, mul_one]

end Papers.arxiv_2212_00923

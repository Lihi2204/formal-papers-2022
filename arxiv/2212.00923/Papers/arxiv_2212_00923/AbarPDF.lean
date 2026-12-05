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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic

/-!
# The Abar Probability Distribution: Density, Special Cases, and Parameter Limits

This module formalizes Definition 1 of `arXiv:2212.00923v6`: the probability density function
(PDF) of the Abar distribution, its hyperbolic-sine representation, nonnegativity, the `a = 0`
Maxwell–Boltzmann specialization and L'Hôpital limit, and the `a → ∞` Gaussian asymptotic regime.

For parameters `a ≥ 0` and `σ > 0`, the Abar density `abarPDFReal a σ` on `[0, ∞)` is given for
`a > 0` and `y ≥ 0` by
`f_{a,σ}(y) = y / (√(2π) σ a) * (exp (-(y - a)^2 / (2 σ^2)) - exp (-(y + a)^2 / (2 σ^2)))`
`= √(2 / π) * (y / (σ a)) * exp (-(y^2 + a^2) / (2 σ^2)) * sinh (y a / σ^2)`,
and at the boundary `a = 0` by its continuous limit
`f_{0,σ}(y) = √(2 / π) * (y^2 / σ^3) * exp (-y^2 / (2 σ^2))`.

## Main declarations

- `Papers.«arxiv-2212.00923».abarPDFReal`, `Papers.«arxiv-2212.00923».abarPDF`,
  `Papers.«arxiv-2212.00923».abarMeasure`: real density, `ℝ≥0∞`-valued density, and measure of the
  Abar distribution.
- `Papers.«arxiv-2212.00923».abarPDFReal_of_pos`, `Papers.«arxiv-2212.00923».abarPDFReal_eq_sinh`:
  exponential-difference and hyperbolic-sine closed forms of the Abar PDF.
- `Papers.«arxiv-2212.00923».abarPDFReal_zero_left`,
  `Papers.«arxiv-2212.00923».abarPDFReal_zero_left_eq_chiPDFReal`,
  `Papers.«arxiv-2212.00923».tendsto_lhopital_abarPDFReal_zero_left`,
  `Papers.«arxiv-2212.00923».tendsto_abarPDFReal_zero_left`: the `a = 0` specialization, its
  identification with the three-degree central chi (Maxwell–Boltzmann) density, and the `a → 0`
  L'Hôpital limit.
- `Papers.«arxiv-2212.00923».tendsto_abarPDFReal_lhopital_atTop`,
  `Papers.«arxiv-2212.00923».tendsto_abarPDFReal_add_atTop`,
  `Papers.«arxiv-2212.00923».tendsto_abarPDFReal_sub_gaussianPDFReal_atTop`,
  `Papers.«arxiv-2212.00923».abs_abarPDFReal_sub_gaussianPDFReal_le`,
  `Papers.«arxiv-2212.00923».tendstoUniformlyOn_abarPDFReal_sub_gaussianPDFReal_atTop`: the
  `a → ∞` pointwise and uniform asymptotic convergence of the Abar density toward the Gaussian
  density `N(a, σ^2)`.
- `Papers.«arxiv-2212.00923».exp_neg_sub_sq_ge_exp_neg_add_sq`,
  `Papers.«arxiv-2212.00923».abarPDFReal_nonneg`, `Papers.«arxiv-2212.00923».abarPDFReal_pos`:
  pointwise nonnegativity and strict positivity on `(0, ∞)`.

## Source correspondence

- Definition 1, Eq. `\label{abar}` (Eq. (1), `AzimiPDF_arXiv.tex`): `abarPDFReal`,
  `abarPDFReal_of_pos`, `abarPDFReal_eq_sinh`.
- Definition 1, `a = 0` special case (Eq. (2), `AzimiPDF_arXiv.tex`): `abarPDFReal_zero_left`,
  `abarPDFReal_zero_left_eq_chiPDFReal`, `tendsto_lhopital_abarPDFReal_zero_left`,
  `tendsto_abarPDFReal_zero_left`.
- Definition 1, `a → ∞` Gaussian specialization (Eq. (3), `AzimiPDF_arXiv.tex`):
  `tendsto_abarPDFReal_lhopital_atTop`, `tendsto_abarPDFReal_add_atTop`,
  `tendsto_abarPDFReal_sub_gaussianPDFReal_atTop`, `abs_abarPDFReal_sub_gaussianPDFReal_le`,
  `tendstoUniformlyOn_abarPDFReal_sub_gaussianPDFReal_atTop`.
- Definition 1, nonnegativity (`AzimiPDF_arXiv.tex`):
  `exp_neg_sub_sq_ge_exp_neg_add_sq`, `abarPDFReal_nonneg`, `abarPDFReal_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-! ### Section 1: The Abar probability density function -/

/-- The real-valued probability density function `f_{a,σ}(y)` of the Abar distribution with
nonnegative location-norm parameter `a` and scale parameter `σ > 0` on `[0, ∞)`. For `a = 0` it
takes the continuous limiting value `√(2 / π) * (y^2 / σ^3) * exp (-y^2 / (2 σ^2))`, and outside
`0 < σ ∧ 0 ≤ y` it vanishes. -/
def abarPDFReal (a σ y : ℝ) : ℝ :=
  if 0 < σ ∧ 0 ≤ y then
    if a = 0 then
      √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
    else
      y / (√(2 * π) * σ * a) *
        (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))
  else 0

/-- Defining formula for `abarPDFReal`. -/
theorem abarPDFReal_def (a σ y : ℝ) :
    abarPDFReal a σ y =
      if 0 < σ ∧ 0 ≤ y then
        if a = 0 then
          √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
        else
          y / (√(2 * π) * σ * a) *
            (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))
      else 0 := by
  rw [abarPDFReal]

/-- The `ℝ≥0∞`-valued probability density function of the Abar distribution. -/
def abarPDF (a σ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (abarPDFReal a σ y)

/-- Defining formula for `abarPDF`. -/
theorem abarPDF_def (a σ y : ℝ) :
    abarPDF a σ y = ENNReal.ofReal (abarPDFReal a σ y) := by
  rw [abarPDF]

/-- The Abar measure on `ℝ` with parameters `a` and `σ`, defined as Lebesgue measure weighted by
`abarPDF a σ`. -/
def abarMeasure (a σ : ℝ) : Measure ℝ :=
  volume.withDensity (abarPDF a σ)

/-- Defining formula for `abarMeasure`. -/
theorem abarMeasure_def (a σ : ℝ) :
    abarMeasure a σ = volume.withDensity (abarPDF a σ) := by
  rw [abarMeasure]

/-- For `a ≠ 0`, `σ > 0`, and `y ≥ 0`, the Abar density is given by its exponential-difference
formula. -/
theorem abarPDFReal_of_ne_zero {a σ y : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPDFReal a σ y =
      y / (√(2 * π) * σ * a) *
        (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2))) := by
  simp [abarPDFReal, ha, hσ, hy]

/-- For `a > 0`, `σ > 0`, and `y ≥ 0`, the Abar density is given by its exponential-difference
closed form. -/
theorem abarPDFReal_of_pos {a σ y : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPDFReal a σ y =
      y / (√(2 * π) * σ * a) *
        (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2))) :=
  abarPDFReal_of_ne_zero ha.ne' hσ hy

/-- At `a = 0`, `σ > 0`, and `y ≥ 0`, the Abar density specializes to
`√(2 / π) * (y^2 / σ^3) * exp (-y^2 / (2 σ^2))`. -/
@[simp]
theorem abarPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPDFReal 0 σ y = √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2)) := by
  simp [abarPDFReal, hσ, hy]

/-- The Abar density vanishes at `y = 0` for all parameter values. -/
@[simp]
theorem abarPDFReal_zero_right (a σ : ℝ) : abarPDFReal a σ 0 = 0 := by
  by_cases hσ : 0 < σ
  · by_cases ha : a = 0 <;> simp [abarPDFReal, hσ, ha]
  · simp [abarPDFReal, hσ]

/-- The Abar density vanishes on the negative half-line `y < 0`. -/
@[simp]
theorem abarPDFReal_of_neg {a σ y : ℝ} (hy : y < 0) : abarPDFReal a σ y = 0 := by
  simp [abarPDFReal, not_le.mpr hy]

/-- The Abar density vanishes on the nonpositive half-line `y ≤ 0`. -/
theorem abarPDFReal_of_nonpos {a σ y : ℝ} (hy : y ≤ 0) : abarPDFReal a σ y = 0 := by
  rcases hy.lt_or_eq with hlt | rfl
  · exact abarPDFReal_of_neg hlt
  · exact abarPDFReal_zero_right a σ

/-- The Abar density vanishes when the scale parameter is nonpositive (`σ ≤ 0`). -/
@[simp]
theorem abarPDFReal_of_scale_nonpos {a σ y : ℝ} (hσ : σ ≤ 0) : abarPDFReal a σ y = 0 := by
  simp [abarPDFReal, not_lt.mpr hσ]

/-- The `ℝ≥0∞`-valued Abar density vanishes on the nonpositive half-line `y ≤ 0`. -/
theorem abarPDF_of_nonpos {a σ y : ℝ} (hy : y ≤ 0) : abarPDF a σ y = 0 := by
  simp [abarPDF, abarPDFReal_of_nonpos hy]

/-- The hyperbolic-sine representation of the Abar density for `a ≠ 0`, `σ > 0`, and `y ≥ 0`:
`f_{a,σ}(y) = √(2 / π) * (y / (σ a)) * exp (-(y^2 + a^2) / (2 σ^2)) * sinh (y a / σ^2)`. -/
theorem abarPDFReal_eq_sinh {a σ y : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarPDFReal a σ y =
      √(2 / π) * (y / (σ * a)) * exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
        sinh (y * a / σ ^ 2) := by
  rw [abarPDFReal_of_ne_zero ha hσ hy, Real.sinh_eq]
  have h1 : -(y - a) ^ 2 / (2 * σ ^ 2) = -(y ^ 2 + a ^ 2) / (2 * σ ^ 2) + y * a / σ ^ 2 := by
    field_simp
    ring
  have h2 : -(y + a) ^ 2 / (2 * σ ^ 2) = -(y ^ 2 + a ^ 2) / (2 * σ ^ 2) + -(y * a / σ ^ 2) := by
    field_simp
    ring
  rw [h1, h2, Real.exp_add, Real.exp_add, ← mul_sub]
  have hπ : 0 < π := Real.pi_pos
  have hsqrt : √(2 / π) / 2 = 1 / √(2 * π) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr hπ
    have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    linarith
  calc
    y / (√(2 * π) * σ * a) *
        (exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
          (exp (y * a / σ ^ 2) - exp (-(y * a / σ ^ 2)))) =
      (1 / √(2 * π)) * (y / (σ * a)) * exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
        (exp (y * a / σ ^ 2) - exp (-(y * a / σ ^ 2))) := by ring
    _ = (√(2 / π) / 2) * (y / (σ * a)) * exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
        (exp (y * a / σ ^ 2) - exp (-(y * a / σ ^ 2))) := by rw [hsqrt]
    _ = √(2 / π) * (y / (σ * a)) * exp (-(y ^ 2 + a ^ 2) / (2 * σ ^ 2)) *
        ((exp (y * a / σ ^ 2) - exp (-(y * a / σ ^ 2))) / 2) := by ring

/-- At `a = 0`, the Abar density on `(0, ∞)` coincides with the three-degree central chi
(Maxwell–Boltzmann) density `TauCeti.Probability.chiPDFReal 3 σ`. -/
theorem abarPDFReal_zero_left_eq_chiPDFReal {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    abarPDFReal 0 σ y = TauCeti.Probability.chiPDFReal 3 σ y := by
  rw [abarPDFReal_zero_left hσ hy.le,
    TauCeti.Probability.chiPDFReal_of_pos (by norm_num) hσ hy]
  have h3 : (3 : ℝ) / 2 = 1 / 2 + 1 := by ring
  have hGamma : Real.Gamma ((3 : ℝ) / 2) = √π / 2 := by
    rw [h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpow2 : (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (√2)⁻¹ := by
    have he : 1 - (3 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [he, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hpowy : (y / σ) ^ ((3 : ℝ) - 1) = y ^ 2 / σ ^ 2 := by
    have he : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_natCast, div_pow]
  have hexp : -(y / σ) ^ 2 / 2 = -y ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow]
    ring
  rw [hGamma, hpow2, hpowy, hexp, Real.sqrt_div zero_le_two]
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  nlinarith [h2sq]

/-- For nonnegative `a` and `y`, `exp (-(y - a)^2 / (2 σ^2)) ≥ exp (-(y + a)^2 / (2 σ^2))`. -/
theorem exp_neg_sub_sq_ge_exp_neg_add_sq {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    exp (-(y + a) ^ 2 / (2 * σ ^ 2)) ≤ exp (-(y - a) ^ 2 / (2 * σ ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hsq : (y - a) ^ 2 ≤ (y + a) ^ 2 := by nlinarith
  have hσ2 : 0 ≤ 2 * σ ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) hσ2

/-- The Abar density is nonnegative for all `a ≥ 0` and all `σ, y ∈ ℝ`. -/
theorem abarPDFReal_nonneg {a : ℝ} (ha : 0 ≤ a) (σ y : ℝ) :
    0 ≤ abarPDFReal a σ y := by
  unfold abarPDFReal
  split_ifs with h1 h2
  · obtain ⟨hσ, _⟩ := h1
    positivity
  · obtain ⟨hσ, hy⟩ := h1
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h2)
    have hdiff : 0 ≤ exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)) :=
      sub_nonneg.mpr (exp_neg_sub_sq_ge_exp_neg_add_sq ha σ hy)
    positivity
  · exact le_rfl

/-- For `a ≥ 0`, `σ > 0`, and `y > 0`, the Abar density is strictly positive. -/
theorem abarPDFReal_pos {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 < y) :
    0 < abarPDFReal a σ y := by
  rcases ha.eq_or_lt' with rfl | ha_pos
  · rw [abarPDFReal_zero_left hσ hy.le]
    positivity
  · rw [abarPDFReal_of_pos ha_pos hσ hy.le]
    have hdiff : 0 < exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)) := by
      refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
      exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
    positivity

/-- Converting `abarPDF a σ y` back to `ℝ` recovers `abarPDFReal a σ y` when `a ≥ 0`. -/
@[simp]
theorem toReal_abarPDF {a : ℝ} (ha : 0 ≤ a) (σ y : ℝ) :
    (abarPDF a σ y).toReal = abarPDFReal a σ y :=
  ENNReal.toReal_ofReal (abarPDFReal_nonneg ha σ y)

/-- The real Abar density is measurable in `y`. -/
@[fun_prop]
theorem measurable_abarPDFReal (a σ : ℝ) : Measurable (abarPDFReal a σ) := by
  unfold abarPDFReal
  refine Measurable.ite (by measurability) ?_ measurable_const
  by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> fun_prop

/-- The `ℝ≥0∞`-valued Abar density is measurable in `y`. -/
@[fun_prop]
theorem measurable_abarPDF (a σ : ℝ) : Measurable (abarPDF a σ) :=
  (measurable_abarPDFReal a σ).ennreal_ofReal

/-! ### Section 2: Special and asymptotic parameter limits (`a → 0` and `a → ∞`) -/

/-- The L'Hôpital differentiated ratio in Definition 1 converges as `a → 0` to the `a = 0` Abar
density `√(2 / π) * (y^2 / σ^3) * exp (-y^2 / (2 σ^2))`. -/
theorem tendsto_lhopital_abarPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    Tendsto
      (fun a : ℝ ↦
        y * (((y - a) / σ ^ 2) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) +
          ((y + a) / σ ^ 2) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) /
          (√(2 * π) * σ))
      (𝓝 0) (𝓝 (abarPDFReal 0 σ y)) := by
  rw [abarPDFReal_zero_left hσ hy]
  have hcont : Continuous
      (fun a : ℝ ↦
        y * (((y - a) / σ ^ 2) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) +
          ((y + a) / σ ^ 2) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) /
          (√(2 * π) * σ)) := by fun_prop
  convert hcont.tendsto 0 using 2
  simp only [sub_zero, add_zero, ← two_mul]
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  nlinarith [h2sq]

/-- As `a → 0`, the Abar density `abarPDFReal a σ y` converges to `abarPDFReal 0 σ y`. -/
theorem tendsto_abarPDFReal_zero_left {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    Tendsto (fun a : ℝ ↦ abarPDFReal a σ y) (𝓝 0) (𝓝 (abarPDFReal 0 σ y)) := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hg1 : HasDerivAt (fun a : ℝ ↦ exp (-(y - a) ^ 2 / (2 * σ ^ 2)))
      ((y / σ ^ 2) * exp (-y ^ 2 / (2 * σ ^ 2))) 0 := by
    have hq : HasDerivAt (fun a : ℝ ↦ -(y - a) ^ 2 / (2 * σ ^ 2)) (y / σ ^ 2) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).const_sub y).fun_pow 2).neg).div_const
        (2 * σ ^ 2)).congr_deriv ?_
      simp only [id_eq, sub_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    exact hq.exp.congr_deriv (by simp [mul_comm])
  have hg2 : HasDerivAt (fun a : ℝ ↦ exp (-(y + a) ^ 2 / (2 * σ ^ 2)))
      (-(y / σ ^ 2) * exp (-y ^ 2 / (2 * σ ^ 2))) 0 := by
    have hq : HasDerivAt (fun a : ℝ ↦ -(y + a) ^ 2 / (2 * σ ^ 2)) (-(y / σ ^ 2)) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).const_add y).fun_pow 2).neg).div_const
        (2 * σ ^ 2)).congr_deriv ?_
      simp only [id_eq, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    exact hq.exp.congr_deriv (by simp [mul_comm])
  have hdiff : HasDerivAt
      (fun a : ℝ ↦ exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))
      (2 * (y / σ ^ 2) * exp (-y ^ 2 / (2 * σ ^ 2))) 0 := by
    refine (hg1.sub hg2).congr_deriv ?_
    ring
  have hslope := (hdiff.tendsto_slope_zero.const_mul (y / (√(2 * π) * σ)))
  have htarget :
      y / (√(2 * π) * σ) * (2 * (y / σ ^ 2) * exp (-y ^ 2 / (2 * σ ^ 2))) =
        abarPDFReal 0 σ y := by
    rw [abarPDFReal_zero_left hσ hy, Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp
    nlinarith [h2sq]
  rw [htarget] at hslope
  have hwithin : Tendsto (fun a : ℝ ↦ abarPDFReal a σ y) (𝓝[≠] 0) (𝓝 (abarPDFReal 0 σ y)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    dsimp
    rw [abarPDFReal_of_ne_zero ha hσ hy]
    simp only [zero_add, sub_zero, add_zero, sub_self]
    ring
  exact continuousAt_iff_punctured_nhds.mpr hwithin

private theorem tendsto_self_atTop : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id

/-- For a fixed displacement `u = y - a`, the asymptotic leading expression
`((u / a + 1) / (√(2π) σ)) * exp (-u^2 / (2 σ^2))` from Definition 1 converges as `a → ∞` to the
centered Gaussian density `(1 / (√(2π) σ)) * exp (-u^2 / (2 σ^2))`. -/
theorem tendsto_abarPDFReal_lhopital_atTop (σ u : ℝ) :
    Tendsto
      (fun a : ℝ ↦ ((u / a + 1) / (√(2 * π) * σ)) * exp (-u ^ 2 / (2 * σ ^ 2)))
      atTop (𝓝 ((1 / (√(2 * π) * σ)) * exp (-u ^ 2 / (2 * σ ^ 2)))) := by
  have hu : Tendsto (fun a : ℝ ↦ u / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_self_atTop
  have h1 : Tendsto (fun a : ℝ ↦ (u / a + 1) / (√(2 * π) * σ)) atTop
      (𝓝 ((0 + 1) / (√(2 * π) * σ))) :=
    (hu.add tendsto_const_nhds).div_const _
  rw [zero_add] at h1
  exact h1.mul tendsto_const_nhds

/-- As `a → ∞` with displacement `u = y - a` held fixed, the shifted Abar density
`abarPDFReal a σ (a + u)` converges to the Gaussian density
`gaussianPDFReal a (σ.toNNReal ^ 2) (a + u) = (1 / (√(2π) σ)) * exp (-u^2 / (2 σ^2))`. -/
theorem tendsto_abarPDFReal_add_atTop {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Tendsto (fun a : ℝ ↦ abarPDFReal a σ (a + u)) atTop
      (𝓝 ((1 / (√(2 * π) * σ)) * exp (-u ^ 2 / (2 * σ ^ 2)))) := by
  have hlead := tendsto_abarPDFReal_lhopital_atTop σ u
  have hquad : Tendsto (fun a : ℝ ↦ -(2 * a + u) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hlin : Tendsto (fun a : ℝ ↦ 2 * a + u) atTop atTop :=
      (tendsto_self_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun a : ℝ ↦ (2 * a + u) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  have hexp2 : Tendsto (fun a : ℝ ↦ exp (-(2 * a + u) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hquad
  have hfac : Tendsto (fun a : ℝ ↦ (u / a + 1) / (√(2 * π) * σ)) atTop
      (𝓝 (1 / (√(2 * π) * σ))) := by
    have hu : Tendsto (fun a : ℝ ↦ u / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_self_atTop
    have h1 := (hu.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const (√(2 * π) * σ)
    rwa [zero_add] at h1
  have htail : Tendsto
      (fun a : ℝ ↦ ((u / a + 1) / (√(2 * π) * σ)) * exp (-(2 * a + u) ^ 2 / (2 * σ ^ 2)))
      atTop (𝓝 0) := by
    simpa using hfac.mul hexp2
  have hdiff := hlead.sub htail
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-u))] with a ha
  have ha_pos : 0 < a := lt_of_le_of_lt (le_max_left 0 (-u)) ha
  have hau : 0 ≤ a + u := by
    have : -u < a := lt_of_le_of_lt (le_max_right 0 (-u)) ha
    linarith
  rw [abarPDFReal_of_pos ha_pos hσ hau]
  have h1 : a + u - a = u := by ring
  have h2 : a + u + a = 2 * a + u := by ring
  have h3 : (a + u) / (√(2 * π) * σ * a) = (u / a + 1) / (√(2 * π) * σ) := by
    have hane : a ≠ 0 := ha_pos.ne'
    field_simp
    ring
  rw [h1, h2, h3, mul_sub]

/-- For any fixed `y ≥ 0` and `σ > 0`, the difference between the Abar density `abarPDFReal a σ y`
and the Gaussian density `gaussianPDFReal a (σ.toNNReal ^ 2) y` tends to `0` as `a → ∞`. -/
theorem tendsto_abarPDFReal_sub_gaussianPDFReal_atTop {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    Tendsto
      (fun a : ℝ ↦ abarPDFReal a σ y - gaussianPDFReal a (σ.toNNReal ^ 2) y)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ ↦ -(y - a) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hlin : Tendsto (fun a : ℝ ↦ a - y) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-y) tendsto_self_atTop
    have hsq : Tendsto (fun a : ℝ ↦ (y - a) ^ 2) atTop atTop := by
      refine ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin).congr fun a ↦ ?_
      dsimp
      ring
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  have h2 : Tendsto (fun a : ℝ ↦ -(y + a) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have hlin : Tendsto (fun a : ℝ ↦ y + a) atTop atTop :=
      tendsto_atTop_add_const_left atTop y tendsto_self_atTop
    have hsq : Tendsto (fun a : ℝ ↦ (y + a) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  have hexp1 : Tendsto (fun a : ℝ ↦ exp (-(y - a) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have hexp2 : Tendsto (fun a : ℝ ↦ exp (-(y + a) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have hfac : Tendsto (fun a : ℝ ↦ y / (√(2 * π) * σ * a)) atTop (𝓝 0) := by
    have : (fun a : ℝ ↦ y / (√(2 * π) * σ * a)) =
        fun a : ℝ ↦ (y / (√(2 * π) * σ)) / a := by
      ext a
      ring
    rw [this]
    exact tendsto_const_nhds.div_atTop tendsto_self_atTop
  have habar : Tendsto (fun a : ℝ ↦ abarPDFReal a σ y) atTop (𝓝 0) := by
    have hprod : Tendsto
        (fun a : ℝ ↦
          y / (√(2 * π) * σ * a) *
            (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2))))
        atTop (𝓝 0) := by
      simpa using hfac.mul (hexp1.sub hexp2)
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact (abarPDFReal_of_pos ha hσ hy).symm
  have hgauss : Tendsto (fun a : ℝ ↦ gaussianPDFReal a (σ.toNNReal ^ 2) y) atTop (𝓝 0) := by
    let c : ℝ := (√(2 * π * σ ^ 2))⁻¹
    have hconst :
        (fun a : ℝ ↦ gaussianPDFReal a (σ.toNNReal ^ 2) y) =
          fun a : ℝ ↦ c * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) := by
      ext a
      rw [gaussianPDFReal_def]
      simp only [c, NNReal.coe_pow, Real.coe_toNNReal σ hσ.le, neg_div]
    rw [hconst]
    have hmul := hexp1.const_mul c
    rwa [mul_zero] at hmul
  simpa using habar.sub hgauss

/-- For `σ > 0`, the canonical `Mathlib` Gaussian density `gaussianPDFReal a (σ.toNNReal ^ 2) y`
equals `(1 / (√(2 * π) * σ)) * exp (-(y - a)^2 / (2 * σ^2))`. -/
theorem gaussianPDFReal_eq_exp (a : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianPDFReal a (σ.toNNReal ^ 2) y =
      (1 / (√(2 * π) * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_pow, Real.coe_toNNReal σ hσ.le, neg_div]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le, one_div]

/-- Translation invariance of the Gaussian density: `gaussianPDFReal a (σ.toNNReal ^ 2) (a + u)`
equals `gaussianPDFReal 0 (σ.toNNReal ^ 2) u` for all `a, u ∈ ℝ` and `σ > 0`. -/
theorem gaussianPDFReal_add_eq (a : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    gaussianPDFReal a (σ.toNNReal ^ 2) (a + u) = gaussianPDFReal 0 (σ.toNNReal ^ 2) u := by
  rw [gaussianPDFReal_eq_exp a hσ, gaussianPDFReal_eq_exp 0 hσ]
  ring_nf

private theorem abs_mul_exp_neg_sq_div_two_le_one (u : ℝ) :
    |u| * exp (-u ^ 2 / 2) ≤ 1 := by
  have h1 : |u| ≤ 1 + u ^ 2 / 2 := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have h2 : 1 + u ^ 2 / 2 ≤ exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have h3 : |u| * exp (-u ^ 2 / 2) ≤ exp (u ^ 2 / 2) * exp (-u ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
  refine h3.trans_eq ?_
  rw [← Real.exp_add]
  have hz : u ^ 2 / 2 + -u ^ 2 / 2 = 0 := by ring
  rw [hz, Real.exp_zero]

/-- Uniform error bound for the `a → ∞` Gaussian specialization (Definition 1, Eq. (3)):
for all `a > 0`, `σ > 0`, and `y ≥ 0`,
`|abarPDFReal a σ y - gaussianPDFReal a (σ.toNNReal ^ 2) y| ≤ 2 / (√(2 * π) * a)`. -/
theorem abs_abarPDFReal_sub_gaussianPDFReal_le {a σ y : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hy : 0 ≤ y) :
    |abarPDFReal a σ y - gaussianPDFReal a (σ.toNNReal ^ 2) y| ≤ 2 / (√(2 * π) * a) := by
  rw [abarPDFReal_of_pos ha hσ hy, gaussianPDFReal_eq_exp a hσ y]
  have hdiff :
      y / (√(2 * π) * σ * a) *
          (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2))) -
        1 / (√(2 * π) * σ) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) =
        (1 / (√(2 * π) * a)) *
          (((y - a) / σ) * exp (-((y - a) / σ) ^ 2 / 2) -
            (y / σ) * exp (-((y + a) / σ) ^ 2 / 2)) := by
    have hsq1 : -((y - a) / σ) ^ 2 / 2 = -(y - a) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow]
      ring
    have hsq2 : -((y + a) / σ) ^ 2 / 2 = -(y + a) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow]
      ring
    rw [hsq1, hsq2]
    have hane : a ≠ 0 := ha.ne'
    have hσne : σ ≠ 0 := hσ.ne'
    have h2π : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (√(2 * π) * a))]
  have hterm1 : |((y - a) / σ) * exp (-((y - a) / σ) ^ 2 / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact abs_mul_exp_neg_sq_div_two_le_one ((y - a) / σ)
  have hterm2 : |(y / σ) * exp (-((y + a) / σ) ^ 2 / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (div_nonneg hy hσ.le)]
    have hle : y / σ ≤ |(y + a) / σ| := by
      rw [abs_of_pos (div_pos (by linarith) hσ)]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans
      (abs_mul_exp_neg_sq_div_two_le_one ((y + a) / σ))
  have htri :
      |((y - a) / σ) * exp (-((y - a) / σ) ^ 2 / 2) -
          (y / σ) * exp (-((y + a) / σ) ^ 2 / 2)| ≤ 2 := by
    linarith [abs_sub (((y - a) / σ) * exp (-((y - a) / σ) ^ 2 / 2))
      ((y / σ) * exp (-((y + a) / σ) ^ 2 / 2))]
  calc
    1 / (√(2 * π) * a) *
        |((y - a) / σ) * exp (-((y - a) / σ) ^ 2 / 2) -
          (y / σ) * exp (-((y + a) / σ) ^ 2 / 2)| ≤
      1 / (√(2 * π) * a) * 2 :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 2 / (√(2 * π) * a) := by ring

/-- As `a → ∞`, `abarPDFReal a σ y - gaussianPDFReal a (σ.toNNReal ^ 2) y` converges to `0`
uniformly over all `y ∈ [0, ∞)` (Definition 1, Eq. (3)). -/
theorem tendstoUniformlyOn_abarPDFReal_sub_gaussianPDFReal_atTop {σ : ℝ} (hσ : 0 < σ) :
    TendstoUniformlyOn
      (fun a y ↦ abarPDFReal a σ y - gaussianPDFReal a (σ.toNNReal ^ 2) y)
      (fun _ ↦ 0) atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (2 / (√(2 * π) * ε)))] with a ha y hy
  have ha_pos : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have ha_gt : 2 / (√(2 * π) * ε) < a := lt_of_le_of_lt (le_max_right _ _) ha
  rw [Real.dist_eq, zero_sub, abs_neg]
  refine (abs_abarPDFReal_sub_gaussianPDFReal_le ha_pos hσ hy).trans_lt ?_
  have h2π : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  have hmul := (div_lt_iff₀ (by positivity : 0 < √(2 * π) * ε)).mp ha_gt
  nlinarith

end Papers.arxiv_2212_00923

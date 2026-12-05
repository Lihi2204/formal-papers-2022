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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.CDF
public import Papers.arxiv_2212_00923.AbarPDF
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# The Abar Cumulative Distribution Function and Probability Measure Normalization

This module formalizes the cumulative distribution function (CDF) and normalization of the Abar
distribution from Section II, Eq. `\label{cdf}` (Eq. (4)) of `arXiv:2212.00923v6`.

For `a > 0`, `σ > 0`, and `y ≥ 0`, the cumulative distribution function is
`F_{a,σ}(y) = 1 - ∫_y^∞ f_{a,σ}(t) dt`
`= -(σ / (√(2π) a)) * (exp (-(a - y)^2 / (2 σ^2)) - exp (-(a + y)^2 / (2 σ^2)))`
`+ (1 / 2) * (erfc ((a - y) / (√2 σ)) - erfc ((a + y) / (√2 σ)))`,
where `erfc x = (2 / √π) * ∫_x^∞ exp (-t^2) dt`. It satisfies `F_{a,σ}(0) = 0` and
`lim_{y → ∞} F_{a,σ}(y) = 1`, establishing that `abarPDFReal a σ` integrates to `1` on `[0, ∞)`
and that `abarMeasure a σ` is a probability measure whose canonical `ProbabilityTheory.cdf` is
`abarCDFReal a σ`.

## Main declarations

- `Papers.«arxiv-2212.00923».erfc_eq_integral_Ioi`: upper-tail Gaussian integral representation
  `erfc x = (2 / √π) * ∫ t in Ioi x, exp (-t^2)`.
- `Papers.«arxiv-2212.00923».abarCDFReal`, `Papers.«arxiv-2212.00923».abarCDFReal_of_pos`:
  closed-form CDF of the Abar distribution.
- `Papers.«arxiv-2212.00923».hasDerivAt_abarCDFReal`,
  `Papers.«arxiv-2212.00923».hasDerivWithinAt_abarCDFReal_Ici`: derivative of the Abar CDF.
- `Papers.«arxiv-2212.00923».abarCDFReal_zero`,
  `Papers.«arxiv-2212.00923».tendsto_abarCDFReal_atTop`: boundary values `F_{a,σ}(0) = 0` and
  `F_{a,σ}(∞) = 1`.
- `Papers.«arxiv-2212.00923».integral_Ioi_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integral_abarPDFReal_eq_one`,
  `Papers.«arxiv-2212.00923».isProbabilityMeasure_abarMeasure`,
  `Papers.«arxiv-2212.00923».cdf_abarMeasure_eq`,
  `Papers.«arxiv-2212.00923».abarMeasure_zero_left`: tail integral derivation, total mass one,
  `IsProbabilityMeasure` instance constructor, agreement with `ProbabilityTheory.cdf`, and
  central chi specialization at `a = 0`.

## Source correspondence

- Section II, Eq. `\label{cdf}` (Eq. (4)) and validity remarks (`AzimiPDF_arXiv.tex`):
  `erfc_eq_integral_Ioi`, `abarCDFReal`, `abarCDFReal_of_pos`, `hasDerivAt_abarCDFReal`,
  `abarCDFReal_zero`, `tendsto_abarCDFReal_atTop`, `integral_Ioi_abarPDFReal`,
  `integral_abarPDFReal_eq_one`, `isProbabilityMeasure_abarMeasure`, `cdf_abarMeasure_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-- The complementary error function `TauCeti.Real.erfc` equals the upper-tail Gaussian integral
`(2 / √π) * ∫ t in Ioi x, exp (-t^2)`. -/
theorem erfc_eq_integral_Ioi (x : ℝ) :
    TauCeti.Real.erfc x = (2 / √π) * ∫ t in Ioi x, exp (-t ^ 2) := by
  have hint : Integrable (fun t : ℝ ↦ exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  have hlim := intervalIntegral_tendsto_integral_Ioi x hint.integrableOn tendsto_id
  have herf : ∀ b : ℝ,
      (2 / √π) * (∫ t in x..b, exp (-t ^ 2)) =
        TauCeti.Real.erf b - TauCeti.Real.erf x := fun b ↦ by
    rw [TauCeti.Real.erf_def, TauCeti.Real.erf_def, ← mul_sub,
      intervalIntegral.integral_interval_sub_left hint.intervalIntegrable hint.intervalIntegrable]
  have hlim2 : Tendsto (fun b : ℝ ↦ (2 / √π) * ∫ t in x..b, exp (-t ^ 2)) atTop
      (𝓝 (TauCeti.Real.erfc x)) := by
    rw [TauCeti.Real.erfc_def]
    have hsub : Tendsto (fun b : ℝ ↦ TauCeti.Real.erf b - TauCeti.Real.erf x) atTop
        (𝓝 (1 - TauCeti.Real.erf x)) :=
      TauCeti.Real.tendsto_erf_atTop.sub tendsto_const_nhds
    exact hsub.congr fun b ↦ (herf b).symm
  exact (tendsto_nhds_unique (hlim.const_mul (2 / √π)) hlim2).symm

/-- The closed-form cumulative distribution function `F_{a,σ}(y)` of the Abar distribution from
Section II, Eq. `\label{cdf}`, extended by `0` on `(-∞, 0)` and by the `a = 0` Maxwell–Boltzmann
limit at `a = 0`. -/
def abarCDFReal (a σ y : ℝ) : ℝ :=
  if 0 < σ ∧ 0 ≤ y then
    if a = 0 then
      1 - TauCeti.Real.erfc (y / (√2 * σ)) -
        √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2))
    else
      -(σ / (√(2 * π) * a)) *
        (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
        (1 / 2 : ℝ) *
          (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
            TauCeti.Real.erfc ((a + y) / (√2 * σ)))
  else 0

/-- Defining formula for `abarCDFReal`. -/
theorem abarCDFReal_def (a σ y : ℝ) :
    abarCDFReal a σ y =
      if 0 < σ ∧ 0 ≤ y then
        if a = 0 then
          1 - TauCeti.Real.erfc (y / (√2 * σ)) -
            √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2))
        else
          -(σ / (√(2 * π) * a)) *
            (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
            (1 / 2 : ℝ) *
              (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
                TauCeti.Real.erfc ((a + y) / (√2 * σ)))
      else 0 := by
  rw [abarCDFReal]

/-- For `a ≠ 0`, `σ > 0`, and `y ≥ 0`, `abarCDFReal a σ y` is given by Eq. `\label{cdf}`. -/
theorem abarCDFReal_of_ne_zero {a σ y : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarCDFReal a σ y =
      -(σ / (√(2 * π) * a)) *
        (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
        (1 / 2 : ℝ) *
          (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
            TauCeti.Real.erfc ((a + y) / (√2 * σ))) := by
  simp [abarCDFReal, ha, hσ, hy]

/-- For `a > 0`, `σ > 0`, and `y ≥ 0`, `abarCDFReal a σ y` is given by Eq. `\label{cdf}`. -/
theorem abarCDFReal_of_pos {a σ y : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarCDFReal a σ y =
      -(σ / (√(2 * π) * a)) *
        (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
        (1 / 2 : ℝ) *
          (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
            TauCeti.Real.erfc ((a + y) / (√2 * σ))) :=
  abarCDFReal_of_ne_zero ha.ne' hσ hy

/-- At `y = 0`, the Abar cumulative distribution function vanishes (`F_{a,σ}(0) = 0`). -/
@[simp]
theorem abarCDFReal_zero (a σ : ℝ) : abarCDFReal a σ 0 = 0 := by
  by_cases hσ : 0 < σ
  · by_cases ha : a = 0 <;> simp [abarCDFReal, hσ, ha]
  · simp [abarCDFReal, hσ]

/-- Below zero (`y < 0`), `abarCDFReal a σ y` vanishes. -/
@[simp]
theorem abarCDFReal_of_neg {a σ y : ℝ} (hy : y < 0) : abarCDFReal a σ y = 0 := by
  simp [abarCDFReal, not_le.mpr hy]

/-- On `(-∞, 0]`, `abarCDFReal a σ y` vanishes. -/
theorem abarCDFReal_of_nonpos {a σ y : ℝ} (hy : y ≤ 0) : abarCDFReal a σ y = 0 := by
  rcases hy.lt_or_eq with hlt | rfl
  · exact abarCDFReal_of_neg hlt
  · exact abarCDFReal_zero a σ

/-- Unclamped analytic formula for the Abar CDF on all of `ℝ` for differentiation. -/
private def abarCDFRaw (a σ y : ℝ) : ℝ :=
  if a = 0 then
    1 - TauCeti.Real.erfc (y / (√2 * σ)) -
      √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2))
  else
    -(σ / (√(2 * π) * a)) *
      (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
      (1 / 2 : ℝ) *
        (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
          TauCeti.Real.erfc ((a + y) / (√2 * σ)))

private theorem abarCDFRaw_eq_abarCDFReal {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    abarCDFRaw a σ y = abarCDFReal a σ y := by
  simp [abarCDFRaw, abarCDFReal, hσ, hy]

private theorem abarCDFRaw_zero (a σ : ℝ) : abarCDFRaw a σ 0 = 0 := by
  by_cases ha : a = 0 <;> simp [abarCDFRaw, ha]

private theorem hasDerivAt_abarCDFRaw {a σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    HasDerivAt (abarCDFRaw a σ)
      (if a = 0 then
        √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
      else
        y / (√(2 * π) * σ * a) *
          (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) y := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  by_cases ha : a = 0
  · subst ha
    have hfun : abarCDFRaw 0 σ =
        fun t : ℝ ↦ 1 - TauCeti.Real.erfc (t / (√2 * σ)) -
          √(2 / π) * (t / σ) * exp (-t ^ 2 / (2 * σ ^ 2)) := by
      ext t
      simp [abarCDFRaw]
    rw [hfun, ite_eq_left rfl]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / (√2 * σ)) (1 / (√2 * σ)) y := by
      simpa using (hasDerivAt_id y).div_const (√2 * σ)
    have hderfc : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (t / (√2 * σ)))
        (-(2 / √π * exp (-(y / (√2 * σ)) ^ 2)) * (1 / (√2 * σ))) y :=
      (TauCeti.Real.hasDerivAt_erfc (y / (√2 * σ))).comp y hd1
    have hd_quad : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-y / σ ^ 2) y := by
      refine ((((hasDerivAt_id y).fun_pow 2).neg).div_const (2 * σ ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    have hd_prod : HasDerivAt (fun t : ℝ ↦ (√(2 / π) * (t / σ)) * exp (-t ^ 2 / (2 * σ ^ 2)))
        ((√(2 / π) * (1 / σ)) * exp (-y ^ 2 / (2 * σ ^ 2)) +
          (√(2 / π) * (y / σ)) * (exp (-y ^ 2 / (2 * σ ^ 2)) * (-y / σ ^ 2))) y :=
      (((hasDerivAt_id y).div_const σ).const_mul √(2 / π)).mul hd_quad.exp
    refine (((hasDerivAt_const y (1 : ℝ)).sub hderfc).sub hd_prod).congr_deriv ?_
    have hsq : -(y / (√2 * σ)) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hsq, Real.sqrt_div zero_le_two]
    field_simp
    rw [h2sq]
    ring
  · have hfun : abarCDFRaw a σ =
        fun t : ℝ ↦
          -(σ / (√(2 * π) * a)) *
            (exp (-(a - t) ^ 2 / (2 * σ ^ 2)) - exp (-(a + t) ^ 2 / (2 * σ ^ 2))) +
            (1 / 2 : ℝ) *
              (TauCeti.Real.erfc ((a - t) / (√2 * σ)) -
                TauCeti.Real.erfc ((a + t) / (√2 * σ))) := by
      ext t
      simp [abarCDFRaw, ha]
    rw [hfun, ite_eq_right ha]
    have hq1 : HasDerivAt (fun t : ℝ ↦ -(a - t) ^ 2 / (2 * σ ^ 2)) ((a - y) / σ ^ 2) y := by
      refine (((((hasDerivAt_id y).const_sub a).fun_pow 2).neg).div_const
        (2 * σ ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    have hq2 : HasDerivAt (fun t : ℝ ↦ -(a + t) ^ 2 / (2 * σ ^ 2)) (-(a + y) / σ ^ 2) y := by
      refine (((((hasDerivAt_id y).const_add a).fun_pow 2).neg).div_const
        (2 * σ ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    have hl1 : HasDerivAt (fun t : ℝ ↦ (a - t) / (√2 * σ)) (-1 / (√2 * σ)) y := by
      refine (((hasDerivAt_id y).const_sub a).div_const (√2 * σ)).congr_deriv ?_
      ring
    have hl2 : HasDerivAt (fun t : ℝ ↦ (a + t) / (√2 * σ)) (1 / (√2 * σ)) y := by
      simpa using ((hasDerivAt_id y).const_add a).div_const (√2 * σ)
    have herfc1 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc ((a - t) / (√2 * σ)))
        (-(2 / √π * exp (-((a - y) / (√2 * σ)) ^ 2)) * (-1 / (√2 * σ))) y :=
      (TauCeti.Real.hasDerivAt_erfc ((a - y) / (√2 * σ))).comp y hl1
    have herfc2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc ((a + t) / (√2 * σ)))
        (-(2 / √π * exp (-((a + y) / (√2 * σ)) ^ 2)) * (1 / (√2 * σ))) y :=
      (TauCeti.Real.hasDerivAt_erfc ((a + y) / (√2 * σ))).comp y hl2
    refine ((((hq1.exp.sub hq2.exp).const_mul (-(σ / (√(2 * π) * a)))).add
      ((herfc1.sub herfc2).const_mul (1 / 2 : ℝ)))).congr_deriv ?_
    have hs1 : -((a - y) / (√2 * σ)) ^ 2 = -(y - a) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have hs2 : -(a - y) ^ 2 / (2 * σ ^ 2) = -(y - a) ^ 2 / (2 * σ ^ 2) := by ring
    have hs3 : -((a + y) / (√2 * σ)) ^ 2 = -(y + a) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have hs4 : -(a + y) ^ 2 / (2 * σ ^ 2) = -(y + a) ^ 2 / (2 * σ ^ 2) := by ring
    rw [hs1, hs2, hs3, hs4, Real.sqrt_mul zero_le_two]
    field_simp
    ring

/-- On the open positive half-line `(0, ∞)`, the derivative of `abarCDFReal a σ` at `y` is
`abarPDFReal a σ y`. -/
theorem hasDerivAt_abarCDFReal {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    HasDerivAt (abarCDFReal a σ) (abarPDFReal a σ y) y := by
  have hd := hasDerivAt_abarCDFRaw (a := a) hσ y
  have hval :
      (if a = 0 then
        √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
      else
        y / (√(2 * π) * σ * a) *
          (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) =
        abarPDFReal a σ y := by
    simp [abarPDFReal_def, hσ, hy.le]
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact (abarCDFRaw_eq_abarCDFReal hσ ht.le).symm

/-- Within `[0, ∞)`, `abarCDFReal a σ` has derivative `abarPDFReal a σ y` at every `y ≥ 0`. -/
theorem hasDerivWithinAt_abarCDFReal_Ici {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    HasDerivWithinAt (abarCDFReal a σ) (abarPDFReal a σ y) (Ici 0) y := by
  have hd := (hasDerivAt_abarCDFRaw (a := a) hσ y).hasDerivWithinAt (s := Ici 0)
  have hval :
      (if a = 0 then
        √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
      else
        y / (√(2 * π) * σ * a) *
          (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) =
        abarPDFReal a σ y := by
    simp [abarPDFReal_def, hσ, hy]
  rw [hval] at hd
  exact hd.congr (fun t ht ↦ (abarCDFRaw_eq_abarCDFReal hσ ht).symm)
    (abarCDFRaw_eq_abarCDFReal hσ hy).symm

private theorem tendsto_self_atTop : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id

private theorem tendsto_pow_mul_exp_neg_sq_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * exp (-x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun x hx ↦ by positivity)
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ ?_)
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  gcongr
  nlinarith

private theorem tendsto_abarCDFRaw_atTop {a σ : ℝ} (hσ : 0 < σ) :
    Tendsto (abarCDFRaw a σ) atTop (𝓝 1) := by
  by_cases ha : a = 0
  · subst ha
    have hfun : abarCDFRaw 0 σ =
        fun y : ℝ ↦ 1 - TauCeti.Real.erfc (y / (√2 * σ)) -
          √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2)) := by
      ext y
      simp [abarCDFRaw]
    rw [hfun]
    have hlin : Tendsto (fun y : ℝ ↦ y / (√2 * σ)) atTop atTop :=
      tendsto_self_atTop.atTop_div_const (by positivity)
    have herfc : Tendsto (fun y : ℝ ↦ TauCeti.Real.erfc (y / (√2 * σ))) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp hlin
    have htail : Tendsto (fun y : ℝ ↦ √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2)))
        atTop (𝓝 0) := by
      have hcomp := (tendsto_pow_mul_exp_neg_sq_atTop 1).comp hlin
      have hrew : (fun y : ℝ ↦ √(2 / π) * (y / σ) * exp (-y ^ 2 / (2 * σ ^ 2))) =
          fun y : ℝ ↦ (2 / √π) * ((y / (√2 * σ)) ^ (1 : ℕ) *
            exp (-(y / (√2 * σ)) ^ 2)) := by
        ext y
        simp only [pow_one]
        have hsq : -(y / (√2 * σ)) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
        rw [hsq, Real.sqrt_div zero_le_two]
        have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
        have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp
        rw [h2sq]
        ring
      rw [hrew]
      simpa using hcomp.const_mul (2 / √π)
    simpa using (tendsto_const_nhds.sub herfc).sub htail
  · have hfun : abarCDFRaw a σ =
        fun y : ℝ ↦
          -(σ / (√(2 * π) * a)) *
            (exp (-(a - y) ^ 2 / (2 * σ ^ 2)) - exp (-(a + y) ^ 2 / (2 * σ ^ 2))) +
            (1 / 2 : ℝ) *
              (TauCeti.Real.erfc ((a - y) / (√2 * σ)) -
                TauCeti.Real.erfc ((a + y) / (√2 * σ))) := by
      ext y
      simp [abarCDFRaw, ha]
    rw [hfun]
    have hl1 : Tendsto (fun y : ℝ ↦ (a - y) / (√2 * σ)) atTop atBot := by
      have hsub : Tendsto (fun y : ℝ ↦ a - y) atTop atBot := by
        simpa only [sub_eq_add_neg] using
          tendsto_atBot_add_const_left atTop a tendsto_neg_atTop_atBot
      exact hsub.atBot_div_const (by positivity)
    have hl2 : Tendsto (fun y : ℝ ↦ (a + y) / (√2 * σ)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop a tendsto_self_atTop).atTop_div_const (by positivity)
    have hexp1 : Tendsto (fun y : ℝ ↦ exp (-(a - y) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun y : ℝ ↦ y - a) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-a) tendsto_self_atTop
      have hsq : Tendsto (fun y : ℝ ↦ -(a - y) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
        have h1 : Tendsto (fun y : ℝ ↦ (a - y) ^ 2) atTop atTop := by
          refine ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin).congr fun y ↦ ?_
          dsimp
          ring
        exact (tendsto_neg_atTop_atBot.comp h1).atBot_div_const (by positivity)
      exact Real.tendsto_exp_atBot.comp hsq
    have hexp2 : Tendsto (fun y : ℝ ↦ exp (-(a + y) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun y : ℝ ↦ a + y) atTop atTop :=
        tendsto_atTop_add_const_left atTop a tendsto_self_atTop
      have hsq : Tendsto (fun y : ℝ ↦ -(a + y) ^ 2 / (2 * σ ^ 2)) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)).atBot_div_const
          (by positivity)
      exact Real.tendsto_exp_atBot.comp hsq
    have herfc1 : Tendsto (fun y : ℝ ↦ TauCeti.Real.erfc ((a - y) / (√2 * σ))) atTop (𝓝 2) :=
      TauCeti.Real.tendsto_erfc_atBot.comp hl1
    have herfc2 : Tendsto (fun y : ℝ ↦ TauCeti.Real.erfc ((a + y) / (√2 * σ))) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp hl2
    have htotal :=
      ((hexp1.sub hexp2).const_mul (-(σ / (√(2 * π) * a)))).add
        ((herfc1.sub herfc2).const_mul (1 / 2 : ℝ))
    convert htotal using 2
    ring

/-- As `y → ∞`, the Abar cumulative distribution function tends to `1` (`F_{a,σ}(∞) = 1`). -/
theorem tendsto_abarCDFReal_atTop {a σ : ℝ} (hσ : 0 < σ) :
    Tendsto (abarCDFReal a σ) atTop (𝓝 1) := by
  refine (tendsto_abarCDFRaw_atTop (a := a) hσ).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact abarCDFRaw_eq_abarCDFReal hσ hy

/-- Over `[0, y]`, the Abar density integrates to `abarCDFReal a σ y`. -/
theorem intervalIntegral_zero_abarPDFReal {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    (∫ t in (0 : ℝ)..y, abarPDFReal a σ t) = abarCDFReal a σ y := by
  have hcont : Continuous fun t : ℝ ↦
      if a = 0 then
        √(2 / π) * (t ^ 2 / σ ^ 3) * exp (-t ^ 2 / (2 * σ ^ 2))
      else
        t / (√(2 * π) * σ * a) *
          (exp (-(t - a) ^ 2 / (2 * σ ^ 2)) - exp (-(t + a) ^ 2 / (2 * σ ^ 2))) := by
    by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_abarCDFRaw (a := a) hσ t) (hcont.intervalIntegrable 0 y)
  rw [abarCDFRaw_zero, sub_zero, abarCDFRaw_eq_abarCDFReal hσ hy] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy] at ht
  simp [abarPDFReal_def, hσ, ht.1]

/-- Over `(y, ∞)` for `y ≥ 0`, the Abar density integrates to `1 - abarCDFReal a σ y`, proving
Eq. `\label{cdf}` (`F_{a,σ}(y) = 1 - ∫_y^∞ f_{a,σ}(t) dt`). -/
theorem integral_Ioi_abarPDFReal {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hy : 0 ≤ y) :
    (∫ t in Ioi y, abarPDFReal a σ t) = 1 - abarCDFReal a σ y := by
  have hderiv : ∀ t ∈ Ici y, HasDerivAt (abarCDFRaw a σ) (abarPDFReal a σ t) t := by
    intro t (ht : y ≤ t)
    have h0 : 0 ≤ t := hy.trans ht
    convert hasDerivAt_abarCDFRaw (a := a) hσ t using 1
    simp [abarPDFReal_def, hσ, h0]
  have hnn : ∀ t ∈ Ioi y, 0 ≤ abarPDFReal a σ t := fun t _ ↦ abarPDFReal_nonneg ha σ t
  have hintegral := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn
    (tendsto_abarCDFRaw_atTop hσ)
  rwa [abarCDFRaw_eq_abarCDFReal hσ hy] at hintegral

/-- The Abar density is integrable over `ℝ` for all `a ≥ 0`. -/
theorem integrable_abarPDFReal {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (abarPDFReal a σ) := by
  by_cases hσ : 0 < σ
  swap
  · have hzero : abarPDFReal a σ = 0 := funext fun _ ↦ abarPDFReal_of_scale_nonpos (not_lt.mp hσ)
    rw [hzero]
    exact integrable_zero _ _ _
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (abarCDFRaw a σ) (abarPDFReal a σ t) t := by
    intro t (ht : 0 ≤ t)
    convert hasDerivAt_abarCDFRaw (a := a) hσ t using 1
    simp [abarPDFReal_def, hσ, ht]
  have hIoi : IntegrableOn (abarPDFReal a σ) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ abarPDFReal_nonneg ha σ t)
      (tendsto_abarCDFRaw_atTop hσ)
  have hIic : IntegrableOn (abarPDFReal a σ) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    exact (abarPDFReal_of_nonpos ht).symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The Abar density integrates to `1` over `(0, ∞)` for `a ≥ 0` and `σ > 0`. -/
theorem integral_Ioi_zero_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), abarPDFReal a σ y) = 1 := by
  simpa using integral_Ioi_abarPDFReal ha hσ le_rfl

/-- The Abar density integrates to `1` over `ℝ` for `a ≥ 0` and `σ > 0`, confirming that
`abarPDFReal a σ` is a valid probability density function. -/
theorem integral_abarPDFReal_eq_one {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, abarPDFReal a σ y) = 1 := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), abarPDFReal a σ y = 0 := fun y hy ↦
    abarPDFReal_of_nonpos (not_lt.mp hy)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_abarPDFReal ha hσ]

/-- For `a ≥ 0` and `σ > 0`, `abarMeasure a σ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    IsProbabilityMeasure (abarMeasure a σ) := by
  constructor
  rw [abarMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_abarPDFReal ha σ)
    (ae_of_all _ (abarPDFReal_nonneg ha σ))
  simp_rw [← abarPDF_def] at h
  rw [← h, integral_abarPDFReal_eq_one ha hσ, ENNReal.ofReal_one]

/-- The cumulative distribution function `ProbabilityTheory.cdf (abarMeasure a σ)` equals
`abarCDFReal a σ` everywhere on `ℝ` for `a ≥ 0` and `σ > 0`. -/
theorem cdf_abarMeasure_eq {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (y : ℝ) :
    cdf (abarMeasure a σ) y = abarCDFReal a σ y := by
  let _ := isProbabilityMeasure_abarMeasure ha hσ
  have hwd : abarMeasure a σ = volume.withDensity fun x ↦ ENNReal.ofReal (abarPDFReal a σ x) := by
    rw [abarMeasure_def]
    congr 1
    ext x
    exact abarPDF_def a σ x
  have hreal : (volume.withDensity fun x ↦ ENNReal.ofReal (abarPDFReal a σ x)).real (Iic y) =
      ∫ x in Iic y, abarPDFReal a σ x := by
    rw [Measure.real_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_abarPDFReal ha σ).integrableOn
        (ae_restrict_of_ae (ae_of_all _ (abarPDFReal_nonneg ha σ))),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
        abarPDFReal_nonneg ha σ x)]
  rw [cdf_eq_real, hwd, hreal]
  rcases lt_or_ge y 0 with hy | hy
  · rw [abarCDFReal_of_neg hy]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact abarPDFReal_of_nonpos ((mem_Iic.mp ht).trans hy.le)
  · have hsplit : Iic y = Iio (0 : ℝ) ∪ Icc 0 y := (Iio_union_Icc_eq_Iic hy).symm
    have hdisj : Disjoint (Iio (0 : ℝ)) (Icc 0 y) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht1 ht2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Icc
      (integrable_abarPDFReal ha σ).integrableOn (integrable_abarPDFReal ha σ).integrableOn]
    have hzero : (∫ t in Iio (0 : ℝ), abarPDFReal a σ t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ abarPDFReal_of_neg ht
    rw [hzero, zero_add, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, intervalIntegral_zero_abarPDFReal hσ hy]

/-- At `a = 0` and `σ > 0`, `abarMeasure 0 σ` equals the three-degree central chi
(Maxwell–Boltzmann) measure `TauCeti.Probability.chiMeasure 3 σ`. -/
theorem abarMeasure_zero_left {σ : ℝ} (hσ : 0 < σ) :
    abarMeasure 0 σ = TauCeti.Probability.chiMeasure 3 σ := by
  rw [abarMeasure_def, TauCeti.Probability.chiMeasure_eq_withDensity (by norm_num)]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  rcases le_or_gt y 0 with hy | hy
  · rw [abarPDF_of_nonpos hy, TauCeti.Probability.chiPDF_of_nonpos hy]
  · rw [abarPDF_def, TauCeti.Probability.chiPDF_eq_ofReal,
      abarPDFReal_zero_left_eq_chiPDFReal hσ hy]

end Papers.arxiv_2212_00923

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

public import Papers.arxiv_2212_00923.AbarCDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Density

/-!
# The Abar Mean: Upper-Tail Gaussian Moment Integrals, Closed-Form Mean, and Asymptotics

This module formalizes the upper-tail Gaussian moment integrals and Section II, Eqs. `\label{mean}`
(5) and (6) and the asymptotic regimes `a / σ → 0` and `a / σ → ∞` (`AzimiPDF_arXiv.tex`)
of `arXiv:2212.00923v6`.

For parameters `a > 0` and `σ > 0`, the expected value of the Abar distribution is
`E_{a,σ}[Y] = ∫_0^∞ y f_{a,σ}(y) dy`
`= ∫_{-a/(√2 σ)}^∞ ((√2 σ t + a)^2 / (√π a)) e^{-t^2} dt`
`- ∫_{a/(√2 σ)}^∞ ((√2 σ t - a)^2 / (√π a)) e^{-t^2} dt`
`= (a + σ^2 / a) * (1 - erfc (a / (√2 σ))) + √(2 / π) * σ * exp (-a^2 / (2 σ^2))`.
As `a → 0`, both terms contribute `√(2 / π) * σ`, giving `E_{0,σ}[Y] = 2 * √(2 / π) * σ`
(Eq. (6)); as `a → ∞`, `E_{a,σ}[Y] - (a + σ^2 / a) → 0` and `E_{a,σ}[Y] / a → 1`.

## Main declarations

- `Papers.«arxiv-2212.00923».tendsto_id_mul_exp_neg_sq_atTop`,
  `Papers.«arxiv-2212.00923».integrable_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».integrable_mul_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».integral_Ioi_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».integral_Ioi_mul_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».integral_Ioi_sq_mul_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».integral_Ioi_cube_mul_exp_neg_sq`: Gaussian upper-tail moment integrals
  over `(c, ∞)` corresponding to the antiderivative brackets in Eqs. (5), (7), and (9).
- `Papers.«arxiv-2212.00923».erfc_le_inv_sqrt_pi_mul_exp_neg_sq`,
  `Papers.«arxiv-2212.00923».tendsto_pow_mul_erfc_atTop`: upper-tail exponential bound and rapid
  decay `x^n * erfc x → 0` as `x → ∞`.
- `Papers.«arxiv-2212.00923».abarMean`,
  `Papers.«arxiv-2212.00923».integral_mul_abarPDFReal_eq_sub_integral_Ioi`,
  `Papers.«arxiv-2212.00923».integral_Ioi_zero_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integral_mul_abarPDFReal`,
  `Papers.«arxiv-2212.00923».integrable_id_abarMeasure`,
  `Papers.«arxiv-2212.00923».integral_id_abarMeasure`: closed-form mean of the Abar distribution
  and its Gaussian substitution derivation (Eq. `\label{mean}`).
- `Papers.«arxiv-2212.00923».tendsto_lhopital_abarMean_first_term_zero`,
  `Papers.«arxiv-2212.00923».tendsto_abarMean_first_term_zero`,
  `Papers.«arxiv-2212.00923».tendsto_abarMean_second_term_zero`,
  `Papers.«arxiv-2212.00923».tendsto_abarMean_zero`,
  `Papers.«arxiv-2212.00923».tendsto_abarMean_sub_add_div_atTop`,
  `Papers.«arxiv-2212.00923».tendsto_abarMean_div_atTop`: `a → 0` (Eq. (6)) and `a → ∞`
  asymptotics of the Abar mean.

## Source correspondence

- Section II, Eq. `\label{mean}` (Eq. (5), `AzimiPDF_arXiv.tex`): `abarMean`,
  `integral_mul_abarPDFReal_eq_sub_integral_Ioi`, `integral_Ioi_zero_mul_abarPDFReal`,
  `integral_mul_abarPDFReal`, `integral_id_abarMeasure`.
- Section II, Eq. (6) and mean asymptotics (`AzimiPDF_arXiv.tex`):
  `tendsto_lhopital_abarMean_first_term_zero`, `tendsto_abarMean_first_term_zero`,
  `tendsto_abarMean_second_term_zero`, `tendsto_abarMean_zero`,
  `tendsto_abarMean_sub_add_div_atTop`, `tendsto_abarMean_div_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

/-! ### Section 1: Upper-tail Gaussian moment integrals over `(c, ∞)` -/

private theorem tendsto_self_atTop : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id

/-- For every `n : ℕ`, `x^n * exp (-x^2) → 0` as `x → ∞`. -/
theorem tendsto_pow_mul_exp_neg_sq_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * exp (-x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun x hx ↦ by positivity)
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ ?_)
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  gcongr
  nlinarith

/-- `x * exp (-x^2) → 0` as `x → ∞`. -/
theorem tendsto_id_mul_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ ↦ x * exp (-x ^ 2)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_neg_sq_atTop 1

/-- `x^2 * exp (-x^2) → 0` as `x → ∞`. -/
theorem tendsto_sq_mul_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2)) atTop (𝓝 0) :=
  tendsto_pow_mul_exp_neg_sq_atTop 2

/-- `exp (-x^2) → 0` as `x → ∞`. -/
theorem tendsto_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ ↦ exp (-x ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  exact Real.tendsto_exp_atBot.comp hsq

/-- `-(exp (-x^2) / 2) * (x^2 + 1) → 0` as `x → ∞`. -/
theorem tendsto_sq_add_one_mul_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ ↦ -(exp (-x ^ 2) / 2) * (x ^ 2 + 1)) atTop (𝓝 0) := by
  have hsum := tendsto_sq_mul_exp_neg_sq_atTop.add tendsto_exp_neg_sq_atTop
  rw [add_zero] at hsum
  have hmul := hsum.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at hmul
  refine hmul.congr fun x ↦ ?_
  ring

private theorem hasDerivAt_neg_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * t)) t := by
  have h := ((hasDerivAt_id t).fun_pow 2).const_mul (-1 : ℝ)
  simpa [neg_one_mul] using h

/-- Derivative of `u ↦ (√π / 2) * (1 - erfc u)` is `exp (-t^2)`. -/
theorem hasDerivAt_erfc_antideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (√π / 2) * (1 - TauCeti.Real.erfc u)) (exp (-t ^ 2)) t := by
  have hd := ((hasDerivAt_const t (1 : ℝ)).sub (TauCeti.Real.hasDerivAt_erfc t)).const_mul (√π / 2)
  refine hd.congr_deriv ?_
  have hπ : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp
  ring

/-- Derivative of `u ↦ -(1 / 2) * exp (-u^2)` is `t * exp (-t^2)`. -/
theorem hasDerivAt_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) (t * exp (-t ^ 2)) t := by
  refine ((hasDerivAt_neg_sq t).exp.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  ring

/-- Derivative of `u ↦ (√π / 4) * (1 - erfc u) - (u / 2) * exp (-u^2)` is `t^2 * exp (-t^2)`. -/
theorem hasDerivAt_sq_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2))
      (t ^ 2 * exp (-t ^ 2)) t := by
  have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (TauCeti.Real.hasDerivAt_erfc t)).const_mul (√π / 4)
  have h2 := ((hasDerivAt_id t).div_const 2).mul (hasDerivAt_neg_sq t).exp
  refine (h1.sub h2).congr_deriv ?_
  have hπ : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  simp only [id_eq]
  field_simp
  ring

/-- Derivative of `u ↦ -(exp (-u^2) / 2) * (u^2 + 1)` is `t^3 * exp (-t^2)`. -/
theorem hasDerivAt_cube_mul_exp_neg_sq_antideriv (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ -(exp (-u ^ 2) / 2) * (u ^ 2 + 1))
      (t ^ 3 * exp (-t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(exp (-u ^ 2) / 2)) (t * exp (-t ^ 2)) t := by
    convert hasDerivAt_mul_exp_neg_sq_antideriv t using 1
    ext u
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * t) t := by
    refine (((hasDerivAt_id t).fun_pow 2).add (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_
    simp
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- For every `n : ℕ`, `t ↦ t^n * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * exp (-t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine h.congr (.of_forall fun t ↦ ?_)
  simp [Real.rpow_natCast]

/-- `t ↦ exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ exp (-t ^ 2)) := by
  simpa using integrable_pow_mul_exp_neg_sq 0

/-- `t ↦ t * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_mul_exp_neg_sq : Integrable (fun t : ℝ ↦ t * exp (-t ^ 2)) := by
  simpa using integrable_pow_mul_exp_neg_sq 1

/-- `t ↦ t^2 * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_sq_mul_exp_neg_sq : Integrable (fun t : ℝ ↦ t ^ 2 * exp (-t ^ 2)) :=
  integrable_pow_mul_exp_neg_sq 2

/-- `t ↦ t^3 * exp (-t^2)` is integrable over `ℝ`. -/
theorem integrable_cube_mul_exp_neg_sq : Integrable (fun t : ℝ ↦ t ^ 3 * exp (-t ^ 2)) :=
  integrable_pow_mul_exp_neg_sq 3

/-- Upper-tail Gaussian integral over `(c, ∞)`:
`∫ t in Ioi c, exp (-t^2) = (√π / 2) * erfc c`, matching the bracket
`[(√π / 2) * (1 - erfc t)]_c^∞` in Eqs. (5) and (7). -/
theorem integral_Ioi_exp_neg_sq (c : ℝ) :
    (∫ t in Ioi c, exp (-t ^ 2)) = (√π / 2) * TauCeti.Real.erfc c := by
  have h := erfc_eq_integral_Ioi c
  have hπ : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc
    (∫ t in Ioi c, exp (-t ^ 2)) = (√π / 2) * ((2 / √π) * ∫ t in Ioi c, exp (-t ^ 2)) := by
      field_simp
    _ = (√π / 2) * TauCeti.Real.erfc c := by rw [← h]

/-- First-moment Gaussian tail integral over `(c, ∞)`:
`∫ t in Ioi c, t * exp (-t^2) = (1 / 2) * exp (-c^2)`, matching the bracket
`[-(1 / 2) * exp (-t^2)]_c^∞` in Eqs. (5), (7), and (9). -/
theorem integral_Ioi_mul_exp_neg_sq (c : ℝ) :
    (∫ t in Ioi c, t * exp (-t ^ 2)) = (1 / 2 : ℝ) * exp (-c ^ 2) := by
  have hexp_top : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * exp (-u ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_mul_exp_neg_sq_antideriv t)
    integrable_mul_exp_neg_sq.integrableOn hexp_top]
  ring

/-- Second-moment Gaussian tail integral over `(c, ∞)`:
`∫ t in Ioi c, t^2 * exp (-t^2) = (√π / 4) * erfc c + (c / 2) * exp (-c^2)`, matching the
bracket `[(√π / 4) * (1 - erfc t) - (t / 2) * exp (-t^2)]_c^∞` in Eqs. (5) and (7). -/
theorem integral_Ioi_sq_mul_exp_neg_sq (c : ℝ) :
    (∫ t in Ioi c, t ^ 2 * exp (-t ^ 2)) =
      (√π / 4) * TauCeti.Real.erfc c + (c / 2) * exp (-c ^ 2) := by
  have htop : Tendsto
      (fun u : ℝ ↦ (√π / 4) * (1 - TauCeti.Real.erfc u) - (u / 2) * exp (-u ^ 2))
      atTop (𝓝 (√π / 4)) := by
    have h1 : Tendsto (fun u : ℝ ↦ (√π / 4) * (1 - TauCeti.Real.erfc u)) atTop (𝓝 (√π / 4)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        TauCeti.Real.tendsto_erfc_atTop).const_mul (√π / 4)
    have h2 : Tendsto (fun u : ℝ ↦ (u / 2) * exp (-u ^ 2)) atTop (𝓝 0) := by
      have hmul := tendsto_id_mul_exp_neg_sq_atTop.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr fun u ↦ ?_
      ring
    simpa using h1.sub h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t _ ↦ hasDerivAt_sq_mul_exp_neg_sq_antideriv t)
    (fun t _ ↦ by positivity) htop]
  ring

/-- Third-moment Gaussian tail integral over `(c, ∞)`:
`∫ t in Ioi c, t^3 * exp (-t^2) = (1 / 2) * (c^2 + 1) * exp (-c^2)`, matching the bracket
`[-(exp (-t^2) / 2) * (t^2 + 1)]_c^∞` in Eq. (7). -/
theorem integral_Ioi_cube_mul_exp_neg_sq (c : ℝ) :
    (∫ t in Ioi c, t ^ 3 * exp (-t ^ 2)) = (1 / 2 : ℝ) * (c ^ 2 + 1) * exp (-c ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_cube_mul_exp_neg_sq_antideriv t)
    integrable_cube_mul_exp_neg_sq.integrableOn
    tendsto_sq_add_one_mul_exp_neg_sq_atTop]
  ring

/-- `TauCeti.Real.erfc x` is nonnegative for all `x ∈ ℝ`. -/
theorem erfc_nonneg (x : ℝ) : 0 ≤ TauCeti.Real.erfc x := by
  rw [erfc_eq_integral_Ioi]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity)

/-- For `x ≥ 1`, `erfc x ≤ (1 / √π) * exp (-x^2)`. -/
theorem erfc_le_inv_sqrt_pi_mul_exp_neg_sq {x : ℝ} (hx : 1 ≤ x) :
    TauCeti.Real.erfc x ≤ (1 / √π) * exp (-x ^ 2) := by
  rw [erfc_eq_integral_Ioi]
  have hmono : (∫ t in Ioi x, exp (-t ^ 2)) ≤ ∫ t in Ioi x, t * exp (-t ^ 2) := by
    refine setIntegral_mono_on integrable_exp_neg_sq.integrableOn
      integrable_mul_exp_neg_sq.integrableOn measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := hx.trans (mem_Ioi.mp ht).le
    exact le_mul_of_one_le_left (Real.exp_nonneg _) ht1
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / √π)
  rw [integral_Ioi_mul_exp_neg_sq] at hmul
  refine hmul.trans_eq ?_
  ring

/-- For every `n : ℕ`, `x^n * erfc x → 0` as `x → ∞`. -/
theorem tendsto_pow_mul_erfc_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * TauCeti.Real.erfc x) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ ↦ (1 / √π) * (x ^ n * exp (-x ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop n).const_mul (1 / √π)
  refine squeeze_zero'
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ mul_nonneg (by positivity) (erfc_nonneg x))
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ ?_) hbound
  calc
    x ^ n * TauCeti.Real.erfc x ≤ x ^ n * ((1 / √π) * exp (-x ^ 2)) :=
      mul_le_mul_of_nonneg_left (erfc_le_inv_sqrt_pi_mul_exp_neg_sq hx) (by positivity)
    _ = (1 / √π) * (x ^ n * exp (-x ^ 2)) := by ring

/-- Affine substitution bridge on `(0, ∞)` via Fundamental Theorem of Calculus: if `G` is an
antiderivative of an integrable function `g` with limit `L` at `∞` and `g ((y - b) / (√2 σ)) ≥ 0`
for `y > 0`, then `y ↦ (1 / (√2 σ)) * g ((y - b) / (√2 σ))` is integrable on `(0, ∞)` and its
integral equals both `∫ t in Ioi (-b / (√2 σ)), g t` and `L - G (-b / (√2 σ))`. -/
theorem integrableOn_and_integral_Ioi_zero_comp_sub_div {g G : ℝ → ℝ} {L σ : ℝ} (hσ : 0 < σ)
    (b : ℝ) (hderiv : ∀ t, HasDerivAt G (g t) t) (hint : Integrable g)
    (htop : Tendsto G atTop (𝓝 L))
    (hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ g ((y - b) / (√2 * σ))) :
    IntegrableOn (fun y : ℝ ↦ (1 / (√2 * σ)) * g ((y - b) / (√2 * σ))) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), (1 / (√2 * σ)) * g ((y - b) / (√2 * σ))) =
        (∫ t in Ioi (-b / (√2 * σ)), g t) ∧
      (∫ t in Ioi (-b / (√2 * σ)), g t) = L - G (-b / (√2 * σ)) := by
  have hderiv_y : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ G ((u - b) / (√2 * σ)))
        ((1 / (√2 * σ)) * g ((y - b) / (√2 * σ))) y := by
    intro y _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - b) / (√2 * σ)) (1 / (√2 * σ)) y := by
      simpa using ((hasDerivAt_id y).sub_const b).div_const (√2 * σ)
    refine ((hderiv ((y - b) / (√2 * σ))).comp y hlin).congr_deriv ?_
    ring
  have hnn_y : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ (1 / (√2 * σ)) * g ((y - b) / (√2 * σ)) :=
    fun y hy ↦ mul_nonneg (by positivity) (hnn y hy)
  have hlin_top : Tendsto (fun u : ℝ ↦ (u - b) / (√2 * σ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-b) tendsto_self_atTop).atTop_div_const (by positivity)
  have htop_y : Tendsto (fun u : ℝ ↦ G ((u - b) / (√2 * σ))) atTop (𝓝 L) :=
    htop.comp hlin_top
  have hint_y : IntegrableOn (fun y : ℝ ↦ (1 / (√2 * σ)) * g ((y - b) / (√2 * σ))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_y hnn_y htop_y
  have hint_eq_y := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_y hnn_y htop_y
  have h0 : (0 - b) / (√2 * σ) = -b / (√2 * σ) := by ring
  rw [h0] at hint_eq_y
  have hint_eq_t : (∫ t in Ioi (-b / (√2 * σ)), g t) = L - G (-b / (√2 * σ)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (a := -b / (√2 * σ))
      (fun t _ ↦ hderiv t) hint.integrableOn htop
  exact ⟨hint_y, hint_eq_y.trans hint_eq_t.symm, hint_eq_t⟩

/-! ### Section 2: Mean of the Abar distribution and asymptotics (Eqs. (5) and (6)) -/

/-- The closed-form mean `E_{a,σ}[Y]` of the Abar distribution (Section II, Eqs. `\label{mean}` and
(6)). At `a = 0` it takes the continuous limiting Maxwell–Boltzmann mean `2 * √(2 / π) * σ`, and
outside `0 < σ` it vanishes. -/
def abarMean (a σ : ℝ) : ℝ :=
  if 0 < σ then
    if a = 0 then
      2 * √(2 / π) * σ
    else
      (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
        √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2))
  else 0

/-- Defining formula for `abarMean`. -/
theorem abarMean_def (a σ : ℝ) :
    abarMean a σ =
      if 0 < σ then
        if a = 0 then
          2 * √(2 / π) * σ
        else
          (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
            √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2))
      else 0 := by
  rw [abarMean]

/-- For `a ≠ 0` and `σ > 0`, `abarMean a σ` is given by Eq. `\label{mean}`. -/
theorem abarMean_of_ne_zero {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) :
    abarMean a σ =
      (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
        √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)) := by
  simp [abarMean, ha, hσ]

/-- For `a > 0` and `σ > 0`, `abarMean a σ` is given by Eq. `\label{mean}`. -/
theorem abarMean_of_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    abarMean a σ =
      (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
        √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)) :=
  abarMean_of_ne_zero ha.ne' hσ

/-- At `a = 0` and `σ > 0`, `abarMean 0 σ = 2 * √(2 / π) * σ` (Eq. (6)). -/
@[simp]
theorem abarMean_zero_left {σ : ℝ} (hσ : 0 < σ) :
    abarMean 0 σ = 2 * √(2 / π) * σ := by
  simp [abarMean, hσ]

/-- When `σ ≤ 0`, `abarMean a σ = 0`. -/
@[simp]
theorem abarMean_of_scale_nonpos {a σ : ℝ} (hσ : σ ≤ 0) : abarMean a σ = 0 := by
  simp [abarMean, not_lt.mpr hσ]

/-- Antiderivative combination used in Eq. `\label{mean}` for `t ↦ (√2 σ t + b)^2 * exp (-t^2)`. -/
def meanQuadAntideriv (σ b t : ℝ) : ℝ :=
  2 * σ ^ 2 * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) +
    2 * √2 * σ * b * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
    b ^ 2 * ((√π / 2) * (1 - TauCeti.Real.erfc t))

/-- Defining formula for `meanQuadAntideriv`. -/
theorem meanQuadAntideriv_def (σ b t : ℝ) :
    meanQuadAntideriv σ b t =
      2 * σ ^ 2 * ((√π / 4) * (1 - TauCeti.Real.erfc t) - (t / 2) * exp (-t ^ 2)) +
        2 * √2 * σ * b * (-(1 / 2 : ℝ) * exp (-t ^ 2)) +
        b ^ 2 * ((√π / 2) * (1 - TauCeti.Real.erfc t)) := by
  rw [meanQuadAntideriv]

/-- Derivative of `meanQuadAntideriv σ b` is `t ↦ (√2 * σ * t + b)^2 * exp (-t^2)`. -/
theorem hasDerivAt_meanQuadAntideriv (σ b t : ℝ) :
    HasDerivAt (meanQuadAntideriv σ b) ((√2 * σ * t + b) ^ 2 * exp (-t ^ 2)) t := by
  unfold meanQuadAntideriv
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

/-- The quadratic Gaussian integrand `t ↦ (√2 * σ * t + b)^2 * exp (-t^2)` is integrable over
`ℝ`. -/
theorem integrable_meanQuadIntegrand (σ b : ℝ) :
    Integrable (fun t : ℝ ↦ (√2 * σ * t + b) ^ 2 * exp (-t ^ 2)) := by
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrew : (fun t : ℝ ↦ (√2 * σ * t + b) ^ 2 * exp (-t ^ 2)) =
      fun t : ℝ ↦
        (2 * σ ^ 2) * (t ^ 2 * exp (-t ^ 2)) +
          (2 * √2 * σ * b) * (t * exp (-t ^ 2)) +
          b ^ 2 * exp (-t ^ 2) := by
    ext t
    calc
      (√2 * σ * t + b) ^ 2 * exp (-t ^ 2) =
        (√2 ^ 2 * σ ^ 2 * t ^ 2 + 2 * √2 * σ * b * t + b ^ 2) * exp (-t ^ 2) := by ring
      _ = (2 * σ ^ 2) * (t ^ 2 * exp (-t ^ 2)) +
          (2 * √2 * σ * b) * (t * exp (-t ^ 2)) +
          b ^ 2 * exp (-t ^ 2) := by
        rw [h2sq]
        ring
  rw [hrew]
  exact ((integrable_sq_mul_exp_neg_sq.const_mul _).add
    (integrable_mul_exp_neg_sq.const_mul _)).add
    (integrable_exp_neg_sq.const_mul _)

/-- As `t → ∞`, `meanQuadAntideriv σ b t` converges to `(√π / 2) * (σ^2 + b^2)`. -/
theorem tendsto_meanQuadAntideriv_atTop (σ b : ℝ) :
    Tendsto (meanQuadAntideriv σ b) atTop (𝓝 ((√π / 2) * (σ ^ 2 + b ^ 2))) := by
  unfold meanQuadAntideriv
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

private theorem mean_term_rewrite {σ : ℝ} (hσ : 0 < σ) (b y : ℝ) :
    (1 / (√2 * σ)) * ((√2 * σ * ((y - b) / (√2 * σ)) + b) ^ 2 *
      exp (-((y - b) / (√2 * σ)) ^ 2)) =
      (y ^ 2 / (√2 * σ)) * exp (-(y - b) ^ 2 / (2 * σ ^ 2)) := by
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hlin : √2 * σ * ((y - b) / (√2 * σ)) + b = y := by
    rw [mul_div_cancel₀ _ h2σ, sub_add_cancel]
  have hsq : -((y - b) / (√2 * σ)) ^ 2 = -(y - b) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hlin, hsq]
  ring

/-- Gaussian substitution decomposition of the Abar mean integral (Section II, Eq. `\label{mean}` /
Eq. (5), `AzimiPDF_arXiv.tex`): for `a ≠ 0` and `σ > 0`,
`∫_0^∞ y f_{a,σ}(y) dy = ∫_{-a/(√2 σ)}^∞ ((√2 σ t + a)^2 / (√π a)) e^{-t^2} dt`
`- ∫_{a/(√2 σ)}^∞ ((√2 σ t - a)^2 / (√π a)) e^{-t^2} dt`. -/
theorem integral_mul_abarPDFReal_eq_sub_integral_Ioi {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), y * abarPDFReal a σ y) =
      (∫ t in Ioi (-a / (√2 * σ)), ((√2 * σ * t + a) ^ 2 / (√π * a)) * exp (-t ^ 2)) -
        (∫ t in Ioi (a / (√2 * σ)), ((√2 * σ * t - a) ^ 2 / (√π * a)) * exp (-t ^ 2)) := by
  have hpos := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
    (hasDerivAt_meanQuadAntideriv σ a) (integrable_meanQuadIntegrand σ a)
    (tendsto_meanQuadAntideriv_atTop σ a) (fun y _ ↦ by positivity)
  have hneg := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
    (hasDerivAt_meanQuadAntideriv σ (-a)) (integrable_meanQuadIntegrand σ (-a))
    (tendsto_meanQuadAntideriv_atTop σ (-a)) (fun y _ ↦ by positivity)
  have hint1 : IntegrableOn
      (fun y : ℝ ↦ (y ^ 2 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
    hpos.1.congr_fun (fun y _ ↦ mean_term_rewrite hσ a y) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ (y ^ 2 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
    refine hneg.1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simpa [sub_neg_eq_add] using mean_term_rewrite hσ (-a) y
  have hcongr : EqOn (fun y : ℝ ↦ y * abarPDFReal a σ y)
      (fun y : ℝ ↦ (1 / (√π * a)) *
        ((y ^ 2 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
          (y ^ 2 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [abarPDFReal_of_ne_zero ha hσ hy.le, Real.sqrt_mul zero_le_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint2]
  have heq1 : (∫ y in Ioi (0 : ℝ), (y ^ 2 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi (-a / (√2 * σ)), (√2 * σ * t + a) ^ 2 * exp (-t ^ 2) := by
    rw [← hpos.2.1]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (mean_term_rewrite hσ a y).symm
  have heq2 : (∫ y in Ioi (0 : ℝ), (y ^ 2 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) =
      ∫ t in Ioi (a / (√2 * σ)), (√2 * σ * t - a) ^ 2 * exp (-t ^ 2) := by
    have hlim : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
    have hsub := hneg.2.1
    rw [hlim] at hsub
    have hrew_t : (fun t : ℝ ↦ (√2 * σ * t + -a) ^ 2 * exp (-t ^ 2)) =
        fun t : ℝ ↦ (√2 * σ * t - a) ^ 2 * exp (-t ^ 2) := by
      ext t
      ring
    rw [hrew_t] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simpa [sub_neg_eq_add] using (mean_term_rewrite hσ (-a) y).symm
  rw [heq1, heq2, mul_sub]
  congr 1 <;>
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring

private theorem mean_zero_term_rewrite {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    √(2 / π) * (y ^ 3 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2)) =
      (4 * √(2 / π) * σ) *
        ((1 / (√2 * σ)) * ((y / (√2 * σ)) ^ 3 * exp (-(y / (√2 * σ)) ^ 2))) := by
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hσne : σ ≠ 0 := hσ.ne'
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq : -(y / (√2 * σ)) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, h2sq]
    ring
  have hcub : (y / (√2 * σ)) ^ 3 = y ^ 3 / (2 * √2 * σ ^ 3) := by
    rw [div_pow, mul_pow]
    have hc3 : √2 ^ 3 = 2 * √2 := by
      calc
        √2 ^ 3 = √2 ^ 2 * √2 := by ring
        _ = 2 * √2 := by rw [h2sq]
    rw [hc3]
  rw [hsq, hcub]
  field_simp
  linear_combination 2 * y ^ 3 * h2sq

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y * abarPDFReal a σ y` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_abarPDFReal_Ioi {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y * abarPDFReal a σ y) (Ioi 0) := by
  by_cases hσ : 0 < σ
  swap
  · refine integrableOn_zero.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [abarPDFReal_of_scale_nonpos (not_lt.mp hσ)]
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_cube_mul_exp_neg_sq_antideriv integrable_cube_mul_exp_neg_sq
      tendsto_sq_add_one_mul_exp_neg_sq_atTop
      (fun y (hy : 0 < y) ↦ by positivity)).1
    have hmul : IntegrableOn
        (fun y : ℝ ↦ (4 * √(2 / π) * σ) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 3 * exp (-((y - 0) / (√2 * σ)) ^ 2))))
        (Ioi 0) := h0.const_mul (4 * √(2 / π) * σ)
    refine hmul.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← mean_zero_term_rewrite hσ y]
    ring
  · have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_meanQuadAntideriv σ a) (integrable_meanQuadIntegrand σ a)
      (tendsto_meanQuadAntideriv_atTop σ a) (fun y _ ↦ by positivity)).1
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_meanQuadAntideriv σ (-a)) (integrable_meanQuadIntegrand σ (-a))
      (tendsto_meanQuadAntideriv_atTop σ (-a)) (fun y _ ↦ by positivity)).1
    have hint1 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 2 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
      hpos.congr_fun (fun y _ ↦ mean_term_rewrite hσ a y) measurableSet_Ioi
    have hint2 : IntegrableOn
        (fun y : ℝ ↦ (y ^ 2 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))) (Ioi 0) := by
      refine hneg.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simpa [sub_neg_eq_add] using mean_term_rewrite hσ (-a) y
    have hcomb : IntegrableOn
        (fun y : ℝ ↦ (1 / (√π * a)) *
          ((y ^ 2 / (√2 * σ)) * exp (-(y - a) ^ 2 / (2 * σ ^ 2)) -
            (y ^ 2 / (√2 * σ)) * exp (-(y + a) ^ 2 / (2 * σ ^ 2))))
        (Ioi 0) := (hint1.sub hint2).const_mul (1 / (√π * a))
    refine hcomb.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abarPDFReal_of_ne_zero ha0 hσ hy.le, Real.sqrt_mul zero_le_two]
    ring

/-- For all `a ≥ 0` and `σ ∈ ℝ`, `y ↦ y * abarPDFReal a σ y` is integrable over `ℝ`. -/
theorem integrable_mul_abarPDFReal {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ y * abarPDFReal a σ y) := by
  have hIic : IntegrableOn (fun y : ℝ ↦ y * abarPDFReal a σ y) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    simp [abarPDFReal_of_nonpos hy]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union (integrableOn_mul_abarPDFReal_Ioi ha σ)

/-- The identity function is integrable under `abarMeasure a σ` for all `a ≥ 0` and `σ ∈ ℝ`. -/
theorem integrable_id_abarMeasure {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Integrable id (abarMeasure a σ) := by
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
  refine (integrable_mul_abarPDFReal ha σ).congr (.of_forall fun y ↦ ?_)
  dsimp only [id_eq, smul_eq_mul]
  ring

/-- Over `(0, ∞)`, `∫ y in Ioi 0, y * abarPDFReal a σ y = abarMean a σ` for all `a ≥ 0` and
`σ > 0` (Section II, Eqs. `\label{mean}` and (6)). -/
theorem integral_Ioi_zero_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y in Ioi (0 : ℝ), y * abarPDFReal a σ y) = abarMean a σ := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  by_cases ha0 : a = 0
  · subst ha0
    rw [abarMean_zero_left hσ]
    have h0 := integrableOn_and_integral_Ioi_zero_comp_sub_div hσ 0
      hasDerivAt_cube_mul_exp_neg_sq_antideriv integrable_cube_mul_exp_neg_sq
      tendsto_sq_add_one_mul_exp_neg_sq_atTop
      (fun y (hy : 0 < y) ↦ by positivity)
    have hcongr : EqOn (fun y : ℝ ↦ y * abarPDFReal 0 σ y)
        (fun y : ℝ ↦ (4 * √(2 / π) * σ) *
          ((1 / (√2 * σ)) * (((y - 0) / (√2 * σ)) ^ 3 *
            exp (-((y - 0) / (√2 * σ)) ^ 2)))) (Ioi 0) := by
      intro y (hy : 0 < y)
      dsimp only
      rw [sub_zero, abarPDFReal_zero_left hσ hy.le, ← mean_zero_term_rewrite hσ y]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      h0.2.1, h0.2.2]
    simp only [neg_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.exp_zero, zero_add, mul_one, zero_sub, neg_neg]
    ring
  · rw [integral_mul_abarPDFReal_eq_sub_integral_Ioi ha0 hσ, abarMean_of_ne_zero ha0 hσ]
    have hpos := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ a
      (hasDerivAt_meanQuadAntideriv σ a) (integrable_meanQuadIntegrand σ a)
      (tendsto_meanQuadAntideriv_atTop σ a) (fun y _ ↦ by positivity)).2.2
    have hneg := (integrableOn_and_integral_Ioi_zero_comp_sub_div hσ (-a)
      (hasDerivAt_meanQuadAntideriv σ (-a)) (integrable_meanQuadIntegrand σ (-a))
      (tendsto_meanQuadAntideriv_atTop σ (-a)) (fun y _ ↦ by positivity)).2.2
    have hrew1 :
        (∫ t in Ioi (-a / (√2 * σ)), ((√2 * σ * t + a) ^ 2 / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-a / (√2 * σ)), (√2 * σ * t + a) ^ 2 * exp (-t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    have hrew2 :
        (∫ t in Ioi (a / (√2 * σ)), ((√2 * σ * t - a) ^ 2 / (√π * a)) * exp (-t ^ 2)) =
          (1 / (√π * a)) * ∫ t in Ioi (-(-a) / (√2 * σ)),
            (√2 * σ * t + -a) ^ 2 * exp (-t ^ 2) := by
      have hlim : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
      rw [hlim, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hrew1, hrew2, hpos, hneg]
    unfold meanQuadAntideriv
    have harg : -a / (√2 * σ) = -(a / (√2 * σ)) := neg_div _ _
    have harg2 : -(-a) / (√2 * σ) = a / (√2 * σ) := by ring
    have hsq : -(a / (√2 * σ)) ^ 2 = -a ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [harg, harg2, TauCeti.Real.erfc_neg, neg_sq, hsq, Real.sqrt_div zero_le_two]
    field_simp
    linear_combination 8 * σ * a * exp (-(a ^ 2 / (2 * σ ^ 2))) * h2sq

/-- Over `ℝ`, `∫ y, y * abarPDFReal a σ y = abarMean a σ` for all `a ≥ 0` and `σ > 0`. -/
theorem integral_mul_abarPDFReal {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y * abarPDFReal a σ y) = abarMean a σ := by
  have hcompl : ∀ y ∉ Ioi (0 : ℝ), y * abarPDFReal a σ y = 0 := fun y hy ↦ by
    rw [abarPDFReal_of_nonpos (not_lt.mp hy), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_zero_mul_abarPDFReal ha hσ]

/-- The expected value `∫ y, y ∂(abarMeasure a σ)` equals `abarMean a σ` for all `a ≥ 0` and
`σ > 0` (Section II, Eq. `\label{mean}`). -/
theorem integral_id_abarMeasure {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    (∫ y : ℝ, y ∂abarMeasure a σ) = abarMean a σ := by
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
  exact integral_mul_abarPDFReal ha hσ

/-- The L'Hôpital differentiated ratio in Eq. (6), step `(a)` (`AzimiPDF_arXiv.tex`),
`(-(2 / √π) * (-1 / √2) * exp (-a^2 / (2 σ^2))) / (1 / σ)`, converges as `a → 0` to
`√(2 / π) * σ`. -/
theorem tendsto_lhopital_abarMean_first_term_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun a : ℝ ↦ (-(2 / √π) * (-(1 / √2)) * exp (-a ^ 2 / (2 * σ ^ 2))) / (1 / σ))
      (𝓝 0) (𝓝 (√(2 / π) * σ)) := by
  have hcont : Continuous
      (fun a : ℝ ↦ (-(2 / √π) * (-(1 / √2)) * exp (-a ^ 2 / (2 * σ ^ 2))) / (1 / σ)) := by
    fun_prop
  convert hcont.tendsto 0 using 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one, Real.sqrt_div zero_le_two]
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  nlinarith [h2sq]

/-- The first summand `(a + σ^2 / a) * (1 - erfc (a / (√2 σ)))` of `abarMean a σ` converges as
`a → 0` (`a ≠ 0`) to `√(2 / π) * σ` (Eq. (6), `AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarMean_first_term_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun a : ℝ ↦ (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))))
      (𝓝[≠] 0) (𝓝 (√(2 / π) * σ)) := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hπne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hderiv : HasDerivAt (fun a : ℝ ↦ 1 - TauCeti.Real.erfc (a / (√2 * σ)))
      (√(2 / π) / σ) 0 := by
    have hlin : HasDerivAt (fun a : ℝ ↦ a / (√2 * σ)) (1 / (√2 * σ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (√2 * σ)
    have herfc := (TauCeti.Real.hasDerivAt_erfc (0 / (√2 * σ))).comp (0 : ℝ) hlin
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub herfc).congr_deriv ?_
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero, mul_one, Real.sqrt_div zero_le_two]
    field_simp
    nlinarith [h2sq]
  have hslope := hderiv.tendsto_slope_zero
  simp only [zero_add, zero_div, TauCeti.Real.erfc_zero, sub_self, sub_zero,
    smul_eq_mul] at hslope
  have hquad : Tendsto (fun a : ℝ ↦ a ^ 2 + σ ^ 2) (𝓝[≠] 0) (𝓝 (σ ^ 2)) := by
    have hc : Continuous (fun a : ℝ ↦ a ^ 2 + σ ^ 2) := by fun_prop
    have ht := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hprod := hquad.mul hslope
  have hval : σ ^ 2 * (√(2 / π) / σ) = √(2 / π) * σ := by
    field_simp
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  field_simp

/-- The second summand `√(2 / π) * σ * exp (-a^2 / (2 σ^2))` of `abarMean a σ` converges as
`a → 0` to `√(2 / π) * σ` (`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarMean_second_term_zero (σ : ℝ) :
    Tendsto
      (fun a : ℝ ↦ √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)))
      (𝓝 0) (𝓝 (√(2 / π) * σ)) := by
  have hc : Continuous (fun a : ℝ ↦ √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2))) := by fun_prop
  convert hc.tendsto 0 using 2
  simp

/-- As `a → 0`, the Abar mean `abarMean a σ` converges to `2 * √(2 / π) * σ = abarMean 0 σ`
(Section II, Eq. (6)). -/
theorem tendsto_abarMean_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun a : ℝ ↦ abarMean a σ) (𝓝 0) (𝓝 (2 * √(2 / π) * σ)) := by
  have hwithin : Tendsto (fun a : ℝ ↦ abarMean a σ) (𝓝[≠] 0) (𝓝 (abarMean 0 σ)) := by
    rw [abarMean_zero_left hσ]
    have hsum := (tendsto_abarMean_first_term_zero hσ).add
      ((tendsto_abarMean_second_term_zero σ).mono_left nhdsWithin_le_nhds)
    have htwo : √(2 / π) * σ + √(2 / π) * σ = 2 * √(2 / π) * σ := by ring
    rw [htwo] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    exact (abarMean_of_ne_zero ha hσ).symm
  have hcont : ContinuousAt (fun a : ℝ ↦ abarMean a σ) 0 :=
    continuousAt_iff_punctured_nhds.mpr hwithin
  simpa only [abarMean_zero_left hσ] using hcont.tendsto

/-- As `a → ∞`, `abarMean a σ - (a + σ^2 / a) → 0` (`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarMean_sub_add_div_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun a : ℝ ↦ abarMean a σ - (a + σ ^ 2 / a)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun a : ℝ ↦ a / (√2 * σ)) atTop atTop :=
    tendsto_self_atTop.atTop_div_const (by positivity)
  have ht1 : Tendsto
      (fun a : ℝ ↦ √2 * σ * ((a / (√2 * σ)) * TauCeti.Real.erfc (a / (√2 * σ))))
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_mul_erfc_atTop 1
    simp only [pow_one] at hpow
    simpa using (hpow.comp hlin).const_mul (√2 * σ)
  have ht2 : Tendsto
      (fun a : ℝ ↦ (σ ^ 2 / a) * TauCeti.Real.erfc (a / (√2 * σ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ σ ^ 2 / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_self_atTop
    have h2 : Tendsto (fun a : ℝ ↦ TauCeti.Real.erfc (a / (√2 * σ))) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp hlin
    simpa using h1.mul h2
  have ht3 : Tendsto
      (fun a : ℝ ↦ √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ exp (-(a / (√2 * σ)) ^ 2)) atTop (𝓝 0) :=
      tendsto_exp_neg_sq_atTop.comp hlin
    have hmul := h1.const_mul (√(2 / π) * σ)
    rw [mul_zero] at hmul
    refine hmul.congr fun a ↦ ?_
    congr 2
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hcomb := (ht3.sub ht1).sub ht2
  rw [sub_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [abarMean_of_pos ha hσ]
  have h2σ : √2 * σ ≠ 0 := by positivity
  have hmul : √2 * σ * (a / (√2 * σ)) = a := mul_div_cancel₀ a h2σ
  calc
    √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)) -
        √2 * σ * (a / (√2 * σ) * TauCeti.Real.erfc (a / (√2 * σ))) -
        σ ^ 2 / a * TauCeti.Real.erfc (a / (√2 * σ)) =
      √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)) -
        (√2 * σ * (a / (√2 * σ))) * TauCeti.Real.erfc (a / (√2 * σ)) -
        σ ^ 2 / a * TauCeti.Real.erfc (a / (√2 * σ)) := by ring
    _ = (a + σ ^ 2 / a) * (1 - TauCeti.Real.erfc (a / (√2 * σ))) +
        √(2 / π) * σ * exp (-a ^ 2 / (2 * σ ^ 2)) - (a + σ ^ 2 / a) := by
      rw [hmul]
      ring

/-- As `a → ∞`, the relative mean `abarMean a σ / a` converges to `1`, matching
`E_{a,σ}[Y] → a + σ^2 / a = a (1 + σ^2 / a^2) → a` (`AzimiPDF_arXiv.tex`). -/
theorem tendsto_abarMean_div_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun a : ℝ ↦ abarMean a σ / a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ ↦ (abarMean a σ - (a + σ ^ 2 / a)) / a) atTop (𝓝 0) :=
    (tendsto_abarMean_sub_add_div_atTop hσ).div_atTop tendsto_self_atTop
  have h2 : Tendsto (fun a : ℝ ↦ 1 + σ ^ 2 / a ^ 2) atTop (𝓝 1) := by
    have hsq : Tendsto (fun a : ℝ ↦ σ ^ 2 / a ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using tendsto_const_nhds.add hsq
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hane : a ≠ 0 := ha.ne'
  field_simp
  ring

end Papers.arxiv_2212_00923

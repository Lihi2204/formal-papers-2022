/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05696.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact Improper Hyperbolic Integrals for $N$-Component CNLSE Solitons

Evaluates the improper Lebesgue integrals over $\mathbb{R}$ arising in the modified Lagrangian
variational method for $N$-component coupled nonlinear Schrödinger solitons, including standard
$\mathrm{sech}^2$, $\mathrm{sech}^4$, $\mathrm{sech}^2 \tanh^2$, weighted odd integrals, the
dark-soliton phase-density integral of Eq. (`\label{int}`), and the odd vanishing integrals
associated with time-varying soliton amplitudes $f_i'(t)$ and widths $w_i'(t)$.

## Main declarations

* `Papers.«arxiv-2208.05696».integrable_sech_sq`,
  `Papers.«arxiv-2208.05696».integral_sech_sq`: Integrability and exact integral $2/w$ of
  $\mathrm{sech}^2(w(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_sech_pow_four`,
  `Papers.«arxiv-2208.05696».integral_sech_pow_four`: Integrability and exact integral $4/(3w)$ of
  $\mathrm{sech}^4(w(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_sech_sq_mul_tanh_sq`,
  `Papers.«arxiv-2208.05696».integral_sech_sq_mul_tanh_sq`: Integrability and exact integral
  $2/(3w)$ of $\mathrm{sech}^2(w(x - b)) \tanh^2(w(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_sub_mul_sech_pow_four_mul_tanh`,
  `Papers.«arxiv-2208.05696».integral_sub_mul_sech_pow_four_mul_tanh`: Integrability and exact
  integral $1/(3w^2)$ of $(x - b)\mathrm{sech}^4(w(x - b))\tanh(w(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_sub_mul_sech_sq`,
  `Papers.«arxiv-2208.05696».integral_sub_mul_sech_sq_eq_zero`: Integrability and vanishing of
  $(x - b)\mathrm{sech}^2(w(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_sech_sq_mul_sech_sq`: Integrability of mixed-width
  products $\mathrm{sech}^2(w_1(x - b)) \mathrm{sech}^2(w_2(x - b))$.
* `Papers.«arxiv-2208.05696».integrable_dark_time_integrand`,
  `Papers.«arxiv-2208.05696».integral_dark_time_integrand`: Integrability and exact closed form
  $-2 f \sqrt{a^2 - f^2} + 2 a^2 \arcsin(f/a)$ for the dark-soliton phase-density integral of
  Eq. (`\label{int}`).
* `Papers.«arxiv-2208.05696».integrable_dark_amp_deriv_integrand`,
  `Papers.«arxiv-2208.05696».integral_dark_amp_deriv_integrand_eq_zero`,
  `Papers.«arxiv-2208.05696».integrable_dark_width_deriv_integrand`,
  `Papers.«arxiv-2208.05696».integral_dark_width_deriv_integrand_eq_zero`: Integrability and
  vanishing of the odd dark-component integrals multiplying $f'(t)$ and $w'(t)$.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, Eq.
`\label{int}`) and `Supplementalmeterial.tex` (Sec. 1).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_05696

/-! ### 1. Elementary Bounds, Derivatives, and Symmetry Helpers -/

private theorem hasDerivAt_comp_fn {g f : ℝ → ℝ} {x g' f' : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ g (f y)) (g' * f') x :=
  hg.comp x hf

private theorem sech_nonneg (x : ℝ) : 0 ≤ Real.sech x :=
  (Real.sech_pos x).le

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [abs_le]
  have h1 : Real.tanh x ^ 2 ≤ 1 := by
    nlinarith [sech_sq_add_tanh_sq x, sq_nonneg (Real.sech x)]
  constructor <;> nlinarith

private theorem abs_mul_sech_le_two (x : ℝ) : |x| * Real.sech x ≤ 2 := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  rw [Real.sech_def, ← div_eq_mul_inv, div_le_iff₀ hcosh_pos]
  have habs_le : |x| ≤ Real.exp |x| := by
    have h1 := Real.add_one_le_exp |x|
    linarith
  have hexp_le : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have hpos := Real.exp_pos (-x)
      linarith
    · rw [abs_of_nonpos hx]
      have hpos := Real.exp_pos x
      linarith
  linarith

private theorem tendsto_affine_atTop {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ w * (x - b)) atTop atTop :=
  (tendsto_atTop_add_const_right atTop (-b) tendsto_id).const_mul_atTop hw

private theorem tendsto_affine_atBot {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ w * (x - b)) atBot atBot :=
  (tendsto_atBot_add_const_right atBot (-b) tendsto_id).const_mul_atBot hw

private theorem integral_affine_antideriv (c w b : ℝ) {G g' f : ℝ → ℝ} {bot top : ℝ}
    (hw : 0 < w) (hG : ∀ u : ℝ, HasDerivAt G (g' u) u)
    (heq : ∀ x : ℝ, c * (g' (w * (x - b)) * w) = f x) (hint : Integrable f)
    (hbot : Tendsto G atBot (𝓝 bot)) (htop : Tendsto G atTop (𝓝 top)) :
    (∫ x : ℝ, f x) = c * top - c * bot := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ c * G (w * (y - b))) (f x) x := by
    intro x
    have harg : HasDerivAt (fun y ↦ w * (y - b)) w x := by
      simpa using ((hasDerivAt_id x).sub_const b).const_mul w
    convert ((hG (w * (x - b))).comp x harg).const_mul c using 1
    · ext y
      dsimp [Function.comp_def]
    · exact (heq x).symm
  exact integral_of_hasDerivAt_of_tendsto hderiv hint
    ((hbot.comp (tendsto_affine_atBot hw b)).const_mul c)
    ((htop.comp (tendsto_affine_atTop hw b)).const_mul c)

private theorem integral_eq_zero_of_odd_shift (g : ℝ → ℝ) (b : ℝ)
    (hg : ∀ u : ℝ, g (-u) = -g u) :
    (∫ x : ℝ, g (x - b)) = 0 := by
  have hshift : (∫ x : ℝ, g (x - b)) = ∫ u : ℝ, g u :=
    (measurePreserving_sub_right (volume : Measure ℝ) b).integral_comp'
      (f := MeasurableEquiv.subRight b) g
  have hneg : (∫ u : ℝ, g (-u)) = ∫ u : ℝ, g u :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp'
      (f := MeasurableEquiv.neg ℝ) g
  have hodd : (∫ u : ℝ, g (-u)) = -(∫ u : ℝ, g u) := by
    simp_rw [hg]
    exact integral_neg g
  linarith

private theorem integrable_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x)
    (hIoi : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hneg : IntegrableOn (fun x : ℝ ↦ f (-x)) (Iio 0) := by
    have hIio_eq : Iio (0 : ℝ) = (MeasurableEquiv.neg ℝ) ⁻¹' Ioi 0 := by
      ext x
      simp
    rw [hIio_eq]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
  have hIic : IntegrableOn f (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    simpa [heven] using hneg
  simpa [Set.Iic_union_Ioi] using hIic.union hIoi

/-! ### 2. Base `sech` and `sech^2` Integrability -/

private theorem integrable_sech_unit : Integrable Real.sech := by
  have hexp_Ioi : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-x)) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun y ↦ -2 * Real.exp (-y)) (l := 0)
      (fun x _ ↦ ?_) (fun x _ ↦ by positivity) ?_
    · have h1 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-2 : ℝ)
      convert h1 using 1
      · ext y; dsimp
      · ring
    · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (-2 : ℝ)
  refine integrable_of_even_Ioi Real.sech_neg ?_
  refine hexp_Ioi.mono' Real.continuous_sech.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sech_nonneg x), Real.sech_def]
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  rw [inv_le_comm₀ hcosh_pos (by positivity), Real.cosh_eq]
  have hinv_le : (2 * Real.exp (-x))⁻¹ ≤ Real.exp x / 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_eq_mul_inv, ← Real.exp_neg]
  have hexp_nn : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  linarith

private theorem integrable_sech {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sech (w * (x - b))) :=
  (integrable_sech_unit.comp_mul_left' hw.ne').comp_sub_right b

private theorem integrable_sech_sq_unit : Integrable (fun x : ℝ ↦ Real.sech x ^ 2) := by
  refine integrable_of_even_Ioi (fun x ↦ by simp [Real.sech_neg]) ?_
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_tanh_sech_sq x)
    (fun x _ ↦ sq_nonneg (Real.sech x))
    Real.tendsto_tanh_atTop

/-! ### 3. Standard Hyperbolic Integrals (`sech^2`, `sech^4`, `sech^2 tanh^2`, Weighted) -/

/-- Integrability of `x ↦ Real.sech (w * (x - b)) ^ 2` on `ℝ` for `w > 0`. -/
theorem integrable_sech_sq {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sech (w * (x - b)) ^ 2) :=
  (integrable_sech_sq_unit.comp_mul_left' hw.ne').comp_sub_right b

/-- Exact improper integral `∫_{-∞}^{+∞} sech^2(w (x - b)) dx = 2 / w` for `w > 0`. -/
theorem integral_sech_sq {w : ℝ} (hw : 0 < w) (b : ℝ) :
    (∫ x : ℝ, Real.sech (w * (x - b)) ^ 2) = 2 / w := by
  rw [integral_affine_antideriv (1 / w) w b hw hasDerivAt_tanh_sech_sq
    (fun x ↦ by field_simp [hw.ne']) (integrable_sech_sq hw b)
    Real.tendsto_tanh_atBot Real.tendsto_tanh_atTop]
  ring

private theorem hasDerivAt_sech_pow_four_antideriv (x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh y - (1 / 3) * Real.tanh y ^ 3) (Real.sech x ^ 4) x := by
  have h1 := hasDerivAt_tanh_sech_sq x
  have h3 : HasDerivAt (fun y ↦ (1 / 3) * Real.tanh y ^ 3)
      (Real.tanh x ^ 2 * Real.sech x ^ 2) x := by
    convert ((hasDerivAt_tanh_sech_sq x).pow 3).const_mul (1 / 3 : ℝ) using 1
    norm_num
    ring
  convert h1.sub h3 using 1
  have hrel := Real.one_sub_tanh_sq_eq_sech_sq x
  calc Real.sech x ^ 4
      = Real.sech x ^ 2 * (1 - Real.tanh x ^ 2) := by rw [hrel]; ring
    _ = Real.sech x ^ 2 - Real.tanh x ^ 2 * Real.sech x ^ 2 := by ring

/-- Integrability of `x ↦ Real.sech (w * (x - b)) ^ 4` on `ℝ` for `w > 0`. -/
theorem integrable_sech_pow_four {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sech (w * (x - b)) ^ 4) := by
  refine (integrable_sech_sq hw b).mono' ?_ ?_
  · exact (Continuous.pow
      (Real.continuous_sech.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      4).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_nonneg _) 4)]
    have hs := sech_nonneg (w * (x - b))
    have hle := Real.sech_le_one (w * (x - b))
    have hs2 : Real.sech (w * (x - b)) ^ 2 ≤ 1 := by nlinarith
    calc Real.sech (w * (x - b)) ^ 4
        = Real.sech (w * (x - b)) ^ 2 * Real.sech (w * (x - b)) ^ 2 := by ring
      _ ≤ 1 * Real.sech (w * (x - b)) ^ 2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
      _ = Real.sech (w * (x - b)) ^ 2 := one_mul _

/-- Exact improper integral `∫_{-∞}^{+∞} sech^4(w (x - b)) dx = 4 / (3 w)` for `w > 0`. -/
theorem integral_sech_pow_four {w : ℝ} (hw : 0 < w) (b : ℝ) :
    (∫ x : ℝ, Real.sech (w * (x - b)) ^ 4) = 4 / (3 * w) := by
  have hbot : Tendsto (fun u : ℝ ↦ Real.tanh u - (1 / 3) * Real.tanh u ^ 3)
      atBot (𝓝 (-(2 / 3))) := by
    have ht := Real.tendsto_tanh_atBot
    convert ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ)) using 2
    norm_num
  have htop : Tendsto (fun u : ℝ ↦ Real.tanh u - (1 / 3) * Real.tanh u ^ 3)
      atTop (𝓝 (2 / 3)) := by
    have ht := Real.tendsto_tanh_atTop
    convert ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ)) using 2
    norm_num
  rw [integral_affine_antideriv (1 / w) w b hw hasDerivAt_sech_pow_four_antideriv
    (fun x ↦ by field_simp [hw.ne']) (integrable_sech_pow_four hw b) hbot htop]
  field_simp [hw.ne']
  ring

private theorem sech_sq_mul_tanh_sq_eq (u : ℝ) :
    Real.sech u ^ 2 * Real.tanh u ^ 2 = Real.sech u ^ 2 - Real.sech u ^ 4 := by
  have hrel := sech_sq_add_tanh_sq u
  calc Real.sech u ^ 2 * Real.tanh u ^ 2
      = Real.sech u ^ 2 * (1 - Real.sech u ^ 2) := by rw [← hrel]; ring
    _ = Real.sech u ^ 2 - Real.sech u ^ 4 := by ring

/-- Integrability of `x ↦ Real.sech (w * (x - b)) ^ 2 * Real.tanh (w * (x - b)) ^ 2` on `ℝ`. -/
theorem integrable_sech_sq_mul_tanh_sq {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sech (w * (x - b)) ^ 2 * Real.tanh (w * (x - b)) ^ 2) := by
  simp_rw [sech_sq_mul_tanh_sq_eq]
  exact (integrable_sech_sq hw b).sub (integrable_sech_pow_four hw b)

/-- Exact improper integral `∫_{-∞}^{+∞} sech^2(w (x - b)) tanh^2(w (x - b)) dx = 2 / (3 w)`. -/
theorem integral_sech_sq_mul_tanh_sq {w : ℝ} (hw : 0 < w) (b : ℝ) :
    (∫ x : ℝ, Real.sech (w * (x - b)) ^ 2 * Real.tanh (w * (x - b)) ^ 2) = 2 / (3 * w) := by
  simp_rw [sech_sq_mul_tanh_sq_eq]
  rw [integral_sub (integrable_sech_sq hw b) (integrable_sech_pow_four hw b),
    integral_sech_sq hw b, integral_sech_pow_four hw b]
  field_simp [hw.ne']
  ring

private theorem hasDerivAt_weighted_sech_pow_four_tanh (x : ℝ) :
    HasDerivAt
      (fun y ↦ -(1 / 4) * y * Real.sech y ^ 4 +
        (1 / 4) * (Real.tanh y - (1 / 3) * Real.tanh y ^ 3))
      (x * Real.sech x ^ 4 * Real.tanh x) x := by
  have h1 : HasDerivAt (fun y ↦ -(1 / 4) * y) (-(1 / 4)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(1 / 4 : ℝ))
  have h2 : HasDerivAt (fun y ↦ Real.sech y ^ 4)
      (-4 * Real.sech x ^ 4 * Real.tanh x) x := by
    convert (Real.hasDerivAt_sech x).pow 4 using 1
    norm_num
    ring
  have hprod := h1.mul h2
  have h3 := (hasDerivAt_sech_pow_four_antideriv x).const_mul (1 / 4 : ℝ)
  convert hprod.add h3 using 1
  ring

private theorem norm_mul_sech_pow_four_le (x : ℝ) :
    ‖x * Real.sech x ^ 4‖ ≤ 2 * Real.sech x ^ 3 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sech_nonneg x) 4)]
  calc |x| * Real.sech x ^ 4
      = (|x| * Real.sech x) * Real.sech x ^ 3 := by ring
    _ ≤ 2 * Real.sech x ^ 3 :=
        mul_le_mul_of_nonneg_right (abs_mul_sech_le_two x) (pow_nonneg (sech_nonneg x) 3)

private theorem tendsto_mul_sech_pow_four_atTop :
    Tendsto (fun x : ℝ ↦ x * Real.sech x ^ 4) atTop (𝓝 0) :=
  squeeze_zero_norm' (Filter.Eventually.of_forall norm_mul_sech_pow_four_le)
    (by simpa using (Real.tendsto_sech_atTop.pow 3).const_mul (2 : ℝ))

private theorem tendsto_mul_sech_pow_four_atBot :
    Tendsto (fun x : ℝ ↦ x * Real.sech x ^ 4) atBot (𝓝 0) :=
  squeeze_zero_norm' (Filter.Eventually.of_forall norm_mul_sech_pow_four_le)
    (by simpa using (Real.tendsto_sech_atBot.pow 3).const_mul (2 : ℝ))

/-- Integrability of `x ↦ (x - b) * Real.sech (w * (x - b)) ^ 4 * Real.tanh (w * (x - b))`. -/
theorem integrable_sub_mul_sech_pow_four_mul_tanh {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ (x - b) * Real.sech (w * (x - b)) ^ 4 * Real.tanh (w * (x - b))) := by
  refine ((integrable_sech_sq hw b).const_mul (2 / w)).mono' ?_ ?_
  · have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact (((continuous_id.sub continuous_const).mul
      ((Real.continuous_sech.comp hlin).pow 4)).mul
      (Real.continuous_tanh.comp hlin)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sech_nonneg _) 4)]
    set u := w * (x - b)
    have hxw : |x - b| = |u| / w := by
      rw [show u = w * (x - b) by rfl, abs_mul, abs_of_pos hw]
      field_simp [hw.ne']
    have h1 : |u| * Real.sech u ≤ 2 := abs_mul_sech_le_two u
    have h2 : Real.sech u ≤ 1 := Real.sech_le_one u
    have h3 : |Real.tanh u| ≤ 1 := abs_tanh_le_one u
    have h4 : 0 ≤ Real.sech u := sech_nonneg u
    calc |x - b| * Real.sech u ^ 4 * |Real.tanh u|
        = ((|u| * Real.sech u) * Real.sech u * |Real.tanh u| / w) * Real.sech u ^ 2 := by
            rw [hxw]; ring
      _ ≤ (2 * 1 * 1 / w) * Real.sech u ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine div_le_div_of_nonneg_right ?_ hw.le
            exact mul_le_mul (mul_le_mul h1 h2 h4 (by norm_num)) h3 (abs_nonneg _) (by norm_num)
      _ = (2 / w) * Real.sech u ^ 2 := by ring

/-- Exact improper integral
`∫_{-∞}^{+∞} (x - b) sech^4(w (x - b)) tanh(w (x - b)) dx = 1 / (3 w^2)`. -/
theorem integral_sub_mul_sech_pow_four_mul_tanh {w : ℝ} (hw : 0 < w) (b : ℝ) :
    (∫ x : ℝ, (x - b) * Real.sech (w * (x - b)) ^ 4 * Real.tanh (w * (x - b))) =
      1 / (3 * w ^ 2) := by
  have hbot : Tendsto (fun u : ℝ ↦ -(1 / 4) * u * Real.sech u ^ 4 +
      (1 / 4) * (Real.tanh u - (1 / 3) * Real.tanh u ^ 3)) atBot (𝓝 (-(1 / 6))) := by
    have h1 : Tendsto (fun u : ℝ ↦ -(1 / 4) * u * Real.sech u ^ 4) atBot (𝓝 0) := by
      simpa [mul_assoc] using tendsto_mul_sech_pow_four_atBot.const_mul (-(1 / 4 : ℝ))
    have ht := Real.tendsto_tanh_atBot
    have h2 : Tendsto (fun u : ℝ ↦ (1 / 4) * (Real.tanh u - (1 / 3) * Real.tanh u ^ 3))
        atBot (𝓝 (-(1 / 6))) := by
      convert (ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / 4 : ℝ) using 2
      norm_num
    convert h1.add h2 using 2
    norm_num
  have htop : Tendsto (fun u : ℝ ↦ -(1 / 4) * u * Real.sech u ^ 4 +
      (1 / 4) * (Real.tanh u - (1 / 3) * Real.tanh u ^ 3)) atTop (𝓝 (1 / 6)) := by
    have h1 : Tendsto (fun u : ℝ ↦ -(1 / 4) * u * Real.sech u ^ 4) atTop (𝓝 0) := by
      simpa [mul_assoc] using tendsto_mul_sech_pow_four_atTop.const_mul (-(1 / 4 : ℝ))
    have ht := Real.tendsto_tanh_atTop
    have h2 : Tendsto (fun u : ℝ ↦ (1 / 4) * (Real.tanh u - (1 / 3) * Real.tanh u ^ 3))
        atTop (𝓝 (1 / 6)) := by
      convert (ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / 4 : ℝ) using 2
      norm_num
    convert h1.add h2 using 2
    norm_num
  rw [integral_affine_antideriv (1 / w ^ 2) w b hw hasDerivAt_weighted_sech_pow_four_tanh
    (fun x ↦ by field_simp [hw.ne'])
    (integrable_sub_mul_sech_pow_four_mul_tanh hw b) hbot htop]
  field_simp [hw.ne']
  ring

/-- Integrability of `x ↦ (x - b) * Real.sech (w * (x - b)) ^ 2` on `ℝ` for `w > 0`. -/
theorem integrable_sub_mul_sech_sq {w : ℝ} (hw : 0 < w) (b : ℝ) :
    Integrable (fun x : ℝ ↦ (x - b) * Real.sech (w * (x - b)) ^ 2) := by
  refine ((integrable_sech hw b).const_mul (2 / w)).mono' ?_ ?_
  · have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact ((continuous_id.sub continuous_const).mul
      ((Real.continuous_sech.comp hlin).pow 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.sech _))]
    set u := w * (x - b)
    have hxw : |x - b| = |u| / w := by
      rw [show u = w * (x - b) by rfl, abs_mul, abs_of_pos hw]
      field_simp [hw.ne']
    calc |x - b| * Real.sech u ^ 2
        = ((|u| * Real.sech u) / w) * Real.sech u := by rw [hxw]; ring
      _ ≤ (2 / w) * Real.sech u := by
            refine mul_le_mul_of_nonneg_right ?_ (sech_nonneg _)
            exact div_le_div_of_nonneg_right (abs_mul_sech_le_two u) hw.le

/-- Odd symmetry vanishing `∫_{-∞}^{+∞} (x - b) sech^2(w (x - b)) dx = 0` for `w > 0`. -/
theorem integral_sub_mul_sech_sq_eq_zero {w : ℝ} (hw : 0 < w) (b : ℝ) :
    (∫ x : ℝ, (x - b) * Real.sech (w * (x - b)) ^ 2) = 0 := by
  have hint := integrable_sub_mul_sech_sq hw b
  have hadd := integral_add hint hint
  have hodd : (∫ x : ℝ, (x - b) * Real.sech (w * (x - b)) ^ 2 +
      (x - b) * Real.sech (w * (x - b)) ^ 2) = 0 :=
    integral_eq_zero_of_odd_shift
      (fun u : ℝ ↦ u * Real.sech (w * u) ^ 2 + u * Real.sech (w * u) ^ 2) b
      (fun u ↦ by simp [mul_neg, Real.sech_neg])
  linarith

/-- Integrability of mixed-width products `sech^2(w₁ (x - b)) * sech^2(w₂ (x - b))`
for `w₁ > 0`. -/
theorem integrable_sech_sq_mul_sech_sq (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sech (w₁ * (x - b)) ^ 2 * Real.sech (w₂ * (x - b)) ^ 2) := by
  refine (integrable_sech_sq hw₁ b).mono' ?_ ?_
  · have hlin₁ : Continuous (fun x : ℝ ↦ w₁ * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hlin₂ : Continuous (fun x : ℝ ↦ w₂ * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact (((Real.continuous_sech.comp hlin₁).pow 2).mul
      ((Real.continuous_sech.comp hlin₂).pow 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hs := sech_nonneg (w₂ * (x - b))
    have hle := Real.sech_le_one (w₂ * (x - b))
    have hs2 : Real.sech (w₂ * (x - b)) ^ 2 ≤ 1 := by nlinarith
    calc Real.sech (w₁ * (x - b)) ^ 2 * Real.sech (w₂ * (x - b)) ^ 2
        ≤ Real.sech (w₁ * (x - b)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      _ = Real.sech (w₁ * (x - b)) ^ 2 := mul_one _

/-- Translation invariance of the mixed-width `sech^2 * sech^2` integral over `ℝ`. -/
theorem integral_sech_sq_mul_sech_sq_shift_zero (w₁ w₂ b : ℝ) :
    (∫ x : ℝ, Real.sech (w₁ * (x - b)) ^ 2 * Real.sech (w₂ * (x - b)) ^ 2) =
      ∫ u : ℝ, Real.sech (w₁ * u) ^ 2 * Real.sech (w₂ * u) ^ 2 := by
  simpa [sub_eq_add_neg] using
    MeasureTheory.integral_add_right_eq_self
      (fun u : ℝ ↦ Real.sech (w₁ * u) ^ 2 * Real.sech (w₂ * u) ^ 2) (-b)

/-! ### 4. Dark-Soliton Phase-Density Integral and Odd Derivative Vanishings -/

private theorem sub_mul_sech_sq_ge (a f u : ℝ) :
    a ^ 2 - f ^ 2 ≤ a ^ 2 - f ^ 2 * Real.sech u ^ 2 := by
  have hs0 : 0 ≤ Real.sech u := sech_nonneg u
  have hs1 : Real.sech u ≤ 1 := Real.sech_le_one u
  have hsq : Real.sech u ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg f]

private theorem sub_mul_sech_sq_pos {a f : ℝ} (hfa : f ^ 2 < a ^ 2) (u : ℝ) :
    0 < a ^ 2 - f ^ 2 * Real.sech u ^ 2 := by
  linarith [sub_mul_sech_sq_ge a f u]

private theorem aestronglyMeasurable_div_dark_den {num : ℝ → ℝ} (hnum : Continuous num)
    {a f w : ℝ} (hfa : f ^ 2 < a ^ 2) (b : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ num x / (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) := by
  have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hden : Continuous (fun x : ℝ ↦ a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2) :=
    continuous_const.sub (continuous_const.mul ((Real.continuous_sech.comp hlin).pow 2))
  exact (hnum.div hden fun x ↦ (sub_mul_sech_sq_pos hfa _).ne').aestronglyMeasurable

/-- Integrability of the dark-soliton phase-density integrand in Eq. (`\label{int}`). -/
theorem integrable_dark_time_integrand (a f w b : ℝ) (hfa : f ^ 2 < a ^ 2) (hw : 0 < w) :
    Integrable (fun x : ℝ ↦
      f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * w * Real.sech (w * (x - b)) ^ 4 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) := by
  have hdiff_pos : 0 < a ^ 2 - f ^ 2 := by linarith
  set C := |f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * w| / (a ^ 2 - f ^ 2)
  refine ((integrable_sech_pow_four hw b).const_mul C).mono' ?_ ?_
  · have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact aestronglyMeasurable_div_dark_den
      (continuous_const.mul ((Real.continuous_sech.comp hlin).pow 4)) hfa b
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    set u := w * (x - b)
    have hden_ge : a ^ 2 - f ^ 2 ≤ a ^ 2 - f ^ 2 * Real.sech u ^ 2 := sub_mul_sech_sq_ge a f u
    have hden_pos : 0 < a ^ 2 - f ^ 2 * Real.sech u ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_mul,
      abs_of_nonneg (pow_nonneg (sech_nonneg u) 4)]
    calc |f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * w| * Real.sech u ^ 4 /
          (a ^ 2 - f ^ 2 * Real.sech u ^ 2)
        ≤ |f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * w| * Real.sech u ^ 4 / (a ^ 2 - f ^ 2) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (abs_nonneg _) (pow_nonneg (sech_nonneg u) 4)) hdiff_pos hden_ge
      _ = C * Real.sech u ^ 4 := by dsimp [C]; ring

private theorem hasDerivAt_dark_time_antideriv {a f : ℝ} (hfa : f ^ 2 < a ^ 2) (u : ℝ) :
    HasDerivAt
      (fun z ↦ -f * Real.sqrt (a ^ 2 - f ^ 2) * Real.tanh z +
        a ^ 2 * Real.arctan ((f / Real.sqrt (a ^ 2 - f ^ 2)) * Real.tanh z))
      (f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * Real.sech u ^ 4 /
        (a ^ 2 - f ^ 2 * Real.sech u ^ 2)) u := by
  set s := Real.sqrt (a ^ 2 - f ^ 2)
  have hdiff_pos : 0 < a ^ 2 - f ^ 2 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = a ^ 2 - f ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hden_ne : a ^ 2 - f ^ 2 * Real.sech u ^ 2 ≠ 0 := (sub_mul_sech_sq_pos hfa u).ne'
  have h1 : HasDerivAt (fun z ↦ -f * s * Real.tanh z) (-f * s * Real.sech u ^ 2) u := by
    simpa [mul_assoc] using (hasDerivAt_tanh_sech_sq u).const_mul (-f * s)
  have harg : HasDerivAt (fun z ↦ (f / s) * Real.tanh z) ((f / s) * Real.sech u ^ 2) u :=
    (hasDerivAt_tanh_sech_sq u).const_mul (f / s)
  have hatan : HasDerivAt (fun z ↦ a ^ 2 * Real.arctan ((f / s) * Real.tanh z))
      (a ^ 2 * ((1 / (1 + ((f / s) * Real.tanh u) ^ 2)) * ((f / s) * Real.sech u ^ 2))) u :=
    ((Real.hasDerivAt_arctan ((f / s) * Real.tanh u)).comp u harg).const_mul (a ^ 2)
  convert h1.add hatan using 1
  have hquad : 1 + ((f / s) * Real.tanh u) ^ 2 =
      (a ^ 2 - f ^ 2 * Real.sech u ^ 2) / s ^ 2 := by
    have hrel := sech_sq_add_tanh_sq u
    have ht2 : Real.tanh u ^ 2 = 1 - Real.sech u ^ 2 := by linarith
    field_simp [hs_ne]
    rw [hs_sq, ht2]
    ring
  rw [hquad, one_div, inv_div]
  field_simp [hs_ne, hden_ne]
  ring

private theorem arctan_div_sqrt_eq_arcsin {a f : ℝ} (ha : 0 < a) (hfa : f ^ 2 < a ^ 2) :
    Real.arctan (f / Real.sqrt (a ^ 2 - f ^ 2)) = Real.arcsin (f / a) := by
  set s := Real.sqrt (a ^ 2 - f ^ 2)
  have hdiff_pos : 0 < a ^ 2 - f ^ 2 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hdiv_sq : (f / a) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos ha)]
    exact hfa
  have hdiv_lt_one : f / a < 1 := by nlinarith
  have hneg_one_lt_div : -1 < f / a := by nlinarith
  have hlt1 : -(Real.pi / 2) < Real.arcsin (f / a) :=
    Real.neg_pi_div_two_lt_arcsin.mpr hneg_one_lt_div
  have hlt2 : Real.arcsin (f / a) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hdiv_lt_one
  have htan : Real.tan (Real.arcsin (f / a)) = f / s := by
    rw [Real.tan_arcsin]
    have h1sub : 1 - (f / a) ^ 2 = (a ^ 2 - f ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    have hsqrt : Real.sqrt (1 - (f / a) ^ 2) = s / a := by
      rw [h1sub, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq ha.le]
    rw [hsqrt]
    field_simp [ha.ne', hs_pos.ne']
  rw [← htan, Real.arctan_tan hlt1 hlt2]

/-- Exact closed-form evaluation of the dark-soliton phase-density integral in Eq. (`\label{int}`):
`∫_{-∞}^{+∞} f^3 √(a^2 - f^2) w sech^4(w(x-b)) / (a^2 - f^2 sech^2(w(x-b))) dx
  = -2 f √(a^2 - f^2) + 2 a^2 arcsin(f / a)`. -/
theorem integral_dark_time_integrand (a f w b : ℝ) (ha : 0 < a) (hfa : f ^ 2 < a ^ 2)
    (hw : 0 < w) :
    (∫ x : ℝ,
      f ^ 3 * Real.sqrt (a ^ 2 - f ^ 2) * w * Real.sech (w * (x - b)) ^ 4 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) =
      -2 * f * Real.sqrt (a ^ 2 - f ^ 2) + 2 * a ^ 2 * Real.arcsin (f / a) := by
  set s := Real.sqrt (a ^ 2 - f ^ 2)
  set G : ℝ → ℝ := fun u ↦ -f * s * Real.tanh u + a ^ 2 * Real.arctan ((f / s) * Real.tanh u)
  have hG_bot : Tendsto G atBot (𝓝 (f * s - a ^ 2 * Real.arctan (f / s))) := by
    have ht := Real.tendsto_tanh_atBot
    have h1 : Tendsto (fun u : ℝ ↦ -f * s * Real.tanh u) atBot (𝓝 (f * s)) := by
      convert ht.const_mul (-f * s) using 2
      ring
    have harg_lim : Tendsto (fun u : ℝ ↦ (f / s) * Real.tanh u) atBot (𝓝 (-(f / s))) := by
      convert ht.const_mul (f / s) using 2
      ring
    have hatan_lim : Tendsto (fun u : ℝ ↦ Real.arctan ((f / s) * Real.tanh u))
        atBot (𝓝 (Real.arctan (-(f / s)))) :=
      (Real.continuous_arctan.tendsto (-(f / s))).comp harg_lim
    have h2 : Tendsto (fun u : ℝ ↦ a ^ 2 * Real.arctan ((f / s) * Real.tanh u))
        atBot (𝓝 (-(a ^ 2 * Real.arctan (f / s)))) := by
      rw [show -(a ^ 2 * Real.arctan (f / s)) = a ^ 2 * Real.arctan (-(f / s)) by
        rw [Real.arctan_neg]; ring]
      exact hatan_lim.const_mul (a ^ 2)
    rw [sub_eq_add_neg]
    exact h1.add h2
  have hG_top : Tendsto G atTop (𝓝 (-f * s + a ^ 2 * Real.arctan (f / s))) := by
    have ht := Real.tendsto_tanh_atTop
    have h1 : Tendsto (fun u : ℝ ↦ -f * s * Real.tanh u) atTop (𝓝 (-f * s)) := by
      convert ht.const_mul (-f * s) using 2
      ring
    have h2 : Tendsto (fun u : ℝ ↦ a ^ 2 * Real.arctan ((f / s) * Real.tanh u))
        atTop (𝓝 (a ^ 2 * Real.arctan (f / s))) := by
      have harg_lim : Tendsto (fun u : ℝ ↦ (f / s) * Real.tanh u) atTop (𝓝 (f / s)) := by
        simpa using ht.const_mul (f / s)
      exact ((Real.continuous_arctan.tendsto (f / s)).comp harg_lim).const_mul (a ^ 2)
    exact h1.add h2
  rw [integral_affine_antideriv 1 w b hw (hasDerivAt_dark_time_antideriv hfa)
    (fun x ↦ by ring) (integrable_dark_time_integrand a f w b hfa hw) hG_bot hG_top,
    arctan_div_sqrt_eq_arcsin ha hfa]
  ring

/-- Integrability of the odd dark-component integrand multiplying `f'(t)`. -/
theorem integrable_dark_amp_deriv_integrand (a f w b : ℝ) (hfa : f ^ 2 < a ^ 2)
    (hw : 0 < w) :
    Integrable (fun x : ℝ ↦
      Real.tanh (w * (x - b)) * Real.sech (w * (x - b)) ^ 2 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) := by
  have hdiff_pos : 0 < a ^ 2 - f ^ 2 := by linarith
  refine ((integrable_sech_sq hw b).const_mul (a ^ 2 - f ^ 2)⁻¹).mono' ?_ ?_
  · have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact aestronglyMeasurable_div_dark_den
      ((Real.continuous_tanh.comp hlin).mul ((Real.continuous_sech.comp hlin).pow 2)) hfa b
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    set u := w * (x - b)
    have hden_ge : a ^ 2 - f ^ 2 ≤ a ^ 2 - f ^ 2 * Real.sech u ^ 2 := sub_mul_sech_sq_ge a f u
    have hden_pos : 0 < a ^ 2 - f ^ 2 * Real.sech u ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_mul,
      abs_of_nonneg (sq_nonneg (Real.sech _)), inv_mul_eq_div]
    calc |Real.tanh u| * Real.sech u ^ 2 / (a ^ 2 - f ^ 2 * Real.sech u ^ 2)
        ≤ 1 * Real.sech u ^ 2 / (a ^ 2 - f ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (abs_tanh_le_one u) (sq_nonneg _)) hdiff_pos hden_ge
      _ = Real.sech u ^ 2 / (a ^ 2 - f ^ 2) := by ring

/-- Odd symmetry vanishing of the dark-component integrand multiplying `f'(t)`. -/
theorem integral_dark_amp_deriv_integrand_eq_zero (a f w b : ℝ) (hfa : f ^ 2 < a ^ 2)
    (hw : 0 < w) :
    (∫ x : ℝ,
      Real.tanh (w * (x - b)) * Real.sech (w * (x - b)) ^ 2 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) = 0 := by
  have hint := integrable_dark_amp_deriv_integrand a f w b hfa hw
  have hadd := integral_add hint hint
  let g : ℝ → ℝ := fun u ↦
    Real.tanh (w * u) * Real.sech (w * u) ^ 2 / (a ^ 2 - f ^ 2 * Real.sech (w * u) ^ 2)
  have hodd : (∫ x : ℝ, g (x - b) + g (x - b)) = 0 :=
    integral_eq_zero_of_odd_shift (fun u ↦ g u + g u) b
      (fun u ↦ by simp [g, mul_neg, Real.tanh_neg, Real.sech_neg, neg_div])
  change (∫ x : ℝ, g (x - b)) = 0
  linarith

/-- Integrability of the odd dark-component integrand multiplying `w'(t)`. -/
theorem integrable_dark_width_deriv_integrand (a f w b : ℝ) (hfa : f ^ 2 < a ^ 2)
    (hw : 0 < w) :
    Integrable (fun x : ℝ ↦
      (x - b) * Real.sech (w * (x - b)) ^ 4 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) := by
  have hdiff_pos : 0 < a ^ 2 - f ^ 2 := by linarith
  set C := (2 / w) / (a ^ 2 - f ^ 2)
  refine ((integrable_sech_sq hw b).const_mul C).mono' ?_ ?_
  · have hlin : Continuous (fun x : ℝ ↦ w * (x - b)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact aestronglyMeasurable_div_dark_den
      ((continuous_id.sub continuous_const).mul ((Real.continuous_sech.comp hlin).pow 4)) hfa b
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    set u := w * (x - b)
    have hden_ge : a ^ 2 - f ^ 2 ≤ a ^ 2 - f ^ 2 * Real.sech u ^ 2 := sub_mul_sech_sq_ge a f u
    have hden_pos : 0 < a ^ 2 - f ^ 2 * Real.sech u ^ 2 := by linarith
    have hxw : |x - b| = |u| / w := by
      rw [show u = w * (x - b) by rfl, abs_mul, abs_of_pos hw]
      field_simp [hw.ne']
    have hnum_le : |x - b| * Real.sech u ^ 4 ≤ (2 / w) * Real.sech u ^ 2 := by
      have h1 : |u| * Real.sech u ≤ 2 := abs_mul_sech_le_two u
      have h2 : Real.sech u ≤ 1 := Real.sech_le_one u
      have h4 : 0 ≤ Real.sech u := sech_nonneg u
      calc |x - b| * Real.sech u ^ 4
          = ((|u| * Real.sech u) * Real.sech u / w) * Real.sech u ^ 2 := by rw [hxw]; ring
        _ ≤ (2 * 1 / w) * Real.sech u ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 h4 (by norm_num)) hw.le
        _ = (2 / w) * Real.sech u ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_mul,
      abs_of_nonneg (pow_nonneg (sech_nonneg u) 4)]
    calc |x - b| * Real.sech u ^ 4 / (a ^ 2 - f ^ 2 * Real.sech u ^ 2)
        ≤ ((2 / w) * Real.sech u ^ 2) / (a ^ 2 - f ^ 2) :=
            div_le_div₀ (by positivity) hnum_le hdiff_pos hden_ge
      _ = C * Real.sech u ^ 2 := by dsimp [C]; ring

/-- Odd symmetry vanishing of the dark-component integrand multiplying `w'(t)`. -/
theorem integral_dark_width_deriv_integrand_eq_zero (a f w b : ℝ) (hfa : f ^ 2 < a ^ 2)
    (hw : 0 < w) :
    (∫ x : ℝ,
      (x - b) * Real.sech (w * (x - b)) ^ 4 /
        (a ^ 2 - f ^ 2 * Real.sech (w * (x - b)) ^ 2)) = 0 := by
  have hint := integrable_dark_width_deriv_integrand a f w b hfa hw
  have hadd := integral_add hint hint
  let g : ℝ → ℝ := fun u ↦
    u * Real.sech (w * u) ^ 4 / (a ^ 2 - f ^ 2 * Real.sech (w * u) ^ 2)
  have hodd : (∫ x : ℝ, g (x - b) + g (x - b)) = 0 :=
    integral_eq_zero_of_odd_shift (fun u ↦ g u + g u) b
      (fun u ↦ by simp [g, mul_neg, Real.sech_neg, neg_div])
  change (∫ x : ℝ, g (x - b)) = 0
  linarith

end Papers.arxiv_2208_05696

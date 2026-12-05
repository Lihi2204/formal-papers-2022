module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.HessianInvariants
public import Papers.arxiv_2210_17413.StationaryPhase
public import TauCeti.Analysis.Calculus.Hadamard

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Quadratic Oscillatory Phase Factors and Hadamard Division

Establishes the 1D quadratic stationary phase factor `quadPhaseFactor1D`, Gaussian oscillatory
approximation bounds, and smooth Hadamard division integration-by-parts estimates used in
`Papers.arxiv_2210_17413.RegularStationaryPhase`.

## Main declarations

- `realSignInt`, `quadPhaseFactor1D`: integer sign $\mathrm{sgn}(c)$ and 1D quadratic
  phase factor $\left(\frac{2\pi}{s |c|}\right)^{1/2} e^{i\frac{\pi}{4}\mathrm{sgn}(c)}$.
- `norm_gaussian_quad_sub_quadPhaseFactor1D_le`: $O(s^{-3/2})$ Gaussian quadratic oscillatory
  approximation bound.
- `hadamardDiv1D`, `mul_hadamardDiv1D`, `contDiff_hadamardDiv1D`: 1D smooth Hadamard division
  $H(y) = \int_0^1 R'(ty)\,dt$ satisfying $y H(y) = R(y)$.
- `ibp_quad1D_schwartz_hadamard`, `hadamardDiv1D_deriv_integrable_and_bound`: integration by parts
  for quadratic phase $\frac{c}{2} y^2$ and quantitative $L^1$ derivative bounds.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 589–595 and 647–653.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap unitInterval

section QuadraticPhase1D

/-- Integer sign $\mathrm{sgn}(c) \in \{-1, 0, 1\}$ for real numbers. -/
noncomputable def realSignInt (c : ℝ) : ℤ :=
  if 0 < c then 1 else if c < 0 then -1 else 0

lemma realSignInt_def (c : ℝ) :
    realSignInt c = if 0 < c then 1 else if c < 0 then -1 else 0 := rfl

lemma realSignInt_pos {c : ℝ} (hc : 0 < c) : realSignInt c = 1 := by
  simp [realSignInt, hc]

lemma realSignInt_neg {c : ℝ} (hc : c < 0) : realSignInt c = -1 := by
  simp [realSignInt, not_lt_of_gt hc, hc]

/-- Leading 1D quadratic stationary phase factor
$\left(\frac{2\pi}{s |c|}\right)^{1/2} e^{i \frac{\pi}{4} \mathrm{sgn}(c)}$. -/
noncomputable def quadPhaseFactor1D (s c : ℝ) : ℂ :=
  (((2 * Real.pi / (s * |c|) : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((Real.pi * (realSignInt c : ℝ) / 4 : ℝ) : ℂ))

lemma quadPhaseFactor1D_def (s c : ℝ) :
    quadPhaseFactor1D s c =
      (((2 * Real.pi / (s * |c|) : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * (realSignInt c : ℝ) / 4 : ℝ) : ℂ)) := rfl

lemma norm_quadPhaseFactor1D {s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    ‖quadPhaseFactor1D s c‖ = Real.sqrt (2 * Real.pi / (s * |c|)) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hpos : 0 < 2 * Real.pi / (s * |c|) := by positivity
  rw [quadPhaseFactor1D, norm_mul,
    show Complex.I * ((Real.pi * (realSignInt c : ℝ) / 4 : ℝ) : ℂ) =
      ((Real.pi * (realSignInt c : ℝ) / 4 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_cpow hpos.le,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.sqrt_eq_rpow]

lemma quadPhaseFactor1D_sq {s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    quadPhaseFactor1D s c ^ 2 = ((2 * Real.pi : ℝ) : ℂ) / (-Complex.I * ((s * c : ℝ) : ℂ)) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hpos : 0 < 2 * Real.pi / (s * |c|) := by positivity
  rw [quadPhaseFactor1D, mul_pow, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num
  rw [← Complex.exp_nat_mul]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos_c
  · have hsg : (realSignInt c : ℂ) = -1 := by exact_mod_cast realSignInt_neg hneg
    rw [hsg, abs_of_neg hneg]
    have hexp : Complex.exp ((2 : ℂ) * (Complex.I * ((Real.pi * (-1 : ℝ) / 4 : ℝ) : ℂ))) =
        -Complex.I := by
      have harg : (2 : ℂ) * (Complex.I * ((Real.pi * (-1 : ℝ) / 4 : ℝ) : ℂ)) =
          ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hpow2 : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hpow2]
    have hexp' : Complex.exp (2 * (Complex.I * (↑Real.pi * -1 / 4))) = -Complex.I := by
      simpa using hexp
    rw [hexp']
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast
    field_simp [hs0, hc0]
    simp [Complex.I_sq]
  · exact absurd rfl hc
  · have hsg : (realSignInt c : ℂ) = 1 := by exact_mod_cast realSignInt_pos hpos_c
    rw [hsg, abs_of_pos hpos_c]
    have hexp : Complex.exp ((2 : ℂ) * (Complex.I * ((Real.pi * (1 : ℝ) / 4 : ℝ) : ℂ))) =
        Complex.I := by
      have harg : (2 : ℂ) * (Complex.I * ((Real.pi * (1 : ℝ) / 4 : ℝ) : ℂ)) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hpow2 : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hpow2]
    have hexp' : Complex.exp (2 * (Complex.I * (↑Real.pi * 1 / 4))) = Complex.I := by
      simpa using hexp
    rw [hexp']
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    field_simp [hs0, hc0]
    simp [Complex.I_sq]

lemma re_quadPhaseFactor1D {s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    (quadPhaseFactor1D s c).re = Real.sqrt (Real.pi / (s * |c|)) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hpos : 0 < 2 * Real.pi / (s * |c|) := by positivity
  rw [quadPhaseFactor1D, ← Complex.ofReal_cpow hpos.le, Complex.re_ofReal_mul]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos_c
  · have hsg : realSignInt c = -1 := realSignInt_neg hneg
    rw [hsg]
    have hexp : (Complex.exp (Complex.I * ((Real.pi * ((-1 : ℤ) : ℝ) / 4 : ℝ) : ℂ))).re =
        Real.sqrt 2 / 2 := by
      have harg : Complex.I * ((Real.pi * ((-1 : ℤ) : ℝ) / 4 : ℝ) : ℂ) =
          ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
      simp
    rw [hexp, ← Real.sqrt_eq_rpow]
    calc Real.sqrt (2 * Real.pi / (s * |c|)) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 * Real.sqrt (Real.pi / (s * |c|))) * (Real.sqrt 2 / 2) := by
          rw [show 2 * Real.pi / (s * |c|) = 2 * (Real.pi / (s * |c|)) by ring,
            Real.sqrt_mul zero_le_two]
      _ = (Real.sqrt 2 * Real.sqrt 2 / 2) * Real.sqrt (Real.pi / (s * |c|)) := by ring
      _ = Real.sqrt (Real.pi / (s * |c|)) := by
          rw [Real.mul_self_sqrt zero_le_two]; ring
  · exact absurd rfl hc
  · have hsg : realSignInt c = 1 := realSignInt_pos hpos_c
    rw [hsg]
    have hexp : (Complex.exp (Complex.I * ((Real.pi * ((1 : ℤ) : ℝ) / 4 : ℝ) : ℂ))).re =
        Real.sqrt 2 / 2 := by
      have harg : Complex.I * ((Real.pi * ((1 : ℤ) : ℝ) / 4 : ℝ) : ℂ) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four]
      simp
    rw [hexp, ← Real.sqrt_eq_rpow]
    calc Real.sqrt (2 * Real.pi / (s * |c|)) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 * Real.sqrt (Real.pi / (s * |c|))) * (Real.sqrt 2 / 2) := by
          rw [show 2 * Real.pi / (s * |c|) = 2 * (Real.pi / (s * |c|)) by ring,
            Real.sqrt_mul zero_le_two]
      _ = (Real.sqrt 2 * Real.sqrt 2 / 2) * Real.sqrt (Real.pi / (s * |c|)) := by ring
      _ = Real.sqrt (Real.pi / (s * |c|)) := by
          rw [Real.mul_self_sqrt zero_le_two]; ring

/-- Gaussian oscillatory integral approximation bound for 1D quadratic phase. -/
lemma norm_gaussian_quad_sub_quadPhaseFactor1D_le {s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    ‖(∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) -
      quadPhaseFactor1D s c‖ ≤
      4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) := by
  let b : ℂ := 1 - Complex.I * ((s * c / 2 : ℝ) : ℂ)
  have hb_re : b.re = 1 := by simp [b]
  have hb_pos : 0 < b.re := by linarith
  have hb_ne : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb_re; norm_num at hb_re
  have hint : (∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) =
      ((Real.pi : ℂ) / b) ^ ((1 / 2 : ℝ) : ℂ) := by
    have hfun : (fun y : ℝ ↦ (Real.exp (-y ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) =
        fun y : ℝ ↦ Complex.exp (-b * (y : ℂ) ^ 2) := by
      ext y
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [b]
      push_cast
      ring
    rw [hfun]
    simpa using integral_gaussian_complex hb_pos
  rw [hint]
  let z1 : ℂ := ((Real.pi : ℂ) / b) ^ ((1 / 2 : ℝ) : ℂ)
  let z2 : ℂ := quadPhaseFactor1D s c
  have hw_re : 0 < ((Real.pi : ℂ) / b).re := by
    rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hb_re]
    simp only [mul_one, zero_mul, zero_div, add_zero]
    exact div_pos Real.pi_pos (Complex.normSq_pos.mpr hb_ne)
  have hz1_re : 0 < z1.re := by
    dsimp only [z1]
    rw [Complex.cpow_def_of_ne_zero
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb_ne), Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    rw [abs_lt] at harg
    have him : (Complex.log ((Real.pi : ℂ) / b) * ((1 / 2 : ℝ) : ℂ)).im =
        ((Real.pi : ℂ) / b).arg / 2 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.log_im]
      simp [div_eq_mul_inv]
    rw [him]
    constructor <;> linarith [Real.pi_pos]
  have hz2_re : z2.re = Real.sqrt (Real.pi / (s * |c|)) := re_quadPhaseFactor1D hs hc
  have hsum_ge : Real.sqrt (Real.pi / (s * |c|)) ≤ ‖z1 + z2‖ := by
    calc Real.sqrt (Real.pi / (s * |c|))
        ≤ (z1 + z2).re := by rw [Complex.add_re, hz2_re]; linarith
      _ ≤ |(z1 + z2).re| := le_abs_self _
      _ ≤ ‖z1 + z2‖ := Complex.abs_re_le_norm _
  have hsum_ne : z1 + z2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsum_ge
    have hcabs : 0 < |c| := abs_pos.mpr hc
    linarith [Real.sqrt_pos.mpr (show 0 < Real.pi / (s * |c|) by positivity)]
  have hz1_sq : z1 ^ 2 = (Real.pi : ℂ) / b := by
    dsimp only [z1]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hz2_sq : z2 ^ 2 = ((2 * Real.pi : ℝ) : ℂ) / (-Complex.I * ((s * c : ℝ) : ℂ)) :=
    quadPhaseFactor1D_sq hs hc
  have hsq_diff : z1 ^ 2 - z2 ^ 2 =
      -((4 * Real.pi : ℝ) : ℂ) / (((2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)) *
        (-Complex.I * ((s * c : ℝ) : ℂ))) := by
    rw [hz1_sq, hz2_sq]
    have hb2 : (2 : ℂ) * b = (2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ) := by
      dsimp only [b]; push_cast; ring
    have hne1 : (2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ) ≠ 0 := by
      rw [← hb2]; exact mul_ne_zero two_ne_zero hb_ne
    have hne2 : -Complex.I * ((s * c : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs.ne' hc))
    have hpi : (Real.pi : ℂ) / b = ((2 * Real.pi : ℝ) : ℂ) / ((2 : ℂ) * b) := by
      dsimp only [b]; push_cast; field_simp
    rw [hpi, hb2, div_sub_div _ _ hne1 hne2]
    congr 1
    push_cast
    ring_nf
  have hsq_norm : ‖z1 ^ 2 - z2 ^ 2‖ ≤ 4 * Real.pi / (s ^ 2 * |c| ^ 2) := by
    rw [hsq_diff, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_mul]
    have hn1 : s * |c| ≤ ‖(2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)‖ := by
      calc s * |c| = |((-Complex.I * ((s * c : ℝ) : ℂ))).im| := by simp [abs_of_pos hs]
        _ = |((2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)).im| := by simp
        _ ≤ ‖(2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
    have hn2 : ‖-Complex.I * ((s * c : ℝ) : ℂ)‖ = s * |c| := by
      simp [abs_of_pos hs]
    rw [hn2]
    have hcabs : 0 < |c| := abs_pos.mpr hc
    have hprod_le : (s * |c|) * (s * |c|) ≤
        ‖(2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)‖ * (s * |c|) := by gcongr
    calc 4 * Real.pi / (‖(2 : ℂ) - Complex.I * ((s * c : ℝ) : ℂ)‖ * (s * |c|))
        ≤ 4 * Real.pi / ((s * |c|) * (s * |c|)) := by gcongr
      _ = 4 * Real.pi / (s ^ 2 * |c| ^ 2) := by ring
  have hdiff_eq : z1 - z2 = (z1 ^ 2 - z2 ^ 2) / (z1 + z2) := by
    rw [sq_sub_sq, mul_div_cancel_left₀ _ hsum_ne]
  have hcabs : 0 < |c| := abs_pos.mpr hc
  calc ‖z1 - z2‖ = ‖z1 ^ 2 - z2 ^ 2‖ / ‖z1 + z2‖ := by rw [hdiff_eq, norm_div]
    _ ≤ (4 * Real.pi / (s ^ 2 * |c| ^ 2)) / Real.sqrt (Real.pi / (s * |c|)) := by
        gcongr
    _ = 4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_mul hs.le,
          show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg hcabs.le, Real.rpow_neg hs.le]
        have hc32 : |c| ^ (3 / 2 : ℝ) = |c| * Real.sqrt |c| := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hcabs, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have hs32 : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        rw [hc32, hs32]
        have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h2 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        have h3 : Real.sqrt |c| ≠ 0 := (Real.sqrt_pos.mpr hcabs).ne'
        field_simp [hs.ne', hcabs.ne', h1, h2, h3]
        rw [Real.sq_sqrt Real.pi_nonneg, Real.sq_sqrt hs.le, Real.sq_sqrt hcabs.le]
        ring

/-- Smooth 1D Hadamard division $H(y) = \int_0^1 R'(ty)\,dt$ satisfying $y H(y) = R(y)$
when $R(0) = 0$. -/
noncomputable def hadamardDiv1D (R : ℝ → ℂ) (y : ℝ) : ℂ :=
  segmentAverage (fun _ : ℝ ↦ (1 : ℝ)) (deriv R) 0 y

lemma hadamardDiv1D_eq_intervalIntegral (R : ℝ → ℂ) (y : ℝ) :
    hadamardDiv1D R y = ∫ t in (0 : ℝ)..1, deriv R (0 + t • y) := by
  rw [hadamardDiv1D, congr_fun (segmentAverage_eq_integral_Icc _ _ _) y,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [one_smul]

lemma mul_hadamardDiv1D {R : ℝ → ℂ} (hR : ContDiff ℝ 1 R) (hR0 : R 0 = 0) (y : ℝ) :
    (y : ℂ) * hadamardDiv1D R y = R y := by
  have h0 : hadamardDiv1D R y = ∫ t in (0 : ℝ)..1, deriv R (0 + t • y) :=
    hadamardDiv1D_eq_intervalIntegral R y
  have hmul : (y : ℂ) * ∫ t in (0 : ℝ)..1, deriv R (0 + t • y) =
      ∫ t in (0 : ℝ)..1, (y : ℂ) * deriv R (0 + t • y) :=
    (intervalIntegral.integral_const_mul (y : ℂ) (fun t : ℝ ↦ deriv R (0 + t • y))).symm
  rw [h0, hmul]
  have hftc : ∫ t in (0 : ℝ)..1, (y : ℂ) * deriv R (0 + t • y) =
      R (0 + (1 : ℝ) • y) - R (0 + (0 : ℝ) • y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ R (0 + t • y)) (f' := fun t : ℝ ↦ (y : ℂ) * deriv R (0 + t • y))
      (a := 0) (b := 1) (fun t _ ↦ ?_) ?_
    · have hd1 : HasDerivAt (fun u : ℝ ↦ 0 + u • y) y t := by
        simpa using (hasDerivAt_id t).mul_const y
      have hd2 : HasDerivAt R (deriv R (0 + t • y)) (0 + t • y) :=
        ((hR.differentiable one_ne_zero) (0 + t • y)).hasDerivAt
      refine (hd2.scomp t hd1).congr_deriv ?_
      rw [Complex.real_smul, mul_comm]
    · exact (continuous_const.mul ((hR.continuous_deriv le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  rw [hftc, one_smul, zero_smul, add_zero, zero_add, hR0, sub_zero]

lemma contDiff_hadamardDiv1D {R : ℝ → ℂ} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (hadamardDiv1D R) := by
  have hd : ContDiff ℝ ∞ (deriv R) := by
    have heq : deriv R = fun x : ℝ ↦ fderiv ℝ R x 1 := by ext x; simp
    rw [heq]
    exact (hR.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  exact hd.contDiff_segmentAverage intervalIntegrable_const 0

lemma hadamardDiv1D_eq_inv_mul {R : ℝ → ℂ} (hR : ContDiff ℝ 1 R) (hR0 : R 0 = 0)
    {y : ℝ} (hy : y ≠ 0) :
    hadamardDiv1D R y = ((y : ℂ))⁻¹ * R y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [← mul_hadamardDiv1D hR hR0 y, inv_mul_cancel_left₀ hyc]

lemma tendsto_hadamardDiv1D_zero {R : ℝ → ℂ} (hR : ContDiff ℝ 1 R) (hR0 : R 0 = 0)
    (hlim : Tendsto R atTop (𝓝 0)) :
    Tendsto (hadamardDiv1D R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ ((y : ℂ))⁻¹ * R y) atTop (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ ↦ ((y : ℂ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
    simpa using hinv.mul hlim
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  exact (hadamardDiv1D_eq_inv_mul hR hR0 hy).symm

lemma tendsto_hadamardDiv1D_zero_atBot {R : ℝ → ℂ} (hR : ContDiff ℝ 1 R) (hR0 : R 0 = 0)
    (hlim : Tendsto R atBot (𝓝 0)) :
    Tendsto (hadamardDiv1D R) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ ((y : ℂ))⁻¹ * R y) atBot (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ ↦ ((y : ℂ))⁻¹) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop
    simpa using hinv.mul hlim
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atBot 0] with y hy
  exact (hadamardDiv1D_eq_inv_mul hR hR0 hy).symm

/-- Integration by parts for 1D quadratic phase $\frac{c}{2} y^2$ against $y H(y)$. -/
lemma ibp_quad1D_schwartz_hadamard {H : ℝ → ℂ} (hH : ContDiff ℝ 1 H)
    (hH_top : Tendsto H atTop (𝓝 0)) (hH_bot : Tendsto H atBot (𝓝 0))
    (hint1 : Integrable (fun y : ℝ ↦ (y : ℂ) * H y) volume)
    (hint2 : Integrable (deriv H) volume)
    {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) :
    (∫ y : ℝ, (y : ℂ) * H y *
        Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) =
      -((Complex.I * ((s * c : ℝ) : ℂ))⁻¹) *
        ∫ y : ℝ, deriv H y *
          Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ)) := by
  let k : ℂ := Complex.I * ((s * c : ℝ) : ℂ)
  have hk0 : k ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hc))
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))
  have hψ_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ k⁻¹ * ψ u) ((y : ℂ) * ψ y) y := by
    intro y
    have harg : HasDerivAt (fun u : ℝ ↦ Complex.I * ((s * (c / 2 * u ^ 2) : ℝ) : ℂ))
        (k * (y : ℂ)) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have h2 := ((h1.const_mul (c / 2)).const_mul s).ofReal_comp.const_mul Complex.I
      refine h2.congr_deriv ?_
      dsimp only [k]
      push_cast
      ring
    have h3 := (harg.cexp).const_mul k⁻¹
    refine h3.congr_deriv ?_
    dsimp only [ψ]
    field_simp [hk0]
  have hibp_A : ∀ A : ℝ,
      (∫ y in (-A)..A, H y * ((y : ℂ) * ψ y)) =
        H A * (k⁻¹ * ψ A) - H (-A) * (k⁻¹ * ψ (-A)) -
          ∫ y in (-A)..A, deriv H y * (k⁻¹ * ψ y) := by
    intro A
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ ((hH.differentiable one_ne_zero) y).hasDerivAt)
      (fun y _ ↦ hψ_deriv y)
      ((hH.continuous_deriv le_rfl).intervalIntegrable _ _) ?_
    exact (continuous_ofReal.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
  have hint_lhs : Integrable (fun y : ℝ ↦ (y : ℂ) * H y * ψ y) volume := by
    have hnorm : ∀ y : ℝ, ‖(y : ℂ) * H y * ψ y‖ ≤ ‖(y : ℂ) * H y‖ := fun y ↦ by
      rw [norm_mul]
      have : ‖ψ y‖ = 1 := by
        dsimp only [ψ]
        rw [show Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) =
          ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      rw [this, mul_one]
    exact hint1.norm.mono'
      ((continuous_ofReal.mul hH.continuous).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ hnorm)
  have hint_rhs : Integrable (fun y : ℝ ↦ deriv H y * ψ y) volume := by
    have hnorm : ∀ y : ℝ, ‖deriv H y * ψ y‖ ≤ ‖deriv H y‖ := fun y ↦ by
      rw [norm_mul]
      have : ‖ψ y‖ = 1 := by
        dsimp only [ψ]
        rw [show Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) =
          ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      rw [this, mul_one]
    exact hint2.norm.mono'
      ((hH.continuous_deriv le_rfl).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ hnorm)
  have ht1 : Tendsto (fun A : ℝ ↦ ∫ y in (-A)..A, (y : ℂ) * H y * ψ y) atTop
      (𝓝 (∫ y : ℝ, (y : ℂ) * H y * ψ y)) :=
    intervalIntegral_tendsto_integral hint_lhs tendsto_neg_atTop_atBot tendsto_id
  have ht2 : Tendsto
      (fun A : ℝ ↦ H A * (k⁻¹ * ψ A) - H (-A) * (k⁻¹ * ψ (-A)) -
        k⁻¹ * ∫ y in (-A)..A, deriv H y * ψ y) atTop
      (𝓝 (0 - 0 - k⁻¹ * ∫ y : ℝ, deriv H y * ψ y)) := by
    have hbdA : Tendsto (fun A : ℝ ↦ H A * (k⁻¹ * ψ A)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hle : ∀ A : ℝ, ‖H A * (k⁻¹ * ψ A)‖ ≤ ‖k⁻¹‖ * ‖H A‖ := fun A ↦ by
        rw [norm_mul, norm_mul]
        have : ‖ψ A‖ = 1 := by
          dsimp only [ψ]
          rw [show Complex.I * ((s * (c / 2 * A ^ 2) : ℝ) : ℂ) =
            ((s * (c / 2 * A ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
        rw [this, mul_one]; ring_nf; rfl
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hH_top).const_mul ‖k⁻¹‖
    have hbdmA : Tendsto (fun A : ℝ ↦ H (-A) * (k⁻¹ * ψ (-A))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hle : ∀ A : ℝ, ‖H (-A) * (k⁻¹ * ψ (-A))‖ ≤ ‖k⁻¹‖ * ‖H (-A)‖ := fun A ↦ by
        rw [norm_mul, norm_mul]
        have : ‖ψ (-A)‖ = 1 := by
          dsimp only [ψ]
          rw [show Complex.I * ((s * (c / 2 * (-A) ^ 2) : ℝ) : ℂ) =
            ((s * (c / 2 * (-A) ^ 2) : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [this, mul_one]; ring_nf; rfl
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
      have hbot := (tendsto_zero_iff_norm_tendsto_zero.mp hH_bot).comp tendsto_neg_atTop_atBot
      simpa using hbot.const_mul ‖k⁻¹‖
    exact (hbdA.sub hbdmA).sub
      ((intervalIntegral_tendsto_integral hint_rhs
        tendsto_neg_atTop_atBot tendsto_id).const_mul k⁻¹)
  have heq_fn : ∀ A : ℝ,
      (∫ y in (-A)..A, (y : ℂ) * H y * ψ y) =
        H A * (k⁻¹ * ψ A) - H (-A) * (k⁻¹ * ψ (-A)) -
          k⁻¹ * ∫ y in (-A)..A, deriv H y * ψ y := by
    intro A
    have h1 : (∫ y in (-A)..A, (y : ℂ) * H y * ψ y) =
        ∫ y in (-A)..A, H y * ((y : ℂ) * ψ y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    have h2 : (∫ y in (-A)..A, deriv H y * (k⁻¹ * ψ y)) =
        k⁻¹ * ∫ y in (-A)..A, deriv H y * ψ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    rw [h1, hibp_A A, h2]
  have hun := tendsto_nhds_unique ht1 (ht2.congr fun A ↦ (heq_fn A).symm)
  simpa [k, ψ] using hun

lemma hasDerivAt_hadamardDiv1D_ne {R : ℝ → ℂ} (hR : ContDiff ℝ 2 R) (hR0 : R 0 = 0)
    {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (hadamardDiv1D R)
      (-((y : ℂ) ^ 2)⁻¹ * R y + ((y : ℂ))⁻¹ * deriv R y) y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have h1 : HasDerivAt (fun u : ℝ ↦ ((u : ℂ))⁻¹) (-((y : ℂ) ^ 2)⁻¹) y := by
    have h0 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    exact (h0.inv hyc).congr_deriv (by ring)
  have h2 : HasDerivAt R (deriv R y) y := ((hR.differentiable (by decide)) y).hasDerivAt
  have hmul := h1.mul h2
  refine (hmul.congr_of_eventuallyEq ?_).congr_deriv (by simp [mul_comm])
  filter_upwards [isOpen_ne.mem_nhds hy] with u hu
  exact hadamardDiv1D_eq_inv_mul (hR.of_le one_le_two) hR0 hu

lemma hasDerivAt_deriv_hadamardDiv1D_ne {R : ℝ → ℂ} (hR : ContDiff ℝ 2 R) (hR0 : R 0 = 0)
    {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (deriv (hadamardDiv1D R))
      (2 * ((y : ℂ) ^ 3)⁻¹ * R y - 2 * ((y : ℂ) ^ 2)⁻¹ * deriv R y +
        ((y : ℂ))⁻¹ * deriv (deriv R) y) y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have h0 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h1 : HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ 2)⁻¹) (2 * ((y : ℂ) ^ 3)⁻¹) y := by
    have hp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (y : ℂ)) y :=
      (h0.pow 2).congr_deriv (by simp)
    have hinv := (hp.inv (pow_ne_zero 2 hyc)).neg
    refine hinv.congr_deriv ?_
    field_simp [hyc]
  have h2 : HasDerivAt (fun u : ℝ ↦ ((u : ℂ))⁻¹) (-((y : ℂ) ^ 2)⁻¹) y :=
    (h0.inv hyc).congr_deriv (by ring)
  have hR1 : HasDerivAt R (deriv R y) y := ((hR.differentiable (by decide)) y).hasDerivAt
  have hR2 : HasDerivAt (deriv R) (deriv (deriv R) y) y := by
    have hd : ContDiff ℝ 1 (deriv R) := by
      have heq : deriv R = fun u : ℝ ↦ fderiv ℝ R u 1 := by ext u; simp
      rw [heq]; exact (hR.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact ((hd.differentiable one_ne_zero) y).hasDerivAt
  have hcomb := (h1.mul hR1).add (h2.mul hR2)
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_ne.mem_nhds hy] with u hu
  exact (hasDerivAt_hadamardDiv1D_ne hR hR0 hu).deriv

lemma norm_clm_real_eq_norm_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) :
    ‖L‖ = ‖L 1‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv : v = v • (1 : ℝ) := by simp
    conv_lhs => rw [hv]
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  · simpa using L.le_opNorm 1

lemma norm_fderiv_eq_norm_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (y : ℝ) :
    ‖fderiv ℝ g y‖ = ‖deriv g y‖ :=
  norm_clm_real_eq_norm_apply_one (fderiv ℝ g y)

lemma deriv_clm_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → ℝ →L[ℝ] F} {y : ℝ} (hc : DifferentiableAt ℝ c y) :
    deriv c y 1 = deriv (fun u : ℝ ↦ c u 1) y := by
  have h1 := (hc.hasDerivAt.clm_apply (hasDerivAt_const y (1 : ℝ))).deriv
  rw [map_zero, add_zero] at h1
  exact h1.symm

lemma norm_iteratedFDeriv_two_real {g : ℝ → ℂ} {y : ℝ} (hg : ContDiff ℝ 2 g) :
    ‖iteratedFDeriv ℝ 2 g y‖ = ‖deriv (deriv g) y‖ := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) y
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
    norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv, norm_clm_real_eq_norm_apply_one,
    deriv_clm_apply_one hd1]
  rfl

lemma norm_iteratedFDeriv_three_real {g : ℝ → ℂ} {y : ℝ} (hg : ContDiff ℝ 3 g) :
    ‖iteratedFDeriv ℝ 3 g y‖ = ‖deriv (deriv (deriv g)) y‖ := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) y :=
    (((hg.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) y
  have hd_fderiv : DifferentiableAt ℝ (deriv (fderiv ℝ g)) y := by
    have heq : deriv (fderiv ℝ g) = fun u : ℝ ↦ fderiv ℝ (fderiv ℝ g) u 1 := rfl
    rw [heq]; exact hd2.clm_apply (differentiableAt_const 1)
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
    iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
    norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv, norm_clm_real_eq_norm_apply_one,
    deriv_clm_apply_one hd2,
    show (fun u : ℝ ↦ fderiv ℝ (fderiv ℝ g) u 1) = deriv (fderiv ℝ g) from rfl,
    norm_clm_real_eq_norm_apply_one, deriv_clm_apply_one hd_fderiv]
  refine congr_arg (fun f : ℝ → ℂ ↦ ‖deriv f y‖) (funext fun u ↦ ?_)
  exact deriv_clm_apply_one
    (((hg.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable (by decide)) u)

lemma norm_iteratedFDeriv_four_real {g : ℝ → ℂ} {y : ℝ} (hg : ContDiff ℝ 4 g) :
    ‖iteratedFDeriv ℝ 4 g y‖ = ‖deriv (deriv (deriv (deriv g))) y‖ := by
  have hd3 : ContDiff ℝ 3 (deriv g) := by
    have heq : deriv g = fun u : ℝ ↦ fderiv ℝ g u 1 := rfl
    rw [heq]; exact (hg.fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).clm_apply
      contDiff_const
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
    ← norm_iteratedFDeriv_three_real hd3]
  have hd3_eq : ∀ u : ℝ,
      ‖iteratedFDeriv ℝ 3 (fderiv ℝ g) u‖ = ‖iteratedFDeriv ℝ 3 (deriv g) u‖ := fun u ↦ by
    have h1 : ContDiff ℝ 3 (fderiv ℝ g) :=
      hg.fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) u :=
      ((h1.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable (by decide)) u
    have hd3' : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) u :=
      (((h1.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) u
    have hd_ffderiv : DifferentiableAt ℝ (deriv (fderiv ℝ (fderiv ℝ g))) u := by
      have heq : deriv (fderiv ℝ (fderiv ℝ g)) =
          fun v : ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ g)) v 1 := rfl
      rw [heq]; exact hd3'.clm_apply (differentiableAt_const 1)
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
      norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv, norm_clm_real_eq_norm_apply_one,
      norm_iteratedFDeriv_three_real hd3, deriv_clm_apply_one hd3']
    have hstep1 : (fun v : ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ g)) v 1) =
        deriv (fderiv ℝ (fderiv ℝ g)) := rfl
    have hd_inner : DifferentiableAt ℝ
        (fun w : ℝ ↦ (deriv (fderiv ℝ (fderiv ℝ g)) w : ℝ →L[ℝ] ℝ →L[ℝ] ℂ) (1 : ℝ)) u := by
      have heq1 : (fun w : ℝ ↦ (deriv (fderiv ℝ (fderiv ℝ g)) w : ℝ →L[ℝ] ℝ →L[ℝ] ℂ) (1 : ℝ)) =
          fun w : ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ g)) w 1 1 := rfl
      rw [heq1]
      exact (hd3'.clm_apply (differentiableAt_const 1)).clm_apply (differentiableAt_const 1)
    have hstep2 := deriv_clm_apply_one hd_inner
    rw [hstep1, norm_clm_real_eq_norm_apply_one, deriv_clm_apply_one hd_ffderiv,
      norm_clm_real_eq_norm_apply_one, hstep2]
    have heq_fn :
        (fun w : ℝ ↦ ((deriv (fderiv ℝ (fderiv ℝ g)) w : ℝ →L[ℝ] ℝ →L[ℝ] ℂ) (1 : ℝ)) (1 : ℝ)) =
          fun w : ℝ ↦ deriv (deriv (deriv g)) w := by
      ext w
      have hw : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) w :=
        ((h1.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable (by decide)) w
      have hw1 : DifferentiableAt ℝ (fun v : ℝ ↦ fderiv ℝ (fderiv ℝ g) v 1) w :=
        hw.clm_apply (differentiableAt_const 1)
      rw [deriv_clm_apply_one hw, deriv_clm_apply_one hw1]
      refine congr_arg (fun f : ℝ → ℂ ↦ deriv f w) (funext fun z ↦ ?_)
      exact deriv_clm_apply_one ((h1.differentiable (by decide)) z)
    exact congr_arg (fun f : ℝ → ℂ ↦ ‖deriv f u‖) heq_fn
  exact hd3_eq y

lemma deriv_segmentAverage_unit {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (y : ℝ) :
    deriv (fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, g (0 + t • u)) y =
      ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv g (0 + t • y) := by
  let G : ℝ × ℝ → ℂ := fun p ↦ g (0 + p.2 • p.1)
  have hG : ContDiff ℝ 1 G :=
    hg.comp (contDiff_const.add (contDiff_snd.smul contDiff_fst))
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G) (x₀ := y)
    (a := 0) (b := 1) isOpen_univ hG.contDiffOn (subset_univ _)).2
  have hderiv_G : ∀ t : ℝ, fderiv ℝ G (y, t) (1, 0) = (t : ℂ) * deriv g (0 + t • y) := by
    intro t
    have hd1 : HasDerivAt (fun u : ℝ ↦ 0 + t • u) t y := by
      simpa using (hasDerivAt_id y).const_mul t
    have hd2 : HasDerivAt g (deriv g (0 + t • y)) (0 + t • y) :=
      ((hg.differentiable one_ne_zero) (0 + t • y)).hasDerivAt
    have hd_comp : HasDerivAt (fun u : ℝ ↦ G (u, t)) ((t : ℂ) * deriv g (0 + t • y)) y := by
      refine (hd2.scomp y hd1).congr_deriv ?_
      rw [Complex.real_smul]
    have hd_pair : HasDerivAt (fun u : ℝ ↦ G (u, t)) (fderiv ℝ G (y, t) (1, 0)) y := by
      have hp : HasDerivAt (fun u : ℝ ↦ (u, t)) ((1 : ℝ), (0 : ℝ)) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
      exact (hG.differentiable one_ne_zero (y, t)).hasFDerivAt.comp_hasDerivAt y hp
    exact hd_pair.unique hd_comp
  have hparam' : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, g (0 + t • u))
      (∫ t in (0 : ℝ)..1, (t : ℂ) * deriv g (0 + t • y)) y := by
    refine hparam.congr_deriv ?_
    exact intervalIntegral.integral_congr fun t _ ↦ hderiv_G t
  exact hparam'.deriv

lemma hadamardDiv1D_deriv_integrable_and_bound {R : ℝ → ℂ} (hR_cd : ContDiff ℝ ∞ R)
    (hR0 : R 0 = 0) {M : ℝ} (hM_nn : 0 ≤ M)
    (hR_bound : ∀ (j : ℕ) (y : ℝ), j ≤ 3 → (1 + ‖y‖) ^ 2 * ‖iteratedFDeriv ℝ j R y‖ ≤ M) :
    Tendsto (deriv (hadamardDiv1D R)) atTop (𝓝 0) ∧
    Tendsto (deriv (hadamardDiv1D R)) atBot (𝓝 0) ∧
    Integrable (deriv (hadamardDiv1D R)) volume ∧
    Integrable (deriv (deriv (hadamardDiv1D R))) volume ∧
    (∫ y : ℝ, ‖deriv (hadamardDiv1D R) y‖) ≤
      (2 + 6 * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * M ∧
    (∫ y : ℝ, ‖deriv (deriv (hadamardDiv1D R)) y‖) ≤
      (2 + 26 * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * M := by
  let H := hadamardDiv1D R
  have hH_cd : ContDiff ℝ ∞ H := contDiff_hadamardDiv1D hR_cd
  have hR_b0 : ∀ y : ℝ, ‖R y‖ ≤ M := fun y ↦ by
    have h1 := hR_bound 0 y (by decide)
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
    nlinarith [norm_nonneg (R y)]
  have hR_b1 : ∀ y : ℝ, ‖deriv R y‖ ≤ M := fun y ↦ by
    have h1 := hR_bound 1 y (by decide)
    have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
    have hn : ‖deriv R y‖ = ‖iteratedFDeriv ℝ 1 R y‖ := by
      rw [norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv]
    rw [hn]
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 1 R y)]
  have hR_b2 : ∀ y : ℝ, ‖deriv (deriv R) y‖ ≤ M := fun y ↦ by
    have h1 := hR_bound 2 y (by decide)
    have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
    rw [← norm_iteratedFDeriv_two_real (hR_cd.of_le (by decide))]
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 R y)]
  have hd1_far : ∀ {y : ℝ}, 1 ≤ |y| → ‖deriv H y‖ ≤ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
    rw [(hasDerivAt_hadamardDiv1D_ne (hR_cd.of_le (by decide)) hR0 hy0).deriv]
    have hinv1 : |y|⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹ := by
      rw [show 2 * (1 + ‖y‖)⁻¹ = ((1 + ‖y‖) / 2)⁻¹ by field_simp,
        inv_le_inv₀ (by positivity) (by positivity)]
      linarith [Real.norm_eq_abs y]
    have hinv2 : (|y| ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      calc (|y| ^ 2)⁻¹ = (|y|⁻¹) ^ 2 := (inv_pow _ 2).symm
        _ ≤ (2 * (1 + ‖y‖)⁻¹) ^ 2 := by gcongr
        _ = 4 * ((1 + ‖y‖) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; ring
    have h1 : ‖-((y : ℂ) ^ 2)⁻¹ * R y‖ ≤ 4 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc (|y| ^ 2)⁻¹ * ‖R y‖ ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * M := by
            gcongr; exact hR_b0 y
        _ = 4 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
    have h2 : ‖((y : ℂ))⁻¹ * deriv R y‖ ≤ 2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hderiv_le : ‖deriv R y‖ ≤ (1 + ‖y‖) ^ (-1 : ℝ) * M := by
        have hb := hR_bound 1 y (by decide)
        have hn : ‖deriv R y‖ = ‖iteratedFDeriv ℝ 1 R y‖ := by
          rw [norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv]
        rw [hn, Real.rpow_neg (by positivity), Real.rpow_one, inv_mul_eq_div,
          le_div_iff₀' (by positivity)]
        have h1y : (1 + ‖y‖) ^ (1 : ℕ) ≤ (1 + ‖y‖) ^ (2 : ℕ) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by decide)
        nlinarith [norm_nonneg (iteratedFDeriv ℝ 1 R y)]
      calc |y|⁻¹ * ‖deriv R y‖
          ≤ (2 * (1 + ‖y‖)⁻¹) * ((1 + ‖y‖) ^ (-1 : ℝ) * M) := by gcongr
        _ = 2 * M * ((1 + ‖y‖) ^ (-1 : ℝ) * (1 + ‖y‖) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖-((y : ℂ) ^ 2)⁻¹ * R y + ((y : ℂ))⁻¹ * deriv R y‖
        ≤ ‖-((y : ℂ) ^ 2)⁻¹ * R y‖ + ‖((y : ℂ))⁻¹ * deriv R y‖ := norm_add_le _ _
      _ ≤ 4 * M * (1 + ‖y‖) ^ (-2 : ℝ) + 2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := add_le_add h1 h2
      _ = 6 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
  have hd2_far : ∀ {y : ℝ}, 1 ≤ |y| →
      ‖deriv (deriv H) y‖ ≤ 26 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
    rw [(hasDerivAt_deriv_hadamardDiv1D_ne (hR_cd.of_le (by decide)) hR0 hy0).deriv]
    have hinv1 : |y|⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹ := by
      rw [show 2 * (1 + ‖y‖)⁻¹ = ((1 + ‖y‖) / 2)⁻¹ by field_simp,
        inv_le_inv₀ (by positivity) (by positivity)]
      linarith [Real.norm_eq_abs y]
    have hinv2 : (|y| ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      calc (|y| ^ 2)⁻¹ = (|y|⁻¹) ^ 2 := (inv_pow _ 2).symm
        _ ≤ (2 * (1 + ‖y‖)⁻¹) ^ 2 := by gcongr
        _ = 4 * ((1 + ‖y‖) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; ring
    have hinv3 : (|y| ^ 3)⁻¹ ≤ 8 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      have hle1 : |y|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
      calc (|y| ^ 3)⁻¹ = (|y| ^ 2)⁻¹ * |y|⁻¹ := by ring
        _ ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * 1 := by gcongr
        _ ≤ 8 * (1 + ‖y‖) ^ (-2 : ℝ) := by
            nlinarith [Real.rpow_pos_of_pos (show 0 < 1 + ‖y‖ by positivity) (-2 : ℝ)]
    have hy_abs : |y| = ‖y‖ := (Real.norm_eq_abs y).symm
    have h1 : ‖2 * ((y : ℂ) ^ 3)⁻¹ * R y‖ ≤ 16 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
      calc 2 * (|y| ^ 3)⁻¹ * ‖R y‖
          ≤ 2 * (8 * (1 + ‖y‖) ^ (-2 : ℝ)) * M := by gcongr; exact hR_b0 y
        _ = 16 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
    have h2 : ‖2 * ((y : ℂ) ^ 2)⁻¹ * deriv R y‖ ≤ 8 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
      calc 2 * (|y| ^ 2)⁻¹ * ‖deriv R y‖
          ≤ 2 * (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * M := by gcongr; exact hR_b1 y
        _ = 8 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
    have h3 : ‖((y : ℂ))⁻¹ * deriv (deriv R) y‖ ≤ 2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hd2_le : ‖deriv (deriv R) y‖ ≤ (1 + ‖y‖) ^ (-1 : ℝ) * M := by
        have hb := hR_bound 2 y (by decide)
        rw [← norm_iteratedFDeriv_two_real (hR_cd.of_le (by decide)), Real.rpow_neg (by positivity),
          Real.rpow_one, inv_mul_eq_div, le_div_iff₀' (by positivity)]
        have h1y : (1 + ‖y‖) ^ (1 : ℕ) ≤ (1 + ‖y‖) ^ (2 : ℕ) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by decide)
        nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 R y)]
      calc |y|⁻¹ * ‖deriv (deriv R) y‖
          ≤ (2 * (1 + ‖y‖)⁻¹) * ((1 + ‖y‖) ^ (-1 : ℝ) * M) := by gcongr
        _ = 2 * M * ((1 + ‖y‖) ^ (-1 : ℝ) * (1 + ‖y‖) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖2 * ((y : ℂ) ^ 3)⁻¹ * R y - 2 * ((y : ℂ) ^ 2)⁻¹ * deriv R y +
          ((y : ℂ))⁻¹ * deriv (deriv R) y‖
        ≤ ‖2 * ((y : ℂ) ^ 3)⁻¹ * R y - 2 * ((y : ℂ) ^ 2)⁻¹ * deriv R y‖ +
            ‖((y : ℂ))⁻¹ * deriv (deriv R) y‖ := norm_add_le _ _
      _ ≤ ‖2 * ((y : ℂ) ^ 3)⁻¹ * R y‖ + ‖2 * ((y : ℂ) ^ 2)⁻¹ * deriv R y‖ +
            ‖((y : ℂ))⁻¹ * deriv (deriv R) y‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 16 * M * (1 + ‖y‖) ^ (-2 : ℝ) +
            8 * M * (1 + ‖y‖) ^ (-2 : ℝ) +
            2 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by linarith [h1, h2, h3]
      _ = 26 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
  have hdR_cd_infty : ContDiff ℝ ∞ (deriv R) := by
    have heq : deriv R = fun u : ℝ ↦ fderiv ℝ R u 1 := by ext u; simp
    rw [heq]
    exact (hR_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  have hdR_cd : ContDiff ℝ 1 (deriv R) := hdR_cd_infty.of_le (by decide)
  have hd1_eq_all : ∀ u : ℝ,
      deriv H u = ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • u) := by
    intro u
    have hH_eq : H = fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv R (0 + t • x) :=
      funext (hadamardDiv1D_eq_intervalIntegral R)
    rw [hH_eq]
    exact deriv_segmentAverage_unit hdR_cd u
  have hd1_near : ∀ y ∈ Icc (-1 : ℝ) 1, ‖deriv H y‖ ≤ M := by
    intro y _
    rw [hd1_eq_all y]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans_eq
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    calc t * ‖deriv (deriv R) (0 + t • y)‖ ≤ 1 * M := by
          gcongr
          · exact ht.2
          · exact hR_b2 _
      _ = M := one_mul _
  have h1_all : ∀ y : ℝ,
      ‖deriv H y‖ ≤
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) y + 6 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
    intro y
    by_cases hy : |y| ≤ 1
    · have hycc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      rw [indicator_of_mem hycc]
      have hpos : 0 ≤ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by positivity
      linarith [hd1_near y hycc]
    · push Not at hy
      have hnot : y ∉ Icc (-1 : ℝ) 1 := fun h ↦ not_le.mpr hy (abs_le.mpr h)
      rw [indicator_of_notMem hnot, zero_add]
      exact hd1_far hy.le
  have hint_rpow : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
    simpa using integrable_one_add_norm_rpow_neg ℝ
  have hint_d1 : Integrable (deriv H) volume := by
    have hH1 : ContDiff ℝ 1 H := hH_cd.of_le (by decide)
    refine (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).add (hint_rpow.const_mul (6 * M))).mono'
      (hH1.continuous_deriv le_rfl).aestronglyMeasurable
      (ae_of_all _ h1_all)
  have hbound_d1 : (∫ y : ℝ, ‖deriv H y‖) ≤
      (2 + 6 * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * M := by
    have hdom_int : Integrable (fun y : ℝ ↦
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) y + 6 * M * (1 + ‖y‖) ^ (-2 : ℝ)) volume :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).add (hint_rpow.const_mul (6 * M))
    refine (integral_mono hint_d1.norm hdom_int h1_all).trans_eq ?_
    rw [integral_add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (hint_rpow.const_mul _), integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_const_mul]
    ring
  have hd2_near : ∀ y ∈ Icc (-1 : ℝ) 1, ‖deriv (deriv H) y‖ ≤ M := by
    intro y _
    have hR_b3 : ∀ z : ℝ, ‖deriv (deriv (deriv R)) z‖ ≤ M := fun z ↦ by
      have h1 := hR_bound 3 z (le_refl 3)
      have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg z])
      rw [← norm_iteratedFDeriv_three_real (hR_cd.of_le (by decide))]
      nlinarith [norm_nonneg (iteratedFDeriv ℝ 3 R z)]
    have hd2_cd : ContDiff ℝ 1 (deriv (deriv R)) := by
      have heq : deriv (deriv R) = fun u : ℝ ↦ fderiv ℝ (deriv R) u 1 := by ext u; simp
      rw [heq]
      exact (hdR_cd_infty.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiff_const
    have hd2_eq : deriv (deriv H) y =
        ∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • y) := by
      have hfun : deriv H =
          fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • u) :=
        funext hd1_eq_all
      rw [hfun]
      let G2 : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * deriv (deriv R) (0 + p.2 • p.1)
      have hG2 : ContDiff ℝ 1 G2 :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
          (hd2_cd.comp (contDiff_const.add (contDiff_snd.smul contDiff_fst)))
      have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G2) (x₀ := y)
        (a := 0) (b := 1) isOpen_univ hG2.contDiffOn (subset_univ _)).2
      have hderiv_G2 : ∀ t : ℝ,
          fderiv ℝ G2 (y, t) (1, 0) =
            ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • y) := by
        intro t
        have hd_t1 : HasDerivAt (fun u : ℝ ↦ 0 + t • u) t y := by
          simpa using (hasDerivAt_id y).const_mul t
        have hd_t2 : HasDerivAt (deriv (deriv R))
            (deriv (deriv (deriv R)) (0 + t • y)) (0 + t • y) :=
          ((hd2_cd.differentiable one_ne_zero) (0 + t • y)).hasDerivAt
        have hmul := (hd_t2.scomp y hd_t1).const_mul (t : ℂ)
        have hd_comp : HasDerivAt (fun u : ℝ ↦ G2 (u, t))
            (((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • y)) y := by
          refine hmul.congr_deriv ?_
          rw [Complex.real_smul]
          push_cast; ring
        have hd_pair : HasDerivAt (fun u : ℝ ↦ G2 (u, t)) (fderiv ℝ G2 (y, t) (1, 0)) y := by
          have hp : HasDerivAt (fun u : ℝ ↦ (u, t)) ((1 : ℝ), (0 : ℝ)) y :=
            (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
          exact (hG2.differentiable one_ne_zero (y, t)).hasFDerivAt.comp_hasDerivAt y hp
        exact hd_pair.unique hd_comp
      have hparam' : HasDerivAt
          (fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • u))
          (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • y)) y := by
        refine hparam.congr_deriv ?_
        exact intervalIntegral.integral_congr fun t _ ↦ hderiv_G2 t
      exact hparam'.deriv
    rw [hd2_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans_eq
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    calc t ^ 2 * ‖deriv (deriv (deriv R)) (0 + t • y)‖ ≤ 1 * M := by gcongr; exact hR_b3 _
      _ = M := one_mul _
  have h2_all : ∀ y : ℝ,
      ‖deriv (deriv H) y‖ ≤
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) y + 26 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
    intro y
    by_cases hy : |y| ≤ 1
    · have hycc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      rw [indicator_of_mem hycc]
      have hpos : 0 ≤ 26 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by positivity
      linarith [hd2_near y hycc]
    · push Not at hy
      have hnot : y ∉ Icc (-1 : ℝ) 1 := fun h ↦ not_le.mpr hy (abs_le.mpr h)
      rw [indicator_of_notMem hnot, zero_add]
      exact hd2_far hy.le
  have hint_d2 : Integrable (deriv (deriv H)) volume := by
    have hd2_cont : Continuous (deriv (deriv H)) := by
      have hd1_cd : ContDiff ℝ 1 (deriv H) := by
        have heq : deriv H = fun u : ℝ ↦ fderiv ℝ H u 1 := by ext u; simp
        rw [heq]; exact (hH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact hd1_cd.continuous_deriv le_rfl
    refine (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).add (hint_rpow.const_mul (26 * M))).mono'
      hd2_cont.aestronglyMeasurable (ae_of_all _ h2_all)
  have hbound_d2 : (∫ y : ℝ, ‖deriv (deriv H) y‖) ≤
      (2 + 26 * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * M := by
    have hdom_int : Integrable (fun y : ℝ ↦
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) y + 26 * M * (1 + ‖y‖) ^ (-2 : ℝ)) volume :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).add (hint_rpow.const_mul (26 * M))
    refine (integral_mono hint_d2.norm hdom_int h2_all).trans_eq ?_
    rw [integral_add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (hint_rpow.const_mul _), integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_const_mul]
    ring
  have ht_top : Tendsto (deriv H) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun y : ℝ ↦ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have habs : 1 ≤ |y| := by rwa [abs_of_pos (by linarith)]
      exact hd1_far habs
    · have h0 : Tendsto (fun y : ℝ ↦ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ)) atTop
          (𝓝 (6 * M * 0)) := by
        refine Tendsto.const_mul _ ?_
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_atTop_add_const_left atTop 1 tendsto_norm_atTop_atTop)
      simpa using h0
  have ht_bot : Tendsto (deriv H) atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun y : ℝ ↦ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      have habs : 1 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
      exact hd1_far habs
    · have h0 : Tendsto (fun y : ℝ ↦ 6 * M * (1 + ‖y‖) ^ (-2 : ℝ)) atBot
          (𝓝 (6 * M * 0)) := by
        refine Tendsto.const_mul _ ?_
        have hnorm_bot : Tendsto (fun y : ℝ ↦ ‖y‖) atBot atTop := by
          simpa only [Real.norm_eq_abs] using tendsto_abs_atBot_atTop
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_atTop_add_const_left atBot 1 hnorm_bot)
      simpa using h0
  exact ⟨ht_top, ht_bot, hint_d1, hint_d2, hbound_d1, hbound_d2⟩

end QuadraticPhase1D

end Papers.arxiv_2210_17413

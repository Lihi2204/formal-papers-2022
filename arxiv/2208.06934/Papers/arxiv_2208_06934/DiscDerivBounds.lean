module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Section 2 One-Dimensional Disc Derivative and Vanishing Bounds (Lemma 2.3)

This module formalizes the one-dimensional unit-disc derivative estimates from Lemma 2.3 of Martin
Chuaqui and Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk*
(`arXiv:2208.06934`), together with the boundary-decay vanishing lemma used when deducing component
vanishing on coordinate slices, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.disc_deriv_le_of_norm_le`: if `g` is holomorphic on `ball (0 : ℂ) 1`
  with `‖g z‖ ≤ C`, then `‖deriv g z‖ ≤ C / (1 - ‖z‖ ^ 2)`.
* `Papers.arxiv_2208_06934.disc_deriv_le_of_one_sub_sq_inv`: if `g` is holomorphic on
  `ball (0 : ℂ) 1` with `‖g z‖ ≤ C / (1 - ‖z‖ ^ 2)`, then `‖deriv g z‖ ≤ 4 * C / (1 - ‖z‖ ^ 2) ^ 2`.
* `Papers.arxiv_2208_06934.eq_zero_of_norm_le_mul_one_sub_norm_sq`: if `g` is holomorphic on
  `ball (0 : ℂ) 1` with `‖g z‖ ≤ M * (1 - ‖z‖ ^ 2)`, then `g` vanishes identically on
  `ball (0 : ℂ) 1`.

## Source correspondence

* Section 2, Lemma 2.3(i) (lines 256–262, 269): `disc_deriv_le_of_norm_le`.
* Section 2, Lemma 2.3(ii) (lines 256–257, 265–283): `disc_deriv_le_of_one_sub_sq_inv`.
* Section 2 (line 298, supporting coordinate-slice vanishing from `[CH1]`):
  `eq_zero_of_norm_le_mul_one_sub_norm_sq`.

## Formalization Notes

None in the subset formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06934

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Topology

/-- **One-dimensional Schwarz–Pick bound for bounded holomorphic maps**: if `g` is complex
differentiable on the open unit disc `ball (0 : ℂ) 1` and satisfies `‖g w‖ ≤ C` throughout the
disc, then `‖deriv g z‖ ≤ C / (1 - ‖z‖ ^ 2)` at every `z ∈ ball (0 : ℂ) 1`. -/
theorem disc_deriv_le_of_norm_le {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {C : ℝ} (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ C / (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hbd 0 (mem_ball_self zero_lt_one))
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η * (1 - ‖z‖ ^ 2)
  have hε : 0 < ε := mul_pos hη hden_pos
  have hCε : 0 < C + ε := by linarith
  let f : ℂ → ℂ := fun w ↦ ((C + ε : ℝ) : ℂ)⁻¹ * g w
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hg.const_mul _
  have hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hnw : ‖f w‖ = (C + ε)⁻¹ * ‖g w‖ := by
      dsimp only [f]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCε]
    rw [hnw, ← div_eq_inv_mul, div_lt_one hCε]
    exact (hbd w hw).trans_lt (by linarith)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps hz
  have hfz1 : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hfz_den_pos : 0 < 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  have hfz_den_le : 1 - ‖f z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖f z‖]
  have hdfz_le : ‖deriv f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
    calc ‖deriv f z‖
        = ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) * (1 - ‖f z‖ ^ 2) := by
          field_simp [hfz_den_pos.ne']
      _ ≤ 1 / (1 - ‖z‖ ^ 2) * 1 :=
          mul_le_mul hsp hfz_den_le hfz_den_pos.le (by positivity)
      _ = 1 / (1 - ‖z‖ ^ 2) := mul_one _
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hderiv_f : deriv f z = ((C + ε : ℝ) : ℂ)⁻¹ * deriv g z :=
    deriv_const_mul (((C + ε : ℝ) : ℂ)⁻¹) hg_at
  have hnorm_df : ‖deriv f z‖ = (C + ε)⁻¹ * ‖deriv g z‖ := by
    rw [hderiv_f, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCε]
  rw [hnorm_df, ← div_eq_inv_mul, div_le_iff₀ hCε] at hdfz_le
  calc ‖deriv g z‖
      ≤ 1 / (1 - ‖z‖ ^ 2) * (C + ε) := hdfz_le
    _ = C / (1 - ‖z‖ ^ 2) + η := by
        dsimp [ε]
        field_simp [hden_pos.ne']

/-- Exact circle integral of `1 / (A - B * cos θ)` over `[0, 2π]` for `0 ≤ B < A`, proved via
the Poisson integral formula for the constant harmonic function `1`. -/
private lemma poisson_cos_integral_eval {A B : ℝ} (hB0 : 0 ≤ B) (hBA : B < A) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ) =
      1 / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hA0 : 0 < A := hB0.trans_lt hBA
  have hD2_pos : 0 < A ^ 2 - B ^ 2 := by nlinarith
  set D : ℝ := Real.sqrt (A ^ 2 - B ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
  have hD2 : D ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hD2_pos.le
  have hAD_pos : 0 < A + D := by linarith
  set s : ℝ := B / (A + D)
  have hs0 : 0 ≤ s := div_nonneg hB0 hAD_pos.le
  have hs1 : s < 1 := (div_lt_one hAD_pos).mpr (by linarith)
  have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact hs1
  have hharm : HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (closedBall (0 : ℂ) 1) :=
    harmonicOnNhd_const 1
  have havg : Real.circleAverage (poissonKernel 0 (s : ℂ)) 0 1 = 1 := by
    have h := hharm.circleAverage_poissonKernel_smul hs_ball
    have hsmul : poissonKernel 0 (s : ℂ) • (fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel 0 (s : ℂ) := by
      ext ζ
      simp
    rwa [hsmul] at h
  have hker : ∀ θ : ℝ, poissonKernel 0 (s : ℂ) (circleMap 0 1 θ) = D / (A - B * Real.cos θ) := by
    intro θ
    have hden_pos : 0 < A - B * Real.cos θ := by nlinarith [Real.cos_le_one θ]
    have hcircle_re : (circleMap 0 1 θ - (s : ℂ)).re = Real.cos θ - s := by
      simp [circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hcircle_im : (circleMap 0 1 θ - (s : ℂ)).im = Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hnorm_sq : ‖circleMap 0 1 θ - (s : ℂ)‖ ^ 2 = 1 + s ^ 2 - 2 * s * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcircle_re, hcircle_im]
      linear_combination Real.cos_sq_add_sin_sq θ
    have hnum_eq : 1 - s ^ 2 = 2 * D / (A + D) := by
      dsimp [s]
      field_simp [hAD_pos.ne']
      linear_combination -hD2
    have hden_eq : 1 + s ^ 2 - 2 * s * Real.cos θ = 2 * (A - B * Real.cos θ) / (A + D) := by
      dsimp [s]
      field_simp [hAD_pos.ne']
      linear_combination hD2
    rw [poissonKernel_def]
    simp only [sub_zero, norm_circleMap_zero, abs_one, one_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0]
    rw [hnorm_sq, hnum_eq, hden_eq]
    field_simp [hAD_pos.ne', hden_pos.ne']
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 (s : ℂ) (circleMap 0 1 θ) =
      D * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ) := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 (s : ℂ) (circleMap 0 1 θ)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), D * (1 / (A - B * Real.cos θ)) :=
          intervalIntegral.integral_congr fun θ _ ↦ by rw [hker θ, mul_one_div]
      _ = D * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ) :=
          intervalIntegral.integral_const_mul D _
  rw [Real.circleAverage_def, smul_eq_mul, hint_eq] at havg
  have hmul : D * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ)) =
      1 := by
    linarith [havg]
  exact eq_one_div_of_mul_eq_one_right hmul

/-- Real-nonnegative unit-constant specialization of the inverse-weight derivative bound. -/
private lemma disc_deriv_le_of_one_sub_sq_inv_real {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ 1 / (1 - ‖w‖ ^ 2))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ‖deriv g (a : ℂ)‖ ≤ 4 / (1 - a ^ 2) ^ 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have h1_lt_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  set r : ℝ := (1 - a) / Real.sqrt 2
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hr_pos : 0 < r := div_pos h1a_pos hsqrt2_pos
  have hr_lt : r < 1 - a := div_lt_self h1a_pos h1_lt_sqrt2
  have har_lt : a + r < 1 := by linarith
  have hcb_sub : closedBall (a : ℂ) r ⊆ ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    rw [mem_ball_zero_iff]
    have ha_norm : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
    calc ‖ζ‖
        = ‖(ζ - (a : ℂ)) + (a : ℂ)‖ := by ring_nf
      _ ≤ ‖ζ - (a : ℂ)‖ + ‖(a : ℂ)‖ := norm_add_le _ _
      _ ≤ r + a := by linarith [hζ, ha_norm]
      _ < 1 := by linarith
  have hcif : ∮ ζ in C((a : ℂ), r), (1 / (ζ - (a : ℂ)) ^ 2) • g ζ =
      (2 * Real.pi * Complex.I) • deriv g (a : ℂ) :=
    (hg.mono hcb_sub).deriv_eq_smul_circleIntegral hr_pos
  set A : ℝ := 1 - a ^ 2 - r ^ 2
  set B : ℝ := 2 * a * r
  have hB0 : 0 ≤ B := by positivity
  have hBA : B < A := by
    have hdiff : A - B = 1 - (a + r) ^ 2 := by dsimp [A, B]; ring
    have har0 : 0 ≤ a + r := by linarith
    nlinarith
  have hden_pos : ∀ θ : ℝ, 0 < A - B * Real.cos θ := fun θ ↦ by nlinarith [Real.cos_le_one θ]
  have hint_bd : ∀ θ : ℝ,
      ‖deriv (circleMap (a : ℂ) r) θ •
          ((1 / (circleMap (a : ℂ) r θ - (a : ℂ)) ^ 2) • g (circleMap (a : ℂ) r θ))‖ ≤
        r⁻¹ * (1 / (A - B * Real.cos θ)) := by
    intro θ
    set ζ : ℂ := circleMap (a : ℂ) r θ
    have hζ_cb : ζ ∈ closedBall (a : ℂ) r := by
      rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hr_pos]
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := hcb_sub hζ_cb
    have hζ_re : ζ.re = a + r * Real.cos θ := by
      simp [ζ, circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hζ_im : ζ.im = r * Real.sin θ := by
      simp [ζ, circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hζ_norm_sq : ‖ζ‖ ^ 2 = a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hζ_re, hζ_im]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    have h1_sub_norm_sq : 1 - ‖ζ‖ ^ 2 = A - B * Real.cos θ := by
      dsimp [A, B]
      linarith [hζ_norm_sq]
    have hnorm_lhs :
        ‖deriv (circleMap (a : ℂ) r) θ • ((1 / (ζ - (a : ℂ)) ^ 2) • g ζ)‖ =
          r⁻¹ * ‖g ζ‖ := by
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
        mul_one, norm_circleMap_zero, abs_of_pos hr_pos, norm_div, norm_one, norm_pow,
        circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
      field_simp [hr_pos.ne']
    rw [hnorm_lhs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    rw [← h1_sub_norm_sq]
    exact hbd ζ hζ_ball
  have hg_cont : ContinuousOn g (closedBall (a : ℂ) r) := (hg.mono hcb_sub).continuousOn
  have hint1 : IntervalIntegrable
      (fun θ ↦ ‖deriv (circleMap (a : ℂ) r) θ •
          ((1 / (circleMap (a : ℂ) r θ - (a : ℂ)) ^ 2) • g (circleMap (a : ℂ) r θ))‖)
      volume 0 (2 * Real.pi) := by
    have hcont : Continuous fun θ : ℝ ↦
        deriv (circleMap (a : ℂ) r) θ •
          ((1 / (circleMap (a : ℂ) r θ - (a : ℂ)) ^ 2) • g (circleMap (a : ℂ) r θ)) := by
      have hg_c : Continuous fun θ : ℝ ↦ g (circleMap (a : ℂ) r θ) :=
        hg_cont.comp_continuous (continuous_circleMap (a : ℂ) r) fun θ ↦ by
          rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hr_pos]
      have hne : ∀ θ : ℝ, (circleMap (a : ℂ) r θ - (a : ℂ)) ^ 2 ≠ 0 := fun θ ↦ by
        rw [circleMap_sub_center]
        exact pow_ne_zero 2 (circleMap_ne_center hr_pos.ne')
      simp_rw [deriv_circleMap, smul_eq_mul]
      refine ((continuous_circleMap 0 r).mul continuous_const).mul
        ((continuous_const.div ((continuous_circleMap _ _ |>.sub continuous_const).pow 2)
          hne).mul hg_c)
    exact hcont.norm.intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ ↦ r⁻¹ * (1 / (A - B * Real.cos θ)))
      volume 0 (2 * Real.pi) := by
    have hcont : Continuous fun θ : ℝ ↦ r⁻¹ * (1 / (A - B * Real.cos θ)) :=
      continuous_const.mul (continuous_const.div (by fun_prop) fun θ ↦ (hden_pos θ).ne')
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hnorm_deriv_le :
      2 * Real.pi * ‖deriv g (a : ℂ)‖ ≤
        r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ) := by
    have h2pi_norm : ‖(2 * Real.pi * Complex.I) • deriv g (a : ℂ)‖ =
        2 * Real.pi * ‖deriv g (a : ℂ)‖ := by
      rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc 2 * Real.pi * ‖deriv g (a : ℂ)‖
        = ‖∮ ζ in C((a : ℂ), r), (1 / (ζ - (a : ℂ)) ^ 2) • g ζ‖ := by
          rw [hcif, h2pi_norm]
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (circleMap (a : ℂ) r) θ •
              ((1 / (circleMap (a : ℂ) r θ - (a : ℂ)) ^ 2) • g (circleMap (a : ℂ) r θ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), r⁻¹ * (1 / (A - B * Real.cos θ)) :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun θ _ ↦ hint_bd θ
      _ = r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ) :=
          intervalIntegral.integral_const_mul r⁻¹ _
  have hderiv_le_sqrt : ‖deriv g (a : ℂ)‖ ≤ r⁻¹ * (1 / Real.sqrt (A ^ 2 - B ^ 2)) := by
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hdiv : ‖deriv g (a : ℂ)‖ ≤
        r⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ)) := by
      rw [← mul_inv_cancel_left₀ h2pi_pos.ne' ‖deriv g (a : ℂ)‖, mul_comm (2 * Real.pi)⁻¹]
      have hscaled := mul_le_mul_of_nonneg_left hnorm_deriv_le (inv_nonneg.mpr h2pi_pos.le)
      linarith [hscaled,
        show (2 * Real.pi)⁻¹ * (r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ)) =
          r⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (A - B * Real.cos θ)) by
          ring]
    rwa [poisson_cos_integral_eval hB0 hBA] at hdiv
  have hr_sq : r ^ 2 = (1 - a) ^ 2 / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hAB_sq : A ^ 2 - B ^ 2 = (1 - a) ^ 2 / 4 * (a ^ 2 + 6 * a + 1) := by
    have h1 : A ^ 2 - B ^ 2 =
        (1 - a ^ 2) ^ 2 - 2 * (1 + a ^ 2) * r ^ 2 + (r ^ 2) ^ 2 := by
      dsimp [A, B]
      ring
    rw [h1, hr_sq]
    ring
  have hpoly_pos : 0 < a ^ 2 + 6 * a + 1 := by positivity
  have hsqrt_AB :
      Real.sqrt (A ^ 2 - B ^ 2) = (1 - a) / 2 * Real.sqrt (a ^ 2 + 6 * a + 1) := by
    rw [hAB_sq, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq h1a_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt_poly_pos : 0 < Real.sqrt (a ^ 2 + 6 * a + 1) := Real.sqrt_pos.mpr hpoly_pos
  have hpoly_ineq : (1 + a) ^ 4 ≤ 2 * (a ^ 2 + 6 * a + 1) := by
    have hfac : 2 * (a ^ 2 + 6 * a + 1) - (1 + a) ^ 4 =
        (1 - a) * (1 + 9 * a + 5 * a ^ 2 + a ^ 3) := by ring
    have hnonneg : 0 ≤ (1 - a) * (1 + 9 * a + 5 * a ^ 2 + a ^ 3) := by positivity
    linarith
  have hsq_ineq : (1 + a) ^ 2 ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + 6 * a + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by linear_combination hpoly_ineq)
  have hfin_num : 2 * Real.sqrt 2 * (1 + a) ^ 2 ≤ 4 * Real.sqrt (a ^ 2 + 6 * a + 1) := by
    calc 2 * Real.sqrt 2 * (1 + a) ^ 2
        ≤ 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (a ^ 2 + 6 * a + 1)) :=
          mul_le_mul_of_nonneg_left hsq_ineq (by positivity)
      _ = 2 * (Real.sqrt 2) ^ 2 * Real.sqrt (a ^ 2 + 6 * a + 1) := by ring
      _ = 4 * Real.sqrt (a ^ 2 + 6 * a + 1) := by
          rw [Real.sq_sqrt (by norm_num)]
          ring
  have h1pa_pos : 0 < 1 + a := by linarith
  have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hr_eq_inv :
      r⁻¹ * (1 / Real.sqrt (A ^ 2 - B ^ 2)) =
        (2 * Real.sqrt 2 * (1 + a) ^ 2) / ((1 - a ^ 2) ^ 2 * Real.sqrt (a ^ 2 + 6 * a + 1)) := by
    rw [hsqrt_AB]
    dsimp [r]
    have h1a2_fac : (1 - a ^ 2) ^ 2 = (1 - a) ^ 2 * (1 + a) ^ 2 := by ring
    rw [h1a2_fac]
    field_simp [h1a_pos.ne', h1pa_pos.ne', hsqrt2_pos.ne', hsqrt_poly_pos.ne']
  calc ‖deriv g (a : ℂ)‖
      ≤ r⁻¹ * (1 / Real.sqrt (A ^ 2 - B ^ 2)) := hderiv_le_sqrt
    _ = (2 * Real.sqrt 2 * (1 + a) ^ 2) /
          ((1 - a ^ 2) ^ 2 * Real.sqrt (a ^ 2 + 6 * a + 1)) := hr_eq_inv
    _ ≤ (4 * Real.sqrt (a ^ 2 + 6 * a + 1)) /
          ((1 - a ^ 2) ^ 2 * Real.sqrt (a ^ 2 + 6 * a + 1)) :=
        div_le_div_of_nonneg_right hfin_num (by positivity)
    _ = 4 / (1 - a ^ 2) ^ 2 := by
        field_simp [h1ma2_pos.ne', hsqrt_poly_pos.ne']

/-- **One-dimensional derivative bound under `(1 - ‖z‖ ^ 2)⁻¹` growth**: if `g` is complex
differentiable on the open unit disc `ball (0 : ℂ) 1` and satisfies
`‖g w‖ ≤ C / (1 - ‖w‖ ^ 2)` throughout the disc, then
`‖deriv g z‖ ≤ 4 * C / (1 - ‖z‖ ^ 2) ^ 2` at every `z ∈ ball (0 : ℂ) 1`. -/
theorem disc_deriv_le_of_one_sub_sq_inv {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {C : ℝ} (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ C / (1 - ‖w‖ ^ 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ 4 * C / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hC0 : 0 ≤ C := by
    have h0 := hbd 0 (mem_ball_self zero_lt_one)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at h0
    exact (norm_nonneg (g 0)).trans h0
  rcases hC0.eq_or_lt with rfl | hCpos
  · have hg0 : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hnw : ‖g w‖ ≤ 0 := by simpa only [zero_div] using hbd w hw
      exact norm_le_zero_iff.mp hnw
    have hd0 : deriv g z = 0 := by
      rw [hg0.deriv_eq]
      simp
    simp [hd0]
  · set a : ℝ := ‖z‖
    have ha0 : 0 ≤ a := norm_nonneg z
    obtain ⟨u, hu_norm, huz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (a : ℂ) = z := by
      by_cases hz0 : z = 0
      · refine ⟨1, norm_one, ?_⟩
        simp [a, hz0]
      · refine ⟨z / (a : ℂ), ?_, ?_⟩
        · have ha_ne : a ≠ 0 := norm_ne_zero_iff.mpr hz0
          have ha_pos : 0 < a := lt_of_le_of_ne ha0 ha_ne.symm
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
          exact div_self ha_ne
        · have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
          exact div_mul_cancel₀ z ha_ne
    let h : ℂ → ℂ := fun w ↦ (C : ℂ)⁻¹ * g (u * w)
    have hrot_maps : MapsTo (fun w : ℂ ↦ u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hw
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
      have hcomp : DifferentiableOn ℂ (fun w : ℂ ↦ g (u * w)) (ball (0 : ℂ) 1) :=
        hg.comp (differentiable_const u |>.mul differentiable_id).differentiableOn hrot_maps
      exact hcomp.const_mul _
    have hh_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 / (1 - ‖w‖ ^ 2) := by
      intro w hw
      have huw : u * w ∈ ball (0 : ℂ) 1 := hrot_maps hw
      have hnw : ‖u * w‖ = ‖w‖ := by rw [norm_mul, hu_norm, one_mul]
      calc ‖h w‖
          = C⁻¹ * ‖g (u * w)‖ := by
            dsimp only [h]
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCpos]
        _ ≤ C⁻¹ * (C / (1 - ‖u * w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbd (u * w) huw) (inv_nonneg.mpr hCpos.le)
        _ = 1 / (1 - ‖w‖ ^ 2) := by
            rw [hnw]
            field_simp [hCpos.ne']
    have hh_a := disc_deriv_le_of_one_sub_sq_inv_real hh_diff hh_bd ha0 hz1
    have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have hrot_at : HasDerivAt (fun w : ℂ ↦ u * w) u (a : ℂ) := by
      simpa using (hasDerivAt_id (a : ℂ)).const_mul u
    have hcomp_at : HasDerivAt (fun w : ℂ ↦ g (u * w)) (deriv g z * u) (a : ℂ) := by
      have hgz : HasDerivAt g (deriv g z) (u * (a : ℂ)) := by
        rw [huz]
        exact hg_at.hasDerivAt
      exact hgz.comp (a : ℂ) hrot_at
    have hh_at : HasDerivAt h ((C : ℂ)⁻¹ * (deriv g z * u)) (a : ℂ) := hcomp_at.const_mul _
    have hnorm_dh : ‖deriv h (a : ℂ)‖ = C⁻¹ * ‖deriv g z‖ := by
      rw [hh_at.deriv, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hCpos, hu_norm, mul_one]
    rw [hnorm_dh, ← div_eq_inv_mul, div_le_iff₀ hCpos] at hh_a
    calc ‖deriv g z‖
        ≤ 4 / (1 - a ^ 2) ^ 2 * C := hh_a
      _ = 4 * C / (1 - ‖z‖ ^ 2) ^ 2 := by ring

/-- **One-dimensional boundary-decay vanishing lemma**: if `g` is complex differentiable on the
open unit disc `ball (0 : ℂ) 1` and satisfies `‖g z‖ ≤ M * (1 - ‖z‖ ^ 2)` on `ball (0 : ℂ) 1`,
then `g z = 0` for every `z ∈ ball (0 : ℂ) 1`. -/
theorem eq_zero_of_norm_le_mul_one_sub_norm_sq {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ M * (1 - ‖z‖ ^ 2)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0 := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hle_radius : ∀ R ∈ Ioo ‖z‖ 1, ‖g z‖ ≤ R * M * (1 - R ^ 2) / (R - ‖z‖) := by
    intro R hR
    have hR0 : 0 < R := (norm_nonneg z).trans_lt hR.1
    have hRsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR.2
    have hcdiff : DifferentiableOn ℂ g (closedBall (0 : ℂ) R) := hg.mono hRsub
    have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hR.1
    have hcif : ∮ ζ in C((0 : ℂ), R), (ζ - z)⁻¹ • g ζ = (2 * Real.pi * Complex.I) • g z :=
      hcdiff.circleIntegral_sub_inv_smul hzR
    have h2pi_norm : ‖(2 * Real.pi * Complex.I) • g z‖ = 2 * Real.pi * ‖g z‖ := by
      rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hRz_pos : 0 < R - ‖z‖ := sub_pos.mpr hR.1
    have hint_bd :
        ∀ ζ ∈ sphere (0 : ℂ) R, ‖(ζ - z)⁻¹ • g ζ‖ ≤ M * (1 - R ^ 2) / (R - ‖z‖) := by
      intro ζ hζ
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hζR]
        exact hR.2
      have hgζ : ‖g ζ‖ ≤ M * (1 - R ^ 2) := by
        simpa only [hζR] using hbd ζ hζ_ball
      have hdist : R - ‖z‖ ≤ ‖ζ - z‖ := by
        linarith [norm_sub_norm_le ζ z, hζR]
      have hinv : ‖ζ - z‖⁻¹ ≤ (R - ‖z‖)⁻¹ := inv_anti₀ hRz_pos hdist
      rw [smul_eq_mul, norm_mul, norm_inv, div_eq_mul_inv, mul_comm (M * (1 - R ^ 2))]
      exact mul_le_mul hinv hgζ (norm_nonneg _) (inv_nonneg.mpr hRz_pos.le)
    have hnorm_cif :=
      circleIntegral.norm_integral_le_of_norm_le_const hR0.le hint_bd
    rw [hcif, h2pi_norm] at hnorm_cif
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hdiv := (mul_le_mul_iff_right₀ h2pi_pos).mp (by
      calc 2 * Real.pi * ‖g z‖
          ≤ 2 * Real.pi * R * (M * (1 - R ^ 2) / (R - ‖z‖)) := hnorm_cif
        _ = (R * M * (1 - R ^ 2) / (R - ‖z‖)) * (2 * Real.pi) := by ring
        _ = 2 * Real.pi * (R * M * (1 - R ^ 2) / (R - ‖z‖)) := by ring)
    exact hdiv
  have hlim : Tendsto (fun R : ℝ ↦ R * M * (1 - R ^ 2) / (R - ‖z‖)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun R : ℝ ↦ R * M * (1 - R ^ 2) / (R - ‖z‖)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hz1.ne')
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle0 : ‖g z‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT hz1) hle_radius)
  exact norm_le_zero_iff.mp hle0

end Papers.arxiv_2208_06934

end

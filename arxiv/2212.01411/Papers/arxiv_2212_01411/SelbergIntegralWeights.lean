module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2212_01411.SelbergIntegralPrep

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Weight Decay and Oscillatory Integral Bounds for Selberg's Integral

This module establishes differentiability and rapid decay of `selbergGaussWeight` and its
logarithmic derivative, an integration-by-parts bound for oscillatory weighted integrals, and
elementary harmonic/power sum bounds used in the proof of Lemma 3.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Section 1: Derivative and `(1 + x)⁻²` decay of `selbergGaussWeight` -/

private lemma norm_cexp_sq' (z : ℂ) :
    ‖Complex.exp (z ^ 2)‖ = Real.exp (z.re ^ 2) * Real.exp (-(z.im ^ 2)) := by
  have hre : (z ^ 2).re = z.re ^ 2 + -(z.im ^ 2) := by simp [sq, Complex.mul_re]; ring
  rw [Complex.norm_exp, hre, Real.exp_add]

private lemma integrable_exp_neg_sq' : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2))) := by
  simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

private lemma rpow_neg_two_le_four {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-2 : ℝ) ≤ 4 * (1 + x) ^ (-2 : ℝ) := by
  calc x ^ (-2 : ℝ) = 4 * (2 * x) ^ (-2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith),
          show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num]; ring
    _ ≤ 4 * (1 + x) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by norm_num)

private lemma one_le_four_rpow_neg_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 : ℝ) ≤ 4 * (1 + x) ^ (-2 : ℝ) := by
  calc (1 : ℝ) = 4 * (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    _ ≤ 4 * (1 + x) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by norm_num)

/-- Differentiability of `selbergGaussWeight` on `(0, ∞)` with explicit integral derivative. -/
theorem hasDerivAt_selbergGaussWeight {x : ℝ} (hx : 0 < x) :
    HasDerivAt selbergGaussWeight
      (-(1 / (2 * (π : ℂ))) * (x : ℂ)⁻¹ *
        ∫ y : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)) x := by
  let F : ℝ → ℝ → ℂ := fun u y ↦
    (u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
      Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)
  let F' : ℝ → ℝ → ℂ := fun u y ↦
    -((u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I) - 1)) * Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)
  have hball_pos : ∀ u ∈ Metric.ball x (x / 2), x / 2 < u := fun u hu ↦ by
    have := abs_lt.mp (Real.dist_eq u x ▸ Metric.mem_ball.mp hu); linarith
  have hF_cont : ∀ u : ℝ, 0 < u → Continuous (F u) := fun u hu ↦
    Continuous.div (Continuous.mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))) (by fun_prop)) (by fun_prop) fun y h0 ↦ by
        have := congrArg Complex.re h0; simp at this
  have hF_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F u) volume := by
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < x / 2)] with u hu
    exact (hF_cont u (by linarith [hball_pos u hu])).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    refine (integrable_exp_neg_sq'.const_mul (x ^ (-2 : ℝ) * Real.exp 4)).mono'
      (hF_cont x hx).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]; rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
    have hden : (1 : ℝ) ≤ ‖(2 : ℂ) + (y : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + (y : ℂ) * I); simp at this; linarith
    simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact (div_le_self (by positivity) hden).trans_eq (by ring)
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (Continuous.mul (Continuous.neg (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))) (by fun_prop)).aestronglyMeasurable
  have hbound_le : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball x (x / 2),
      ‖F' u y‖ ≤ (x / 2) ^ (-3 : ℝ) * Real.exp 4 * Real.exp (-(y ^ 2)) :=
    Eventually.of_forall fun y u hu ↦ by
      have hu_ge := hball_pos u hu
      dsimp only [F']; rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        norm_cexp_sq']
      simp only [sub_re, neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, one_re, add_im, im_ofNat, mul_im, zero_add]
      rw [show (-(2 : ℝ) - 1) = -3 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge.le (by norm_num)) (by positivity)
  have hderiv : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball x (x / 2),
      HasDerivAt (fun v : ℝ ↦ F v y) (F' u y) u :=
    Eventually.of_forall fun y u hu ↦ by
      have hu_pos : 0 < u := by linarith [hball_pos u hu]
      set w : ℂ := (2 : ℂ) + (y : ℂ) * I
      have hw0 : w ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [w] at this
      have hcpow : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ (-w)) ((-w) * (u : ℂ) ^ (-w - 1)) u :=
        (Complex.hasStrictDerivAt_cpow_const (c := -w)
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hu_pos)))).hasDerivAt.comp_ofReal
      refine ((hcpow.mul_const (Complex.exp (w ^ 2))).div_const w).congr_deriv ?_
      dsimp only [F']
      rw [mul_div_right_comm, show (-w) * (u : ℂ) ^ (-w - 1) / w = -((u : ℂ) ^ (-w - 1)) by
        field_simp [hw0]]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x (by positivity)) hF_meas hF_int hF'_meas hbound_le
    (integrable_exp_neg_sq'.const_mul _) hderiv).2.const_mul (1 / (2 * (π : ℂ)))
  refine hd_int.congr_deriv ?_
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hF'_eq : ∀ y : ℝ, F' x y = -((x : ℂ)⁻¹ *
      ((x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) * Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2))) :=
    fun y ↦ by
      dsimp only [F']; rw [sub_eq_add_neg, Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]; ring
  simp_rw [hF'_eq, integral_neg, integral_const_mul]; ring

/-- Continuity of `selbergGaussWeight` on `(0, ∞)`. -/
theorem continuousOn_selbergGaussWeight : ContinuousOn selbergGaussWeight (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_selbergGaussWeight hx).continuousAt.continuousWithinAt

/-- Rapid decay bound `‖W(x)‖ ≤ C (1 + x)⁻²` for all `x > 0`. -/
theorem exists_norm_selbergGaussWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖selbergGaussWeight x‖ ≤ C * (1 + x) ^ (-2 : ℝ) := by
  set I0 : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 2))
  have hI0_pos : 0 < I0 := by
    have : I0 = √π := by dsimp only [I0]; simpa using integral_gaussian (1 : ℝ)
    rw [this]; positivity
  set C : ℝ := 4 * (1 + 2 / π * Real.exp 4 * I0)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  by_cases hx1 : 1 ≤ x
  · have hpt : ∀ y : ℝ, ‖(x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-2 : ℝ) * Real.exp 4 * Real.exp (-(y ^ 2)) := fun y ↦ by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
      have hden : (1 : ℝ) ≤ ‖(2 : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((2 : ℂ) + (y : ℂ) * I); simp at this; linarith
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact (div_le_self (by positivity) hden).trans_eq (by ring)
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)) volume :=
      (Continuous.div (Continuous.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx_ne))
        (by fun_prop)) (by fun_prop) fun y h0 ↦ by
          have := congrArg Complex.re h0; simp at this).aestronglyMeasurable
    have hI_le := (norm_integral_le_integral_norm _).trans ((integral_mono
      ((integrable_exp_neg_sq'.const_mul _).mono' hmeas (Eventually.of_forall hpt)).norm
      (integrable_exp_neg_sq'.const_mul _) hpt).trans_eq (integral_const_mul _ _))
    rw [selbergGaussWeight_def, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc 1 / (2 * π) * ‖∫ y : ℝ, _‖ ≤ 1 / (2 * π) * (x ^ (-2 : ℝ) * Real.exp 4 * I0) := by gcongr
      _ ≤ 1 / (2 * π) * (4 * (1 + x) ^ (-2 : ℝ) * Real.exp 4 * I0) := by
          gcongr; exact rpow_neg_two_le_four hx1
      _ ≤ C * (1 + x) ^ (-2 : ℝ) := by
          rw [show 1 / (2 * π) * (4 * (1 + x) ^ (-2 : ℝ) * Real.exp 4 * I0) =
            (2 / π * Real.exp 4 * I0) * (1 + x) ^ (-2 : ℝ) by ring]
          gcongr; dsimp only [C]; linarith [show 0 ≤ 2 / π * Real.exp 4 * I0 by positivity]
  · push Not at hx1
    set H : ℂ → ℂ := fun w ↦ (x : ℂ) ^ (-w) * Complex.exp (w ^ 2)
    set F : ℂ → ℂ := fun w ↦ H w / w
    have hH_diff : Differentiable ℂ H := (differentiable_id.neg.const_cpow (Or.inl hx_ne)).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
    have hU : IsOpen {w : ℂ | -(1 / 4 : ℝ) - 1 / 8 < w.re ∧ w.re < 2 + 1 / 8} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    obtain ⟨R, hRd, hReq⟩ := exists_holo_sub_simple_poles hU (P := {0}) (F := F) (res := fun _ ↦ 1)
      (fun w hw ↦ (hH_diff.differentiableAt.div differentiableAt_id
        (by simpa using hw.2)).differentiableWithinAt)
      (fun p hp hpU ↦ by
        obtain rfl : p = 0 := Finset.mem_singleton.mp hp
        obtain ⟨g, hgd, hgEq⟩ := div_id_simple_pole hU hpU hH_diff.differentiableOn
        exact ⟨g, hgd, by simpa only [show H 0 = 1 by simp [H]] using hgEq⟩)
    have hbd : ∀ u y : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 2 → 1 ≤ |y| →
        ‖F ((u : ℂ) + (y : ℂ) * I)‖ ≤
          (x ^ (-2 : ℝ) * Real.exp 4) * (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
      fun u y _ hu2 hy ↦ by
        dsimp only [F, H]
        rw [norm_div, norm_mul, Real.rpow_zero, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
        have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith : -2 ≤ -u)
        have hexp : Real.exp (u ^ 2) ≤ Real.exp 4 :=
          Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -2 ≤ u) hu2])
        have hden : 1 ≤ ‖(u : ℂ) + (y : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((u : ℂ) + (y : ℂ) * I); simp at this; linarith
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        exact (div_le_self (by positivity) hden).trans ((by gcongr : _ ≤ x ^ (-2 : ℝ) *
          (Real.exp 4 * Real.exp (-(y ^ 2)))).trans_eq (by ring))
    obtain ⟨_, hint_a, hshift⟩ := vertical_shift_simple_poles (F := F) (P := {0}) (res := fun _ ↦ 1)
      (a := -(1 / 4 : ℝ)) (b := 2) (η := 1 / 8) (C := x ^ (-2 : ℝ) * Real.exp 4) (B := 0) (Y₀ := 1)
      (by norm_num) (by norm_num) (by positivity) le_rfl le_rfl
      (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; norm_num)
      ⟨R, hRd, fun w h1 h2 h3 ↦ hReq w ⟨h1, h2⟩ h3⟩ hbd
    simp only [Finset.sum_singleton] at hshift
    have hW_eq : selbergGaussWeight x =
        1 + (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [selbergGaussWeight_def]
      change (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) = _
      rw [hcast] at hshift; linear_combination hshift
    have hpt : ∀ y : ℝ, ‖F (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        4 * Real.exp 4 * Real.exp (-(y ^ 2)) := fun y ↦ by
      dsimp only [F, H]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
      have hden : (1 / 4 : ℝ) ≤ ‖(((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
        have h1 := Complex.abs_re_le_norm (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)
        have hre : (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp
        rw [hre, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1; exact h1
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_neg, add_im, mul_im, zero_add]
      calc x ^ (1 / 4 : ℝ) * (Real.exp ((-(1 / 4 : ℝ)) ^ 2) * Real.exp (-(y ^ 2))) /
            ‖(((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ 1 * (Real.exp 4 * Real.exp (-(y ^ 2))) / (1 / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul (Real.rpow_le_one hx.le hx1.le (by norm_num))
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_pos _).le)
              (by positivity) zero_le_one) (by norm_num) hden
        _ = 4 * Real.exp 4 * Real.exp (-(y ^ 2)) := by ring
    have hI_le := (norm_integral_le_integral_norm _).trans ((integral_mono hint_a.norm
      (integrable_exp_neg_sq'.const_mul _) hpt).trans_eq (integral_const_mul _ _))
    rw [hW_eq]
    calc ‖1 + (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ 1 + 1 / (2 * π) * (4 * Real.exp 4 * I0) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; gcongr
      _ = (1 + 2 / π * Real.exp 4 * I0) * 1 := by ring
      _ ≤ (1 + 2 / π * Real.exp 4 * I0) * (4 * (1 + x) ^ (-2 : ℝ)) := by
          gcongr; exact one_le_four_rpow_neg_two hx hx1.le
      _ = C * (1 + x) ^ (-2 : ℝ) := by dsimp only [C]; ring

/-- Rapid decay bound `‖x * deriv selbergGaussWeight x‖ ≤ C (1 + x)⁻²` for all `x > 0`. -/
theorem exists_norm_mul_deriv_selbergGaussWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C * (1 + x) ^ (-2 : ℝ) := by
  set I0 : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 2))
  have hI0_pos : 0 < I0 := by
    have : I0 = √π := by dsimp only [I0]; simpa using integral_gaussian (1 : ℝ)
    rw [this]; positivity
  set C : ℝ := 4 / (2 * π) * Real.exp 4 * I0
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxd : (x : ℂ) * deriv selbergGaussWeight x =
      -(1 / (2 * (π : ℂ))) * ∫ y : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) := by
    rw [(hasDerivAt_selbergGaussWeight hx).deriv, ← mul_assoc, ← mul_assoc,
      mul_comm (x : ℂ) (-(1 / (2 * (π : ℂ)))), mul_assoc (-(1 / (2 * (π : ℂ)))),
      mul_inv_cancel₀ hx_ne, mul_one]
  rw [hxd, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  by_cases hx1 : 1 ≤ x
  · have hpt : ∀ y : ℝ, ‖(x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
        x ^ (-2 : ℝ) * Real.exp 4 * Real.exp (-(y ^ 2)) := fun y ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)) volume :=
      (Continuous.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx_ne))
        (by fun_prop)).aestronglyMeasurable
    have hI_le := (norm_integral_le_integral_norm _).trans ((integral_mono
      ((integrable_exp_neg_sq'.const_mul _).mono' hmeas (Eventually.of_forall hpt)).norm
      (integrable_exp_neg_sq'.const_mul _) hpt).trans_eq (integral_const_mul _ _))
    calc 1 / (2 * π) * ‖∫ y : ℝ, _‖ ≤ 1 / (2 * π) * (x ^ (-2 : ℝ) * Real.exp 4 * I0) := by gcongr
      _ ≤ 1 / (2 * π) * (4 * (1 + x) ^ (-2 : ℝ) * Real.exp 4 * I0) := by
          gcongr; exact rpow_neg_two_le_four hx1
      _ = C * (1 + x) ^ (-2 : ℝ) := by dsimp only [C]; ring
  · push Not at hx1
    set H : ℂ → ℂ := fun w ↦ (x : ℂ) ^ (-w) * Complex.exp (w ^ 2)
    have hH_diff : Differentiable ℂ H := (differentiable_id.neg.const_cpow (Or.inl hx_ne)).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
    have hbd : ∀ u y : ℝ, 0 ≤ u → u ≤ 2 → 1 ≤ |y| →
        ‖H ((u : ℂ) + (y : ℂ) * I)‖ ≤
          (x ^ (-2 : ℝ) * Real.exp 4) * (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
      fun u y _ hu2 _ ↦ by
        dsimp only [H]; rw [norm_mul, Real.rpow_zero, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith : -2 ≤ -u)
        have hexp : Real.exp (u ^ 2) ≤ Real.exp 4 :=
          Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -2 ≤ u) hu2])
        exact (by gcongr : _ ≤ x ^ (-2 : ℝ) * (Real.exp 4 * Real.exp (-(y ^ 2)))).trans_eq (by ring)
    obtain ⟨_, hint_0, hshift⟩ := vertical_shift_simple_poles (F := H) (P := ∅) (res := fun _ ↦ 0)
      (a := 0) (b := 2) (η := 1 / 2) (C := x ^ (-2 : ℝ) * Real.exp 4) (B := 0) (Y₀ := 1)
      (by norm_num) (by norm_num) (by positivity) le_rfl le_rfl (by simp)
      ⟨H, hH_diff.differentiableOn, fun _ _ _ _ ↦ by simp⟩ hbd
    have hEq_int : (∫ y : ℝ, H ((2 : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ, H (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
      simp only [Finset.sum_empty] at hshift
      have hne : (1 / (2 * (π : ℂ))) ≠ 0 := div_ne_zero one_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [hcast] at hshift; exact mul_left_cancel₀ hne (sub_eq_zero.mp hshift)
    have hI0_le : ‖∫ y : ℝ, H (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ I0 :=
      (norm_integral_le_integral_norm _).trans (integral_mono hint_0.norm integrable_exp_neg_sq'
        fun y ↦ by
          dsimp only [H]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']; simp)
    change 1 / (2 * π) * ‖∫ y : ℝ, H ((2 : ℂ) + (y : ℂ) * I)‖ ≤ _
    rw [hEq_int]
    have hexp4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    calc 1 / (2 * π) * ‖∫ y : ℝ, H (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * π) * (1 * I0) := by rw [one_mul]; gcongr
      _ ≤ 1 / (2 * π) * (Real.exp 4 * I0) * 1 := by rw [mul_one]; gcongr
      _ ≤ 1 / (2 * π) * (Real.exp 4 * I0) * (4 * (1 + x) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_le_four_rpow_neg_two hx hx1.le) (by positivity)
      _ = C * (1 + x) ^ (-2 : ℝ) := by dsimp only [C]; ring

/-! ### Section 2: Oscillatory integration by parts and off-diagonal sums -/

lemma abs_log_sub_log_ge_of_ne {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hne : A ≠ B) :
    |(A : ℝ) - (B : ℝ)| / (2 * max (A : ℝ) (B : ℝ)) ≤ |Real.log A - Real.log B| := by
  wlog hlt : B < A generalizing A B
  · have hlt' : A < B := by omega
    simpa [abs_sub_comm, max_comm] using this hB hA hne.symm hlt'
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hBA : (B : ℝ) < A := Nat.cast_lt.mpr hlt
  rw [max_eq_left hBA.le, abs_of_pos (sub_pos.mpr hBA),
    abs_of_pos (sub_pos.mpr (Real.log_lt_log hB_pos hBA))]
  have h := Real.log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
  rw [Real.log_div hB_pos.ne' hA_pos.ne'] at h
  have hsub : (B : ℝ) / (A : ℝ) - 1 = -(((A : ℝ) - (B : ℝ)) / (A : ℝ)) := by
    field_simp [hA_pos.ne']; ring
  have hhalf : ((A : ℝ) - (B : ℝ)) / (2 * (A : ℝ)) ≤ ((A : ℝ) - (B : ℝ)) / (A : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) hA_pos (by linarith)
  linarith

lemma norm_osc_smooth_weight_integral_le {C₀ C₁ : ℝ}
    (hC₀ : ∀ x : ℝ, 0 < x → ‖selbergGaussWeight x‖ ≤ C₀ * (1 + x) ^ (-2 : ℝ))
    (hC₁ : ∀ x : ℝ, 0 < x → ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C₁ * (1 + x) ^ (-2 : ℝ))
    {β M T ω : ℝ} (hβ1 : -1 ≤ β) (hβ2 : β ≤ 0) (hM : 0 < M) (hT : 1 ≤ T) (hω : ω ≠ 0) :
    ‖∫ t in T..(2 * T),
        (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergGaussWeight (M / (t / (2 * π))) *
          Complex.exp (((ω * t : ℝ) : ℂ) * I)‖ ≤
      (3 * (2 * π) * C₀ + (2 * π) * C₁) * T ^ β *
        (1 + M / (2 * T / (2 * π))) ^ (-2 : ℝ) / |ω| := by
  have hC₀_nn : 0 ≤ C₀ := by
    have h := (norm_nonneg _).trans (hC₀ 1 zero_lt_one)
    have hp : (0 : ℝ) < (1 + 1) ^ (-2 : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  have hC₁_nn : 0 ≤ C₁ := by
    have h := (norm_nonneg _).trans (hC₁ 1 zero_lt_one)
    have hp : (0 : ℝ) < (1 + 1) ^ (-2 : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  set u : ℝ → ℂ := fun t ↦
    (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergGaussWeight (M / (t / (2 * π)))
  set u' : ℝ → ℂ := fun t ↦
    ((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ) *
      selbergGaussWeight (M / (t / (2 * π))) +
    (((t / (2 * π)) ^ β : ℝ) : ℂ) *
      (deriv selbergGaussWeight (M / (t / (2 * π))) *
        ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))
  set v : ℝ → ℂ := fun t ↦ Complex.exp (((ω * t : ℝ) : ℂ) * I) / ((ω : ℂ) * I)
  set v' : ℝ → ℂ := fun t ↦ Complex.exp (((ω * t : ℝ) : ℂ) * I)
  have hωI_ne : ((ω : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hdu : ∀ t : ℝ, 0 < t → HasDerivAt u (u' t) t := fun t ht ↦ by
    have ht2pi : 0 < t / (2 * π) := by positivity
    have harg_pos : 0 < M / (t / (2 * π)) := div_pos hM ht2pi
    have hd1 : HasDerivAt (fun s : ℝ ↦ (((s / (2 * π)) ^ β : ℝ) : ℂ))
        (((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ (s / (2 * π)) ^ β)
          (β * (t / (2 * π)) ^ (β - 1) * (1 / (2 * π))) t := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id t).mul_const (2 * π)⁻¹).rpow_const (p := β) (Or.inl ht2pi.ne')
      simpa [mul_comm, mul_left_comm, mul_assoc] using hr.ofReal_comp
    have hd_arg : HasDerivAt (fun s : ℝ ↦ M / (s / (2 * π))) (-(M * (2 * π) / t ^ 2)) t := by
      have hfun : (fun s : ℝ ↦ M / (s / (2 * π))) = fun s : ℝ ↦ (M * (2 * π)) * s⁻¹ :=
        funext fun s ↦ by field_simp
      rw [hfun]
      simpa [div_eq_mul_inv, mul_assoc] using ((hasDerivAt_inv ht.ne').const_mul (M * (2 * π)))
    have hd2 : HasDerivAt (fun s : ℝ ↦ selbergGaussWeight (M / (s / (2 * π))))
        (deriv selbergGaussWeight (M / (t / (2 * π))) * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ)) t := by
      have hderiv_val : deriv selbergGaussWeight (M / (t / (2 * π))) =
          -(1 / (2 * (π : ℂ))) * ((M / (t / (2 * π)) : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, ((M / (t / (2 * π)) : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
              Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) :=
        (hasDerivAt_selbergGaussWeight harg_pos).deriv
      have hcomp := (hasDerivAt_selbergGaussWeight harg_pos).scomp t hd_arg
      have hcomp' : HasDerivAt (fun s : ℝ ↦ selbergGaussWeight (M / (s / (2 * π))))
          (deriv selbergGaussWeight (M / (t / (2 * π))) * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))
          t := by
        refine hcomp.congr_deriv ?_
        rw [Complex.real_smul, mul_comm, ← hderiv_val]
      exact hcomp'
    exact hd1.mul hd2
  have hdv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (((ω * s : ℝ) : ℂ) * I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * I) * (((ω : ℂ) * I))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ((ω * s : ℝ) : ℂ) * I) ((ω : ℂ) * I) t := by
        simpa [mul_assoc] using (((hasDerivAt_id t).const_mul ω).ofReal_comp).mul_const I
      exact hlin.cexp
    simpa [v, v', mul_div_cancel_right₀ _ hωI_ne] using hd.div_const ((ω : ℂ) * I)
  have hu_cont : ContinuousOn u (Set.uIcc T (2 * T)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (hdu t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.uIcc T (2 * T)) := fun t _ ↦
    (hdv t).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.uIcc T (2 * T)) := by
    rw [Set.uIcc_of_le (by linarith)]
    have hpos_on : ∀ t ∈ Set.Icc T (2 * T), 0 < t := fun t ht ↦ by linarith [ht.1]
    have harg_on : Set.MapsTo (fun t : ℝ ↦ M / (t / (2 * π))) (Set.Icc T (2 * T)) (Set.Ioi 0) :=
      fun t ht ↦ div_pos hM (div_pos (hpos_on t ht) (by positivity))
    have hcW : ContinuousOn (fun t : ℝ ↦ selbergGaussWeight (M / (t / (2 * π))))
        (Set.Icc T (2 * T)) :=
      continuousOn_selbergGaussWeight.comp
        (continuousOn_const.div (continuousOn_id.div_const _) fun t ht ↦
          (div_pos (hpos_on t ht) (by positivity)).ne') harg_on
    have hcdW : ContinuousOn (fun t : ℝ ↦ deriv selbergGaussWeight (M / (t / (2 * π))))
        (Set.Icc T (2 * T)) := by
      have hd_eq : Set.EqOn (deriv selbergGaussWeight)
          (fun x : ℝ ↦ -(1 / (2 * (π : ℂ))) * (x : ℂ)⁻¹ *
            ∫ y : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
              Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)) (Set.Ioi 0) :=
        fun x hx ↦ (hasDerivAt_selbergGaussWeight hx).deriv
      have hd_cont : ContinuousOn (deriv selbergGaussWeight) (Set.Ioi 0) := by
        refine ContinuousOn.congr ?_ hd_eq
        intro x hx
        have hx_pos : 0 < x := hx
        have hcont_int : ContinuousAt
            (fun u : ℝ ↦ ∫ y : ℝ, (u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
              Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)) x := by
          refine continuousAt_of_dominated (bound := fun y ↦ (x / 2) ^ (-2 : ℝ) * Real.exp 4 *
              Real.exp (-(y ^ 2))) ?_ ?_ (integrable_exp_neg_sq'.const_mul _) ?_
          · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < x / 2)] with u hu
            have hu_pos : 0 < u := by
              have := abs_lt.mp (Real.dist_eq u x ▸ Metric.mem_ball.mp hu); linarith
            exact (Continuous.mul (Continuous.const_cpow (by fun_prop)
              (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))) (by fun_prop)).aestronglyMeasurable
          · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < x / 2)] with u hu
            have hu_ge : x / 2 < u := by
              have := abs_lt.mp (Real.dist_eq u x ▸ Metric.mem_ball.mp hu); linarith
            exact Eventually.of_forall fun y ↦ by
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cexp_sq']
              simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
                I_im, mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge.le (by norm_num)) (by positivity)
          · exact Eventually.of_forall fun y ↦ ContinuousAt.mul
              (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
                (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx_pos)))) continuousAt_const
        exact ((continuousAt_const.mul (continuous_ofReal.continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).mul hcont_int).continuousWithinAt
      exact hd_cont.comp (continuousOn_const.div (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (hpos_on t ht) (by positivity)).ne') harg_on
    have hc_p1 : ContinuousOn (fun t : ℝ ↦ ((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ))
        (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((continuousOn_id.div_const _).rpow_const fun t ht ↦
          Or.inl (div_pos (hpos_on t ht) (by positivity)).ne'))
    have hc_p2 : ContinuousOn (fun t : ℝ ↦ (((t / (2 * π)) ^ β : ℝ) : ℂ)) (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.div_const _).rpow_const
        fun t ht ↦ Or.inl (div_pos (hpos_on t ht) (by positivity)).ne')
    have hc_rat : ContinuousOn (fun t : ℝ ↦ ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))
        (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div
        (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (hpos_on t ht).ne').neg)
    exact (hc_p1.mul hcW).add (hc_p2.mul (hcdW.mul hc_rat))
  have hv'_cont : ContinuousOn v' (Set.uIcc T (2 * T)) := by
    dsimp only [v']; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont
    (fun t ht ↦ hdu t (by rw [min_eq_left (by linarith)] at ht; linarith [ht.1]))
    (fun t _ ↦ hdv t) (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 / |ω| := fun t ↦ by
    dsimp only [v]
    have hexp : ‖Complex.exp (((ω * t : ℝ) : ℂ) * I)‖ = 1 := by
      simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (ω * t)
    rw [norm_div, hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  set D : ℝ := (1 + M / (2 * T / (2 * π))) ^ (-2 : ℝ)
  have hD_mono : ∀ t ∈ Set.Icc T (2 * T),
      (1 + M / (t / (2 * π))) ^ (-2 : ℝ) ≤ D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hle : 1 + M / (2 * T / (2 * π)) ≤ 1 + M / (t / (2 * π)) := by
      gcongr; exact ht.2
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have ht_rpow_le : ∀ t ∈ Set.Icc T (2 * T), (t / (2 * π)) ^ β ≤ (2 * π) * T ^ β := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    by_cases hβ0 : 0 ≤ β
    · have h1 : t / (2 * π) ≤ T := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, ht.2]
      calc (t / (2 * π)) ^ β ≤ T ^ β := Real.rpow_le_rpow (by positivity) h1 hβ0
        _ ≤ (2 * π) * T ^ β :=
            le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    · push Not at hβ0
      have h1 : T / (2 * π) ≤ t / (2 * π) := by gcongr; exact ht.1
      calc (t / (2 * π)) ^ β ≤ (T / (2 * π)) ^ β :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 hβ0.le
        _ = (2 * π) ^ (-β) * T ^ β := by
            rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
              div_eq_mul_inv, mul_comm]
        _ ≤ (2 * π) ^ (1 : ℝ) * T ^ β := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le
              (by linarith [Real.pi_gt_three]) (by linarith)
        _ = (2 * π) * T ^ β := by rw [Real.rpow_one]
  have hu_bd : ∀ t ∈ Set.Icc T (2 * T), ‖u t‖ ≤ (2 * π) * C₀ * T ^ β * D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (t / (2 * π)) ^ β * ‖selbergGaussWeight (M / (t / (2 * π)))‖
        ≤ ((2 * π) * T ^ β) * (C₀ * (1 + M / (t / (2 * π))) ^ (-2 : ℝ)) :=
          mul_le_mul (ht_rpow_le t ht) (hC₀ _ (by positivity)) (norm_nonneg _) (by positivity)
      _ ≤ ((2 * π) * T ^ β) * (C₀ * D) := by gcongr; exact hD_mono t ht
      _ = (2 * π) * C₀ * T ^ β * D := by ring
  have hu'_bd : ∀ t ∈ Set.Icc T (2 * T),
      ‖u' t‖ ≤ (|β| * (2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht2pi : 0 < t / (2 * π) := by positivity
    set x : ℝ := M / (t / (2 * π))
    have hx_pos : 0 < x := div_pos hM ht2pi
    have hpow_m1 : (t / (2 * π)) ^ (β - 1) ≤ (2 * π) ^ (2 : ℝ) * T ^ (β - 1) := by
      have hsplit : (t / (2 * π)) ^ (β - 1) = (t / (2 * π)) ^ β * (2 * π) / t := by
        rw [Real.rpow_sub ht2pi, Real.rpow_one, div_div_eq_mul_div]
      rw [hsplit]
      calc (t / (2 * π)) ^ β * (2 * π) / t
          ≤ ((2 * π) * T ^ β) * (2 * π) / T :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (ht_rpow_le t ht) (by positivity)) (by linarith) ht.1
        _ = (2 * π) ^ (2 : ℝ) * T ^ (β - 1) := by
            rw [Real.rpow_two, Real.rpow_sub (by linarith), Real.rpow_one]; ring
    have hterm1 : ‖((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ) *
        selbergGaussWeight x‖ ≤ |β| * (2 * π) * C₀ * T ^ (β - 1) * D := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)),
        abs_of_pos (Real.rpow_pos_of_pos ht2pi _)]
      calc |β| * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) * ‖selbergGaussWeight x‖
          ≤ |β| * (1 / (2 * π)) * ((2 * π) ^ (2 : ℝ) * T ^ (β - 1)) * (C₀ * D) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_m1 (by positivity))
              ((hC₀ x hx_pos).trans (mul_le_mul_of_nonneg_left (hD_mono t ht) hC₀_nn))
              (norm_nonneg _) (by positivity)
        _ = |β| * (2 * π) * C₀ * T ^ (β - 1) * D := by
            rw [Real.rpow_two]; field_simp [Real.pi_pos.ne']
    have hterm2 : ‖(((t / (2 * π)) ^ β : ℝ) : ℂ) *
        (deriv selbergGaussWeight x * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))‖ ≤
        (2 * π) * C₁ * T ^ (β - 1) * D := by
      have hrew : deriv selbergGaussWeight x * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ) =
          ((x : ℂ) * deriv selbergGaussWeight x) * ((-t⁻¹ : ℝ) : ℂ) := by
        dsimp only [x]; push_cast; field_simp [ht_pos.ne', hM.ne', Real.pi_pos.ne']
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr ht_pos)]
      calc (t / (2 * π)) ^ β * (‖(x : ℂ) * deriv selbergGaussWeight x‖ * t⁻¹)
          ≤ ((2 * π) * T ^ β) * ((C₁ * D) * T⁻¹) :=
            mul_le_mul (ht_rpow_le t ht) (mul_le_mul
              ((hC₁ x hx_pos).trans (mul_le_mul_of_nonneg_left (hD_mono t ht) hC₁_nn))
              (inv_anti₀ (by linarith) ht.1) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (2 * π) * C₁ * T ^ (β - 1) * D := by
            rw [Real.rpow_sub (by linarith), Real.rpow_one, div_eq_mul_inv]; ring
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2 |>.trans_eq (by ring))
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hβ_abs : |β| ≤ 1 := abs_le.mpr ⟨hβ1, by linarith⟩
  have hbnd1 : ‖u (2 * T) * v (2 * T)‖ ≤ (2 * π) * C₀ * T ^ β * D / |ω| := by
    rw [norm_mul, hv_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hu_bd (2 * T) ⟨by linarith, le_rfl⟩) hω_pos.le
  have hbnd2 : ‖u T * v T‖ ≤ (2 * π) * C₀ * T ^ β * D / |ω| := by
    rw [norm_mul, hv_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hu_bd T ⟨le_rfl, by linarith⟩) hω_pos.le
  have hint_bd : ‖∫ t in T..(2 * T), u' t * v t‖ ≤
      ((2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| := by
    have hpt : ∀ t ∈ Set.uIoc T (2 * T),
        ‖u' t * v t‖ ≤ ((2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D / |ω| := fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, hv_norm, mul_one_div]
      refine div_le_div_of_nonneg_right ((hu'_bd t ⟨ht.1.le, ht.2⟩).trans ?_) hω_pos.le
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
        (by positivity)) (by positivity)
      calc |β| * (2 * π) * C₀ ≤ 1 * (2 * π) * C₀ := by gcongr
        _ = (2 * π) * C₀ := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |2 * T - T| = T by rw [show 2 * T - T = T by ring, abs_of_pos (by linarith)]] at h1
    refine h1.trans_eq ?_
    have hTpow : T ^ (β - 1) * T = T ^ β := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_cancel₀ _ (by linarith)]
    calc ((2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D / |ω| * T
        = ((2 * π) * C₀ + (2 * π) * C₁) * (T ^ (β - 1) * T) * D / |ω| := by ring
      _ = ((2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| := by rw [hTpow]
  change ‖∫ t in T..(2 * T), u t * v' t‖ ≤ _
  rw [hibp]
  calc ‖u (2 * T) * v (2 * T) - u T * v T - ∫ t in T..(2 * T), u' t * v t‖
      ≤ ‖u (2 * T) * v (2 * T)‖ + ‖u T * v T‖ + ‖∫ t in T..(2 * T), u' t * v t‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (2 * π) * C₀ * T ^ β * D / |ω| + (2 * π) * C₀ * T ^ β * D / |ω| +
          ((2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| :=
        add_le_add (add_le_add hbnd1 hbnd2) hint_bd
    _ = (3 * (2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| := by ring

lemma intervalIntegral_tsum_complex {ι : Type*} [Countable ι] {a b : ℝ} (hab : a ≤ b)
    {F : ι → ℝ → ℂ} {M : ι → ℝ}
    (hcont : ∀ i, ContinuousOn (F i) (Set.Icc a b))
    (hbd : ∀ i, ∀ t ∈ Set.Icc a b, ‖F i t‖ ≤ M i) (hsum : Summable M) :
    (∫ t in a..b, ∑' i, F i t) = ∑' i, ∫ t in a..b, F i t := by
  rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hab]
  have hint : ∀ i, IntegrableOn (F i) (Set.Ioc a b) := fun i ↦
    (hcont i).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
  refine (hsum.mul_left (b - a)).of_nonneg_of_le
    (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
  calc ∫ t in Set.Ioc a b, ‖F i t‖
      ≤ ∫ _t in Set.Ioc a b, M i :=
        MeasureTheory.setIntegral_mono_on (hint i).norm
          (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun t ht ↦ hbd i t (Set.Ioc_subset_Icc_self ht)
    _ = (b - a) * M i := by
        rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

lemma sum_Icc_one_div_le_log {K : ℕ} :
    (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log (max 1 (K : ℝ)) := by
  induction K with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by ext j; simp
    rw [hempty, Finset.sum_empty, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one]; norm_num
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have h1 : Finset.Icc 1 1 = {1} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [h1, Finset.sum_singleton]; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hmax_m : max 1 (m : ℝ) = m := max_eq_right (Nat.one_le_cast.mpr hm1)
      have hmax_s : max 1 ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h := Real.log_le_sub_one_of_pos
          (div_pos hm_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)))
        rw [Real.log_div hm_pos.ne' (by positivity)] at h
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      rw [hmax_m] at ih; rw [hmax_s]
      linarith

lemma exists_norm_selbergGaussWeight_cube_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖selbergGaussWeight x‖ ≤ C * (1 + x) ^ (-3 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_selbergGaussWeight_le
  set I0 : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 2))
  have hI0_pos : 0 < I0 := by
    have : I0 = √π := by dsimp only [I0]; simpa using integral_gaussian (1 : ℝ)
    rw [this]; positivity
  set C₃ : ℝ := 8 * (C₂ + 1 / (2 * π) * Real.exp 9 * I0)
  refine ⟨C₃, by positivity, fun x hx ↦ ?_⟩
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  by_cases hx1 : x ≤ 1
  · have h1 : (1 : ℝ) ≤ 2 * (1 + x) ^ (-1 : ℝ) := by
      have hle : (2 : ℝ) ^ (-1 : ℝ) ≤ (1 + x) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
      rw [h2m1] at hle; linarith
    calc ‖selbergGaussWeight x‖ ≤ C₂ * (1 + x) ^ (-2 : ℝ) := hbd₂ x hx
      _ = C₂ * (1 + x) ^ (-2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ C₂ * (1 + x) ^ (-2 : ℝ) * (2 * (1 + x) ^ (-1 : ℝ)) := by gcongr
      _ = 2 * C₂ * ((1 + x) ^ (-2 : ℝ) * (1 + x) ^ (-1 : ℝ)) := by ring
      _ = 2 * C₂ * (1 + x) ^ (-3 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ C₃ * (1 + x) ^ (-3 : ℝ) := by
          gcongr; dsimp only [C₃]; linarith [show 0 ≤ 1 / (2 * π) * Real.exp 9 * I0 by positivity]
  · push Not at hx1
    set H : ℂ → ℂ := fun w ↦ (x : ℂ) ^ (-w) * Complex.exp (w ^ 2)
    set F : ℂ → ℂ := fun w ↦ H w / w
    have hH_diff : Differentiable ℂ H := (differentiable_id.neg.const_cpow (Or.inl hx_ne)).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
    have hF_diff : DifferentiableOn ℂ F {w : ℂ | 2 - 1 / 2 < w.re ∧ w.re < 3 + 1 / 2} :=
      fun w hw ↦ (hH_diff.differentiableAt.div differentiableAt_id
        (fun h0 ↦ by
          have hre := hw.1
          rw [show w = 0 from h0, Complex.zero_re] at hre; linarith)).differentiableWithinAt
    have hbd : ∀ u y : ℝ, 2 ≤ u → u ≤ 3 → 1 ≤ |y| →
        ‖F ((u : ℂ) + (y : ℂ) * I)‖ ≤
          (x ^ (-2 : ℝ) * Real.exp 9) * (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
      fun u y _ hu2 _ ↦ by
        dsimp only [F, H]
        rw [norm_div, norm_mul, Real.rpow_zero, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
        have hpow := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : -u ≤ -2)
        have hexp : Real.exp (u ^ 2) ≤ Real.exp 9 := Real.exp_le_exp.mpr (by nlinarith)
        have hden : 1 ≤ ‖(u : ℂ) + (y : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((u : ℂ) + (y : ℂ) * I); simp at this; linarith
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        exact (div_le_self (by positivity) hden).trans ((by gcongr : _ ≤ x ^ (-2 : ℝ) *
          (Real.exp 9 * Real.exp (-(y ^ 2)))).trans_eq (by ring))
    obtain ⟨hint_3, _, hshift⟩ := vertical_shift_simple_poles (F := F) (P := ∅) (res := fun _ ↦ 0)
      (a := 2) (b := 3) (η := 1 / 2) (C := x ^ (-2 : ℝ) * Real.exp 9) (B := 0) (Y₀ := 1)
      (by norm_num) (by norm_num) (by positivity) le_rfl le_rfl (by simp)
      ⟨F, hF_diff, fun _ _ _ _ ↦ by simp⟩ hbd
    simp only [Finset.sum_empty] at hshift
    have hW_eq : selbergGaussWeight x =
        (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F ((3 : ℂ) + (y : ℂ) * I) := by
      have hcast2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      have hcast3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
      rw [selbergGaussWeight_def]
      change (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) = _
      rw [hcast2, hcast3] at hshift; linear_combination -hshift
    have hpt3 : ∀ y : ℝ, ‖F ((3 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-3 : ℝ) * Real.exp 9 * Real.exp (-(y ^ 2)) := fun y ↦ by
      dsimp only [F, H]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
      have hden : 1 ≤ ‖(3 : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((3 : ℂ) + (y : ℂ) * I); simp at this; linarith
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
      exact (div_le_self (by positivity) hden).trans_eq (by ring)
    have hI3 : ‖∫ y : ℝ, F ((3 : ℂ) + (y : ℂ) * I)‖ ≤ x ^ (-3 : ℝ) * Real.exp 9 * I0 := by
      have h3c : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
      rw [← h3c]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_3.norm
        (integrable_exp_neg_sq'.const_mul _) fun y ↦ by rw [h3c]; exact hpt3 y).trans_eq
          (integral_const_mul _ _))
    have hx3 : x ^ (-3 : ℝ) ≤ 8 * (1 + x) ^ (-3 : ℝ) := by
      calc x ^ (-3 : ℝ) = 8 * (2 * x) ^ (-3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith),
              show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num]; ring
        _ ≤ 8 * (1 + x) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by norm_num)
    rw [hW_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc 1 / (2 * π) * ‖∫ y : ℝ, F ((3 : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * π) * (x ^ (-3 : ℝ) * Real.exp 9 * I0) := by gcongr
      _ ≤ 1 / (2 * π) * (8 * (1 + x) ^ (-3 : ℝ) * Real.exp 9 * I0) := by gcongr
      _ ≤ C₃ * (1 + x) ^ (-3 : ℝ) := by
          rw [show 1 / (2 * π) * (8 * (1 + x) ^ (-3 : ℝ) * Real.exp 9 * I0) =
            (8 * (1 / (2 * π) * Real.exp 9 * I0)) * (1 + x) ^ (-3 : ℝ) by ring]
          gcongr; dsimp only [C₃]; linarith

lemma exists_norm_mul_deriv_selbergGaussWeight_cube_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C * (1 + x) ^ (-3 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_mul_deriv_selbergGaussWeight_le
  set I0 : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 2))
  have hI0_pos : 0 < I0 := by
    have : I0 = √π := by dsimp only [I0]; simpa using integral_gaussian (1 : ℝ)
    rw [this]; positivity
  set C₃ : ℝ := 8 * (C₂ + 1 / (2 * π) * Real.exp 9 * I0)
  refine ⟨C₃, by positivity, fun x hx ↦ ?_⟩
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  by_cases hx1 : x ≤ 1
  · have h1 : (1 : ℝ) ≤ 2 * (1 + x) ^ (-1 : ℝ) := by
      have hle : (2 : ℝ) ^ (-1 : ℝ) ≤ (1 + x) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
      rw [h2m1] at hle; linarith
    calc ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C₂ * (1 + x) ^ (-2 : ℝ) := hbd₂ x hx
      _ = C₂ * (1 + x) ^ (-2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ C₂ * (1 + x) ^ (-2 : ℝ) * (2 * (1 + x) ^ (-1 : ℝ)) := by gcongr
      _ = 2 * C₂ * ((1 + x) ^ (-2 : ℝ) * (1 + x) ^ (-1 : ℝ)) := by ring
      _ = 2 * C₂ * (1 + x) ^ (-3 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ C₃ * (1 + x) ^ (-3 : ℝ) := by
          gcongr; dsimp only [C₃]; linarith [show 0 ≤ 1 / (2 * π) * Real.exp 9 * I0 by positivity]
  · push Not at hx1
    set H : ℂ → ℂ := fun w ↦ (x : ℂ) ^ (-w) * Complex.exp (w ^ 2)
    have hH_diff : Differentiable ℂ H := (differentiable_id.neg.const_cpow (Or.inl hx_ne)).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
    have hbd : ∀ u y : ℝ, 2 ≤ u → u ≤ 3 → 1 ≤ |y| →
        ‖H ((u : ℂ) + (y : ℂ) * I)‖ ≤
          (x ^ (-2 : ℝ) * Real.exp 9) * (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
      fun u y _ hu2 _ ↦ by
        dsimp only [H]; rw [norm_mul, Real.rpow_zero, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        have hpow := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : -u ≤ -2)
        have hexp : Real.exp (u ^ 2) ≤ Real.exp 9 := Real.exp_le_exp.mpr (by nlinarith)
        exact (by gcongr : _ ≤ x ^ (-2 : ℝ) * (Real.exp 9 * Real.exp (-(y ^ 2)))).trans_eq (by ring)
    obtain ⟨hint_3, _, hshift⟩ := vertical_shift_simple_poles (F := H) (P := ∅) (res := fun _ ↦ 0)
      (a := 2) (b := 3) (η := 1 / 2) (C := x ^ (-2 : ℝ) * Real.exp 9) (B := 0) (Y₀ := 1)
      (by norm_num) (by norm_num) (by positivity) le_rfl le_rfl (by simp)
      ⟨H, hH_diff.differentiableOn, fun _ _ _ _ ↦ by simp⟩ hbd
    have hEq_int : (∫ y : ℝ, H ((2 : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ, H ((3 : ℂ) + (y : ℂ) * I) := by
      simp only [Finset.sum_empty] at hshift
      have hne : (1 / (2 * (π : ℂ))) ≠ 0 := div_ne_zero one_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hcast2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      have hcast3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
      rw [hcast2, hcast3] at hshift; exact (mul_left_cancel₀ hne (sub_eq_zero.mp hshift)).symm
    have hxd : (x : ℂ) * deriv selbergGaussWeight x =
        -(1 / (2 * (π : ℂ))) * ∫ y : ℝ, H ((3 : ℂ) + (y : ℂ) * I) := by
      rw [(hasDerivAt_selbergGaussWeight hx).deriv, ← mul_assoc, ← mul_assoc,
        mul_comm (x : ℂ) (-(1 / (2 * (π : ℂ)))), mul_assoc (-(1 / (2 * (π : ℂ)))),
        mul_inv_cancel₀ hx_ne, mul_one, ← hEq_int]
    have hpt3 : ∀ y : ℝ, ‖H ((3 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-3 : ℝ) * Real.exp 9 * Real.exp (-(y ^ 2)) := fun y ↦ by
      dsimp only [H]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_sq']
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num, mul_assoc]
    have hI3 : ‖∫ y : ℝ, H ((3 : ℂ) + (y : ℂ) * I)‖ ≤ x ^ (-3 : ℝ) * Real.exp 9 * I0 := by
      have h3c : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
      rw [← h3c]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_3.norm
        (integrable_exp_neg_sq'.const_mul _) fun y ↦ by rw [h3c]; exact hpt3 y).trans_eq
          (integral_const_mul _ _))
    have hx3 : x ^ (-3 : ℝ) ≤ 8 * (1 + x) ^ (-3 : ℝ) := by
      calc x ^ (-3 : ℝ) = 8 * (2 * x) ^ (-3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith),
              show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num]; ring
        _ ≤ 8 * (1 + x) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by norm_num)
    rw [hxd, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc 1 / (2 * π) * ‖∫ y : ℝ, H ((3 : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * π) * (x ^ (-3 : ℝ) * Real.exp 9 * I0) := by gcongr
      _ ≤ 1 / (2 * π) * (8 * (1 + x) ^ (-3 : ℝ) * Real.exp 9 * I0) := by gcongr
      _ ≤ C₃ * (1 + x) ^ (-3 : ℝ) := by
          rw [show 1 / (2 * π) * (8 * (1 + x) ^ (-3 : ℝ) * Real.exp 9 * I0) =
            (8 * (1 / (2 * π) * Real.exp 9 * I0)) * (1 + x) ^ (-3 : ℝ) by ring]
          gcongr; dsimp only [C₃]; linarith

lemma sum_Ico_rpow_neg_two_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K + 1 ≤ N) :
    (∑ m ∈ Finset.Ico (K + 1) N, (m : ℝ) ^ (-2 : ℝ)) ≤ 1 / (K : ℝ) := by
  have htele : ∀ m ∈ Finset.Ico (K + 1) N,
      (m : ℝ) ^ (-2 : ℝ) ≤ 1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ) := fun m hm ↦ by
    have hKm : K + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have h1m : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1m
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub h1m, Nat.cast_one]
    rw [Real.rpow_neg hm_pos.le, Real.rpow_two, ← one_div, hcast,
      div_sub_div _ _ (by exact_mod_cast (by omega : m - 1 ≠ 0)) hm_pos.ne',
      show (1 : ℝ) * m - ((m : ℝ) - 1) * 1 = 1 by ring]
    have h1ltm : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hm_pos) (by nlinarith)
  have htel_eq : ∀ M : ℕ, K + 1 ≤ M →
      ∑ m ∈ Finset.Ico (K + 1) M, (1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ)) =
        1 / (K : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have : (m + 1 - 1 : ℕ) = m := by omega
      rw [this]; ring
  calc ∑ m ∈ Finset.Ico (K + 1) N, (m : ℝ) ^ (-2 : ℝ)
      ≤ ∑ m ∈ Finset.Ico (K + 1) N, (1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ)) :=
        Finset.sum_le_sum htele
    _ = 1 / (K : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) := htel_eq N hKN
    _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) by positivity]

lemma sum_Icc_rpow_le {M : ℕ} {γ : ℝ} (hγ0 : -1 < γ) :
    (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ) ≤
      (1 + 1 / (γ + 1)) * (max 1 (M : ℝ)) ^ (γ + 1) := by
  by_cases hM : M = 0
  · subst hM
    have h0 : Finset.Icc 1 0 = ∅ := by ext m; simp
    rw [h0, Finset.sum_empty]
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith)))
      (Real.rpow_nonneg (by norm_num) _)
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hM_ge : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
    have hM_pos : (0 : ℝ) < M := by linarith
    rw [max_eq_right hM_ge]
    by_cases hγ_pos : 0 ≤ γ
    · calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ
          ≤ ∑ _m ∈ Finset.Icc 1 M, (M : ℝ) ^ γ :=
            Finset.sum_le_sum fun m hm ↦ by
              have hmM : (m : ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
              exact Real.rpow_le_rpow (Nat.cast_nonneg m) hmM hγ_pos
        _ = (M : ℝ) * (M : ℝ) ^ γ := by rw [Finset.sum_const, Nat.card_Icc]; simp
        _ = (M : ℝ) ^ (γ + 1) := by
            rw [mul_comm, ← Real.rpow_add_one hM_pos.ne']
        _ = 1 * (M : ℝ) ^ (γ + 1) := (one_mul _).symm
        _ ≤ (1 + 1 / (γ + 1)) * (M : ℝ) ^ (γ + 1) := by
            gcongr; linarith [div_pos zero_lt_one (by linarith : 0 < γ + 1)]
    · push Not at hγ_pos
      have h1 : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ) =
          1 + ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ γ := by
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      have hterm : ∀ m ∈ Finset.Icc 2 M, (m : ℝ) ^ γ ≤
          ((m : ℝ) ^ (γ + 1) - (((m - 1 : ℕ) : ℝ)) ^ (γ + 1)) / (γ + 1) := fun m hm ↦ by
        have h2m : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmm1_lt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
        have hdiff : ∀ x ∈ Set.Icc (((m - 1 : ℕ) : ℝ)) (m : ℝ),
            HasDerivAt (fun t : ℝ ↦ t ^ (γ + 1)) ((γ + 1) * x ^ γ) x := fun x hx ↦ by
          have hx_pos : 0 < x := lt_of_lt_of_le hmm1_pos hx.1
          simpa [add_sub_cancel_right] using
            (hasDerivAt_id x).rpow_const (p := γ + 1) (Or.inl hx_pos.ne')
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (γ + 1))
          (fun t : ℝ ↦ (γ + 1) * t ^ γ) hmm1_lt
          (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
        have hc_pos : 0 < c := lt_trans hmm1_pos hc.1
        have hpow_le : (m : ℝ) ^ γ ≤ c ^ γ :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hγ_pos.le
        have hsub1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub hm1, Nat.cast_one]; ring
        rw [hsub1, div_one] at hmv
        rw [le_div_iff₀ (by linarith), mul_comm, ← hmv]
        exact mul_le_mul_of_nonneg_left hpow_le (by linarith)
      have htele : ∑ m ∈ Finset.Icc 2 M,
          ((m : ℝ) ^ (γ + 1) - (((m - 1 : ℕ) : ℝ)) ^ (γ + 1)) / (γ + 1) ≤
          (M : ℝ) ^ (γ + 1) / (γ + 1) := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have htel_eq : ∀ K : ℕ, 1 ≤ K →
            ∑ m ∈ Finset.Icc 2 K, ((m : ℝ) ^ (γ + 1) - (((m - 1 : ℕ) : ℝ)) ^ (γ + 1)) =
              (K : ℝ) ^ (γ + 1) - 1 := by
          intro K hK; induction K, hK using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ih]
            have : (k + 1 - 1 : ℕ) = k := by omega
            rw [this]; ring
        rw [htel_eq M hM1]; linarith
      have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ (γ + 1) := Real.one_le_rpow hM_ge (by linarith)
      have hsum_le : ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ γ ≤ (M : ℝ) ^ (γ + 1) / (γ + 1) :=
        (Finset.sum_le_sum hterm).trans htele
      calc (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ)
          = 1 + ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ γ := h1
        _ ≤ (M : ℝ) ^ (γ + 1) + (M : ℝ) ^ (γ + 1) / (γ + 1) := add_le_add h1_le hsum_le
        _ = (1 + 1 / (γ + 1)) * (M : ℝ) ^ (γ + 1) := by ring

lemma one_add_log_le_div_rpow' {x δ : ℝ} (hx : 1 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 + Real.log x ≤ (2 / δ) * x ^ δ := by
  have hx0 : 0 < x := by linarith
  have h2 : Real.log x ≤ (1 / δ) * x ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ0, Real.rpow_def_of_pos hx0]
    linarith [Real.add_one_le_exp (Real.log x * δ)]
  have h3 : (1 : ℝ) ≤ (1 / δ) * x ^ δ := by
    calc (1 : ℝ) ≤ (1 / δ) * 1 := by rw [mul_one, one_le_div hδ0]; exact hδ1
      _ ≤ (1 / δ) * x ^ δ := by gcongr; exact Real.one_le_rpow hx hδ0.le
  rw [show (2 / δ) * x ^ δ = (1 / δ) * x ^ δ + (1 / δ) * x ^ δ by ring]
  exact add_le_add h3 h2


end RiemannZeta

end Papers.arxiv_2212_01411

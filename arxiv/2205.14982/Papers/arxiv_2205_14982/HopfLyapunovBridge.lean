module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.HopfNormalForm
public import PaperLib.Analysis.Bifurcation.HopfNormalForm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Lyapunov Coefficient Bridge and Polar Slope Trigonometric Integrals

Bridges `Papers.arxiv_2205_14982.planarHopfCubicCoeff` (used to evaluate the atherosclerosis
Hopf criticality coefficient `matcontHopfAlpha` rationally in `AtheroHopfAndPDE` and
`BifurcationAnalysis`) to `PaperLib`'s `Bifurcation.hopfFirstLyapunov`, together with the
canonical skew-symmetric reduction, a second-order 1D Taylor remainder bound, and the `[0, 2π]`
trigonometric integrals appearing in the first and second radial derivatives of the polar return
map.
-/

public section

namespace Papers.arxiv_2205_14982

open Asymptotics Filter Matrix Metric ODE Set Topology
open scoped ContDiff

/-! ### 1. Trigonometric Integrals on `[0, 2π]` and Second-Order Taylor Remainder -/

private lemma integral_two_pi_eq_zero_of_hasDerivAt (F : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ θ, HasDerivAt F (f θ) θ)
    (hper : F (2 * Real.pi) = F 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    (hf.intervalIntegrable 0 (2 * Real.pi)), hper, sub_self]

private lemma integral_cos_pow_three :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ Real.sin θ - (1 / 3 : ℝ) * Real.sin θ ^ 3)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  have h1 := (Real.hasDerivAt_sin θ).sub
    ((((Real.hasDerivAt_sin θ).pow 3).const_mul (1 / 3 : ℝ)))
  convert h1 using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  have hcs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  rw [hcs]; ring

private lemma integral_cos_sq_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (-1 / 3 : ℝ) * Real.cos θ ^ 3)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_cos θ).pow 3).const_mul (-1 / 3 : ℝ)) using 1
  ring

private lemma integral_cos_mul_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 2 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (1 / 3 : ℝ) * Real.sin θ ^ 3)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_sin θ).pow 3).const_mul (1 / 3 : ℝ)) using 1
  ring

private lemma integral_sin_pow_three :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ -Real.cos θ + (1 / 3 : ℝ) * Real.cos θ ^ 3)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  have h1 := (Real.hasDerivAt_cos θ).neg.add
    (((Real.hasDerivAt_cos θ).pow 3).const_mul (1 / 3 : ℝ))
  convert h1 using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  rw [hcs]; ring

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hF : ∀ θ : ℝ, HasDerivAt (fun t ↦ t / 2 + Real.cos t * Real.sin t / 2)
      (Real.cos θ ^ 2) θ := fun θ ↦ by
    have h1 := ((hasDerivAt_id θ).div_const 2).add
      ((((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ))).div_const 2)
    have hcs : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
      rw [← sq]; exact eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
    have hc : Real.cos θ * Real.cos θ = Real.cos θ ^ 2 := (sq _).symm
    exact (h1.congr_deriv (by rw [neg_mul, hcs, hc]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable 0 (2 * Real.pi))]
  simp

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have h_eq : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 := by
    ext θ; linarith [Real.sin_sq_add_cos_sq θ]
  rw [h_eq, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, integral_cos_sq_two_pi]
  ring

private lemma integral_cos_pow_four :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
  have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (4 * Real.cos θ ^ 4 - 3 * Real.cos θ ^ 2) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ Real.cos θ ^ 3 * Real.sin θ)
      (by fun_prop) (fun θ ↦ ?_) (by simp)
    have h1 := ((Real.hasDerivAt_cos θ).pow 3).mul (Real.hasDerivAt_sin θ)
    convert h1 using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, Pi.pow_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ 4 * Real.cos θ ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ 3 * Real.cos θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_two_pi] at h0
  linarith

private lemma integral_sin_pow_four :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4 = 3 * Real.pi / 4 := by
  have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (3 * Real.sin θ ^ 2 - 4 * Real.sin θ ^ 4) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ Real.cos θ * Real.sin θ ^ 3)
      (by fun_prop) (fun θ ↦ ?_) (by simp)
    have h1 := (Real.hasDerivAt_cos θ).mul ((Real.hasDerivAt_sin θ).pow 3)
    convert h1 using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, Pi.pow_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ 3 * Real.sin θ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ 4 * Real.sin θ ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_two_pi] at h0
  linarith

private lemma integral_cos_sq_mul_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 4 := by
  have h_eq : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) =
      fun θ ↦ Real.cos θ ^ 2 - Real.cos θ ^ 4 := by
    ext θ; nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h_eq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 4).intervalIntegrable _ _),
    integral_cos_sq_two_pi, integral_cos_pow_four]
  ring

private lemma integral_cos_pow_three_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 * Real.sin θ = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (-1 / 4 : ℝ) * Real.cos θ ^ 4)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_cos θ).pow 4).const_mul (-1 / 4 : ℝ)) using 1
  ring

private lemma integral_cos_mul_sin_pow_three :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 3 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (1 / 4 : ℝ) * Real.sin θ ^ 4)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_sin θ).pow 4).const_mul (1 / 4 : ℝ)) using 1
  ring

private lemma integral_cos_pow_six :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 6 = 5 * Real.pi / 8 := by
  have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (6 * Real.cos θ ^ 6 - 5 * Real.cos θ ^ 4) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ Real.cos θ ^ 5 * Real.sin θ)
      (by fun_prop) (fun θ ↦ ?_) (by simp)
    have h1 := ((Real.hasDerivAt_cos θ).pow 5).mul (Real.hasDerivAt_sin θ)
    convert h1 using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, Pi.pow_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ ^ 2)]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ 6 * Real.cos θ ^ 6).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ 5 * Real.cos θ ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pow_four] at h0
  linarith

private lemma integral_sin_pow_six :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 6 = 5 * Real.pi / 8 := by
  have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (5 * Real.sin θ ^ 4 - 6 * Real.sin θ ^ 6) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ Real.cos θ * Real.sin θ ^ 5)
      (by fun_prop) (fun θ ↦ ?_) (by simp)
    have h1 := (Real.hasDerivAt_cos θ).mul ((Real.hasDerivAt_sin θ).pow 5)
    convert h1 using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, Pi.pow_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ ^ 2)]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ 5 * Real.sin θ ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ 6 * Real.sin θ ^ 6).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pow_four] at h0
  linarith

private lemma integral_cos_pow_four_mul_sin_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 * Real.sin θ ^ 2 = Real.pi / 8 := by
  have h_eq : (fun θ : ℝ ↦ Real.cos θ ^ 4 * Real.sin θ ^ 2) =
      fun θ ↦ Real.cos θ ^ 4 - Real.cos θ ^ 6 := by
    ext θ; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ ^ 2)]
  rw [h_eq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 6).intervalIntegrable _ _),
    integral_cos_pow_four, integral_cos_pow_six]
  ring

private lemma integral_cos_sq_mul_sin_pow_four :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 4 = Real.pi / 8 := by
  have h_eq : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 4) =
      fun θ ↦ Real.sin θ ^ 4 - Real.sin θ ^ 6 := by
    ext θ; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ ^ 2)]
  rw [h_eq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 6).intervalIntegrable _ _),
    integral_sin_pow_four, integral_sin_pow_six]
  ring

private lemma integral_cos_pow_five_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 5 * Real.sin θ = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (-1 / 6 : ℝ) * Real.cos θ ^ 6)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_cos θ).pow 6).const_mul (-1 / 6 : ℝ)) using 1
  ring

private lemma integral_cos_mul_sin_pow_five :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 5 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt (fun θ ↦ (1 / 6 : ℝ) * Real.sin θ ^ 6)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  convert (((Real.hasDerivAt_sin θ).pow 6).const_mul (1 / 6 : ℝ)) using 1
  ring

private lemma integral_cos_pow_three_mul_sin_pow_three :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 * Real.sin θ ^ 3 = 0 := by
  refine integral_two_pi_eq_zero_of_hasDerivAt
    (fun θ ↦ (1 / 6 : ℝ) * Real.cos θ ^ 6 - (1 / 4 : ℝ) * Real.cos θ ^ 4)
    (by fun_prop) (fun θ ↦ ?_) (by simp)
  have h1 := (((Real.hasDerivAt_cos θ).pow 6).const_mul (1 / 6 : ℝ)).sub
    (((Real.hasDerivAt_cos θ).pow 4).const_mul (1 / 4 : ℝ))
  convert h1 using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  have hcs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  rw [show Real.sin θ ^ 3 = Real.sin θ ^ 2 * Real.sin θ by ring, hcs]
  ring

/-- Second-order 1D Taylor remainder bound with uniform second-derivative oscillation `ε` on
`Icc a b` (`a ≤ 0 ≤ b`). -/
theorem taylor_two_bound_of_hasDerivAt {g g' g'' : ℝ → ℝ} {a b ε : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (h0 : g 0 = 0)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hbd : ∀ t ∈ Icc a b, |g'' t - g'' 0| ≤ ε)
    {r : ℝ} (hr : r ∈ Icc a b) :
    |g r - (g' 0 * r + g'' 0 / 2 * r ^ 2)| ≤ ε / 2 * r ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ g t - (g' 0 * t + g'' 0 / 2 * t ^ 2)
  let h' : ℝ → ℝ := fun t ↦ g' t - (g' 0 + g'' 0 * t)
  have hh0 : h 0 = 0 := by simp [h, h0]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh_deriv : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t := fun t ht ↦ by
    refine ((hg' t ht).sub (((hasDerivAt_id t).const_mul (g' 0)).add
      ((hasDerivAt_pow 2 t).const_mul (g'' 0 / 2)))).congr_deriv ?_
    dsimp only [h']
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hh'_deriv : ∀ t ∈ Icc a b, HasDerivAt h' (g'' t - g'' 0) t := fun t ht ↦ by
    refine ((hg'' t ht).sub ((hasDerivAt_const t (g' 0)).add
      ((hasDerivAt_id t).const_mul (g'' 0)))).congr_deriv ?_
    ring
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [h0]
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hbd 0 ⟨ha, hb⟩)
  rcases hr0.lt_or_gt with hr_neg | hr_pos
  · have hsub1 : Icc r 0 ⊆ Icc a b := Icc_subset_Icc hr.1 hb
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' hr_neg
      (fun t ht ↦ (hh_deriv t (hsub1 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh_deriv t (hsub1 (Ioo_subset_Icc_self ht)))
      (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t)
      (continuousOn_pow 2) (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
    have hsub2 : Icc c 0 ⊆ Icc a b := Icc_subset_Icc (hr.1.trans hc.1.le) hb
    obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope h' (fun t ↦ g'' t - g'' 0) hc.2
      (fun t ht ↦ (hh'_deriv t (hsub2 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh'_deriv t (hsub2 (Ioo_subset_Icc_self ht)))
    have hd_icc : d ∈ Icc a b := hsub2 (Ioo_subset_Icc_self hd)
    have h_eq : h r = r ^ 2 / 2 * (g'' d - g'' 0) := by
      have h1 : (h 0 - h r) * (2 * c) = h' c * (0 ^ 2 - r ^ 2) := by
        linear_combination -hratio
      have h2 : h' 0 - h' c = (g'' d - g'' 0) * (0 - c) := by
        rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hc.2.ne')] at hslope; linarith
      rw [hh0, zero_sub] at h1
      rw [hh'0, zero_sub] at h2
      have h3 : h' c = (g'' d - g'' 0) * c := by linarith
      rw [h3] at h1
      have hc2 : 2 * c ≠ 0 := by linarith [hc.2]
      apply mul_right_cancel₀ hc2
      calc h r * (2 * c) = -(-h r * (2 * c)) := by ring
        _ = -((g'' d - g'' 0) * c * (0 ^ 2 - r ^ 2)) := by rw [h1]
        _ = (r ^ 2 / 2 * (g'' d - g'' 0)) * (2 * c) := by ring
    change |h r| ≤ ε / 2 * r ^ 2
    rw [h_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc r ^ 2 / 2 * |g'' d - g'' 0| ≤ r ^ 2 / 2 * ε :=
          mul_le_mul_of_nonneg_left (hbd d hd_icc) (by positivity)
      _ = ε / 2 * r ^ 2 := by ring
  · have hsub1 : Icc 0 r ⊆ Icc a b := Icc_subset_Icc ha hr.2
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' hr_pos
      (fun t ht ↦ (hh_deriv t (hsub1 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh_deriv t (hsub1 (Ioo_subset_Icc_self ht)))
      (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t)
      (continuousOn_pow 2) (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
    have hsub2 : Icc 0 c ⊆ Icc a b := Icc_subset_Icc ha (hc.2.le.trans hr.2)
    obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope h' (fun t ↦ g'' t - g'' 0) hc.1
      (fun t ht ↦ (hh'_deriv t (hsub2 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh'_deriv t (hsub2 (Ioo_subset_Icc_self ht)))
    have hd_icc : d ∈ Icc a b := hsub2 (Ioo_subset_Icc_self hd)
    have h_eq : h r = r ^ 2 / 2 * (g'' d - g'' 0) := by
      have h1 : (h r - h 0) * (2 * c) = h' c * (r ^ 2 - 0 ^ 2) := by
        linear_combination -hratio
      have h2 : h' c - h' 0 = (g'' d - g'' 0) * (c - 0) := by
        rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hc.1.ne')] at hslope; linarith
      rw [hh0, sub_zero] at h1
      rw [hh'0, sub_zero] at h2
      have h3 : h' c = (g'' d - g'' 0) * c := by linarith
      rw [h3] at h1
      have hc2 : 2 * c ≠ 0 := by linarith [hc.1]
      apply mul_right_cancel₀ hc2
      calc h r * (2 * c) = (g'' d - g'' 0) * c * (r ^ 2 - 0 ^ 2) := h1
        _ = (r ^ 2 / 2 * (g'' d - g'' 0)) * (2 * c) := by ring
    change |h r| ≤ ε / 2 * r ^ 2
    rw [h_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc r ^ 2 / 2 * |g'' d - g'' 0| ≤ r ^ 2 / 2 * ε :=
          mul_le_mul_of_nonneg_left (hbd d hd_icc) (by positivity)
      _ = ε / 2 * r ^ 2 := by ring

/-- Integral over `[0, 2π]` of the linear-in-`r` polar slope Taylor coefficient vanishes. -/
theorem integral_polarSlope_first_deriv (ω₀ a20 a11 a02 b20 b11 b02 : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
       Real.sin θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))) / ω₀ = 0 := by
  let c3 : ℝ := a20 / (2 * ω₀)
  let c21 : ℝ := (2 * a11 + b20) / (2 * ω₀)
  let c12 : ℝ := (a02 + 2 * b11) / (2 * ω₀)
  let s3 : ℝ := b02 / (2 * ω₀)
  have h_eq : (fun θ : ℝ ↦
      (Real.cos θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
       Real.sin θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))) / ω₀) =
      fun θ ↦ c3 * Real.cos θ ^ 3 + c21 * (Real.cos θ ^ 2 * Real.sin θ) +
        c12 * (Real.cos θ * Real.sin θ ^ 2) + s3 * Real.sin θ ^ 3 := by
    ext θ; dsimp [c3, c21, c12, s3]; ring
  rw [h_eq]
  have i1 : IntervalIntegrable (fun θ ↦ c3 * Real.cos θ ^ 3) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 3)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ c21 * (Real.cos θ ^ 2 * Real.sin θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Real.continuous_cos.pow 2).mul Real.continuous_sin)).intervalIntegrable
      _ _
  have i3 : IntervalIntegrable (fun θ ↦ c12 * (Real.cos θ * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.mul (Real.continuous_sin.pow 2))).intervalIntegrable
      _ _
  have i4 : IntervalIntegrable (fun θ ↦ s3 * Real.sin θ ^ 3) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pow_three, integral_cos_sq_mul_sin, integral_cos_mul_sin_sq,
    integral_sin_pow_three]
  ring

/-- Integral over `[0, 2π]` of half the second radial derivative of `polarSlope` evaluates to
`(2π / ω₀)` times the canonical first Lyapunov formula. -/
theorem integral_polarSlope_second_deriv {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      let P2 := 2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)
      let Q2 := 2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2)
      let R₁ := Real.cos θ * P2 + Real.sin θ * Q2
      let Θ₁ := -Real.sin θ * P2 + Real.cos θ * Q2
      let R₂ := Real.cos θ * (6⁻¹ * (a30 * Real.cos θ ^ 3 + 3 * a21 * Real.cos θ ^ 2 * Real.sin θ +
          3 * a12 * Real.cos θ * Real.sin θ ^ 2 + a03 * Real.sin θ ^ 3)) +
        Real.sin θ * (6⁻¹ * (b30 * Real.cos θ ^ 3 + 3 * b21 * Real.cos θ ^ 2 * Real.sin θ +
          3 * b12 * Real.cos θ * Real.sin θ ^ 2 + b03 * Real.sin θ ^ 3))
      (R₂ / ω₀ - R₁ * Θ₁ / ω₀ ^ 2)) =
      (2 * Real.pi / ω₀) *
        ((a30 + a12 + b21 + b03) / 16 +
          (a11 * (a20 + a02) - b11 * (b20 + b02) - a20 * b20 + a02 * b02) / (16 * ω₀)) := by
  have h_decomp : (fun θ : ℝ ↦
      (Real.cos θ * (6⁻¹ * (a30 * Real.cos θ ^ 3 + 3 * a21 * Real.cos θ ^ 2 * Real.sin θ +
          3 * a12 * Real.cos θ * Real.sin θ ^ 2 + a03 * Real.sin θ ^ 3)) +
        Real.sin θ * (6⁻¹ * (b30 * Real.cos θ ^ 3 + 3 * b21 * Real.cos θ ^ 2 * Real.sin θ +
          3 * b12 * Real.cos θ * Real.sin θ ^ 2 + b03 * Real.sin θ ^ 3))) / ω₀ -
      (Real.cos θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
       Real.sin θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))) *
      (-Real.sin θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
       Real.cos θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))) / ω₀ ^ 2) =
      fun θ ↦
        (a30 / (6 * ω₀)) * Real.cos θ ^ 4 +
        ((3 * a21 + b30) / (6 * ω₀)) * (Real.cos θ ^ 3 * Real.sin θ) +
        ((a12 + b21) / (2 * ω₀)) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
        ((a03 + 3 * b12) / (6 * ω₀)) * (Real.cos θ * Real.sin θ ^ 3) +
        (b03 / (6 * ω₀)) * Real.sin θ ^ 4 +
        (-a20 * b20 / (4 * ω₀ ^ 2)) * Real.cos θ ^ 6 +
        ((a20 ^ 2 - b20 ^ 2 - 2 * a11 * b20 - 2 * a20 * b11) / (4 * ω₀ ^ 2)) *
          (Real.cos θ ^ 5 * Real.sin θ) +
        ((4 * a11 * a20 - 4 * b11 * b20 + a20 * b20 - 4 * a11 * b11 - a20 * b02 - a02 * b20) /
          (4 * ω₀ ^ 2)) * (Real.cos θ ^ 4 * Real.sin θ ^ 2) +
        ((4 * a11 ^ 2 - 4 * b11 ^ 2 + 2 * a20 * a02 - 2 * b20 * b02 +
          2 * a11 * b20 + 2 * a20 * b11 - 2 * a02 * b11 - 2 * a11 * b02) /
          (4 * ω₀ ^ 2)) * (Real.cos θ ^ 3 * Real.sin θ ^ 3) +
        ((4 * a11 * a02 - 4 * b11 * b02 + 4 * a11 * b11 + a20 * b02 + a02 * b20 - a02 * b02) /
          (4 * ω₀ ^ 2)) * (Real.cos θ ^ 2 * Real.sin θ ^ 4) +
        ((a02 ^ 2 - b02 ^ 2 + 2 * a11 * b02 + 2 * a02 * b11) / (4 * ω₀ ^ 2)) *
          (Real.cos θ * Real.sin θ ^ 5) +
        (a02 * b02 / (4 * ω₀ ^ 2)) * Real.sin θ ^ 6 := by
    ext θ; ring
  dsimp only
  rw [h_decomp]
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  repeat rw [intervalIntegral.integral_const_mul]
  rw [integral_cos_pow_four, integral_cos_pow_three_mul_sin, integral_cos_sq_mul_sin_sq,
    integral_cos_mul_sin_pow_three, integral_sin_pow_four, integral_cos_pow_six,
    integral_cos_pow_five_mul_sin, integral_cos_pow_four_mul_sin_sq,
    integral_cos_pow_three_mul_sin_pow_three, integral_cos_sq_mul_sin_pow_four,
    integral_cos_mul_sin_pow_five, integral_sin_pow_six]
  field_simp [hω₀]
  ring

/-! ### 2. First Lyapunov Coefficient Bridge (`hopfFirstLyapunov` vs `planarHopfCubicCoeff`) -/

private lemma deriv_fst_slice_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u ↦ f (u, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  have hmap : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hf.hasFDerivAt.comp_hasDerivAt p.1 hmap

private lemma deriv_snd_slice_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun w ↦ f (p.1, w)) (fderiv ℝ f p (0, 1)) p.2 := by
  have hmap : HasDerivAt (fun w : ℝ ↦ (p.1, w)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hf.hasFDerivAt.comp_hasDerivAt p.2 hmap

private lemma hasDerivAt_fst_slice {g : ℝ × ℝ → ℝ} {g' : (ℝ × ℝ) →L[ℝ] ℝ} {u₀ w₀ : ℝ}
    (hg : HasFDerivAt g g' (u₀, w₀)) :
    HasDerivAt (fun u ↦ g (u, w₀)) (g' (1, 0)) u₀ := by
  have hmap : HasDerivAt (fun u : ℝ ↦ (u, w₀)) (1, 0) u₀ :=
    (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ w₀)
  exact hg.comp_hasDerivAt u₀ hmap

private lemma hasDerivAt_snd_slice {g : ℝ × ℝ → ℝ} {g' : (ℝ × ℝ) →L[ℝ] ℝ} {u₀ w₀ : ℝ}
    (hg : HasFDerivAt g g' (u₀, w₀)) :
    HasDerivAt (fun w ↦ g (u₀, w)) (g' (0, 1)) w₀ := by
  have hmap : HasDerivAt (fun w : ℝ ↦ (u₀, w)) (0, 1) w₀ :=
    (hasDerivAt_const w₀ u₀).prodMk (hasDerivAt_id w₀)
  exact hg.comp_hasDerivAt w₀ hmap

private lemma hasFDerivAt_fderiv_apply {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (v : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ fderiv ℝ f q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p)) p := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (m := 1) (by decide)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p := hf1.differentiableAt (by decide)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdiff.hasFDerivAt

private lemma hasFDerivAt_fderiv2_apply {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 3 f p) (v₁ v₂ : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ fderiv ℝ (fderiv ℝ f) q v₁ v₂)
      ((ContinuousLinearMap.apply ℝ ℝ v₂).comp
        ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v₁).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p))) p := by
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) p := hf.fderiv_right (m := 2) (by decide)
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) p := hf1.fderiv_right (m := 1) (by decide)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) p := hf2.differentiableAt (by decide)
  exact ((ContinuousLinearMap.apply ℝ ℝ v₂).comp
    (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v₁)).hasFDerivAt.comp p hdiff.hasFDerivAt

private lemma fderiv_fderiv_apply_eq_iteratedFDeriv2 {f : ℝ × ℝ → ℝ} (p v₁ v₂ : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) p v₁ v₂ = iteratedFDeriv ℝ 2 f p ![v₁, v₂] := by
  rw [iteratedFDeriv_two_apply]
  rfl

private lemma fderiv3_apply_eq_iteratedFDeriv3 {f : ℝ × ℝ → ℝ} (p v₁ v₂ v₃ : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p v₁ v₂ v₃ =
      iteratedFDeriv ℝ 3 f p ![v₁, v₂, v₃] := by
  symm
  simp [iteratedFDeriv_succ_apply_right, Fin.init]

private lemma pderiv_eq_iteratedFDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 3 f (0, 0)) :
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    pderiv20 f = iteratedFDeriv ℝ 2 f (0, 0) ![e₁, e₁] ∧
    pderiv11 f = iteratedFDeriv ℝ 2 f (0, 0) ![e₁, e₂] ∧
    pderiv02 f = iteratedFDeriv ℝ 2 f (0, 0) ![e₂, e₂] ∧
    pderiv30 f = iteratedFDeriv ℝ 3 f (0, 0) ![e₁, e₁, e₁] ∧
    pderiv21 f = iteratedFDeriv ℝ 3 f (0, 0) ![e₁, e₁, e₂] ∧
    pderiv12 f = iteratedFDeriv ℝ 3 f (0, 0) ![e₁, e₂, e₂] ∧
    pderiv03 f = iteratedFDeriv ℝ 3 f (0, 0) ![e₂, e₂, e₂] := by
  intro e₁ e₂
  have hf_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 3 f q :=
    hf.eventually (by decide)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hf_ev
  have hmem_c3 : ∀ {q : ℝ × ℝ}, q ∈ Metric.ball (0, 0) r → ContDiffAt ℝ 3 f q :=
    fun hq ↦ hball hq
  have hmem_c2 : ∀ {q : ℝ × ℝ}, q ∈ Metric.ball (0, 0) r → ContDiffAt ℝ 2 f q :=
    fun hq ↦ (hmem_c3 hq).of_le (by decide)
  have hmem_d1 : ∀ {q : ℝ × ℝ}, q ∈ Metric.ball (0, 0) r → DifferentiableAt ℝ f q :=
    fun hq ↦ (hmem_c3 hq).differentiableAt (by decide)
  have hu_mem : ∀ᶠ u in 𝓝 (0 : ℝ), (u, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hu hr
  have hw_mem : ∀ᶠ w in 𝓝 (0 : ℝ), ((0 : ℝ), w) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with w hw
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hr hw
  have hd1_u : deriv (fun u ↦ f (u, 0)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ fderiv ℝ f (u, 0) e₁ := by
    filter_upwards [hu_mem] with u hu
    exact (deriv_fst_slice_eq (hmem_d1 hu)).deriv
  have hd1_w : (fun u ↦ deriv (fun w ↦ f (u, w)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ fderiv ℝ f (u, 0) e₂ := by
    filter_upwards [hu_mem] with u hu
    exact (deriv_snd_slice_eq (hmem_d1 hu)).deriv
  have hd1_w0 : deriv (fun w ↦ f (0, w)) =ᶠ[𝓝 (0 : ℝ)] fun w ↦ fderiv ℝ f (0, w) e₂ := by
    filter_upwards [hw_mem] with w hw
    exact (deriv_snd_slice_eq (hmem_d1 hw)).deriv
  have hd2_u : deriv (fun u ↦ fderiv ℝ f (u, 0) e₁) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ fderiv ℝ (fderiv ℝ f) (u, 0) e₁ e₁ := by
    filter_upwards [hu_mem] with u hu
    exact (hasDerivAt_fst_slice (hasFDerivAt_fderiv_apply (hmem_c2 hu) e₁)).deriv
  have hd2_ue₂ : deriv (fun u ↦ fderiv ℝ f (u, 0) e₂) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ fderiv ℝ (fderiv ℝ f) (u, 0) e₁ e₂ := by
    filter_upwards [hu_mem] with u hu
    exact (hasDerivAt_fst_slice (hasFDerivAt_fderiv_apply (hmem_c2 hu) e₂)).deriv
  have hd2_w0 : deriv (fun w ↦ fderiv ℝ f (0, w) e₂) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ fderiv ℝ (fderiv ℝ f) (0, w) e₂ e₂ := by
    filter_upwards [hw_mem] with w hw
    exact (hasDerivAt_snd_slice (hasFDerivAt_fderiv_apply (hmem_c2 hw) e₂)).deriv
  have hd2_w_at_u : (fun u ↦ deriv (deriv (fun w ↦ f (u, w))) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ fderiv ℝ (fderiv ℝ f) (u, 0) e₂ e₂ := by
    filter_upwards [hu_mem] with u hu
    have hu_abs : dist u 0 < r := by
      have hu_b := Metric.mem_ball.mp hu
      rw [Prod.dist_eq] at hu_b
      exact (le_max_left _ _).trans_lt hu_b
    have hslice : deriv (fun w ↦ f (u, w)) =ᶠ[𝓝 (0 : ℝ)] fun w ↦ fderiv ℝ f (u, w) e₂ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with w hw
      have hmem : (u, w) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu_abs hw
      exact (deriv_snd_slice_eq (hmem_d1 hmem)).deriv
    rw [hslice.deriv_eq]
    exact (hasDerivAt_snd_slice (hasFDerivAt_fderiv_apply (hmem_c2 hu) e₂)).deriv
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r :=
    Metric.mem_ball_self hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change deriv (deriv (fun u ↦ f (u, 0))) 0 = _
    rw [hd1_u.deriv_eq, hd2_u.self_of_nhds]
    dsimp only
    rw [fderiv_fderiv_apply_eq_iteratedFDeriv2]
  · change deriv (fun u ↦ deriv (fun w ↦ f (u, w)) 0) 0 = _
    rw [hd1_w.deriv_eq, hd2_ue₂.self_of_nhds]
    dsimp only
    rw [fderiv_fderiv_apply_eq_iteratedFDeriv2]
  · change deriv (deriv (fun w ↦ f (0, w))) 0 = _
    rw [hd1_w0.deriv_eq, hd2_w0.self_of_nhds]
    dsimp only
    rw [fderiv_fderiv_apply_eq_iteratedFDeriv2]
  · change deriv (deriv (deriv (fun u ↦ f (u, 0)))) 0 = _
    rw [hd1_u.deriv.deriv_eq, hd2_u.deriv_eq]
    have hcomp := (hasDerivAt_fst_slice (hasFDerivAt_fderiv2_apply (hmem_c3 h0_mem) e₁ e₁)).deriv
    simpa [fderiv3_apply_eq_iteratedFDeriv3] using hcomp
  · change deriv (deriv (fun u ↦ deriv (fun w ↦ f (u, w)) 0)) 0 = _
    rw [hd1_w.deriv.deriv_eq, hd2_ue₂.deriv_eq]
    have hcomp := (hasDerivAt_fst_slice (hasFDerivAt_fderiv2_apply (hmem_c3 h0_mem) e₁ e₂)).deriv
    simpa [fderiv3_apply_eq_iteratedFDeriv3] using hcomp
  · change deriv (fun u ↦ deriv (deriv (fun w ↦ f (u, w))) 0) 0 = _
    rw [hd2_w_at_u.deriv_eq]
    have hcomp := (hasDerivAt_fst_slice (hasFDerivAt_fderiv2_apply (hmem_c3 h0_mem) e₂ e₂)).deriv
    simpa [fderiv3_apply_eq_iteratedFDeriv3] using hcomp
  · change deriv (deriv (deriv (fun w ↦ f (0, w)))) 0 = _
    rw [hd1_w0.deriv.deriv_eq, hd2_w0.deriv_eq]
    have hcomp := (hasDerivAt_snd_slice (hasFDerivAt_fderiv2_apply (hmem_c3 h0_mem) e₂ e₂)).deriv
    simpa [fderiv3_apply_eq_iteratedFDeriv3] using hcomp

private lemma hopfTransformedField_eq_smul_hopfNormalFormField
    (V : (ℝ × ℝ) → (ℝ × ℝ)) (q₀ : ℝ × ℝ) {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < J.det) (htr : J.trace = 0) (h01 : J 0 1 ≠ 0) (uw : ℝ × ℝ) :
    hopfTransformedField V q₀ (J 0 0) (J 0 1) (Real.sqrt J.det) uw =
      (J 0 1) • Bifurcation.hopfNormalFormField V q₀ hdet htr ((J 0 1)⁻¹ • uw) := by
  let S := Bifurcation.hopfNormalFormLinearEquiv hdet htr
  have hom : Real.sqrt J.det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hS_arg : S ((J 0 1)⁻¹ • uw) =
      (uw.1, -(J 0 0 / J 0 1) * uw.1 - (Real.sqrt J.det / J 0 1) * uw.2) := by
    rw [Bifurcation.hopfNormalFormLinearEquiv_apply]
    ext <;> dsimp <;> field_simp [h01]
  have hS_symm : ∀ v : ℝ × ℝ,
      (J 0 1) • S.symm v = (v.1, -(J 0 0 * v.1 + J 0 1 * v.2) / Real.sqrt J.det) := by
    intro v
    rcases S.surjective v with ⟨⟨w₁, w₂⟩, rfl⟩
    rw [S.symm_apply_apply, Bifurcation.hopfNormalFormLinearEquiv_apply]
    simp only [Prod.smul_mk, smul_eq_mul]
    ext
    · rfl
    · dsimp; field_simp [hom]; ring
  rw [hopfTransformedField_apply, Bifurcation.hopfNormalFormField_apply, hS_arg, hS_symm]
  dsimp [hopfChart_def]
  have harg : (q₀.1 + uw.1, q₀.2 - J 0 0 / J 0 1 * uw.1 - Real.sqrt J.det / J 0 1 * uw.2) =
      q₀ + (uw.1, -(J 0 0 / J 0 1) * uw.1 - Real.sqrt J.det / J 0 1 * uw.2) :=
    Prod.ext rfl (by simp only [Prod.snd_add]; ring)
  rw [harg]

/-- **First Lyapunov coefficient bridge**: for every $C^3$ planar vector field `V` at an
equilibrium `q₀` with `J := PaperLib.Dynamics.planarDerivMatrix V q₀`, `0 < J.det`,
`J.trace = 0`, and `J 0 1 ≠ 0`, `Bifurcation.hopfFirstLyapunov V q₀` equals
`(J 0 1) ^ 2 * planarHopfCubicCoeff V q₀ J`. -/
theorem hopfFirstLyapunov_eq_mul_planarHopfCubicCoeff {V : (ℝ × ℝ) → (ℝ × ℝ)} {q₀ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hV0 : V q₀ = (0, 0)) (hV : ContDiffAt ℝ 3 V q₀)
    (hJ : J = PaperLib.Dynamics.planarDerivMatrix V q₀)
    (hdet : 0 < J.det) (htr : J.trace = 0) (h01 : J 0 1 ≠ 0) :
    Bifurcation.hopfFirstLyapunov V q₀ = (J 0 1) ^ 2 * planarHopfCubicCoeff V q₀ J := by
  subst hJ
  let om := Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V q₀).det
  let H := hopfTransformedField V q₀ (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 0)
    (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1) om
  have hom_pos : 0 < om := Real.sqrt_pos.mpr hdet
  have hom : om ≠ 0 := hom_pos.ne'
  have hH_c3 : ContDiffAt ℝ 3 H (0, 0) := by
    have hVnorm_c3 := Bifurcation.hopfNormalFormField_contDiffAt (V := V) (x₀ := q₀) hV hdet htr
    have h_eq : H = fun uw ↦ (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1) •
        Bifurcation.hopfNormalFormField V q₀ hdet htr
          ((PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1)⁻¹ • uw) :=
      funext (hopfTransformedField_eq_smul_hopfNormalFormField V q₀ hdet htr h01)
    rw [h_eq]
    have hsc : ContDiffAt ℝ ((3 : ℕ∞) : ℕ∞ω)
        (fun x : ℝ × ℝ ↦ (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1)⁻¹ • x) (0, 0) :=
      (contDiffAt_const (n := ((3 : ℕ∞) : ℕ∞ω))
        (c := (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1)⁻¹)).smul
        (contDiffAt_id (𝕜 := ℝ) (E := ℝ × ℝ) (n := ((3 : ℕ∞) : ℕ∞ω)) (x := (0, 0)))
    have hVnorm' : ContDiffAt ℝ ((3 : ℕ∞) : ℕ∞ω) (Bifurcation.hopfNormalFormField V q₀ hdet htr)
        ((PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1)⁻¹ • ((0 : ℝ), (0 : ℝ))) := by
      simp only [Prod.smul_mk, smul_zero]; exact hVnorm_c3
    have hcomp := hVnorm'.comp (0, 0) hsc
    exact (hcomp.const_smul (PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1)).of_le (by simp)
  have hH1_c3 : ContDiffAt ℝ 3 (fun p ↦ (H p).1) (0, 0) := contDiffAt_fst.comp (0, 0) hH_c3
  have hH2_c3 : ContDiffAt ℝ 3 (fun p ↦ (H p).2) (0, 0) := contDiffAt_snd.comp (0, 0) hH_c3
  have hp1 := pderiv_eq_iteratedFDeriv hH1_c3
  have hp2 := pderiv_eq_iteratedFDeriv hH2_c3
  have hF_deriv : HasFDerivAt V
      (ODE.prodMatrixCLM (PaperLib.Dynamics.planarDerivMatrix V q₀)) q₀ := by
    have hd := (hV.differentiableAt (by simp)).hasFDerivAt
    rwa [PaperLib.Dynamics.fderiv_eq_matToPlanarCLM] at hd
  have hH_lin := hasFDerivAt_hopfTransformedField_zero hV0 hF_deriv htr hdet h01
  have hH_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 H (0, 0) :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hH_c3 (by simp)
  have hH_d1 : HasFDerivAt H
      (PaperLib.Dynamics.matToPlanarCLM !![0, -om; om, 0]) (0, 0) := by
    dsimp only [om] at *
    convert hH_lin.2 using 1
    ext <;> simp [PaperLib.Dynamics.matToPlanarCLM_apply, ODE.prodMatrixCLM_apply]
  have hpeano_H : (fun uw : ℝ × ℝ ↦ H uw - PaperLib.PeanoTaylor.peanoTaylorPoly H 3 (0, 0) uw)
      =o[𝓝 (0 : ℝ × ℝ)] fun uw ↦ ‖uw‖ ^ 3 := by
    simpa only [← Prod.zero_eq_mk, sub_zero] using hH_id.taylor_isLittleO (by decide)
  let c : ℝ := PaperLib.Dynamics.planarDerivMatrix V q₀ 0 1
  have hc_ne : c ≠ 0 := h01
  let d2H := iteratedFDeriv ℝ 2 H (0, 0)
  let d3H := iteratedFDeriv ℝ 3 H (0, 0)
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hpeano_exp := Bifurcation.peanoTaylor_three_expand hH_id hH_lin.1 hH_d1
  have hjet_Vnorm : (fun y : ℝ × ℝ ↦
      (Bifurcation.hopfNormalFormLinearEquiv hdet htr).symm
          (V (q₀ + Bifurcation.hopfNormalFormLinearEquiv hdet htr y)) -
        ((-om * y.2, om * y.1) +
          (2⁻¹ * ((c * (d2H ![e₁, e₁]).1) * y.1 ^ 2 +
              2 * (c * (d2H ![e₁, e₂]).1) * y.1 * y.2 +
              (c * (d2H ![e₂, e₂]).1) * y.2 ^ 2),
           2⁻¹ * ((c * (d2H ![e₁, e₁]).2) * y.1 ^ 2 +
              2 * (c * (d2H ![e₁, e₂]).2) * y.1 * y.2 +
              (c * (d2H ![e₂, e₂]).2) * y.2 ^ 2)) +
          (6⁻¹ * ((c ^ 2 * (d3H ![e₁, e₁, e₁]).1) * y.1 ^ 3 +
              3 * (c ^ 2 * (d3H ![e₁, e₁, e₂]).1) * y.1 ^ 2 * y.2 +
              3 * (c ^ 2 * (d3H ![e₁, e₂, e₂]).1) * y.1 * y.2 ^ 2 +
              (c ^ 2 * (d3H ![e₂, e₂, e₂]).1) * y.2 ^ 3),
           6⁻¹ * ((c ^ 2 * (d3H ![e₁, e₁, e₁]).2) * y.1 ^ 3 +
              3 * (c ^ 2 * (d3H ![e₁, e₁, e₂]).2) * y.1 ^ 2 * y.2 +
              3 * (c ^ 2 * (d3H ![e₁, e₂, e₂]).2) * y.1 * y.2 ^ 2 +
              (c ^ 2 * (d3H ![e₂, e₂, e₂]).2) * y.2 ^ 3))))
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    have hcomp := hpeano_H.comp_tendsto
      (show Tendsto (fun y : ℝ × ℝ ↦ c • y) (𝓝 0) (𝓝 0) from by
        simpa [smul_zero] using
          (continuous_const_smul c).continuousAt (x := (0 : ℝ × ℝ)) |>.tendsto)
    have hsm : (fun y : ℝ × ℝ ↦ c⁻¹ • (H (c • y) -
        PaperLib.PeanoTaylor.peanoTaylorPoly H 3 (0, 0) (c • y)))
        =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
      have h1 := hcomp.const_smul_left c⁻¹
      refine h1.trans_isBigO (Asymptotics.IsBigO.of_bound (|c| ^ 3) ?_)
      filter_upwards with y
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖c • y‖ ^ 3), norm_smul,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ ^ 3),
        mul_comm]
    refine hsm.congr_left fun y ↦ ?_
    have hV_eq : (Bifurcation.hopfNormalFormLinearEquiv hdet htr).symm
        (V (q₀ + Bifurcation.hopfNormalFormLinearEquiv hdet htr y)) = c⁻¹ • H (c • y) := by
      have h := hopfTransformedField_eq_smul_hopfNormalFormField V q₀ hdet htr h01 (c • y)
      rw [smul_smul, inv_mul_cancel₀ h01, one_smul] at h
      change H (c • y) = c • Bifurcation.hopfNormalFormField V q₀ hdet htr y at h
      rw [h, smul_smul, inv_mul_cancel₀ h01, one_smul, Bifurcation.hopfNormalFormField_apply]
    rw [hV_eq, hpeano_exp (c • y)]
    ext
    · simp [d2H, d3H, e₁, e₂, smul_eq_mul]; field_simp [hc_ne]
    · simp [d2H, d3H, e₁, e₂, smul_eq_mul]; field_simp [hc_ne]
  have hlyap := Bifurcation.hopfFirstLyapunov_eq_of_isLittleO hV0 hV hdet htr _ _ _ _ _ _
    _ _ _ _ _ _ _ _ hjet_Vnorm
  rw [hlyap, planarHopfCubicCoeff_def, canonicalHopfCubicCoeff_def]
  have h_d2_fst : ∀ v₁ v₂, (d2H ![v₁, v₂]).1 =
      iteratedFDeriv ℝ 2 (fun p ↦ (H p).1) (0, 0) ![v₁, v₂] := fun v₁ v₂ ↦ by
    change _ = iteratedFDeriv ℝ 2 (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ H) (0, 0) ![v₁, v₂]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hH_c3 (by decide)]
    rfl
  have h_d2_snd : ∀ v₁ v₂, (d2H ![v₁, v₂]).2 =
      iteratedFDeriv ℝ 2 (fun p ↦ (H p).2) (0, 0) ![v₁, v₂] := fun v₁ v₂ ↦ by
    change _ = iteratedFDeriv ℝ 2 (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ H) (0, 0) ![v₁, v₂]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hH_c3 (by decide)]
    rfl
  have h_d3_fst : ∀ v₁ v₂ v₃, (d3H ![v₁, v₂, v₃]).1 =
      iteratedFDeriv ℝ 3 (fun p ↦ (H p).1) (0, 0) ![v₁, v₂, v₃] := fun v₁ v₂ v₃ ↦ by
    change _ = iteratedFDeriv ℝ 3 (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ H) (0, 0) ![v₁, v₂, v₃]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hH_c3 (by decide)]
    rfl
  have h_d3_snd : ∀ v₁ v₂ v₃, (d3H ![v₁, v₂, v₃]).2 =
      iteratedFDeriv ℝ 3 (fun p ↦ (H p).2) (0, 0) ![v₁, v₂, v₃] := fun v₁ v₂ v₃ ↦ by
    change _ = iteratedFDeriv ℝ 3 (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ H) (0, 0) ![v₁, v₂, v₃]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hH_c3 (by decide)]
    rfl
  dsimp only
  rw [hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.2.1,
    hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.2.1, hp2.2.2.2.2.2.2,
    ← h_d2_fst e₁ e₁, ← h_d2_fst e₁ e₂, ← h_d2_fst e₂ e₂,
    ← h_d3_fst e₁ e₁ e₁, ← h_d3_fst e₁ e₂ e₂,
    ← h_d2_snd e₁ e₁, ← h_d2_snd e₁ e₂, ← h_d2_snd e₂ e₂,
    ← h_d3_snd e₁ e₁ e₂, ← h_d3_snd e₂ e₂ e₂]
  change _ = c ^ 2 * _
  ring

/-- Canonical skew-symmetric evaluation of `Bifurcation.hopfFirstLyapunov V (0, 0)` when
`DV(0, 0) = !![0, -ω₀; ω₀, 0]` (`0 < ω₀`). -/
theorem hopfFirstLyapunov_canonical_eq {V : (ℝ × ℝ) → (ℝ × ℝ)} {ω₀ : ℝ}
    (hω₀ : 0 < ω₀) (hV0 : V (0, 0) = (0, 0)) (hV : ContDiffAt ℝ 3 V (0, 0))
    (hLin : PaperLib.Dynamics.planarDerivMatrix V (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    let d2 := iteratedFDeriv ℝ 2 V (0, 0)
    let d3 := iteratedFDeriv ℝ 3 V (0, 0)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    Bifurcation.hopfFirstLyapunov V (0, 0) = ω₀ ^ 2 * (
      ((d3 ![e₁, e₁, e₁]).1 + (d3 ![e₁, e₂, e₂]).1 +
          (d3 ![e₁, e₁, e₂]).2 + (d3 ![e₂, e₂, e₂]).2) / 16 +
        ((d2 ![e₁, e₂]).1 * ((d2 ![e₁, e₁]).1 + (d2 ![e₂, e₂]).1) -
          (d2 ![e₁, e₂]).2 * ((d2 ![e₁, e₁]).2 + (d2 ![e₂, e₂]).2) -
          (d2 ![e₁, e₁]).1 * (d2 ![e₁, e₁]).2 + (d2 ![e₂, e₂]).1 * (d2 ![e₂, e₂]).2) /
          (16 * ω₀)) := by
  intro d2 d3 e₁ e₂
  have hM_det : (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det = ω₀ ^ 2 := by
    rw [hLin, Matrix.det_fin_two]; simp; ring
  have hM_tr : (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).trace = 0 := by
    rw [hLin, Matrix.trace_fin_two]; simp
  have hdet_pos : 0 < (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det := by
    rw [hM_det]; positivity
  have hV_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 V (0, 0) :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hV (by simp)
  have hV_d1 : HasFDerivAt V (PaperLib.Dynamics.matToPlanarCLM !![0, -ω₀; ω₀, 0]) (0, 0) := by
    have hd := (hV.differentiableAt (by simp)).hasFDerivAt
    rw [PaperLib.Dynamics.fderiv_eq_matToPlanarCLM, hLin] at hd
    convert hd using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpeano := Bifurcation.peanoTaylor_three_expand hV_id hV0 hV_d1
  have hlo : (fun y : ℝ × ℝ ↦ V y - PaperLib.PeanoTaylor.peanoTaylorPoly V 3 (0, 0) y)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    simpa only [← Prod.zero_eq_mk, sub_zero] using hV_id.taylor_isLittleO (by decide)
  have hS_eq : ∀ y : ℝ × ℝ,
      Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr y = (-ω₀) • y := fun y ↦ by
    rw [Bifurcation.hopfNormalFormLinearEquiv_apply, hM_det, Real.sqrt_sq hω₀.le, hLin]
    ext <;> simp [smul_eq_mul]
  have hS_symm : ∀ v : ℝ × ℝ,
      (Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr).symm v = (-ω₀)⁻¹ • v := fun v ↦ by
    obtain ⟨w, rfl⟩ := (Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr).surjective v
    rw [ContinuousLinearEquiv.symm_apply_apply, hS_eq, smul_smul, inv_mul_cancel₀ (by linarith),
      one_smul]
  have hjet : (fun y : ℝ × ℝ ↦
      (Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr).symm
          (V ((0, 0) + Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr y)) -
        ((-Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.2,
            Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.1) +
          (2⁻¹ * (((-ω₀) * (d2 ![e₁, e₁]).1) * y.1 ^ 2 +
              2 * ((-ω₀) * (d2 ![e₁, e₂]).1) * y.1 * y.2 +
              ((-ω₀) * (d2 ![e₂, e₂]).1) * y.2 ^ 2),
           2⁻¹ * (((-ω₀) * (d2 ![e₁, e₁]).2) * y.1 ^ 2 +
              2 * ((-ω₀) * (d2 ![e₁, e₂]).2) * y.1 * y.2 +
              ((-ω₀) * (d2 ![e₂, e₂]).2) * y.2 ^ 2)) +
          (6⁻¹ * ((ω₀ ^ 2 * (d3 ![e₁, e₁, e₁]).1) * y.1 ^ 3 +
              3 * (ω₀ ^ 2 * (d3 ![e₁, e₁, e₂]).1) * y.1 ^ 2 * y.2 +
              3 * (ω₀ ^ 2 * (d3 ![e₁, e₂, e₂]).1) * y.1 * y.2 ^ 2 +
              (ω₀ ^ 2 * (d3 ![e₂, e₂, e₂]).1) * y.2 ^ 3),
           6⁻¹ * ((ω₀ ^ 2 * (d3 ![e₁, e₁, e₁]).2) * y.1 ^ 3 +
              3 * (ω₀ ^ 2 * (d3 ![e₁, e₁, e₂]).2) * y.1 ^ 2 * y.2 +
              3 * (ω₀ ^ 2 * (d3 ![e₁, e₂, e₂]).2) * y.1 * y.2 ^ 2 +
              (ω₀ ^ 2 * (d3 ![e₂, e₂, e₂]).2) * y.2 ^ 3))))
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    have hcomp := hlo.comp_tendsto
      (show Tendsto (fun y : ℝ × ℝ ↦ (-ω₀) • y) (𝓝 0) (𝓝 0) from by
        simpa [smul_zero] using
          (continuous_const_smul (-ω₀)).continuousAt (x := (0 : ℝ × ℝ)) |>.tendsto)
    have hsm : (fun y : ℝ × ℝ ↦ (-ω₀)⁻¹ • (V ((-ω₀) • y) -
        PaperLib.PeanoTaylor.peanoTaylorPoly V 3 (0, 0) ((-ω₀) • y)))
        =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
      refine (hcomp.const_smul_left (-ω₀)⁻¹).trans_isBigO
        (Asymptotics.IsBigO.of_bound (|-ω₀| ^ 3) ?_)
      filter_upwards with y
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖(-ω₀) • y‖ ^ 3), norm_smul,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ ^ 3),
        mul_comm]
    refine hsm.congr_left fun y ↦ ?_
    rw [show (0, 0) + Bifurcation.hopfNormalFormLinearEquiv hdet_pos hM_tr y = (-ω₀) • y by
      rw [hS_eq]; ext <;> simp, hS_symm, hpeano ((-ω₀) • y), hM_det, Real.sqrt_sq hω₀.le]
    ext <;> simp [d2, d3, e₁, e₂, smul_eq_mul] <;>
      field_simp [hω₀.ne'] <;> ring
  rw [Bifurcation.hopfFirstLyapunov_eq_of_isLittleO hV0 hV hdet_pos hM_tr _ _ _ _ _ _
    _ _ _ _ _ _ _ _ hjet, hM_det, Real.sqrt_sq hω₀.le]
  ring

end Papers.arxiv_2205_14982

end

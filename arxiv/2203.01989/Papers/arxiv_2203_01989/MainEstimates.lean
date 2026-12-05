module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.AuxEstimates
public import Papers.arxiv_2203_01989.FourierIdentities

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# 1D Kernel Factorization, Half-Step Decomposition, and 2D Minkowski Helpers

This module provides the analytical infrastructure for the $J_1, J_2, J_3, J_4$ decomposition
(eq. (14) and eqs. (15)–(b13) of `arXiv:2203.01989`) for double even-type delayed arithmetic
means of order `(m, 2am; n, 2bn)` (`a, b ≥ 1`):

1. **1D Kernel Factorization & Bounds**: `N1D`, `K1D`, `evenDelayedKernel_eq_K1D`, small-`t`,
   linear-`t`, `t⁻²`, and asymptotic-replacement bounds, plus the uniform $O(m)$ $L^1(0, \pi / m)$
   kernel mass bound `integral_abs_K1D_Ioc_le`.
2. **Half-Step 5-Segment Integral Decomposition**: `segA`, `segB`, `segW`, `segOp`,
   `seg_kernel_integral_eq`, and `seg_weight_integral_le`.
3. **Subadditive Modulus Growth, 2D Minkowski Rectangle Bound, and a.e. Integrability**:
   `subadditive_le_two_mul_div`, `minkowski_rect`, `aemeas_phiDiff`, `aemeas_HShiftDiff`,
   `ae_integrable_phiDiff_box`, and `ae_integrable_HShiftDiff_box`.

## Source correspondence

Corresponds to Section 4 (eqs. (14)–(23), eqs. (b1)–(b13), lines 639–1854) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. 1D Even-Delayed Kernel Factorization and Bounds -/

/-- 1D sine numerator `(1 / a) * sin((a + 1) m t) * sin(a m t)` for the even-type delayed kernel. -/
def N1D (m a : ℕ) (t : ℝ) : ℝ :=
  (1 / (a : ℝ)) * (Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t) * Real.sin ((a : ℝ) * (m : ℝ) * t))

/-- 1D even-type delayed Fejér factor `N1D m a t / (2 sin(t / 2))^2`. -/
def K1D (m a : ℕ) (t : ℝ) : ℝ :=
  N1D m a t / (2 * Real.sin (t / 2)) ^ 2

theorem evenDelayedKernel_eq_K1D (m a n b : ℕ) (t₁ t₂ : ℝ) :
    evenDelayedKernel m (2 * a) n (2 * b) t₁ t₂ = K1D m a t₁ * K1D n b t₂ := by
  rw [evenDelayedKernel_def, K1D, K1D, N1D, N1D]
  have h1 : (((2 * a + 2 : ℕ) : ℝ) * (m : ℝ) * t₁ / 2) = ((a + 1 : ℕ) : ℝ) * (m : ℝ) * t₁ := by
    push_cast; ring
  have h2 : (((2 * a : ℕ) : ℝ) * (m : ℝ) * t₁ / 2) = (a : ℝ) * (m : ℝ) * t₁ := by
    push_cast; ring
  have h3 : (((2 * b + 2 : ℕ) : ℝ) * (n : ℝ) * t₂ / 2) = ((b + 1 : ℕ) : ℝ) * (n : ℝ) * t₂ := by
    push_cast; ring
  have h4 : (((2 * b : ℕ) : ℝ) * (n : ℝ) * t₂ / 2) = (b : ℝ) * (n : ℝ) * t₂ := by
    push_cast; ring
  rw [h1, h2, h3, h4]; push_cast; ring

theorem N1D_half_step_shift {m : ℕ} (hm : 0 < m) (a : ℕ) (t : ℝ) :
    N1D m a (t + Real.pi / m) = -N1D m a t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [N1D, N1D]
  have ha1 : ((a + 1 : ℕ) : ℝ) * (m : ℝ) * (t + Real.pi / m) =
      ((a + 1 : ℕ) : ℝ) * (m : ℝ) * t + ((a + 1 : ℕ) : ℝ) * Real.pi := by field_simp
  have ha2 : (a : ℝ) * (m : ℝ) * (t + Real.pi / m) =
      (a : ℝ) * (m : ℝ) * t + (a : ℝ) * Real.pi := by field_simp
  rw [ha1, ha2, Real.sin_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a = -1 := by
    rw [pow_succ]
    have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℝ) * hsq
  calc
    (1 / (a : ℝ)) * (((-1 : ℝ) ^ (a + 1) * Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t)) *
        ((-1 : ℝ) ^ a * Real.sin ((a : ℝ) * (m : ℝ) * t))) =
      ((-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a) *
        ((1 / (a : ℝ)) * (Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t) *
          Real.sin ((a : ℝ) * (m : ℝ) * t))) := by ring
    _ = -((1 / (a : ℝ)) * (Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t) *
          Real.sin ((a : ℝ) * (m : ℝ) * t))) := by rw [hpow]; ring

theorem abs_N1D_le_one {a : ℕ} (ha : 0 < a) (m : ℕ) (t : ℝ) :
    |N1D m a t| ≤ 1 / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [N1D, abs_mul, abs_of_nonneg (by positivity), abs_mul]
  calc
    (1 / (a : ℝ)) * (|Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t)| *
        |Real.sin ((a : ℝ) * (m : ℝ) * t)|) ≤
      (1 / (a : ℝ)) * (1 * 1) := by
      gcongr
      · exact Real.abs_sin_le_one _
      · exact Real.abs_sin_le_one _
    _ = 1 / (a : ℝ) := by ring

theorem abs_N1D_le_small {a : ℕ} (ha : 0 < a) (m : ℕ) (t : ℝ) :
    |N1D m a t| ≤ ((a : ℝ) + 1) * ((m : ℝ) * t) ^ 2 := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hnum := abs_evenKernelNum_le_small m a t
  have ha1 : (((2 * a + 2 : ℕ) : ℝ) * (m : ℝ) * t / 2) = ((a + 1 : ℕ) : ℝ) * (m : ℝ) * t := by
    push_cast; ring
  have ha2 : (2 * (a : ℝ) * (m : ℝ) * t / 2) = (a : ℝ) * (m : ℝ) * t := by ring
  rw [ha1, ha2] at hnum
  rw [N1D, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (1 / (a : ℝ)) * |Real.sin (((a + 1 : ℕ) : ℝ) * (m : ℝ) * t) *
        Real.sin ((a : ℝ) * (m : ℝ) * t)| ≤
      (1 / (a : ℝ)) * (((a : ℝ) + 1) * (a : ℝ) * ((m : ℝ) * t) ^ 2) := by gcongr
    _ = ((a : ℝ) + 1) * ((m : ℝ) * t) ^ 2 := by field_simp

theorem abs_N1D_le_linear {a : ℕ} (ha : 0 < a) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |N1D m a t| ≤ 2 * (m : ℝ) * t := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set θ := ((a + 1 : ℕ) : ℝ) * (m : ℝ) * t
  have hθ_nn : 0 ≤ θ := by positivity
  have hsin1 : |Real.sin θ| ≤ ((a : ℝ) + 1) * (m : ℝ) * t := by
    have h1 : |Real.sin θ| ≤ θ := by
      refine abs_le.mpr ⟨?_, Real.sin_le hθ_nn⟩
      by_cases hθ1 : θ ≤ 1
      · have hpos : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.two_le_pi])
        linarith
      · have := Real.neg_one_le_sin θ; linarith
    have hθ_eq : θ = ((a : ℝ) + 1) * (m : ℝ) * t := by dsimp only [θ]; push_cast; ring
    simpa only [hθ_eq] using h1
  rw [N1D, abs_mul, abs_of_nonneg (by positivity), abs_mul]
  calc
    (1 / (a : ℝ)) * (|Real.sin θ| * |Real.sin ((a : ℝ) * (m : ℝ) * t)|) ≤
      (1 / (a : ℝ)) * ((((a : ℝ) + 1) * (m : ℝ) * t) * 1) := by
      gcongr; exact Real.abs_sin_le_one _
    _ = (((a : ℝ) + 1) / (a : ℝ)) * (m : ℝ) * t := by ring
    _ ≤ 2 * (m : ℝ) * t := by
      have hdiv : ((a : ℝ) + 1) / (a : ℝ) ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
      gcongr

private lemma sin_half_sq_ge {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    (4 / Real.pi ^ 2) * t ^ 2 ≤ (2 * Real.sin (t / 2)) ^ 2 := by
  have hs := sin_ge_two_div_pi_mul (half_pos ht0).le (by linarith)
  have h1 : (2 / Real.pi) * t ≤ 2 * Real.sin (t / 2) := by linarith
  calc
    (4 / Real.pi ^ 2) * t ^ 2 = ((2 / Real.pi) * t) ^ 2 := by ring
    _ ≤ (2 * Real.sin (t / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

theorem abs_K1D_le_small {a : ℕ} (ha : 0 < a) (m : ℕ) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    |K1D m a t| ≤ (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2 := by
  have hden_pos : 0 < (4 / Real.pi ^ 2) * t ^ 2 := by positivity
  rw [K1D, abs_div, abs_of_nonneg (sq_nonneg (2 * Real.sin (t / 2)))]
  calc
    |N1D m a t| / (2 * Real.sin (t / 2)) ^ 2 ≤
        (((a : ℝ) + 1) * ((m : ℝ) * t) ^ 2) / (2 * Real.sin (t / 2)) ^ 2 :=
      div_le_div_of_nonneg_right (abs_N1D_le_small ha m t) (sq_nonneg _)
    _ ≤ (((a : ℝ) + 1) * ((m : ℝ) * t) ^ 2) / ((4 / Real.pi ^ 2) * t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (sin_half_sq_ge ht0 htpi)
    _ = (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2 := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp

theorem abs_K1D_le_inv_sq {a : ℕ} (ha : 0 < a) (m : ℕ) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    |K1D m a t| ≤ Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2) := by
  have hden_pos : 0 < (4 / Real.pi ^ 2) * t ^ 2 := by positivity
  rw [K1D, abs_div, abs_of_nonneg (sq_nonneg (2 * Real.sin (t / 2)))]
  calc
    |N1D m a t| / (2 * Real.sin (t / 2)) ^ 2 ≤
        (1 / (a : ℝ)) / (2 * Real.sin (t / 2)) ^ 2 :=
      div_le_div_of_nonneg_right (abs_N1D_le_one ha m t) (sq_nonneg _)
    _ ≤ (1 / (a : ℝ)) / ((4 / Real.pi ^ 2) * t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (sin_half_sq_ge ht0 htpi)
    _ = Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2) := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      field_simp

theorem abs_K1D_sub_asymp_le {a : ℕ} (ha : 0 < a) (m : ℕ) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    |K1D m a t - N1D m a t / t ^ 2| ≤ Real.pi ^ 2 / (48 * (a : ℝ)) := by
  have hdiff : K1D m a t - N1D m a t / t ^ 2 =
      N1D m a t * (1 / (2 * Real.sin (t / 2)) ^ 2 - 1 / t ^ 2) := by rw [K1D]; ring
  rw [hdiff, abs_mul]
  calc
    |N1D m a t| * |1 / (2 * Real.sin (t / 2)) ^ 2 - 1 / t ^ 2| ≤
        (1 / (a : ℝ)) * (Real.pi ^ 2 / 48) :=
      mul_le_mul (abs_N1D_le_one ha m t) (abs_inv_four_sin_sq_sub_inv_sq_le ht0 htpi)
        (abs_nonneg _) (by positivity)
    _ = Real.pi ^ 2 / (48 * (a : ℝ)) := by ring

theorem N1D_continuous (m a : ℕ) : Continuous (N1D m a) := by unfold N1D; fun_prop

theorem K1D_continuousOn_Icc {δ : ℝ} (hδ : 0 < δ) (m a : ℕ) :
    ContinuousOn (K1D m a) (Icc δ Real.pi) := by
  refine (N1D_continuous m a).continuousOn.div
    ((continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2))).pow 2).continuousOn
    fun t ht ↦ ?_
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := t / 2) (by linarith [ht.1])
    (by linarith [ht.2, Real.pi_pos])
  exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hs.ne')

theorem integrableOn_abs_K1D_Ioc {m a : ℕ} (hm : 0 < m) (ha : 0 < a) :
    IntegrableOn (fun t ↦ |K1D m a t|) (Ioc 0 (Real.pi / m)) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  set δ := Real.pi / ((a : ℝ) * m)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_h : δ ≤ h := div_le_div_of_nonneg_left hpi.le hm_pos (by nlinarith)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  have h1 : IntegrableOn (fun t ↦ |K1D m a t|) (Ioc 0 δ) := by
    refine (integrableOn_const (C := ((a : ℝ) + 1) * Real.pi ^ 2 / 4 * (m : ℝ) ^ 2)
      (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · have hmeas : Measurable (K1D m a) := by unfold K1D N1D; measurability
      exact hmeas.aestronglyMeasurable.norm
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_K1D_le_small ha m ht.1 (ht.2.trans (hδ_le_h.trans hh_le_pi))
  have h2 : IntegrableOn (fun t ↦ |K1D m a t|) (Ioc δ h) := by
    have hcont : ContinuousOn (fun t ↦ |K1D m a t|) (Icc δ Real.pi) :=
      (K1D_continuousOn_Icc hδ_pos m a).norm
    exact (hcont.integrableOn_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh_le_pi))
  rw [← Ioc_union_Ioc_eq_Ioc hδ_pos.le hδ_le_h]
  exact h1.union h2

theorem integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 / t ^ 2) ≤ 1 / a := by
  have heq : (∫ t in a..b, (1 / t ^ 2)) = ∫ t in a..b, t ^ (-2 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans ht.1
    rw [Real.rpow_neg ht_pos.le, Real.rpow_two, one_div]
  rw [heq, integral_rpow
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)]
  norm_num
  have hb_pos : 0 < b := ha.trans_le hab
  have hpos : 0 < b⁻¹ := inv_pos.mpr hb_pos
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  linarith

theorem integral_inv_cube_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 / t ^ 3) ≤ 1 / (2 * a ^ 2) := by
  have heq : (∫ t in a..b, (1 / t ^ 3)) = ∫ t in a..b, t ^ (-3 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans ht.1
    rw [Real.rpow_neg ht_pos.le, show (t ^ (3 : ℝ)) = t ^ (3 : ℕ) by norm_cast, one_div]
  rw [heq, integral_rpow
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)]
  norm_num
  have hb_pos : 0 < b := ha.trans_le hab
  have hpos : 0 < (b ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hb_pos)
  linarith [show 1 / (2 * a ^ 2) = (a ^ 2)⁻¹ / 2 by ring]

theorem integral_abs_K1D_Ioc_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a) :
    ∫ t in (0)..(Real.pi / m), |K1D m a t| ≤ (Real.pi ^ 3 / 2 + Real.pi / 4) * (m : ℝ) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  set δ := Real.pi / ((a : ℝ) * m)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_h : δ ≤ h := div_le_div_of_nonneg_left hpi.le hm_pos (by nlinarith)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  have hK_int_Ioc := integrableOn_abs_K1D_Ioc hm ha
  have hint1 : ∫ t in (0)..δ, |K1D m a t| ≤ (Real.pi ^ 3 / 2) * (m : ℝ) := by
    have hsub : IntervalIntegrable (fun t ↦ |K1D m a t|) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
        (hK_int_Ioc.mono_set (Ioc_subset_Ioc_right hδ_le_h))
    calc
      ∫ t in (0)..δ, |K1D m a t| ≤
          ∫ _ in (0)..δ, (((a : ℝ) + 1) * Real.pi ^ 2 / 4 * (m : ℝ) ^ 2) := by
        refine intervalIntegral.integral_mono_on hδ_pos.le hsub
          (intervalIntegrable_const (c := ((a : ℝ) + 1) * Real.pi ^ 2 / 4 * (m : ℝ) ^ 2))
          fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · have hk0 : |K1D m a 0| = 0 := by simp [K1D, N1D]
          rw [hk0]; positivity
        · exact abs_K1D_le_small ha m ht0 (ht.2.trans (hδ_le_h.trans hh_le_pi))
      _ = δ * (((a : ℝ) + 1) * Real.pi ^ 2 / 4 * (m : ℝ) ^ 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (((a : ℝ) + 1) / (a : ℝ)) * (Real.pi ^ 3 / 4) * (m : ℝ) := by
        dsimp only [δ]; field_simp
      _ ≤ 2 * (Real.pi ^ 3 / 4) * (m : ℝ) := by
        have hdiv : ((a : ℝ) + 1) / (a : ℝ) ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
        gcongr
      _ = (Real.pi ^ 3 / 2) * (m : ℝ) := by ring
  have hint2 : ∫ t in δ..h, |K1D m a t| ≤ (Real.pi / 4) * (m : ℝ) := by
    have hsub : IntervalIntegrable (fun t ↦ |K1D m a t|) volume δ h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_h).mpr
        (hK_int_Ioc.mono_set (Ioc_subset_Ioc_left hδ_pos.le))
    have hinv_int : IntervalIntegrable
        (fun t ↦ (Real.pi ^ 2 / (4 * (a : ℝ))) * (1 / t ^ 2)) volume δ h := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hδ_le_h ?_).const_mul _
      refine continuousOn_const.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
      exact pow_ne_zero 2 (lt_of_lt_of_le hδ_pos ht.1).ne'
    calc
      ∫ t in δ..h, |K1D m a t| ≤
          ∫ t in δ..h, (Real.pi ^ 2 / (4 * (a : ℝ))) * (1 / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hδ_le_h hsub hinv_int fun t ht ↦ ?_
        have h1 := abs_K1D_le_inv_sq ha m (lt_of_lt_of_le hδ_pos ht.1) (ht.2.trans hh_le_pi)
        linarith [show Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2) =
          (Real.pi ^ 2 / (4 * (a : ℝ))) * (1 / t ^ 2) by ring]
      _ = (Real.pi ^ 2 / (4 * (a : ℝ))) * ∫ t in δ..h, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.pi ^ 2 / (4 * (a : ℝ))) * (1 / δ) := by
        gcongr; exact integral_inv_sq_le hδ_pos hδ_le_h
      _ = (Real.pi / 4) * (m : ℝ) := by dsimp only [δ]; field_simp
  have hadj : ∫ t in (0)..h, |K1D m a t| =
      (∫ t in (0)..δ, |K1D m a t|) + (∫ t in δ..h, |K1D m a t|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
        (hK_int_Ioc.mono_set (Ioc_subset_Ioc_right hδ_le_h)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_h).mpr
        (hK_int_Ioc.mono_set (Ioc_subset_Ioc_left hδ_pos.le)))).symm
  rw [hadj]; linarith

/-! ### 2. Half-Step 5-Segment Integral Decomposition -/

theorem halfStep_integral_eq {m a : ℕ} (hm : 0 < m) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 (2 * Real.pi)) :
    let h := Real.pi / m
    (∫ t in h..Real.pi, F t * (N1D m a t / t ^ 2)) =
      (1 / 2 : ℝ) * (
        (∫ t in h..Real.pi, (F t - F (t + h)) * (N1D m a t / t ^ 2)) +
        (∫ t in h..Real.pi, F (t + h) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)) -
        (∫ t in (0)..h, F (t + h) * (N1D m a t / (t + h) ^ 2)) +
        (∫ t in (Real.pi - h)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2))) := by
  intro h
  have hpi := Real.pi_pos
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hh_pos : 0 < h := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le hm1
  have hpi_sub_nonneg : 0 ≤ Real.pi - h := sub_nonneg.mpr hh_le_pi
  have hF_sub : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 * Real.pi →
      IntervalIntegrable F volume u v := by
    intro u v hu huv hv
    refine hF.mono_set ?_
    rw [uIcc_of_le huv, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hu hv
  have hN_cont : Continuous (N1D m a) := N1D_continuous m a
  have h1_int : IntervalIntegrable (fun t ↦ F t * (N1D m a t / t ^ 2)) volume h Real.pi := by
    refine (hF_sub h Real.pi hh_pos.le hh_le_pi (by linarith)).mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
  have h2_int : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ Real.pi →
      IntervalIntegrable (fun t ↦ F (t + h) * (N1D m a t / (t + h) ^ 2)) volume u v := by
    intro u v hu huv hv
    have hF_shift : IntervalIntegrable (fun t ↦ F (t + h)) volume u v := by
      simpa using
        (hF_sub (u + h) (v + h) (by linarith) (by linarith) (by linarith)).comp_add_right h
    refine hF_shift.mul_continuousOn ?_
    rw [uIcc_of_le huv]
    refine hN_cont.continuousOn.div
      ((continuous_id.add continuous_const).pow 2).continuousOn fun t ht ↦ ?_
    exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
  have hshift_eq : (∫ t in h..Real.pi, F t * (N1D m a t / t ^ 2)) =
      -(∫ t in (0)..(Real.pi - h), F (t + h) * (N1D m a t / (t + h) ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t ↦ F t * (N1D m a t / t ^ 2)) h (a := 0) (b := Real.pi - h)
    rw [zero_add, sub_add_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    rw [N1D_half_step_shift hm a t]; ring
  have hadj : (∫ t in (0)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2)) =
      (∫ t in (0)..h, F (t + h) * (N1D m a t / (t + h) ^ 2)) +
      (∫ t in h..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h2_int 0 h le_rfl hh_pos.le hh_le_pi)
      (h2_int h Real.pi hh_pos.le hh_le_pi le_rfl)).symm
  have hadj2 : (∫ t in (0)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2)) =
      (∫ t in (0)..(Real.pi - h), F (t + h) * (N1D m a t / (t + h) ^ 2)) +
      (∫ t in (Real.pi - h)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h2_int 0 (Real.pi - h) le_rfl hpi_sub_nonneg (by linarith))
      (h2_int (Real.pi - h) Real.pi hpi_sub_nonneg (by linarith) le_rfl)).symm
  have hmain_int : IntervalIntegrable
      (fun t ↦ (F t - F (t + h)) * (N1D m a t / t ^ 2)) volume h Real.pi := by
    have hF_shift : IntervalIntegrable (fun t ↦ F (t + h)) volume h Real.pi := by
      simpa using (hF_sub (h + h) (Real.pi + h) (by linarith) (by linarith)
        (by linarith)).comp_add_right h
    refine ((hF_sub h Real.pi hh_pos.le hh_le_pi (by linarith)).sub hF_shift).mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
  have hrem_int : IntervalIntegrable
      (fun t ↦ F (t + h) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)) volume h Real.pi := by
    have hF_shift : IntervalIntegrable (fun t ↦ F (t + h)) volume h Real.pi := by
      simpa using (hF_sub (h + h) (Real.pi + h) (by linarith) (by linarith)
        (by linarith)).comp_add_right h
    simp_rw [mul_assoc]
    refine hF_shift.mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine hN_cont.continuousOn.mul ?_
    refine (continuousOn_const.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
      fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne').sub
      (continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
    intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
  have hdiff_split : (∫ t in h..Real.pi, F t * (N1D m a t / t ^ 2)) -
      (∫ t in h..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2)) =
      (∫ t in h..Real.pi, (F t - F (t + h)) * (N1D m a t / t ^ 2)) +
      (∫ t in h..Real.pi, F (t + h) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)) := by
    rw [← intervalIntegral.integral_sub h1_int (h2_int h Real.pi hh_pos.le hh_le_pi le_rfl),
      ← intervalIntegral.integral_add hmain_int hrem_int]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    ring
  linarith

/-- Left endpoints of the 5 half-step segments on `(h, π)`. -/
def segA (h : ℝ) : Fin 5 → ℝ
  | 0 => h
  | 1 => h
  | 2 => h
  | 3 => 0
  | 4 => Real.pi - h

/-- Right endpoints of the 5 half-step segments on `(h, π)`. -/
def segB (h : ℝ) : Fin 5 → ℝ
  | 0 => Real.pi
  | 1 => Real.pi
  | 2 => Real.pi
  | 3 => h
  | 4 => Real.pi

/-- Kernel weights for the 5 half-step segments on `(h, π)`. -/
def segW (m a : ℕ) : Fin 5 → ℝ → ℝ
  | 0 => fun t ↦ K1D m a t - N1D m a t / t ^ 2
  | 1 => fun t ↦ (1 / 2 : ℝ) * (N1D m a t / t ^ 2)
  | 2 => fun t ↦ (1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + Real.pi / m) ^ 2)
  | 3 => fun t ↦ -(1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2)
  | 4 => fun t ↦ (1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2)

/-- Function transformation for each of the 5 half-step segments on `(h, π)`. -/
def segOp (h : ℝ) (F : ℝ → ℝ) : Fin 5 → ℝ → ℝ
  | 0 => fun t ↦ F t
  | 1 => fun t ↦ F t - F (t + h)
  | 2 => fun t ↦ F (t + h)
  | 3 => fun t ↦ F (t + h)
  | 4 => fun t ↦ F (t + h)

theorem seg_kernel_integral_eq {m a : ℕ} (hm : 0 < m) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 (2 * Real.pi)) :
    ∫ t in (Real.pi / m)..Real.pi, F t * K1D m a t =
      ∑ i : Fin 5, ∫ t in segA (Real.pi / m) i..segB (Real.pi / m) i,
        segOp (Real.pi / m) F i t * segW m a i t := by
  have hpi := Real.pi_pos
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le hm1
  have hF_sub : IntervalIntegrable F volume h Real.pi := by
    refine hF.mono_set ?_
    rw [uIcc_of_le hh_le_pi, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hh_pos.le (by linarith)
  have hN_cont : Continuous (N1D m a) := N1D_continuous m a
  have h1_int :
      IntervalIntegrable (fun t ↦ F t * (K1D m a t - N1D m a t / t ^ 2)) volume h Real.pi := by
    refine hF_sub.mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine (K1D_continuousOn_Icc hh_pos m a).sub
      (hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
  have h2_int : IntervalIntegrable (fun t ↦ F t * (N1D m a t / t ^ 2)) volume h Real.pi := by
    refine hF_sub.mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
  have hsplit : (∫ t in h..Real.pi, F t * K1D m a t) =
      (∫ t in h..Real.pi, F t * (K1D m a t - N1D m a t / t ^ 2)) +
      (∫ t in h..Real.pi, F t * (N1D m a t / t ^ 2)) := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    ring
  rw [hsplit, halfStep_integral_eq hm hF, Fin.sum_univ_five]
  dsimp only [segA, segB, segW, segOp]
  have h1 : (∫ t in h..Real.pi, (F t - F (t + h)) * ((1 / 2 : ℝ) * (N1D m a t / t ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in h..Real.pi, (F t - F (t + h)) * (N1D m a t / t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h2 : (∫ t in h..Real.pi,
        F (t + h) * ((1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in h..Real.pi,
        F (t + h) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h3 : (∫ t in (0)..h, F (t + h) * (-(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2))) =
      -(1 / 2 : ℝ) * ∫ t in (0)..h, F (t + h) * (N1D m a t / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h4 : (∫ t in (Real.pi - h)..Real.pi,
        F (t + h) * ((1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in (Real.pi - h)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  rw [h1, h2, h3, h4]
  ring

theorem seg_weight_integral_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 5) :
    ∫ t in segA (Real.pi / m) i..segB (Real.pi / m) i, |segW m a i t| ≤
      (if i = 3 then (2 * Real.pi) * (a : ℝ)
        else Real.pi ^ 3 / 48 + 2 / Real.pi + 2) * (m : ℝ) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi hm_pos
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le hm1
  fin_cases i
  · dsimp only [segA, segB, segW]
    split_ifs with hi
    · cases hi
    have hcont0 : ContinuousOn (fun t ↦ K1D m a t - N1D m a t / t ^ 2) (Icc h Real.pi) :=
      (K1D_continuousOn_Icc hh_pos m a).sub
        ((N1D_continuous m a).continuousOn.div (continuous_id.pow 2).continuousOn fun t ht ↦
          pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    have hint :
        IntervalIntegrable (fun t ↦ |K1D m a t - N1D m a t / t ^ 2|) volume h Real.pi := by
      simpa only [Real.norm_eq_abs] using (hcont0.intervalIntegrable_of_Icc hh_le_pi).norm
    calc
      ∫ t in h..Real.pi, |K1D m a t - N1D m a t / t ^ 2| ≤
          ∫ _ in h..Real.pi, (Real.pi ^ 2 / 48) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint
          (intervalIntegrable_const (c := Real.pi ^ 2 / 48)) fun t ht ↦ ?_
        have h1 := abs_K1D_sub_asymp_le ha m (lt_of_lt_of_le hh_pos ht.1) ht.2
        have h2 : Real.pi ^ 2 / (48 * (a : ℝ)) ≤ Real.pi ^ 2 / 48 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        exact h1.trans h2
      _ = (Real.pi - h) * (Real.pi ^ 2 / 48) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * (Real.pi ^ 2 / 48) := by gcongr; linarith
      _ ≤ (Real.pi ^ 3 / 48 + 2 / Real.pi + 2) * (m : ℝ) := by
        have h1 : Real.pi * (Real.pi ^ 2 / 48) = (Real.pi ^ 3 / 48) * 1 := by ring
        nlinarith [pow_pos hpi 3, div_pos two_pos hpi]
  · dsimp only [segA, segB, segW]
    split_ifs with hi
    · cases hi
    have hcont1 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (N1D m a t / t ^ 2)) (Icc h Real.pi) :=
      continuousOn_const.mul ((N1D_continuous m a).continuousOn.div
        (continuous_id.pow 2).continuousOn fun t ht ↦
          pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    have hint :
        IntervalIntegrable (fun t ↦ |(1 / 2 : ℝ) * (N1D m a t / t ^ 2)|) volume h Real.pi := by
      simpa only [Real.norm_eq_abs] using (hcont1.intervalIntegrable_of_Icc hh_le_pi).norm
    have hdom_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (1 / t ^ 2)) volume h Real.pi := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hh_le_pi ?_).const_mul _
      refine continuousOn_const.div (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
      exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
    calc
      ∫ t in h..Real.pi, |(1 / 2 : ℝ) * (N1D m a t / t ^ 2)| ≤
          ∫ t in h..Real.pi, (1 / 2 : ℝ) * (1 / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint hdom_int fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg t)]
        have h1 := abs_N1D_le_one ha m t
        have h2 : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ ha1 ha_pos.le
        have h3 : |N1D m a t| / t ^ 2 ≤ 1 / t ^ 2 :=
          div_le_div_of_nonneg_right (h1.trans h2) (sq_nonneg t)
        linarith
      _ = (1 / 2 : ℝ) * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (1 / (2 * Real.pi)) * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (Real.pi ^ 3 / 48 + 2 / Real.pi + 2) * (m : ℝ) := by
        have h1 : 1 / (2 * Real.pi) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) hpi]; linarith
        nlinarith [pow_pos hpi 3]
  · dsimp only [segA, segB, segW]
    split_ifs with hi
    · cases hi
    have hcont2 : ContinuousOn
        (fun t ↦ (1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)) (Icc h Real.pi) := by
      refine (continuousOn_const.mul (N1D_continuous m a).continuousOn).mul ?_
      refine (continuousOn_const.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
        fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne').sub
        (continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    have hint : IntervalIntegrable
        (fun t ↦ |(1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)|) volume h Real.pi := by
      simpa only [Real.norm_eq_abs] using (hcont2.intervalIntegrable_of_Icc hh_le_pi).norm
    have hdom_int :
        IntervalIntegrable (fun t ↦ (3 * h / 2) * (1 / t ^ 3)) volume h Real.pi := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hh_le_pi ?_).const_mul _
      refine continuousOn_const.div (continuous_id.pow 3).continuousOn fun t ht ↦ ?_
      exact pow_ne_zero 3 (lt_of_lt_of_le hh_pos ht.1).ne'
    calc
      ∫ t in h..Real.pi, |(1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)| ≤
          ∫ t in h..Real.pi, (3 * h / 2) * (1 / t ^ 3) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint hdom_int fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hh_pos ht.1
        have hth_pos : 0 < t + h := by linarith
        have hdiff_nn : 0 ≤ 1 / t ^ 2 - 1 / (t + h) ^ 2 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by nlinarith))
        have hdiff_le : 1 / t ^ 2 - 1 / (t + h) ^ 2 ≤ 3 * h / t ^ 3 := by
          rw [div_sub_div _ _ (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hth_pos.ne'),
            div_le_div_iff₀ (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hth_pos))
              (pow_pos ht_pos 3)]
          have hnum : (1 * (t + h) ^ 2 - t ^ 2 * 1) = h * (2 * t + h) := by ring
          rw [hnum]
          have h1 : h * (2 * t + h) ≤ 3 * h * t := by nlinarith [ht.1]
          have h2 : t ^ 4 ≤ t ^ 2 * (t + h) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg h]
          nlinarith [pow_pos ht_pos 3]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hdiff_nn]
        have hN1 : |N1D m a t| ≤ 1 :=
          (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
        calc
          (1 / 2 : ℝ) * |N1D m a t| * (1 / t ^ 2 - 1 / (t + h) ^ 2) ≤
              (1 / 2 : ℝ) * 1 * (3 * h / t ^ 3) := by gcongr
          _ = (3 * h / 2) * (1 / t ^ 3) := by ring
      _ = (3 * h / 2) * ∫ t in h..Real.pi, (1 / t ^ 3) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (3 * h / 2) * (1 / (2 * h ^ 2)) := by gcongr; exact integral_inv_cube_le hh_pos hh_le_pi
      _ = (3 / (4 * Real.pi)) * (m : ℝ) := by dsimp only [h]; field_simp; ring
      _ ≤ (Real.pi ^ 3 / 48 + 2 / Real.pi + 2) * (m : ℝ) := by
        have h1 : 3 / (4 * Real.pi) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) hpi]; linarith
        nlinarith [pow_pos hpi 3]
  · dsimp only [segA, segB, segW]
    split_ifs with hi
    swap
    · exact False.elim (hi rfl)
    have hcont3 : ContinuousOn
        (fun t ↦ -(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)) (Icc 0 h) := by
      refine continuousOn_const.mul ((N1D_continuous m a).continuousOn.div
        ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    have hint : IntervalIntegrable
        (fun t ↦ |-(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)|) volume 0 h := by
      simpa only [Real.norm_eq_abs] using (hcont3.intervalIntegrable_of_Icc hh_pos.le).norm
    calc
      ∫ t in (0)..h, |-(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)| ≤
          ∫ _ in (0)..h, (2 * (a : ℝ) * (m : ℝ) ^ 2) := by
        refine intervalIntegral.integral_mono_on hh_pos.le hint
          (intervalIntegrable_const (c := 2 * (a : ℝ) * (m : ℝ) ^ 2)) fun t ht ↦ ?_
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_div,
          abs_of_nonneg (sq_nonneg (t + h))]
        have hN : |N1D m a t| ≤ 2 * (a : ℝ) * ((m : ℝ) * h) ^ 2 := by
          have h1 := abs_N1D_le_small ha m t
          have h2 : ((m : ℝ) * t) ^ 2 ≤ ((m : ℝ) * h) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hm_pos.le ht.1)
              (mul_le_mul_of_nonneg_left ht.2 hm_pos.le) 2
          nlinarith [sq_nonneg ((m : ℝ) * h)]
        have hden : h ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
        calc
          (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
              (1 / 2 : ℝ) * ((2 * (a : ℝ) * ((m : ℝ) * h) ^ 2) / h ^ 2) := by gcongr
          _ = (a : ℝ) * (m : ℝ) ^ 2 := by field_simp
          _ ≤ 2 * (a : ℝ) * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
      _ = h * (2 * (a : ℝ) * (m : ℝ) ^ 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (2 * Real.pi) * (a : ℝ) * (m : ℝ) := by dsimp only [h]; field_simp
  · dsimp only [segA, segB, segW]
    split_ifs with hi
    · cases hi
    have hsub_le : Real.pi - h ≤ Real.pi := by linarith
    have hcont4 : ContinuousOn
        (fun t ↦ (1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)) (Icc (Real.pi - h) Real.pi) := by
      refine continuousOn_const.mul ((N1D_continuous m a).continuousOn.div
        ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    have hint : IntervalIntegrable
        (fun t ↦ |(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)|) volume (Real.pi - h) Real.pi := by
      simpa only [Real.norm_eq_abs] using (hcont4.intervalIntegrable_of_Icc hsub_le).norm
    calc
      ∫ t in (Real.pi - h)..Real.pi, |(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)| ≤
          ∫ _ in (Real.pi - h)..Real.pi, (1 / (2 * Real.pi ^ 2)) := by
        refine intervalIntegral.integral_mono_on hsub_le hint
          (intervalIntegrable_const (c := 1 / (2 * Real.pi ^ 2))) fun t ht ↦ ?_
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_div,
          abs_of_nonneg (sq_nonneg (t + h))]
        have hN : |N1D m a t| ≤ 1 :=
          (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
        have hden : Real.pi ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
        calc
          (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
              (1 / 2 : ℝ) * (1 / Real.pi ^ 2) := by gcongr
          _ = 1 / (2 * Real.pi ^ 2) := by ring
      _ = h * (1 / (2 * Real.pi ^ 2)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (1 / (2 * Real.pi)) / (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (Real.pi ^ 3 / 48 + 2 / Real.pi + 2) * (m : ℝ) := by
        have h1 : (1 / (2 * Real.pi)) / (m : ℝ) ≤ 1 / (2 * Real.pi) :=
          div_le_self (by positivity) hm1
        have h2 : 1 / (2 * Real.pi) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) hpi]; linarith
        have h3 : (2 / Real.pi) * 1 ≤ (2 / Real.pi) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
        nlinarith [pow_pos hpi 3]

/-! ### 3. Subadditive Modulus Growth, 2D Minkowski Rectangle, and a.e. Integrability -/

theorem subadditive_nat_mul_le {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (hsub : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ψ (t + s) ≤ ψ t + ψ s) (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ψ ((k : ℝ) * h) ≤ (k : ℝ) * ψ h := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    rw [hk]
    calc
      ψ ((k : ℝ) * h + h) ≤ ψ ((k : ℝ) * h) + ψ h := hsub _ _ (by positivity) hh
      _ ≤ (k : ℝ) * ψ h + ψ h := add_le_add_left ih _
      _ = ((k + 1 : ℕ) : ℝ) * ψ h := by push_cast; ring

theorem subadditive_le_two_mul_div {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (hmono : MonotoneOn ψ (Ici 0))
    (hsub : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ψ (t + s) ≤ ψ t + ψ s)
    {h t : ℝ} (hh : 0 < h) (hht : h ≤ t) :
    ψ t ≤ 2 * (t / h) * ψ h := by
  have hdiv1 : 1 ≤ t / h := (one_le_div hh).mpr hht
  set k := Nat.floor (t / h)
  have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast hdiv1)
  have hk_le : (k : ℝ) ≤ t / h := Nat.floor_le (by positivity)
  have ht_lt : t / h < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
  have ht_le : t ≤ ((k + 1 : ℕ) : ℝ) * h := by
    have : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp ht_lt
    push_cast; linarith
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (t / h) := by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
    push_cast; linarith
  have hψ_nn : 0 ≤ ψ h := h0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hh.le hh.le
  calc
    ψ t ≤ ψ (((k + 1 : ℕ) : ℝ) * h) :=
      hmono (hh.le.trans hht) (mul_nonneg (Nat.cast_nonneg _) hh.le) ht_le
    _ ≤ ((k + 1 : ℕ) : ℝ) * ψ h := subadditive_nat_mul_le h0 hsub (k + 1) hh.le
    _ ≤ (2 * (t / h)) * ψ h := mul_le_mul_of_nonneg_right hk1_le hψ_nn

theorem minkowski_rect {g : T2 → ℝ → ℝ → ℝ} {hdom : ℝ → ℝ → ℝ} {p : ℝ≥0∞}
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod volume))
    (hg_memLp : ∀ t₁ t₂ : ℝ, MemLp (fun z ↦ g z t₁ t₂) p haarT2)
    (hbound : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo a₁ b₁ → t₂ ∈ Ioo a₂ b₂ →
      lpNorm2D (fun z ↦ g z t₁ t₂) p ≤ hdom t₁ t₂)
    (hdom_int : IntegrableOn (fun q : ℝ × ℝ ↦ hdom q.1 q.2) (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)) :
    lpNorm2D (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) p ≤
      ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, hdom t₁ t₂ := by
  let ν₁ := volume.restrict (Ioc a₁ b₁)
  let ν₂ := volume.restrict (Ioc a₂ b₂)
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hprod_eq :
      (volume : Measure (ℝ × ℝ)).restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) = ν₁.prod ν₂ := by
    rw [hvol2, ← Measure.prod_restrict]
  have hg_meas' : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod (ν₁.prod ν₂)) :=
    hg_meas.mono_measure
      (Measure.prod_mono le_rfl (by rw [← hprod_eq]; exact Measure.restrict_le_self))
  have hnorm_meas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) (ν₁.prod ν₂) := by
    have hswap : AEStronglyMeasurable (fun r : (ℝ × ℝ) × T2 ↦ g r.2 r.1.1 r.1.2)
        ((ν₁.prod ν₂).prod haarT2) :=
      hg_meas'.comp_measurePreserving
        (Measure.measurePreserving_swap (μ := ν₁.prod ν₂) (ν := haarT2))
    obtain ⟨ψ, hψ_meas, hψ_ae⟩ :=
      AEStronglyMeasurable.eLpNorm_prod_right (μ := ν₁.prod ν₂) (ν := haarT2) hswap (p := p)
    refine hψ_meas.measurable.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hψ_ae] with q hq
    rw [lpNorm2D_def, hq]
  have hae_ioo : ∀ᵐ q ∂(ν₁.prod ν₂), q.1 ∈ Ioo a₁ b₁ ∧ q.2 ∈ Ioo a₂ b₂ := by
    have h1 : ∀ᵐ t ∂ν₁, t ∈ Ioo a₁ b₁ := by
      dsimp only [ν₁]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ ht
    have h2 : ∀ᵐ t ∂ν₂, t ∈ Ioo a₂ b₂ := by
      dsimp only [ν₂]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ ht
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))).mpr ?_
    filter_upwards [h1] with t₁ ht₁; filter_upwards [h2] with t₂ ht₂; exact ⟨ht₁, ht₂⟩
  have hnorm_int_prod :
      Integrable (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) (ν₁.prod ν₂) := by
    have hdom_prod : Integrable (fun q : ℝ × ℝ ↦ hdom q.1 q.2) (ν₁.prod ν₂) := by
      rw [IntegrableOn, hprod_eq] at hdom_int; exact hdom_int
    refine hdom_prod.mono' hnorm_meas ?_
    filter_upwards [hae_ioo] with q ⟨hq1, hq2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)]
    exact hbound q.1 q.2 hq1 hq2
  have hnorm_intOn : IntegrableOn (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p)
      (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) := by
    rw [IntegrableOn, hprod_eq]; exact hnorm_int_prod
  calc
    lpNorm2D (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) p ≤
        ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p :=
      minkowski_integral_T2 ha₁ ha₂ hp hg_meas'
        (Eventually.of_forall fun q ↦ hg_memLp q.1 q.2) hnorm_intOn
    _ ≤ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, hdom t₁ t₂ := by
      have hdom_prod : Integrable (fun q : ℝ × ℝ ↦ hdom q.1 q.2) (ν₁.prod ν₂) := by
        rw [IntegrableOn, hprod_eq] at hdom_int; exact hdom_int
      rw [intervalIntegral.integral_of_le ha₁, intervalIntegral.integral_of_le ha₁]
      simp_rw [intervalIntegral.integral_of_le ha₂]
      rw [← integral_prod _ hnorm_int_prod, ← integral_prod _ hdom_prod]
      refine integral_mono_ae hnorm_int_prod hdom_prod ?_
      filter_upwards [hae_ioo] with q ⟨hq1, hq2⟩
      exact hbound q.1 q.2 hq1 hq2

private lemma aemeas_shift_prod {f : T2 → ℝ} (hf : AEStronglyMeasurable f haarT2)
    (s₁ s₂ : ℝ) :
    AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ f (q.1 + mkT2 (s₁ * q.2.1) (s₂ * q.2.2)))
      (haarT2.prod volume) := by
  let φ : (T2 × ℝ × ℝ) → T2 := fun q ↦ q.1 + mkT2 (s₁ * q.2.1) (s₂ * q.2.2)
  have hmk_meas : Measurable (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) :=
    fun _ hs ↦ hs
  have hφ_meas : Measurable φ := by
    have heq : φ = fun q : T2 × ℝ × ℝ ↦
        q.1 + (QuotientAddGroup.mk (s₁ * q.2.1), QuotientAddGroup.mk (s₂ * q.2.2)) := by
      ext q <;> simp [φ, mkT2_def]
    rw [heq]
    exact measurable_fst.add
      ((hmk_meas.comp (measurable_const.mul (measurable_fst.comp measurable_snd))).prodMk
        (hmk_meas.comp (measurable_const.mul (measurable_snd.comp measurable_snd))))
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  have hpre_null : (haarT2.prod volume) (φ ⁻¹' S) = 0 := by
    rw [Measure.prod_apply_symm (hφ_meas hS_meas)]
    have hsec : ∀ p : ℝ × ℝ, haarT2 ((fun x : T2 ↦ (x, p)) ⁻¹' (φ ⁻¹' S)) = 0 := by
      intro p
      have hpre : (fun x : T2 ↦ (x, p)) ⁻¹' (φ ⁻¹' S) =
          (· + mkT2 (s₁ * p.1) (s₂ * p.2)) ⁻¹' S := rfl
      rw [hpre, ← Measure.map_apply (measurable_add_const _) hS_meas,
        (measurePreserving_add_right haarT2 _).map_eq, hS_null]
    simp_rw [hsec, lintegral_zero]
  refine ((hf.measurable_mk.comp hφ_meas).aestronglyMeasurable).congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun q hq ↦ hS_sub (Ne.symm hq)) hpre_null

theorem aemeas_phiDiff {f : T2 → ℝ} (hf : AEStronglyMeasurable f haarT2) :
    AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ phiDiff f q.1 q.2.1 q.2.2)
      (haarT2.prod volume) := by
  have hshift (s₁ s₂ : ℝ) :
      AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ f (q.1 + mkT2 (s₁ * q.2.1) (s₂ * q.2.2)))
        (haarT2.prod volume) :=
    aemeas_shift_prod hf s₁ s₂
  have h0 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ f q.1) (haarT2.prod volume) :=
    hf.comp_fst
  have heq : (fun q : T2 × ℝ × ℝ ↦ phiDiff f q.1 q.2.1 q.2.2) =
      fun q : T2 × ℝ × ℝ ↦ (1 / 4 : ℝ) *
        ((f (q.1 + mkT2 (1 * q.2.1) (1 * q.2.2)) + f (q.1 + mkT2 ((-1) * q.2.1) (1 * q.2.2))) +
         (f (q.1 + mkT2 (1 * q.2.1) ((-1) * q.2.2)) +
           f (q.1 + mkT2 ((-1) * q.2.1) ((-1) * q.2.2))) - 4 * f q.1) := by
    ext q; simp [phiDiff_def, hSymm_def]; ring
  rw [heq]
  exact (((((hshift 1 1).add (hshift (-1) 1)).add
    ((hshift 1 (-1)).add (hshift (-1) (-1)))).sub (h0.const_mul 4)).const_mul (1 / 4 : ℝ))

theorem aemeas_HShiftDiff {f : T2 → ℝ} (hf : AEStronglyMeasurable f haarT2) (z₁ z₂ : ℝ) :
    AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ HShiftDiff f q.1 z₁ z₂ q.2.1 q.2.2)
      (haarT2.prod volume) := by
  have h1 := aemeas_phiDiff hf
  have hmp : MeasurePreserving (fun q : T2 × ℝ × ℝ ↦ (q.1 + mkT2 z₁ z₂, q.2))
      (haarT2.prod volume) (haarT2.prod volume) :=
    (measurePreserving_add_right haarT2 (mkT2 z₁ z₂)).prod (MeasurePreserving.id volume)
  have h2 := h1.comp_measurePreserving hmp
  have heq : (fun q : T2 × ℝ × ℝ ↦ HShiftDiff f q.1 z₁ z₂ q.2.1 q.2.2) =
      fun q ↦ phiDiff f (q.1 + mkT2 z₁ z₂) q.2.1 q.2.2 - phiDiff f q.1 q.2.1 q.2.2 := by
    ext q; simp [HShiftDiff_def]
  rw [heq]
  exact h2.sub h1

theorem ae_integrable_phiDiff_box {f : T2 → ℝ} (hf : Integrable f haarT2) :
    ∀ᵐ z ∂haarT2, IntegrableOn (fun p : ℝ × ℝ ↦ phiDiff f z p.1 p.2)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) := by
  let μ₂ := (volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc 0 (2 * Real.pi)))
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) = μ₂ := by
    rw [hvol2, ← Measure.prod_restrict]
  have hint_shift (s₁ s₂ : ℝ) :
      Integrable (fun q : T2 × ℝ × ℝ ↦ f (q.1 + mkT2 (s₁ * q.2.1) (s₂ * q.2.2)))
        (haarT2.prod μ₂) := by
    have hmeas : AEStronglyMeasurable
        (fun q : T2 × ℝ × ℝ ↦ f (q.1 + mkT2 (s₁ * q.2.1) (s₂ * q.2.2))) (haarT2.prod μ₂) :=
      (aemeas_shift_prod hf.aestronglyMeasurable s₁ s₂).mono_measure
        (Measure.prod_mono le_rfl (by rw [← hprod_eq]; exact Measure.restrict_le_self))
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm, lintegral_lintegral_swap hmeas.eNorm]
    have hsec : ∀ p : ℝ × ℝ,
        (∫⁻ z : T2, ‖f (z + mkT2 (s₁ * p.1) (s₂ * p.2))‖ₑ ∂haarT2) =
          ∫⁻ z : T2, ‖f z‖ₑ ∂haarT2 := fun p ↦
      (measurePreserving_add_right haarT2 (mkT2 (s₁ * p.1) (s₂ * p.2))).lintegral_comp_emb
        (MeasurableEquiv.addRight _).measurableEmbedding (fun z ↦ ‖f z‖ₑ)
    simp_rw [hsec, lintegral_const]
    exact ENNReal.mul_lt_top hf.2 (measure_lt_top μ₂ univ)
  have hint_0 : Integrable (fun q : T2 × ℝ × ℝ ↦ f q.1) (haarT2.prod μ₂) :=
    Integrable.comp_fst (ν := μ₂) hf
  have hint_phi : Integrable (fun q : T2 × ℝ × ℝ ↦ phiDiff f q.1 q.2.1 q.2.2)
      (haarT2.prod μ₂) := by
    have heq : (fun q : T2 × ℝ × ℝ ↦ phiDiff f q.1 q.2.1 q.2.2) =
        fun q : T2 × ℝ × ℝ ↦ (1 / 4 : ℝ) *
          ((f (q.1 + mkT2 (1 * q.2.1) (1 * q.2.2)) + f (q.1 + mkT2 ((-1) * q.2.1) (1 * q.2.2))) +
           (f (q.1 + mkT2 (1 * q.2.1) ((-1) * q.2.2)) +
             f (q.1 + mkT2 ((-1) * q.2.1) ((-1) * q.2.2))) - 4 * f q.1) := by
      ext q; simp [phiDiff_def, hSymm_def]; ring
    rw [heq]
    exact (((((hint_shift 1 1).add (hint_shift (-1) 1)).add
      ((hint_shift 1 (-1)).add (hint_shift (-1) (-1)))).sub (hint_0.const_mul 4)).const_mul
      (1 / 4 : ℝ))
  filter_upwards [hint_phi.prod_right_ae] with z hz
  rw [IntegrableOn, hprod_eq]
  exact hz

theorem ae_integrable_HShiftDiff_box {f : T2 → ℝ} (hf : Integrable f haarT2) (z₁ z₂ : ℝ) :
    ∀ᵐ z ∂haarT2, IntegrableOn (fun p : ℝ × ℝ ↦ HShiftDiff f z z₁ z₂ p.1 p.2)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) := by
  have hbase := ae_integrable_phiDiff_box hf
  have hshift := (measurePreserving_add_right haarT2 (mkT2 z₁ z₂)).quasiMeasurePreserving.ae hbase
  filter_upwards [hshift, hbase] with z hz1 hz2
  have heq : (fun p : ℝ × ℝ ↦ HShiftDiff f z z₁ z₂ p.1 p.2) =
      fun p ↦ phiDiff f (z + mkT2 z₁ z₂) p.1 p.2 - phiDiff f z p.1 p.2 := by
    ext p; simp [HShiftDiff_def]
  rw [heq]
  exact hz1.sub hz2

end Papers.arxiv_2203_01989

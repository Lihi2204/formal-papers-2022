module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "A visual tour via the
   Definite Integration $\int_{a}^{b}\frac{1}{x}dx$", arXiv:2205.09033 (v1),
   https://arxiv.org/abs/2205.09033v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09033.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Inequality `b ^ a < a ^ b` for `e ≤ a < b` and Rational Bounds `2.7 < e < 2.75`

This module formalizes Section 4 (`Tour-3`) and Section 5 (`Tour-4`) of Bikash Chakraborty,
*"A visual tour via the Definite Integration $\int_{a}^{b}\frac{1}{x}dx$"*
(`arXiv:2205.09033v1`).

## Main declarations

- `Papers.arxiv_2205_09033.integral_one_div_mul_log_lt_div`,
  `Papers.arxiv_2205_09033.log_div_log_sub_one_lt_div_sub_one_of_proof1`,
  `Papers.arxiv_2205_09033.mul_log_lt_mul_log_of_exp_one_le`, and
  `Papers.arxiv_2205_09033.rpow_lt_rpow_of_exp_one_le_proof1`: Visual Proof-1 that `b ^ a < a ^ b`
  for `Real.exp 1 ≤ a` and `a < b`, comparing the area under `y = 1 / (x * log a)` on `[a, b]` to
  the rectangle `[a, b] × [0, 1 / a]`.
- `Papers.arxiv_2205_09033.integral_one_div_mul_log_bounds_lt`,
  `Papers.arxiv_2205_09033.log_sub_log_lt_log_mul_div_sub_one`, and
  `Papers.arxiv_2205_09033.rpow_lt_rpow_of_exp_one_le`: Visual Proof-2 that `b ^ a < a ^ b` for
  `Real.exp 1 ≤ a` and `a < b`, comparing the area under `y = 1 / x` on `[a * log a, b * log a]`
  to the rectangle `[a * log a, b * log a] × [0, 1 / a]`.
- `Papers.arxiv_2205_09033.integral_one_div_exp_one_lt`,
  `Papers.arxiv_2205_09033.log_sub_one_lt_div_exp_one_sub_one`,
  `Papers.arxiv_2205_09033.rpow_exp_one_lt_exp_one_rpow`, and
  `Papers.arxiv_2205_09033.rpow_exp_one_lt_exp`: specialization `a = Real.exp 1`, yielding
  `b ^ Real.exp 1 < Real.exp 1 ^ b` and `b ^ Real.exp 1 < Real.exp b` for `Real.exp 1 < b`.
- `Papers.arxiv_2205_09033.pi_rpow_exp_one_lt_exp_one_rpow_pi` and
  `Papers.arxiv_2205_09033.pi_rpow_exp_one_lt_exp_pi`: specialization `b = Real.pi`, yielding
  `Real.pi ^ Real.exp 1 < Real.exp 1 ^ Real.pi` and `Real.pi ^ Real.exp 1 < Real.exp Real.pi`.
- `Papers.arxiv_2205_09033.one_lt_integral_one_div_four_eleven`,
  `Papers.arxiv_2205_09033.integral_one_div_exp_one_lt_eleven_div_four`, and
  `Papers.arxiv_2205_09033.exp_one_lt_two_point_seven_five`: upper bound `Real.exp 1 < 2.75` via
  the midpoint tangent lower bound on `[4, 6]`, `[6, 9]`, and `[9, 11]`.
- `Papers.arxiv_2205_09033.integral_one_div_ten_twenty_seven_lt_one`,
  `Papers.arxiv_2205_09033.integral_one_div_twenty_seven_div_ten_lt_exp_one`, and
  `Papers.arxiv_2205_09033.two_point_seven_lt_exp_one`: lower bound `2.7 < Real.exp 1` via the
  trapezoidal upper bound on `[10, 12]`, `[12, 15]`, `[15, 18]`, `[18, 21]`, `[21, 24]`, `[24, 27]`.
- `Papers.arxiv_2205_09033.exp_one_mem_Ioo_two_point_seven`: combined enclosure
  `2.7 < Real.exp 1 ∧ Real.exp 1 < 2.75`.

## Source correspondence

- `Visual_tour_via_integration.tex`, Section 4 (`Tour-3`, lines 97–137):
  - Visual Proof-1 (lines 100–111): `integral_one_div_mul_log_lt_div`,
    `log_div_log_sub_one_lt_div_sub_one_of_proof1`, `mul_log_lt_mul_log_of_exp_one_le`, and
    `rpow_lt_rpow_of_exp_one_le_proof1`.
  - Visual Proof-2 (lines 114–125): `integral_one_div_mul_log_bounds_lt`,
    `log_sub_log_lt_log_mul_div_sub_one`, and `rpow_lt_rpow_of_exp_one_le`.
  - Corollary 1 (lines 126–134): `integral_one_div_exp_one_lt`,
    `log_sub_one_lt_div_exp_one_sub_one`, `rpow_exp_one_lt_exp_one_rpow`, and
    `rpow_exp_one_lt_exp`.
  - Corollary 2 (lines 135–137): `pi_rpow_exp_one_lt_exp_one_rpow_pi` and
    `pi_rpow_exp_one_lt_exp_pi`.
- `Visual_tour_via_integration.tex`, Section 5 (`Tour-4`, lines 139–161):
  - Upper bound `e < 2.75` (lines 146–149): `one_lt_integral_one_div_four_eleven`,
    `integral_one_div_exp_one_lt_eleven_div_four`, and `exp_one_lt_two_point_seven_five`.
  - Lower bound `2.7 < e` (lines 157–161): `integral_one_div_ten_twenty_seven_lt_one`,
    `integral_one_div_twenty_seven_div_ten_lt_exp_one`, and `two_point_seven_lt_exp_one`.

## Formalization Notes

- In `Visual_tour_via_integration.tex` line 105 (Figure 6 caption), the author accidentally
  repeated the caption from Figure 7
  (`\int_{a \ln a}^{b \ln a} \frac{dx}{x} < \frac{1}{a}(b - a)\ln a`), whereas Figure 6 itself
  and the surrounding text (lines 102 and 108) compare the area `∫ x in a..b, 1 / (x * log a)` to
  `(1 / a) * (b - a)`. Both inequalities are formalized faithfully in
  `integral_one_div_mul_log_lt_div` and `integral_one_div_mul_log_bounds_lt`.
-/

public section

namespace Papers.arxiv_2205_09033

open MeasureTheory Set

/-! ### Visual Proof-1 of `b ^ a < a ^ b` for `e ≤ a < b` -/

/-- When `Real.exp 1 ≤ a`, we have `0 < a` and `1 ≤ Real.log a`. -/
private lemma pos_and_one_le_log_of_exp_one_le {a : ℝ} (ha : Real.exp 1 ≤ a) :
    0 < a ∧ 1 ≤ Real.log a := by
  have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hloga : 1 ≤ Real.log a := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) ha
  exact ⟨hapos, hloga⟩

/-- Pull the constant factor `(Real.log a)⁻¹` out of `∫ x in a..b, 1 / (x * Real.log a)`. -/
private lemma integral_one_div_mul_log (a b : ℝ) :
    (∫ x in a..b, 1 / (x * Real.log a)) = (∫ x in a..b, 1 / x) * (Real.log a)⁻¹ := by
  have hfun : (fun x : ℝ ↦ 1 / (x * Real.log a)) = fun x : ℝ ↦ (1 / x) * (Real.log a)⁻¹ := by
    ext x
    ring
  rw [hfun, intervalIntegral.integral_mul_const]

/-- Visual Proof-1 area bound: for `Real.exp 1 ≤ a` and `a < b`, the area under
`y = 1 / (x * Real.log a)` on `[a, b]` is strictly less than the area `(1 / a) * (b - a)` of the
enclosing rectangle `[a, b] × [0, 1 / a]`. -/
theorem integral_one_div_mul_log_lt_div {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    (∫ x in a..b, 1 / (x * Real.log a)) < (1 / a) * (b - a) := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  rw [integral_one_div_mul_log]
  have hrect : (∫ x in a..b, 1 / x) < (1 / a) * (b - a) := by
    simpa [div_eq_mul_inv, mul_comm] using integral_one_div_lt_div hapos hab
  have hinv_pos : 0 < (Real.log a)⁻¹ := inv_pos.mpr hlogapos
  have hinv_le_one : (Real.log a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hloga
  have hrect_pos : 0 < (1 / a) * (b - a) := mul_pos (one_div_pos.mpr hapos) (sub_pos.mpr hab)
  calc
    (∫ x in a..b, 1 / x) * (Real.log a)⁻¹ < ((1 / a) * (b - a)) * (Real.log a)⁻¹ :=
      mul_lt_mul_of_pos_right hrect hinv_pos
    _ ≤ ((1 / a) * (b - a)) * 1 :=
      mul_le_mul_of_nonneg_left hinv_le_one (le_of_lt hrect_pos)
    _ = (1 / a) * (b - a) := mul_one _

/-- Visual Proof-1 ratio bound: for `Real.exp 1 ≤ a` and `a < b`,
`Real.log b / Real.log a - 1 < b / a - 1`. -/
theorem log_div_log_sub_one_lt_div_sub_one_of_proof1 {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    Real.log b / Real.log a - 1 < b / a - 1 := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hbpos : 0 < b := lt_trans hapos hab
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  have hlhs : (∫ x in a..b, 1 / (x * Real.log a)) = Real.log b / Real.log a - 1 := by
    rw [integral_one_div_mul_log, integral_one_div_eq_log_sub hapos hbpos, ← div_eq_mul_inv,
      sub_div, div_self (ne_of_gt hlogapos)]
  have hrhs : (1 / a) * (b - a) = b / a - 1 := by
    rw [one_div_mul_eq_div, sub_div, div_self (ne_of_gt hapos)]
  rw [← hlhs, ← hrhs]
  exact integral_one_div_mul_log_lt_div ha hab

/-- Cross-multiplication step: for `Real.exp 1 ≤ a` and `a < b`, `a * Real.log b < b * Real.log a`.
-/
theorem mul_log_lt_mul_log_of_exp_one_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    a * Real.log b < b * Real.log a := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  have hdiv : Real.log b / Real.log a < b / a := by
    linarith [log_div_log_sub_one_lt_div_sub_one_of_proof1 ha hab]
  have hmul := mul_lt_mul_of_pos_right hdiv (mul_pos hapos hlogapos)
  have hl : Real.log b / Real.log a * (a * Real.log a) = a * Real.log b := by
    field_simp [ne_of_gt hlogapos]
  have hr : b / a * (a * Real.log a) = b * Real.log a := by
    field_simp [ne_of_gt hapos]
  linarith

/-- Visual Proof-1 main inequality: for `Real.exp 1 ≤ a` and `a < b`, `b ^ a < a ^ b`. -/
theorem rpow_lt_rpow_of_exp_one_le_proof1 {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    b ^ a < a ^ b := by
  obtain ⟨hapos, _⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hbpos : 0 < b := lt_trans hapos hab
  rw [Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos hapos, Real.exp_lt_exp]
  linarith [mul_log_lt_mul_log_of_exp_one_le ha hab]

/-! ### Visual Proof-2 of `b ^ a < a ^ b` for `e ≤ a < b` -/

/-- Visual Proof-2 area bound: for `Real.exp 1 ≤ a` and `a < b`, the area under `y = 1 / x` on
`[a * Real.log a, b * Real.log a]` is strictly less than `(1 / a) * (b - a) * Real.log a`. -/
theorem integral_one_div_mul_log_bounds_lt {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    (∫ x in (a * Real.log a)..(b * Real.log a), 1 / x) < (1 / a) * (b - a) * Real.log a := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  have ha_le : a ≤ a * Real.log a := le_mul_of_one_le_right (le_of_lt hapos) hloga
  have hlow_pos : 0 < a * Real.log a := mul_pos hapos hlogapos
  have hbounds_lt : a * Real.log a < b * Real.log a := mul_lt_mul_of_pos_right hab hlogapos
  have hrect := integral_one_div_lt_div hlow_pos hbounds_lt
  have hinv_le : 1 / (a * Real.log a) ≤ 1 / a := one_div_le_one_div_of_le hapos ha_le
  have hwidth_pos : 0 < (b - a) * Real.log a := mul_pos (sub_pos.mpr hab) hlogapos
  calc
    (∫ x in (a * Real.log a)..(b * Real.log a), 1 / x)
        < (b * Real.log a - a * Real.log a) / (a * Real.log a) := hrect
    _ = ((b - a) * Real.log a) * (1 / (a * Real.log a)) := by
        rw [← sub_mul, div_eq_mul_one_div]
    _ ≤ ((b - a) * Real.log a) * (1 / a) :=
        mul_le_mul_of_nonneg_left hinv_le (le_of_lt hwidth_pos)
    _ = (1 / a) * (b - a) * Real.log a := by ring

/-- Visual Proof-2 logarithmic bound: for `Real.exp 1 ≤ a` and `a < b`,
`Real.log b - Real.log a < Real.log a * (b / a - 1)`. -/
theorem log_sub_log_lt_log_mul_div_sub_one {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    Real.log b - Real.log a < Real.log a * (b / a - 1) := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hbpos : 0 < b := lt_trans hapos hab
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  have hlow_pos : 0 < a * Real.log a := mul_pos hapos hlogapos
  have hhigh_pos : 0 < b * Real.log a := mul_pos hbpos hlogapos
  have hlhs :
      (∫ x in (a * Real.log a)..(b * Real.log a), 1 / x) = Real.log b - Real.log a := by
    rw [integral_one_div_eq_log_sub hlow_pos hhigh_pos,
      Real.log_mul (ne_of_gt hbpos) (ne_of_gt hlogapos),
      Real.log_mul (ne_of_gt hapos) (ne_of_gt hlogapos)]
    ring
  have hrhs : (1 / a) * (b - a) * Real.log a = Real.log a * (b / a - 1) := by
    field_simp [ne_of_gt hapos]
  rw [← hlhs, ← hrhs]
  exact integral_one_div_mul_log_bounds_lt ha hab

/-- Visual Proof-2 main inequality: for `Real.exp 1 ≤ a` and `a < b`, `b ^ a < a ^ b`. -/
theorem rpow_lt_rpow_of_exp_one_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    b ^ a < a ^ b := by
  obtain ⟨hapos, hloga⟩ := pos_and_one_le_log_of_exp_one_le ha
  have hbpos : 0 < b := lt_trans hapos hab
  have hlogapos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  have hstep := log_sub_log_lt_log_mul_div_sub_one ha hab
  have hmul : a * (Real.log b - Real.log a) < a * (Real.log a * (b / a - 1)) :=
    mul_lt_mul_of_pos_left hstep hapos
  have hr : a * (Real.log a * (b / a - 1)) = Real.log a * (b - a) := by
    field_simp [ne_of_gt hapos]
  have hab_log : a * Real.log b < b * Real.log a := by
    linarith
  rw [Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos hapos, Real.exp_lt_exp]
  linarith

/-! ### Corollaries for `a = e` and `(a, b) = (e, π)` -/

/-- Specialization of the area bound at `a = Real.exp 1`: for `Real.exp 1 < b`,
`(∫ x in (Real.exp 1)..b, 1 / x) < (1 / Real.exp 1) * (b - Real.exp 1)`. -/
theorem integral_one_div_exp_one_lt {b : ℝ} (hb : Real.exp 1 < b) :
    (∫ x in (Real.exp 1)..b, 1 / x) < (1 / Real.exp 1) * (b - Real.exp 1) := by
  simpa [div_eq_mul_inv, mul_comm] using integral_one_div_lt_div (Real.exp_pos 1) hb

/-- Specialization of the logarithmic bound at `a = Real.exp 1`: for `Real.exp 1 < b`,
`Real.log b - 1 < b / Real.exp 1 - 1`. -/
theorem log_sub_one_lt_div_exp_one_sub_one {b : ℝ} (hb : Real.exp 1 < b) :
    Real.log b - 1 < b / Real.exp 1 - 1 := by
  simpa [Real.log_exp] using log_sub_log_lt_log_mul_div_sub_one le_rfl hb

/-- For every `b > Real.exp 1`, `b ^ Real.exp 1 < Real.exp 1 ^ b`. -/
theorem rpow_exp_one_lt_exp_one_rpow {b : ℝ} (hb : Real.exp 1 < b) :
    b ^ Real.exp 1 < Real.exp 1 ^ b :=
  rpow_lt_rpow_of_exp_one_le le_rfl hb

/-- For every `b > Real.exp 1`, `b ^ Real.exp 1 < Real.exp b`. -/
theorem rpow_exp_one_lt_exp {b : ℝ} (hb : Real.exp 1 < b) :
    b ^ Real.exp 1 < Real.exp b := by
  simpa [Real.exp_one_rpow] using rpow_exp_one_lt_exp_one_rpow hb

/-- `Real.pi ^ Real.exp 1 < Real.exp 1 ^ Real.pi`. -/
theorem pi_rpow_exp_one_lt_exp_one_rpow_pi :
    Real.pi ^ Real.exp 1 < Real.exp 1 ^ Real.pi := by
  have hexp_lt_pi : Real.exp 1 < Real.pi := by
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  exact rpow_exp_one_lt_exp_one_rpow hexp_lt_pi

/-- `Real.pi ^ Real.exp 1 < Real.exp Real.pi`. -/
theorem pi_rpow_exp_one_lt_exp_pi :
    Real.pi ^ Real.exp 1 < Real.exp Real.pi := by
  simpa [Real.exp_one_rpow] using pi_rpow_exp_one_lt_exp_one_rpow_pi

/-! ### Rational Bounds `2.7 < e < 2.75` -/

/-- Splitting `∫ x in 4..11, 1 / x` across `[4, 6]`, `[6, 9]`, and `[9, 11]` and applying the
midpoint tangent lower bound gives `1 = 2 / 5 + 2 / 5 + 1 / 5 < ∫ x in 4..11, 1 / x`. -/
theorem one_lt_integral_one_div_four_eleven :
    1 < ∫ x in (4 : ℝ)..11, 1 / x := by
  have h46 : (∫ x in (4 : ℝ)..6, 1 / x) + (∫ x in (6 : ℝ)..9, 1 / x) =
      ∫ x in (4 : ℝ)..9, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have h411 : (∫ x in (4 : ℝ)..9, 1 / x) + (∫ x in (9 : ℝ)..11, 1 / x) =
      ∫ x in (4 : ℝ)..11, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have hm1 := midpoint_lt_integral_one_div (a := 4) (b := 6) (by norm_num) (by norm_num)
  have hm2 := midpoint_lt_integral_one_div (a := 6) (b := 9) (by norm_num) (by norm_num)
  have hm3 := midpoint_lt_integral_one_div (a := 9) (b := 11) (by norm_num) (by norm_num)
  linarith

/-- Consequently, `∫ x in 1..(Real.exp 1), 1 / x < ∫ x in 1..(11 / 4), 1 / x`. -/
theorem integral_one_div_exp_one_lt_eleven_div_four :
    (∫ x in (1 : ℝ)..Real.exp 1, 1 / x) < ∫ x in (1 : ℝ)..(11 / 4 : ℝ), 1 / x := by
  have hlhs : (∫ x in (1 : ℝ)..Real.exp 1, 1 / x) = 1 := by
    rw [integral_one_div_eq_log_sub zero_lt_one (Real.exp_pos 1), Real.log_exp, Real.log_one,
      sub_zero]
  have hrhs : (∫ x in (1 : ℝ)..(11 / 4 : ℝ), 1 / x) = ∫ x in (4 : ℝ)..11, 1 / x := by
    rw [integral_one_div_eq_log_sub zero_lt_one (by norm_num),
      integral_one_div_eq_log_sub (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, sub_zero]
  rw [hlhs, hrhs]
  exact one_lt_integral_one_div_four_eleven

/-- Upper bound `Real.exp 1 < 2.75`. -/
theorem exp_one_lt_two_point_seven_five :
    Real.exp 1 < 2.75 := by
  have hlt : Real.exp 1 < (11 / 4 : ℝ) :=
    (strictMonoOn_integral_one_div.lt_iff_lt (Real.exp_pos 1) (by norm_num)).mp
      integral_one_div_exp_one_lt_eleven_div_four
  linarith

/-- Splitting `∫ x in 10..27, 1 / x` across `[10, 12]`, `[12, 15]`, `[15, 18]`, `[18, 21]`,
`[21, 24]`, and `[24, 27]` and applying the trapezoidal upper bound gives
`∫ x in 10..27, 1 / x < 1`. -/
theorem integral_one_div_ten_twenty_seven_lt_one :
    (∫ x in (10 : ℝ)..27, 1 / x) < 1 := by
  have h12 : (∫ x in (10 : ℝ)..12, 1 / x) + (∫ x in (12 : ℝ)..15, 1 / x) =
      ∫ x in (10 : ℝ)..15, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have h15 : (∫ x in (10 : ℝ)..15, 1 / x) + (∫ x in (15 : ℝ)..18, 1 / x) =
      ∫ x in (10 : ℝ)..18, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have h18 : (∫ x in (10 : ℝ)..18, 1 / x) + (∫ x in (18 : ℝ)..21, 1 / x) =
      ∫ x in (10 : ℝ)..21, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have h21 : (∫ x in (10 : ℝ)..21, 1 / x) + (∫ x in (21 : ℝ)..24, 1 / x) =
      ∫ x in (10 : ℝ)..24, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have h24 : (∫ x in (10 : ℝ)..24, 1 / x) + (∫ x in (24 : ℝ)..27, 1 / x) =
      ∫ x in (10 : ℝ)..27, 1 / x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
      (intervalIntegrable_one_div (by norm_num) (by norm_num))
  have ht1 := integral_one_div_lt_trapezoid (a := 10) (b := 12) (by norm_num) (by norm_num)
  have ht2 := integral_one_div_lt_trapezoid (a := 12) (b := 15) (by norm_num) (by norm_num)
  have ht3 := integral_one_div_lt_trapezoid (a := 15) (b := 18) (by norm_num) (by norm_num)
  have ht4 := integral_one_div_lt_trapezoid (a := 18) (b := 21) (by norm_num) (by norm_num)
  have ht5 := integral_one_div_lt_trapezoid (a := 21) (b := 24) (by norm_num) (by norm_num)
  have ht6 := integral_one_div_lt_trapezoid (a := 24) (b := 27) (by norm_num) (by norm_num)
  linarith

/-- Consequently, `∫ x in 1..(27 / 10), 1 / x < ∫ x in 1..(Real.exp 1), 1 / x`. -/
theorem integral_one_div_twenty_seven_div_ten_lt_exp_one :
    (∫ x in (1 : ℝ)..(27 / 10 : ℝ), 1 / x) < ∫ x in (1 : ℝ)..Real.exp 1, 1 / x := by
  have hlhs : (∫ x in (1 : ℝ)..(27 / 10 : ℝ), 1 / x) = ∫ x in (10 : ℝ)..27, 1 / x := by
    rw [integral_one_div_eq_log_sub zero_lt_one (by norm_num),
      integral_one_div_eq_log_sub (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, sub_zero]
  have hrhs : (∫ x in (1 : ℝ)..Real.exp 1, 1 / x) = 1 := by
    rw [integral_one_div_eq_log_sub zero_lt_one (Real.exp_pos 1), Real.log_exp, Real.log_one,
      sub_zero]
  rw [hlhs, hrhs]
  exact integral_one_div_ten_twenty_seven_lt_one

/-- Lower bound `2.7 < Real.exp 1`. -/
theorem two_point_seven_lt_exp_one :
    2.7 < Real.exp 1 := by
  have hlt : (27 / 10 : ℝ) < Real.exp 1 :=
    (strictMonoOn_integral_one_div.lt_iff_lt (by norm_num) (Real.exp_pos 1)).mp
      integral_one_div_twenty_seven_div_ten_lt_exp_one
  linarith

/-- Combined bounds `2.7 < Real.exp 1 < 2.75`. -/
theorem exp_one_mem_Ioo_two_point_seven :
    2.7 < Real.exp 1 ∧ Real.exp 1 < 2.75 :=
  ⟨two_point_seven_lt_exp_one, exp_one_lt_two_point_seven_five⟩

end Papers.arxiv_2205_09033

end

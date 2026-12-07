module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "A visual tour via the
   Definite Integration $\int_{a}^{b}\frac{1}{x}dx$", arXiv:2205.09033 (v3),
   https://arxiv.org/abs/2205.09033v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fundamental Area Inequalities for `∫ x in a..b, 1 / x`

This module formalizes Section 1 (`Introduction`) and the two rectangle comparison inequalities
used in Section 6 (`Tour-5`) of Bikash Chakraborty, *"A visual tour via the Definite Integration
$\int_{a}^{b}\frac{1}{x}dx$"* (`arXiv:2205.09033v3`). Following the paper's geometric area
arguments, we establish continuity, monotonicity, integrability, and strict monotonicity of the
cumulative integral `t ↦ ∫ x in 1..t, 1 / x` on `(0, ∞)`, together with the trapezoidal secant
upper bound, midpoint tangent lower bound, and endpoint rectangle bounds for `∫ x in a..b, 1 / x`
and `Real.log b - Real.log a`.

## Main declarations

- `Papers.arxiv_2205_09033.strictAntiOn_one_div`: `x ↦ 1 / x` is strictly decreasing on `(0, ∞)`.
- `Papers.arxiv_2205_09033.continuousOn_one_div`: `x ↦ 1 / x` is continuous on `(0, ∞)`.
- `Papers.arxiv_2205_09033.intervalIntegrable_one_div`: `x ↦ 1 / x` is interval integrable on
  `a..b` whenever `0 < a` and `0 < b`.
- `Papers.arxiv_2205_09033.integral_one_div_eq_log_sub`: `∫ x in a..b, 1 / x = log b - log a` for
  `0 < a` and `0 < b`.
- `Papers.arxiv_2205_09033.strictMonoOn_integral_one_div`: `t ↦ ∫ x in 1..t, 1 / x` is strictly
  increasing on `(0, ∞)` (and hence on `[1, ∞)`).
- `Papers.arxiv_2205_09033.integral_one_div_lt_trapezoid` and
  `Papers.arxiv_2205_09033.log_sub_log_lt_trapezoid`: trapezoidal upper bound
  `∫ x in a..b, 1 / x < (1 / 2) * (1 / a + 1 / b) * (b - a)` for `0 < a < b`.
- `Papers.arxiv_2205_09033.midpoint_lt_integral_one_div` and
  `Papers.arxiv_2205_09033.midpoint_lt_log_sub_log`: midpoint tangent lower bound
  `2 / (a + b) * (b - a) < ∫ x in a..b, 1 / x` for `0 < a < b`.
- `Papers.arxiv_2205_09033.div_lt_integral_one_div` and
  `Papers.arxiv_2205_09033.div_lt_log_sub_log`: lower rectangle bound
  `(b - a) / b < ∫ x in a..b, 1 / x` for `0 < a < b`.
- `Papers.arxiv_2205_09033.integral_one_div_lt_div` and
  `Papers.arxiv_2205_09033.log_sub_log_lt_div`: upper rectangle bound
  `∫ x in a..b, 1 / x < (b - a) / a` for `0 < a < b`.

## Source correspondence

- `Visual_tour_via_integration.tex`, Section 1 (`Introduction`, lines 40–55): monotonicity,
  continuity, and integrability of `1 / x` on `[a, b]`; strict monotonicity of
  `t ↦ ∫ x in 1..t, 1 / x`; secant-trapezoid upper bound (lines 42–47); midpoint-tangent lower
  bound (lines 48–54).
- `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`, lines 182–198): lower and upper
  rectangle bounds `(b - a) / b < log b - log a < (b - a) / a` for `0 < a < b`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2205_09033

open MeasureTheory Set

/-- The reciprocal function `x ↦ 1 / x` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_one_div : StrictAntiOn (fun x : ℝ ↦ 1 / x) (Ioi 0) := by
  intro x hx y hy hxy
  exact one_div_lt_one_div_of_lt hx hxy

/-- The reciprocal function `x ↦ 1 / x` is continuous on `(0, ∞)`. -/
theorem continuousOn_one_div : ContinuousOn (fun x : ℝ ↦ 1 / x) (Ioi 0) := by
  refine ContinuousOn.div continuousOn_const continuousOn_id ?_
  intro x hx
  exact ne_of_gt hx

/-- Continuity of `x ↦ 1 / x` restricted to `[a, b]` when `0 < a`. -/
private lemma continuousOn_one_div_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ ↦ 1 / x) (Icc a b) :=
  continuousOn_one_div.mono (fun _ hx ↦ lt_of_lt_of_le ha hx.1)

/-- The reciprocal function `x ↦ 1 / x` is interval integrable on `a..b` for `0 < a` and
`0 < b`. -/
theorem intervalIntegrable_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / x) volume a b := by
  rcases le_total a b with hab | hba
  · exact (continuousOn_one_div_Icc ha).intervalIntegrable_of_Icc hab
  · exact ((continuousOn_one_div_Icc hb).intervalIntegrable_of_Icc hba).symm

/-- For positive real numbers `a` and `b`, `∫ x in a..b, 1 / x = Real.log b - Real.log a`. -/
theorem integral_one_div_eq_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, 1 / x) = Real.log b - Real.log a := by
  rw [integral_one_div_of_pos ha hb, Real.log_div (ne_of_gt hb) (ne_of_gt ha)]

/-- The cumulative integral `t ↦ ∫ x in 1..t, 1 / x` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_integral_one_div :
    StrictMonoOn (fun t : ℝ ↦ ∫ x in (1 : ℝ)..t, 1 / x) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  rw [integral_one_div_eq_log_sub zero_lt_one hs, integral_one_div_eq_log_sub zero_lt_one ht,
    Real.log_one, sub_zero, sub_zero]
  exact Real.log_lt_log hs hst

/-- On `[a, b]` with `0 < a` and `0 < b`, the curve `y = 1 / x` lies on or below the secant line
`y = 1 / a + 1 / b - x / (a * b)`, expressed as `1 / x + x / (a * b) ≤ 1 / a + 1 / b`. -/
theorem secant_bound_one_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc a b) :
    1 / x + x / (a * b) ≤ 1 / a + 1 / b := by
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have habx : 0 < a * b * x := mul_pos (mul_pos ha hb) hxpos
  rw [← sub_nonneg]
  have hid :
      1 / a + 1 / b - (1 / x + x / (a * b)) = (b - x) * (x - a) / (a * b * x) := by
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hxpos]
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)) (le_of_lt habx)

/-- On the open interval `(a, b)` with `0 < a`, the secant inequality for `1 / x` is strict. -/
theorem secant_bound_one_div_strict {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo a b) :
    1 / x + x / (a * b) < 1 / a + 1 / b := by
  have hxpos : 0 < x := lt_trans ha hx.1
  have habx : 0 < a * b * x := mul_pos (mul_pos ha hb) hxpos
  rw [← sub_pos]
  have hid :
      1 / a + 1 / b - (1 / x + x / (a * b)) = (b - x) * (x - a) / (a * b * x) := by
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hxpos]
    ring
  rw [hid]
  exact div_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)) habx

/-- Integral of the secant line `x ↦ 1 / a + 1 / b - x / (a * b)` on `[a, b]` equals the
trapezoidal area `(1 / 2) * (1 / a + 1 / b) * (b - a)`. -/
private lemma integral_secant_line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, (1 / a + 1 / b - x / (a * b))) = (1 / 2) * (1 / a + 1 / b) * (b - a) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ 1 / a + 1 / b) volume a b :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x / (a * b)) volume a b :=
    (continuous_id.div_const (a * b)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul]
  have hlin : (∫ x in a..b, x / (a * b)) = ((b ^ 2 - a ^ 2) / 2) / (a * b) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [hlin]
  field_simp [ne_of_gt ha, ne_of_gt hb]
  ring

/-- Trapezoidal upper bound for `∫ x in a..b, 1 / x`: for `0 < a < b`,
`∫ x in a..b, 1 / x < (1 / 2) * (1 / a + 1 / b) * (b - a)`. -/
theorem integral_one_div_lt_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, 1 / x) < (1 / 2) * (1 / a + 1 / b) * (b - a) := by
  have hb : 0 < b := lt_trans ha hab
  rw [← integral_secant_line ha hb, ← sub_pos]
  have hsec_int : IntervalIntegrable (fun x : ℝ ↦ 1 / a + 1 / b - x / (a * b)) volume a b :=
    intervalIntegrable_const.sub ((continuous_id.div_const (a * b)).intervalIntegrable a b)
  rw [← intervalIntegral.integral_sub hsec_int (intervalIntegrable_one_div ha hb)]
  refine intervalIntegral.integral_pos hab ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ (continuousOn_one_div_Icc ha)
    exact (continuous_const.sub (continuous_id.div_const (a * b))).continuousOn
  · intro x hx
    have hsec := secant_bound_one_div ha hb (Ioc_subset_Icc_self hx)
    linarith
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hsec := secant_bound_one_div_strict ha hb hmid
    linarith

/-- Trapezoidal upper bound for `Real.log b - Real.log a`: for `0 < a < b`,
`Real.log b - Real.log a < (1 / 2) * (1 / a + 1 / b) * (b - a)`. -/
theorem log_sub_log_lt_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log b - Real.log a < (1 / 2) * (1 / a + 1 / b) * (b - a) := by
  rw [← integral_one_div_eq_log_sub ha (lt_trans ha hab)]
  exact integral_one_div_lt_trapezoid ha hab

/-- For `0 < a`, `0 < b`, and `0 < x`, the curve `y = 1 / x` lies on or above the midpoint tangent
line `y = 4 / (a + b) - 4 * x / (a + b) ^ 2`, expressed as
`4 / (a + b) ≤ 1 / x + 4 * x / (a + b) ^ 2`. -/
theorem tangent_bound_one_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    4 / (a + b) ≤ 1 / x + 4 * x / (a + b) ^ 2 := by
  have hab : 0 < a + b := add_pos ha hb
  have hden : 0 < x * (a + b) ^ 2 := mul_pos hx (sq_pos_of_pos hab)
  rw [← sub_nonneg]
  have hid :
      1 / x + 4 * x / (a + b) ^ 2 - 4 / (a + b) =
        (2 * x - (a + b)) ^ 2 / (x * (a + b) ^ 2) := by
    field_simp [ne_of_gt hx, ne_of_gt hab]
    ring
  rw [hid]
  exact div_nonneg (sq_nonneg _) (le_of_lt hden)

/-- Away from the midpoint `x = (a + b) / 2`, the midpoint tangent inequality for `1 / x` is
strict. -/
theorem tangent_bound_one_div_strict {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hne : x ≠ (a + b) / 2) :
    4 / (a + b) < 1 / x + 4 * x / (a + b) ^ 2 := by
  have hab : 0 < a + b := add_pos ha hb
  have hden : 0 < x * (a + b) ^ 2 := mul_pos hx (sq_pos_of_pos hab)
  rw [← sub_pos]
  have hid :
      1 / x + 4 * x / (a + b) ^ 2 - 4 / (a + b) =
        (2 * x - (a + b)) ^ 2 / (x * (a + b) ^ 2) := by
    field_simp [ne_of_gt hx, ne_of_gt hab]
    ring
  rw [hid]
  refine div_pos (sq_pos_of_ne_zero ?_) hden
  intro hzero
  apply hne
  linarith

/-- Integral of the midpoint tangent line `x ↦ 4 / (a + b) - 4 * x / (a + b) ^ 2` on `[a, b]`
equals `2 / (a + b) * (b - a)`. -/
private lemma integral_tangent_line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, (4 / (a + b) - 4 * x / (a + b) ^ 2)) = 2 / (a + b) * (b - a) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ 4 / (a + b)) volume a b :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ 4 * x / (a + b) ^ 2) volume a b :=
    ((continuous_const.mul continuous_id).div_const ((a + b) ^ 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul]
  have hlin : (∫ x in a..b, 4 * x / (a + b) ^ 2) = 4 * ((b ^ 2 - a ^ 2) / 2) / (a + b) ^ 2 := by
    have hrew : (fun x : ℝ ↦ 4 * x / (a + b) ^ 2) = fun x : ℝ ↦ x * (4 / (a + b) ^ 2) := by
      ext x
      ring
    rw [hrew, intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [hlin]
  field_simp [hab]
  ring

/-- Midpoint tangent lower bound for `∫ x in a..b, 1 / x`: for `0 < a < b`,
`2 / (a + b) * (b - a) < ∫ x in a..b, 1 / x`. -/
theorem midpoint_lt_integral_one_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 / (a + b) * (b - a) < ∫ x in a..b, 1 / x := by
  have hb : 0 < b := lt_trans ha hab
  rw [← integral_tangent_line ha hb, ← sub_pos]
  have htan_int : IntervalIntegrable (fun x : ℝ ↦ 4 / (a + b) - 4 * x / (a + b) ^ 2) volume a b :=
    intervalIntegrable_const.sub
      (((continuous_const.mul continuous_id).div_const ((a + b) ^ 2)).intervalIntegrable a b)
  rw [← intervalIntegral.integral_sub (intervalIntegrable_one_div ha hb) htan_int]
  refine intervalIntegral.integral_pos hab ?_ ?_ ?_
  · refine ContinuousOn.sub (continuousOn_one_div_Icc ha) ?_
    exact (continuous_const.sub
      ((continuous_const.mul continuous_id).div_const ((a + b) ^ 2))).continuousOn
  · intro x hx
    have hxcc := Ioc_subset_Icc_self hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hxcc.1
    have htan := tangent_bound_one_div ha hb hxpos
    linarith
  · refine ⟨a, ⟨le_rfl, le_of_lt hab⟩, ?_⟩
    have htan := tangent_bound_one_div_strict ha hb ha (by linarith)
    linarith

/-- Midpoint tangent lower bound for `Real.log b - Real.log a`: for `0 < a < b`,
`2 / (a + b) * (b - a) < Real.log b - Real.log a`. -/
theorem midpoint_lt_log_sub_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 / (a + b) * (b - a) < Real.log b - Real.log a := by
  rw [← integral_one_div_eq_log_sub ha (lt_trans ha hab)]
  exact midpoint_lt_integral_one_div ha hab

/-- Lower rectangle bound for `∫ x in a..b, 1 / x`: for `0 < a < b`,
`(b - a) / b < ∫ x in a..b, 1 / x`. -/
theorem div_lt_integral_one_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / b < ∫ x in a..b, 1 / x := by
  have hb : 0 < b := lt_trans ha hab
  have hconst : (∫ _ in a..b, (1 / b : ℝ)) = (b - a) / b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst, ← sub_pos]
  rw [← intervalIntegral.integral_sub (intervalIntegrable_one_div ha hb) intervalIntegrable_const]
  refine intervalIntegral.integral_pos hab ?_ ?_ ?_
  · exact ContinuousOn.sub (continuousOn_one_div_Icc ha) continuousOn_const
  · intro x hx
    have hxcc := Ioc_subset_Icc_self hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hxcc.1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hxcc.2)
  · refine ⟨a, ⟨le_rfl, le_of_lt hab⟩, ?_⟩
    exact sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)

/-- Lower rectangle bound for `Real.log b - Real.log a`: for `0 < a < b`,
`(b - a) / b < Real.log b - Real.log a`. -/
theorem div_lt_log_sub_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / b < Real.log b - Real.log a := by
  rw [← integral_one_div_eq_log_sub ha (lt_trans ha hab)]
  exact div_lt_integral_one_div ha hab

/-- Upper rectangle bound for `∫ x in a..b, 1 / x`: for `0 < a < b`,
`∫ x in a..b, 1 / x < (b - a) / a`. -/
theorem integral_one_div_lt_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, 1 / x) < (b - a) / a := by
  have hb : 0 < b := lt_trans ha hab
  have hconst : (∫ _ in a..b, (1 / a : ℝ)) = (b - a) / a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst, ← sub_pos]
  rw [← intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_one_div ha hb)]
  refine intervalIntegral.integral_pos hab ?_ ?_ ?_
  · exact ContinuousOn.sub continuousOn_const (continuousOn_one_div_Icc ha)
  · intro x hx
    have hxcc := Ioc_subset_Icc_self hx
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hxcc.1)
  · refine ⟨b, ⟨le_of_lt hab, le_rfl⟩, ?_⟩
    exact sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)

/-- Upper rectangle bound for `Real.log b - Real.log a`: for `0 < a < b`,
`Real.log b - Real.log a < (b - a) / a`. -/
theorem log_sub_log_lt_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log b - Real.log a < (b - a) / a := by
  rw [← integral_one_div_eq_log_sub ha (lt_trans ha hab)]
  exact integral_one_div_lt_div ha hab

end Papers.arxiv_2205_09033

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Technical Inequalities

This module formalizes the four elementary analytic and algebraic inequalities in Lean with
standard axioms for the achievability and converse bounds in "Detecting Correlated Gaussian
Databases".

## Main declarations

- `Papers.arxiv_2206_12011.minimizeGObjective`: the objective
  `a * x + (d / 2) * \mathrm{log} (1 / (1 - x ^ 2))`.
- `Papers.arxiv_2206_12011.minimizeGMinimizer`: the unique interior minimizer
  `d / (2 * a) - \mathrm{sign} a * \sqrt{1 + (d / (2 * a)) ^ 2}`.
- `Papers.arxiv_2206_12011.minimizeG_eq_min` and
  `Papers.arxiv_2206_12011.minimizeG_eq_min_ereal`: exact minimization over `(-1, 1)` and its
  extended-real counterpart on `[-1, 1]`.
- `Papers.arxiv_2206_12011.ach_f_lemma`: two-sided radical sandwich
  `x ^ 2 * (\sqrt{1 + x} - 1) \le \sqrt{1 + x ^ 3} - 1 \le x * (\sqrt{1 + x} - 1)` on `[0, 1]`.
- `Papers.arxiv_2206_12011.ach_f_func` and `Papers.arxiv_2206_12011.ach_f_func_at_one`:
  achievability exponent comparison on `(0, 1)` and at the continuous limit `x = 1`.
- `Papers.arxiv_2206_12011.ineq_sqrt`: quadratic-radical threshold bound
  `-1 + \sqrt{1 + x} \ge c * \sqrt{x}`.

## Source correspondence

- `minimizeGObjective`, `minimizeGMinimizer`, `minimizeGMinimizer_mem_Ioo`,
  `minimizeG_value_at_minimizer`, `minimizeG_le`, `minimizeG_eq_min`, `minimizeG_eq_min_ereal`:
  formalize `lemma: minimize-g` in `app-Ineqs.tex`.
- `ach_f_lemma_left`, `ach_f_lemma_right`, `ach_f_lemma`:
  formalize `lemma: ach-f-lemma` in `app-Ineqs.tex`.
- `ach_f_func`, `ach_f_func_Ioc`, `ach_f_func_at_one`, `ach_f_func_tendsto_at_one`:
  formalize `lemma: ach-f-func` in `app-Ineqs.tex`.
- `ineq_sqrt`:
  formalize `lemma: ineq_sqrt` in `app-Ineqs.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_12011

/-! ### Quadratic-Logarithmic Minimization -/

/-- Objective function `a * x + (d / 2) * \mathrm{log} (1 / (1 - x ^ 2))` minimized over
`|x| < 1`. -/
noncomputable def minimizeGObjective (d a x : ℝ) : ℝ :=
  a * x + (d / 2) * Real.log (1 / (1 - x ^ 2))

/-- Definitional unfolding lemma for `minimizeGObjective`. -/
theorem minimizeGObjective_def (d a x : ℝ) :
    minimizeGObjective d a x = a * x + (d / 2) * Real.log (1 / (1 - x ^ 2)) :=
  rfl

/-- Simp-normal unfolding lemma for `minimizeGObjective`. -/
@[simp, grind =]
theorem minimizeGObjective_apply (d a x : ℝ) :
    minimizeGObjective d a x = a * x + -(d / 2 * Real.log (1 - x ^ 2)) := by
  rw [minimizeGObjective_def, one_div, Real.log_inv, mul_neg]

/-- Minimizer `d / (2 * a) - \mathrm{sign} a * \sqrt{1 + (d / (2 * a)) ^ 2}` of
`minimizeGObjective d a` on `(-1, 1)` for `0 < d` and `a \ne 0`. -/
noncomputable def minimizeGMinimizer (d a : ℝ) : ℝ :=
  d / (2 * a) - Real.sign a * Real.sqrt (1 + (d / (2 * a)) ^ 2)

/-- Definitional unfolding lemma for `minimizeGMinimizer`. -/
theorem minimizeGMinimizer_def (d a : ℝ) :
    minimizeGMinimizer d a = d / (2 * a) - Real.sign a * Real.sqrt (1 + (d / (2 * a)) ^ 2) :=
  rfl

/-- Simp-normal unfolding lemma for `minimizeGMinimizer`. -/
@[simp, grind =]
theorem minimizeGMinimizer_apply (d a : ℝ) :
    minimizeGMinimizer d a = d / (2 * a) - Real.sign a * Real.sqrt (1 + (d / (2 * a)) ^ 2) :=
  rfl

/-- Extended-real objective `a * x + (d / 2) * \mathrm{log} (1 / (1 - x ^ 2))` on `ℝ`, taking `⊤`
for `1 \le x ^ 2` (in particular at `x = \pm 1`). -/
noncomputable def minimizeGObjectiveEReal (d a x : ℝ) : EReal :=
  if x ^ 2 < 1 then (minimizeGObjective d a x : EReal) else ⊤

/-- Definitional unfolding lemma for `minimizeGObjectiveEReal`. -/
theorem minimizeGObjectiveEReal_def (d a x : ℝ) :
    minimizeGObjectiveEReal d a x =
      if x ^ 2 < 1 then (minimizeGObjective d a x : EReal) else ⊤ :=
  rfl

/-- Evaluation of `minimizeGObjectiveEReal` on the open interval `x ^ 2 < 1`. -/
@[simp, grind =]
theorem minimizeGObjectiveEReal_of_sq_lt_one {d a x : ℝ} (hx : x ^ 2 < 1) :
    minimizeGObjectiveEReal d a x = (minimizeGObjective d a x : EReal) := by
  rw [minimizeGObjectiveEReal_def]
  split_ifs
  rfl

/-- Evaluation of `minimizeGObjectiveEReal` on `1 \le x ^ 2`. -/
@[simp, grind =]
theorem minimizeGObjectiveEReal_of_one_le_sq {d a x : ℝ} (hx : 1 ≤ x ^ 2) :
    minimizeGObjectiveEReal d a x = ⊤ := by
  rw [minimizeGObjectiveEReal_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hx)
  · rfl

private lemma sign_mul_div_self {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) :
    Real.sign a * (d / (2 * a)) = |d / (2 * a)| := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hs_neg : d / (2 * a) < 0 := div_neg_of_pos_of_neg hd (by linarith)
    rw [Real.sign_of_neg ha_neg, abs_of_neg hs_neg]
    ring
  · have hs_pos : 0 < d / (2 * a) := div_pos hd (by linarith)
    rw [Real.sign_of_pos ha_pos, abs_of_pos hs_pos]
    ring

private lemma sign_sq_eq_one {a : ℝ} (ha : a ≠ 0) : Real.sign a ^ 2 = 1 := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [Real.sign_of_neg ha_neg]
    norm_num
  · rw [Real.sign_of_pos ha_pos]
    norm_num

/-- For `0 < d` and `a \ne 0`, the minimizer has opposite sign to `a`. -/
theorem mul_minimizeGMinimizer_neg {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) :
    a * minimizeGMinimizer d a < 0 := by
  rw [minimizeGMinimizer_def]
  set s := d / (2 * a)
  set r := Real.sqrt (1 + s ^ 2)
  have hs_ne : s ≠ 0 := div_ne_zero hd.ne' (mul_ne_zero two_ne_zero ha)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [Real.sign_of_neg ha_neg]
    have h_abs : -s < r := by
      have hs_sq : (-s) ^ 2 < r ^ 2 := by nlinarith
      nlinarith
    have hx_pos : 0 < s - -1 * r := by linarith
    exact mul_neg_of_neg_of_pos ha_neg hx_pos
  · rw [Real.sign_of_pos ha_pos]
    have hs_lt : s < r := by
      have hs_sq : s ^ 2 < r ^ 2 := by nlinarith
      nlinarith
    have hx_neg : s - 1 * r < 0 := by linarith
    exact mul_neg_of_pos_of_neg ha_pos hx_neg

/-- For `0 < d` and `a \ne 0`, the minimizer lies strictly inside `(-1, 1)`. -/
theorem minimizeGMinimizer_mem_Ioo {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) :
    minimizeGMinimizer d a ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [minimizeGMinimizer_def]
  set s := d / (2 * a)
  set r := Real.sqrt (1 + s ^ 2)
  have hs_ne : s ≠ 0 := div_ne_zero hd.ne' (mul_ne_zero two_ne_zero ha)
  have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_gt_one : 1 < r := by
    have h1 : (1 : ℝ) ^ 2 < r ^ 2 := by nlinarith [sq_pos_iff.mpr hs_ne]
    nlinarith
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [Real.sign_of_neg ha_neg]
    have hs_neg : s < 0 := div_neg_of_pos_of_neg hd (by linarith)
    have h_prod : (r + s) * (r - s) = 1 := by linear_combination hr_sq
    have hrs_gt_one : 1 < r - s := by linarith
    have h_pos : 0 < r + s := by nlinarith
    have h_lt_one : r + s < 1 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · rw [Real.sign_of_pos ha_pos]
    have hs_pos : 0 < s := div_pos hd (by linarith)
    have h_prod : (r - s) * (r + s) = 1 := by linear_combination hr_sq
    have hrs_gt_one : 1 < r + s := by linarith
    have h_pos : 0 < r - s := by nlinarith
    have h_lt_one : r - s < 1 := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Value of `minimizeGObjective d a` at `minimizeGMinimizer d a` in terms of
`\gamma = (2 * a / d) ^ 2`. -/
theorem minimizeG_value_at_minimizer {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) :
    minimizeGObjective d a (minimizeGMinimizer d a) =
      (d / 2) * (Real.log ((Real.sqrt ((2 * a / d) ^ 2 + 1) + 1) / 2) + 1 -
        Real.sqrt ((2 * a / d) ^ 2 + 1)) := by
  rw [minimizeGObjective_def, minimizeGMinimizer_def]
  set s := d / (2 * a)
  set γ := (2 * a / d) ^ 2
  set R := Real.sqrt (γ + 1)
  have hd_ne : d ≠ 0 := hd.ne'
  have hγ_pos : 0 < γ := sq_pos_iff.mpr (div_ne_zero (mul_ne_zero two_ne_zero ha) hd_ne)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = γ + 1 := Real.sq_sqrt (by positivity)
  have hsγ : s ^ 2 * γ = 1 := by
    dsimp [s, γ]
    field_simp
  have hs_id : 1 + s ^ 2 = s ^ 2 * (γ + 1) := by linear_combination -hsγ
  have hsqrt_id : Real.sqrt (1 + s ^ 2) = |s| * R := by
    rw [hs_id, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]
  have h_sign_abs : Real.sign a * |s| = s := by
    dsimp [s]
    rw [← sign_mul_div_self hd ha, ← mul_assoc, ← sq, sign_sq_eq_one ha, one_mul]
  have hx_eq : s - Real.sign a * Real.sqrt (1 + s ^ 2) = s * (1 - R) := by
    rw [hsqrt_id, ← mul_assoc, h_sign_abs]
    ring
  rw [hx_eq]
  have hax : a * (s * (1 - R)) = (d / 2) * (1 - R) := by
    dsimp [s]
    field_simp
  have h_inv_eq : 1 / (1 - (s * (1 - R)) ^ 2) = (R + 1) / 2 := by
    have h_mul : (1 - (s * (1 - R)) ^ 2) * ((R + 1) / 2) = 1 := by
      have h1 : (1 - (s * (1 - R)) ^ 2) * ((R + 1) / 2) =
          (1 - s ^ 2 * (1 - 2 * R + R ^ 2)) * ((R + 1) / 2) := by ring
      rw [h1, hR_sq]
      have h2 : (1 - s ^ 2 * (1 - 2 * R + (γ + 1))) * ((R + 1) / 2) =
          (1 - s ^ 2 * γ - 2 * s ^ 2 * (1 - R)) * ((R + 1) / 2) := by ring
      rw [h2, hsγ]
      have h3 : (1 - 1 - 2 * s ^ 2 * (1 - R)) * ((R + 1) / 2) = s ^ 2 * (R ^ 2 - 1) := by ring
      rw [h3, hR_sq]
      linear_combination hsγ
    rw [one_div]
    exact inv_eq_of_mul_eq_one_right h_mul
  rw [hax, h_inv_eq]
  ring

/-- Global optimality of `minimizeGMinimizer d a` on `(-1, 1)` for `0 < d` and `a \ne 0`. -/
theorem minimizeG_le {d a x : ℝ} (hd : 0 < d) (ha : a ≠ 0) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    minimizeGObjective d a (minimizeGMinimizer d a) ≤ minimizeGObjective d a x := by
  set x₀ := minimizeGMinimizer d a
  have hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := minimizeGMinimizer_mem_Ioo hd ha
  have hx₀_sq : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hx_sq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha_eq : a = -d * x₀ / (1 - x₀ ^ 2) := by
    set s := d / (2 * a)
    have hx₀_def : x₀ = s - Real.sign a * Real.sqrt (1 + s ^ 2) := minimizeGMinimizer_def d a
    have h_diff_sq : (x₀ - s) ^ 2 = (Real.sign a * Real.sqrt (1 + s ^ 2)) ^ 2 := by
      rw [hx₀_def]
      ring
    have h_rhs : (Real.sign a * Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := by
      rw [mul_pow, sign_sq_eq_one ha, Real.sq_sqrt (by positivity), one_mul]
    have h_lin : 1 - x₀ ^ 2 = -(2 * s * x₀) := by linear_combination -(h_diff_sq.trans h_rhs)
    dsimp [s] at h_lin
    have h1x₀_ne : 1 - x₀ ^ 2 ≠ 0 := hx₀_sq.ne'
    field_simp
    field_simp at h_lin
    linarith
  set u := (1 - x ^ 2) / (1 - x₀ ^ 2)
  have hu_pos : 0 < u := div_pos hx_sq hx₀_sq
  have h_log_diff :
      Real.log (1 / (1 - x ^ 2)) - Real.log (1 / (1 - x₀ ^ 2)) = -Real.log u := by
    have h1 : 0 < 1 / (1 - x ^ 2) := div_pos zero_lt_one hx_sq
    have h2 : 0 < 1 / (1 - x₀ ^ 2) := div_pos zero_lt_one hx₀_sq
    rw [← Real.log_div h1.ne' h2.ne']
    have h_quot : (1 / (1 - x ^ 2)) / (1 / (1 - x₀ ^ 2)) = u⁻¹ := by
      dsimp [u]
      field_simp
    rw [h_quot, Real.log_inv]
  have h_obj_diff :
      minimizeGObjective d a x - minimizeGObjective d a x₀ =
        (d / 2) * ((u - 1 - Real.log u) + (x - x₀) ^ 2 / (1 - x₀ ^ 2)) := by
    rw [minimizeGObjective_def, minimizeGObjective_def]
    have h_sub :
        a * x + (d / 2) * Real.log (1 / (1 - x ^ 2)) -
          (a * x₀ + (d / 2) * Real.log (1 / (1 - x₀ ^ 2))) =
          a * (x - x₀) + (d / 2) * (Real.log (1 / (1 - x ^ 2)) - Real.log (1 / (1 - x₀ ^ 2))) := by
      ring
    rw [h_sub, h_log_diff, ha_eq]
    dsimp [u]
    have h1x₀_ne : 1 - x₀ ^ 2 ≠ 0 := hx₀_sq.ne'
    field_simp
    ring
  have h_log_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have h_sq_nonneg : 0 ≤ (x - x₀) ^ 2 / (1 - x₀ ^ 2) := by positivity
  have h_diff_nonneg : 0 ≤ minimizeGObjective d a x - minimizeGObjective d a x₀ := by
    rw [h_obj_diff]
    nlinarith
  linarith

/-- Exact minimum of `minimizeGObjective d a` over `(-1, 1)` for `0 < d`. -/
theorem minimizeG_eq_min {d a : ℝ} (hd : 0 < d) :
    IsLeast {y | ∃ x ∈ Set.Ioo (-1 : ℝ) 1, y = minimizeGObjective d a x}
      ((d / 2) * (Real.log ((Real.sqrt ((2 * a / d) ^ 2 + 1) + 1) / 2) + 1 -
        Real.sqrt ((2 * a / d) ^ 2 + 1))) := by
  by_cases ha : a = 0
  · subst ha
    have h_val :
        (d / 2) * (Real.log ((Real.sqrt ((2 * (0 : ℝ) / d) ^ 2 + 1) + 1) / 2) + 1 -
          Real.sqrt ((2 * (0 : ℝ) / d) ^ 2 + 1)) = 0 := by
      norm_num
    rw [h_val]
    refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · simp
    · rintro y ⟨x, hx, rfl⟩
      rw [minimizeGObjective_def]
      have hx_sq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hx_sq_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have h_one_le : 1 ≤ 1 / (1 - x ^ 2) := (one_le_div hx_sq_pos).mpr hx_sq_le
      have h_log_nonneg : 0 ≤ Real.log (1 / (1 - x ^ 2)) := Real.log_nonneg h_one_le
      nlinarith
  · refine ⟨⟨minimizeGMinimizer d a, minimizeGMinimizer_mem_Ioo hd ha, ?_⟩, ?_⟩
    · exact (minimizeG_value_at_minimizer hd ha).symm
    · rintro y ⟨x, hx, rfl⟩
      rw [← minimizeG_value_at_minimizer hd ha]
      exact minimizeG_le hd ha hx

/-- Extended-real minimum of `minimizeGObjectiveEReal d a` over `[-1, 1]` (`|x| \le 1`) for
`0 < d`. -/
theorem minimizeG_eq_min_ereal {d a : ℝ} (hd : 0 < d) :
    IsLeast {y : EReal | ∃ x ∈ Set.Icc (-1 : ℝ) 1, y = minimizeGObjectiveEReal d a x}
      (((d / 2) * (Real.log ((Real.sqrt ((2 * a / d) ^ 2 + 1) + 1) / 2) + 1 -
        Real.sqrt ((2 * a / d) ^ 2 + 1)) : ℝ) : EReal) := by
  obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, hm_le⟩ := minimizeG_eq_min (a := a) hd
  have hx₀_sq : x₀ ^ 2 < 1 := by nlinarith [hx₀.1, hx₀.2]
  refine ⟨⟨x₀, Set.Ioo_subset_Icc_self hx₀, ?_⟩, ?_⟩
  · rw [minimizeGObjectiveEReal_of_sq_lt_one hx₀_sq, hx₀_eq]
  · rintro y ⟨x, _, rfl⟩
    by_cases hx_lt : x ^ 2 < 1
    · rw [minimizeGObjectiveEReal_of_sq_lt_one hx_lt]
      have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      exact EReal.coe_le_coe_iff.mpr (hm_le ⟨x, hx_Ioo, rfl⟩)
    · rw [minimizeGObjectiveEReal_of_one_le_sq (not_lt.mp hx_lt)]
      exact le_top

/-! ### Cubic-Radical Sandwich Inequality -/

/-- Lower radical bound `x ^ 2 * (\sqrt{1 + x} - 1) \le \sqrt{1 + x ^ 3} - 1` on `[0, 1]`. -/
theorem ach_f_lemma_left {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 * (Real.sqrt (1 + x) - 1) ≤ Real.sqrt (1 + x ^ 3) - 1 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1_nonneg : 0 ≤ 1 + x := by linarith
  have h3_nonneg : 0 ≤ 1 + x ^ 3 := by positivity
  have hs1_pos : 0 < Real.sqrt (1 + x) + 1 := by positivity
  have hs3_pos : 0 < Real.sqrt (1 + x ^ 3) + 1 := by positivity
  have h_mul1 : x ^ 2 * (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) = x ^ 3 := by
    have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1_nonneg
    linear_combination x ^ 2 * hsq
  have h_mul3 : (Real.sqrt (1 + x ^ 3) - 1) * (Real.sqrt (1 + x ^ 3) + 1) = x ^ 3 := by
    have hsq : Real.sqrt (1 + x ^ 3) ^ 2 = 1 + x ^ 3 := Real.sq_sqrt h3_nonneg
    linear_combination hsq
  rw [eq_div_of_mul_eq hs1_pos.ne' h_mul1, eq_div_of_mul_eq hs3_pos.ne' h_mul3]
  have hx3_le : x ^ 3 ≤ x := by nlinarith
  have hsqrt_le : Real.sqrt (1 + x ^ 3) ≤ Real.sqrt (1 + x) :=
    Real.sqrt_le_sqrt (by linarith)
  exact div_le_div_of_nonneg_left (by positivity) hs3_pos (by linarith)

/-- Upper radical bound `\sqrt{1 + x ^ 3} - 1 \le x * (\sqrt{1 + x} - 1)` on `[0, 1]`. -/
theorem ach_f_lemma_right {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 + x ^ 3) - 1 ≤ x * (Real.sqrt (1 + x) - 1) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  set α := Real.sqrt 2 - 1
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hα_lt : α < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h_step1 : Real.sqrt (1 + x ^ 3) - 1 ≤ x ^ 2 * α := by
    have h_le : Real.sqrt (1 + x ^ 3) ≤ 1 + x ^ 2 * α := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h_diff :
          (1 + x ^ 2 * α) ^ 2 - (1 + x ^ 3) = x ^ 2 * α * (1 - x) * (2 - α * x) := by
        dsimp [α]
        ring_nf
        rw [h2_sq]
        ring
      have h_nonneg : 0 ≤ x ^ 2 * α * (1 - x) * (2 - α * x) := by
        have h1x : 0 ≤ 1 - x := by linarith
        have h2αx : 0 ≤ 2 - α * x := by nlinarith
        positivity
      linarith
    linarith
  have h_step2 : x ^ 2 * α ≤ x * (Real.sqrt (1 + x) - 1) := by
    have h_le : 1 + x * α ≤ Real.sqrt (1 + x) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h_diff : (1 + x) - (1 + x * α) ^ 2 = x * (1 - x) * α ^ 2 := by
        dsimp [α]
        ring_nf
        rw [h2_sq]
        ring
      have h_nonneg : 0 ≤ x * (1 - x) * α ^ 2 := by
        have h1x : 0 ≤ 1 - x := by linarith
        positivity
      linarith
    have h_sub : 0 ≤ Real.sqrt (1 + x) - (1 + x * α) := by linarith
    have h_mul : 0 ≤ x * (Real.sqrt (1 + x) - (1 + x * α)) := mul_nonneg hx0 h_sub
    linarith
  linarith

/-- Two-sided cubic-radical sandwich inequality on `[0, 1]`. -/
theorem ach_f_lemma {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 * (Real.sqrt (1 + x) - 1) ≤ Real.sqrt (1 + x ^ 3) - 1 ∧
      Real.sqrt (1 + x ^ 3) - 1 ≤ x * (Real.sqrt (1 + x) - 1) :=
  ⟨ach_f_lemma_left hx, ach_f_lemma_right hx⟩

/-! ### Achievability Exponent Comparison -/

private lemma log_le_pade {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Real.log y ≤ 2 - 4 / (y + 1) := by
  let f : ℝ → ℝ := fun t => 2 - 4 / (t + 1) - Real.log t
  have hconv : Convex ℝ (Set.Ioc (0 : ℝ) 1) := convex_Ioc 0 1
  have hcont : ContinuousOn f (Set.Ioc (0 : ℝ) 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_const ?_) ?_
    · exact ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
        (fun t ht => by linarith [ht.1])
    · exact Real.continuousOn_log.mono (fun t ht => ht.1.ne')
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ioc (0 : ℝ) 1)) := by
    rw [interior_Ioc]
    refine DifferentiableOn.sub (DifferentiableOn.sub (differentiableOn_const 2) ?_) ?_
    · exact DifferentiableOn.div (differentiableOn_const 4)
        (differentiableOn_id.add (differentiableOn_const 1)) (fun t ht => by linarith [ht.1])
    · exact DifferentiableOn.log differentiableOn_id (fun t ht => ht.1.ne')
  have hderiv : ∀ t ∈ interior (Set.Ioc (0 : ℝ) 1), deriv f t ≤ 0 := by
    rw [interior_Ioc]
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht0 : t ≠ 0 := ht_pos.ne'
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => 4 / (t + 1)) ((0 * (t + 1) - 4 * 1) / (t + 1) ^ 2) t :=
      (hasDerivAt_const t (4 : ℝ)).div ((hasDerivAt_id t).add_const 1) ht1
    have hd_f :
        HasDerivAt f (0 - (0 * (t + 1) - 4 * 1) / (t + 1) ^ 2 - t⁻¹) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub hd1).sub (Real.hasDerivAt_log ht0)
    rw [hd_f.deriv]
    have h_eq :
        0 - (0 * (t + 1) - 4 * 1) / (t + 1) ^ 2 - t⁻¹ =
          -(t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp
      ring
    rw [h_eq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (t - 1))) (by positivity)
  have hanti : AntitoneOn f (Set.Ioc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos hconv hcont hdiff hderiv
  have h_le : f 1 ≤ f y := hanti ⟨hy0, hy1⟩ ⟨zero_lt_one, le_rfl⟩ hy1
  dsimp [f] at h_le
  rw [Real.log_one] at h_le
  linarith

private lemma ach_f_log_bound {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) ≤
      -2 * (Real.sqrt 2 - 1) * x := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1x_nonneg : 0 ≤ 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hquad_pos : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  set s := Real.sqrt (1 + x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1px_pos
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt h1px_pos.le
  set y := (Real.sqrt (1 - x + x ^ 2) + 1 - x) / (s + 1)
  have hy_num_pos : 0 < Real.sqrt (1 - x + x ^ 2) + (1 - x) := by positivity
  have hy_den_pos : 0 < s + 1 := by positivity
  have hy_pos : 0 < y := div_pos (by linarith) hy_den_pos
  have h_prod_sqrt : s * Real.sqrt (1 - x + x ^ 2) = Real.sqrt (1 + x ^ 3) := by
    rw [← Real.sqrt_mul h1px_pos.le]
    have h_alg : (1 + x) * (1 - x + x ^ 2) = 1 + x ^ 3 := by ring
    rw [h_alg]
  have hy_rewrite :
      y = (Real.sqrt (1 + x ^ 3) + (1 - x) * s) / (s * (s + 1)) := by
    dsimp [y]
    rw [← h_prod_sqrt]
    field_simp
    ring
  have h_ach_r : Real.sqrt (1 + x ^ 3) - 1 ≤ x * (s - 1) :=
    ach_f_lemma_right ⟨hx0.le, hx1⟩
  have h_num_le : Real.sqrt (1 + x ^ 3) + (1 - x) * s ≤ 1 - x + s := by linarith
  have h_den_pos : 0 < s * (s + 1) := by positivity
  have hy_le_u : y ≤ (1 - x + s) / (s * (s + 1)) := by
    rw [hy_rewrite]
    exact div_le_div_of_nonneg_right h_num_le h_den_pos.le
  have hu_simp : (1 - x + s) / (s * (s + 1)) = (2 - s) / s := by
    have h1xs : 1 - x + s = (2 - s) * (s + 1) := by
      dsimp [s]
      ring_nf
      rw [Real.sq_sqrt h1px_pos.le]
      ring
    rw [h1xs]
    have hs1_ne : s + 1 ≠ 0 := by linarith
    field_simp
  have hy_le_s : y ≤ (2 - s) / s := hy_le_u.trans_eq hu_simp
  have hy_le_one : y ≤ 1 := by
    have h_num_le_den : 1 - x + s ≤ s * (s + 1) := by
      have h_eq : s * (s + 1) - (1 - x + s) = 2 * x := by
        dsimp [s]
        ring_nf
        rw [Real.sq_sqrt h1px_pos.le]
        ring
      linarith
    exact hy_le_u.trans ((div_le_one h_den_pos).mpr h_num_le_den)
  have h_pade : Real.log y ≤ 2 - 4 / (y + 1) := log_le_pade hy_pos hy_le_one
  have h_recip : 4 / ((2 - s) / s + 1) ≤ 4 / (y + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h_simp_4 : 4 / ((2 - s) / s + 1) = 2 * s := by
    field_simp
    ring
  have h_log_le_s : Real.log y ≤ 2 * (1 - s) := by linarith
  have h_s_lower : 1 + x * (Real.sqrt 2 - 1) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h_diff :
        (1 + x) - (1 + x * (Real.sqrt 2 - 1)) ^ 2 =
          x * (1 - x) * (Real.sqrt 2 - 1) ^ 2 + x * (2 - Real.sqrt 2 ^ 2) := by
      ring
    rw [h2_sq] at h_diff
    have h_nonneg : 0 ≤ x * (1 - x) * (Real.sqrt 2 - 1) ^ 2 := by positivity
    linarith
  linarith

/-- Achievability exponent comparison inequality on `(0, 1)`. -/
theorem ach_f_func {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) +
      (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + Real.sqrt (1 + x) ≤
        (Real.sqrt 2 - 1) ^ 2 * x := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hquad_pos : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  set s := Real.sqrt (1 + x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1px_pos
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt h1px_pos.le
  have h_prod_sqrt : s * Real.sqrt (1 - x + x ^ 2) = Real.sqrt (1 + x ^ 3) := by
    rw [← Real.sqrt_mul h1px_pos.le]
    have h_alg : (1 + x) * (1 - x + x ^ 2) = 1 + x ^ 3 := by ring
    rw [h_alg]
  have h_log :
      Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (s + 1)) ≤ -2 * (Real.sqrt 2 - 1) * x :=
    ach_f_log_bound ⟨hx0, hx1.le⟩
  have h_ach_l : x ^ 2 * (s - 1) ≤ Real.sqrt (1 + x ^ 3) - 1 :=
    ach_f_lemma_left ⟨hx0.le, hx1.le⟩
  have h_g_num :
      x * s - Real.sqrt (1 + x ^ 3) + 1 - x ^ 2 ≤ x * ((1 - x) * s) := by
    linarith
  have h_den_pos : 0 < (1 - x) * s := mul_pos h1x_pos hs_pos
  have h_g_eq :
      (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + s =
        (x * s - Real.sqrt (1 + x ^ 3) + 1 - x ^ 2) / ((1 - x) * s) := by
    rw [← h_prod_sqrt]
    have h_alg :
        (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + s =
          (x * s - s * Real.sqrt (1 - x + x ^ 2) + (1 - x) * s ^ 2) / ((1 - x) * s) := by
      field_simp
    rw [h_alg, hs_sq]
    ring_nf
  have h_g_le : (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + s ≤ x := by
    rw [h_g_eq]
    exact (div_le_iff₀ h_den_pos).mpr h_g_num
  have h_rhs_id : -2 * (Real.sqrt 2 - 1) * x + x = (Real.sqrt 2 - 1) ^ 2 * x := by
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h2_sq]
    ring
  linarith

/-- Continuous extension of the achievability exponent comparison inequality to `(0, 1]`. -/
theorem ach_f_func_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) -
      1 / (x + Real.sqrt (1 - x + x ^ 2)) + Real.sqrt (1 + x) ≤
        (Real.sqrt 2 - 1) ^ 2 * x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have h_log :
        Real.log ((Real.sqrt (1 - 1 + (1 : ℝ) ^ 2) + 1 - 1) / (Real.sqrt (1 + 1) + 1)) ≤
          -2 * (Real.sqrt 2 - 1) * 1 :=
      ach_f_log_bound ⟨zero_lt_one, le_rfl⟩
    have h2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num at h_log ⊢
    linarith
  · have h_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx_lt⟩
    have h_alg :
        (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) =
          -(1 / (x + Real.sqrt (1 - x + x ^ 2))) := by
      have h1x_ne : 1 - x ≠ 0 := by linarith
      have hquad_pos : 0 < Real.sqrt (1 - x + x ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (1 - x)])
      have hden_ne : x + Real.sqrt (1 - x + x ^ 2) ≠ 0 := by linarith [hx.1]
      have hsq : Real.sqrt (1 - x + x ^ 2) ^ 2 = 1 - x + x ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg (1 - x)])
      field_simp
      rw [← sub_eq_zero]
      ring_nf
      rw [hsq]
      ring
    have h_main := ach_f_func h_Ioo
    rw [h_alg] at h_main
    linarith

/-- Achievability exponent comparison inequality at the continuous limit `x = 1`. -/
theorem ach_f_func_at_one :
    Real.log ((Real.sqrt (1 - 1 + (1 : ℝ) ^ 2) + 1 - 1) / (Real.sqrt (1 + 1) + 1)) -
      1 / 2 + Real.sqrt (1 + 1) ≤ (Real.sqrt 2 - 1) ^ 2 * 1 := by
  have h := ach_f_func_Ioc ⟨zero_lt_one, le_rfl⟩
  norm_num at h ⊢
  exact h

/-- Left-hand limit at `x = 1` of the achievability exponent comparison expression. -/
theorem ach_f_func_tendsto_at_one :
    Filter.Tendsto
      (fun x : ℝ =>
        Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) +
          (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + Real.sqrt (1 + x))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.log ((Real.sqrt (1 - 1 + (1 : ℝ) ^ 2) + 1 - 1) /
        (Real.sqrt (1 + 1) + 1)) - 1 / 2 + Real.sqrt (1 + 1))) := by
  let g : ℝ → ℝ := fun x =>
    Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) -
      1 / (x + Real.sqrt (1 - x + x ^ 2)) + Real.sqrt (1 + x)
  have hg_cont : ContinuousAt g 1 := by
    have hq1 : (1 : ℝ) - 1 + 1 ^ 2 ≠ 0 := by norm_num
    have hden1 : (1 : ℝ) + Real.sqrt (1 - 1 + 1 ^ 2) ≠ 0 := by norm_num
    have hden2 : Real.sqrt ((1 : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hlog_ne :
        (Real.sqrt ((1 : ℝ) - 1 + 1 ^ 2) + 1 - 1) / (Real.sqrt (1 + 1) + 1) ≠ 0 := by
      positivity
    fun_prop (disch := assumption)
  have hg_eq :
      g 1 = Real.log ((Real.sqrt (1 - 1 + (1 : ℝ) ^ 2) + 1 - 1) /
        (Real.sqrt (1 + 1) + 1)) - 1 / 2 + Real.sqrt (1 + 1) := by
    dsimp [g]
    norm_num
  rw [← hg_eq]
  refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_lt : x < 1 := hx
  have h1x_ne : 1 - x ≠ 0 := by linarith
  have hquad_nonneg : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  have hsq : Real.sqrt (1 - x + x ^ 2) ^ 2 = 1 - x + x ^ 2 := Real.sq_sqrt hquad_nonneg
  have hden_ne : x + Real.sqrt (1 - x + x ^ 2) ≠ 0 := by
    intro hzero
    have h_eq : Real.sqrt (1 - x + x ^ 2) = -x := by linarith
    have h_sq_eq : Real.sqrt (1 - x + x ^ 2) ^ 2 = (-x) ^ 2 := by rw [h_eq]
    linarith
  dsimp [g]
  have h_alg :
      (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) =
        -(1 / (x + Real.sqrt (1 - x + x ^ 2))) := by
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    rw [hsq]
    ring
  linarith

/-! ### Quadratic-Radical Threshold Inequality -/

/-- For `c \in [0, 1]`, `1 \le x_0`, `x_0 ^ 2 - 1 \le x`, and `c \le \sqrt{(x_0 - 1) / (x_0 + 1)}`,
we have `-1 + \sqrt{1 + x} \ge c * \sqrt{x}`. -/
theorem ineq_sqrt {c x x₀ : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx₀ : 1 ≤ x₀)
    (hx : x₀ ^ 2 - 1 ≤ x) (hc_le : c ≤ Real.sqrt ((x₀ - 1) / (x₀ + 1))) :
    -1 + Real.sqrt (1 + x) ≥ c * Real.sqrt x := by
  have hc0 : 0 ≤ c := hc.1
  have hx_nonneg : 0 ≤ x := by nlinarith
  have h1x_pos : 0 < 1 + x := by linarith
  set s := Real.sqrt (1 + x)
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt h1x_pos.le
  have hx₀_le_s : x₀ ≤ s := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x₀)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc_sq : c ^ 2 ≤ (x₀ - 1) / (x₀ + 1) := by
    have h_nonneg : 0 ≤ (x₀ - 1) / (x₀ + 1) := div_nonneg (by linarith) (by linarith)
    calc
      c ^ 2 ≤ Real.sqrt ((x₀ - 1) / (x₀ + 1)) ^ 2 :=
        pow_le_pow_left₀ hc0 hc_le 2
      _ = (x₀ - 1) / (x₀ + 1) := Real.sq_sqrt h_nonneg
  have h_frac_le : (x₀ - 1) / (x₀ + 1) ≤ (s - 1) / (s + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hc_sq_s : c ^ 2 ≤ (s - 1) / (s + 1) := hc_sq.trans h_frac_le
  have hc_mul_s : c ^ 2 * (s + 1) ≤ s - 1 := (le_div_iff₀ (by linarith)).mp hc_sq_s
  have hs_sub_nonneg : 0 ≤ s - 1 := by linarith
  have h_sq_ineq : (c * Real.sqrt x) ^ 2 ≤ (s - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx_nonneg]
    have hx_eq : x = (s - 1) * (s + 1) := by
      dsimp [s]
      ring_nf
      rw [Real.sq_sqrt h1x_pos.le]
      ring
    rw [hx_eq]
    nlinarith
  have h_le : c * Real.sqrt x ≤ s - 1 :=
    (abs_le_of_sq_le_sq' h_sq_ineq hs_sub_nonneg).2
  linarith

end Papers.arxiv_2206_12011

end

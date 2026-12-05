module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Exponential and Logarithmic Legendre-Transformation Pairs

This module formalizes the exponential and logarithmic Legendre-transformation pairs in Part III
(together with the exponential specializations and reverse readings in Section 4) of Quinn T. Kolt,
Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation pairs with
methodologies for construction, authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

## Main declarations

* `LegendreTransform.legendreTransformOn_exp`, `LegendreTransform.isLegendrePairOn_mul_log_sub_self`
  — explicit `legendreTransformOn` formula and inverse pair for `exp` and `m ↦ m * log m - m`
  (bridging `LegendreTransform.isLegendrePairOn_exp` and `LegendreTransform.isConvexLegendreOn_exp`
  from `Defs.lean`).
* `LegendreTransform.sign_eq_sign_sub_one_iff_div_log_pos`,
  `LegendreTransform.setOf_sign_eq_sign_sub_one_of_one_lt`,
  `LegendreTransform.setOf_sign_eq_sign_sub_one_of_lt_one`,
  `LegendreTransform.isLegendrePairOn_rpow_const`,
  `LegendreTransform.isConvexLegendreOn_rpow_const`,
  `LegendreTransform.isLegendrePairOn_exp_of_rpow_const` — general exponential `x ↦ a ^ x` on
  `{m | sign m = sign (a - 1)}` for `0 < a` and `a ≠ 1`, and specialization at `a = exp 1`.
* `LegendreTransform.one_div_one_add_exp_neg_eq_exp_div`,
  `LegendreTransform.one_div_one_add_exp_neg_eq_sigmoid`,
  `LegendreTransform.isLegendrePairOn_logistic_Iio`,
  `LegendreTransform.isLegendrePairOn_logistic_Ioi`,
  `LegendreTransform.half_mul_one_sub_exp_neg_div_eq`,
  `LegendreTransform.isLegendrePairOn_half_one_sub_exp_neg_div_Iio`,
  `LegendreTransform.isLegendrePairOn_half_one_sub_exp_neg_div_Ioi` — logistic and centered
  logistic curves and their `x < 0` and `0 < x` Legendre-pair branches on `(0, 1 / 4)`.
* `LegendreTransform.isLegendrePairOn_log`, `LegendreTransform.isConcaveLegendreOn_log`,
  `LegendreTransform.isLegendrePairOn_mul_log`, `LegendreTransform.isConvexLegendreOn_mul_log`,
  `LegendreTransform.isLegendrePairOn_exp_sub_one`,
  `LegendreTransform.isConvexLegendreOn_exp_sub_one` — `log`, `x ↦ x * log x`, and reverse pair
  `x ↦ exp (x - 1)` with `m ↦ m * log m`.
* `LegendreTransform.isLegendrePairOn_logit_Ioo_left`,
  `LegendreTransform.isLegendrePairOn_logit_Ioo_right`,
  `LegendreTransform.isLegendrePairOn_log_div_add_one_Iio`,
  `LegendreTransform.isLegendrePairOn_log_div_add_one_Ioi`,
  `LegendreTransform.isLegendrePairOn_log_sub_one_div`,
  `LegendreTransform.isConcaveLegendreOn_log_sub_one_div`,
  `LegendreTransform.isLegendrePairOn_log_add_two_mul_sqrt`,
  `LegendreTransform.isConcaveLegendreOn_log_add_two_mul_sqrt`,
  `LegendreTransform.isLegendrePairOn_log_add_sq_div_two_Ioo`,
  `LegendreTransform.isLegendrePairOn_log_add_sq_div_two_Ioi`,
  `LegendreTransform.isLegendrePairOn_mul_log_sq_sub_Ioo`,
  `LegendreTransform.isLegendrePairOn_mul_log_sq_sub_Ioi` — logit, rational-logarithmic, and
  algebraic-logarithmic Legendre pairs.
* `LegendreTransform.isLegendrePairOn_log_one_add_exp`,
  `LegendreTransform.isConvexLegendreOn_log_one_add_exp`,
  `LegendreTransform.isLegendrePairOn_neg_log_one_sub_exp`,
  `LegendreTransform.isConvexLegendreOn_neg_log_one_sub_exp`,
  `LegendreTransform.isLegendrePairOn_log_one_sub_exp_neg`,
  `LegendreTransform.isConcaveLegendreOn_log_one_sub_exp_neg` — Fermi–Dirac and Bose–Einstein
  logarithmic-exponential pairs.

## Source correspondence

* Section 4:
  `LegendreTransform.legendreTransformOn_exp`,
  `LegendreTransform.isLegendrePairOn_exp_of_rpow_const`,
  `LegendreTransform.isLegendrePairOn_exp_sub_one`,
  `LegendreTransform.isConvexLegendreOn_exp_sub_one`.
* Part III: all exponential, logistic,
  logarithmic, rational-logarithmic, algebraic-logarithmic, Fermi–Dirac, and Bose–Einstein entries
  listed under Main declarations above (together with `LegendreTransform.isLegendrePairOn_exp` and
  `LegendreTransform.isConvexLegendreOn_exp` in `Defs.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Private Calculus and Duality Helpers -/

private lemma IsLegendrePairOn.sub_const {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (c : ℝ) :
    IsLegendrePairOn (fun x ↦ f x - c) (fun m ↦ g m + c) U V :=
  IsLegendrePairOn.of_hasDerivAt (fun _ hx ↦ (h.hasDerivAt hx).sub_const c) h.bijOn_deriv
    fun _ hx ↦ by linarith [h.dual_deriv_eq hx]

private lemma hasDerivAt_log_div_one_sub {x : ℝ} (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t / (1 - t))) (1 / (x * (1 - x))) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (1 - t))
      ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_id x).div (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv
      (by ring)) hx1
  exact (hdiv.log (div_ne_zero hx0 hx1)).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_log_div_add_one {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t / (t + 1))) (1 / (x * (x + 1))) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (t + 1))
      ((1 * (x + 1) - x * 1) / (x + 1) ^ 2) x :=
    (hasDerivAt_id x).div (((hasDerivAt_id x).add_const (1 : ℝ)).congr_deriv (by ring)) hx1
  exact (hdiv.log (div_ne_zero hx0 hx1)).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_log_sub_one_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log t - 1 / t) (x⁻¹ + (x ^ 2)⁻¹) x := by
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx.ne'
  exact ((Real.hasDerivAt_log hx.ne').sub hd_inv).congr_deriv (sub_neg_eq_add _ _)

private lemma hasDerivAt_log_add_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log t + 2 * √t) (x⁻¹ + (√x)⁻¹) x := by
  have hsq_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  exact (Real.hasDerivAt_log hx.ne').add
    (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv (by field_simp [hsq_ne]))

private lemma hasDerivAt_mul_log_sq_sub {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2 - 2 * t * Real.log t + 2 * t)
      ((Real.log x) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2)
      (1 * (Real.log x) ^ 2 + x * (2 * Real.log x ^ (2 - 1) * x⁻¹)) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx).pow 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * (Real.log x + 1)) x :=
    ((Real.hasDerivAt_mul_log hx).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ring)
  exact ((h1.sub h2).add ((hasDerivAt_id x).const_mul 2)).congr_deriv (by field_simp [hx]; ring)

private lemma hasDerivAt_neg_log_one_sub_exp {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (1 - Real.exp t))
      (Real.exp x / (1 - Real.exp x)) x := by
  have hsub_pos : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)
  have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp t) (-Real.exp x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
  exact ((hd_in.log hsub_pos.ne').neg).congr_deriv (by ring)

private lemma hasDerivAt_log_one_sub_exp_neg {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-t)))
      (Real.exp (-x) / (1 - Real.exp (-x))) x := by
  have hsub_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_neg x).exp)).congr_deriv (by ring)
  exact (hd_in.log hsub_pos.ne').congr_deriv (by ring)

/-! ### Natural and General Exponential Functions -/

/-- Explicit evaluation of `legendreTransformOn Real.exp Set.univ` at any positive slope `m`:
`legendreTransformOn Real.exp Set.univ m = m * log m - m`. -/
theorem legendreTransformOn_exp {m : ℝ} (hm : 0 < m) :
    legendreTransformOn Real.exp Set.univ m = m * Real.log m - m :=
  (isLegendrePairOn_exp.eq_legendreTransformOn hm).symm

/-- Inverse classical Legendre-transformation pair for `m ↦ m * log m - m` on `(0, ∞)` and `exp`
on `ℝ`. -/
theorem isLegendrePairOn_mul_log_sub_self :
    IsLegendrePairOn (fun m : ℝ ↦ m * Real.log m - m) Real.exp (Set.Ioi 0) Set.univ := by
  refine isLegendrePairOn_exp.symm isOpen_univ ?_
  rw [Real.deriv_exp]
  exact Real.continuous_exp.continuousOn

/-- For `0 < a` and `a ≠ 1`, a real slope `m` satisfies `sign m = sign (a - 1)` if and only if
`0 < m / log a`. -/
theorem sign_eq_sign_sub_one_iff_div_log_pos {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    Real.sign m = Real.sign (a - 1) ↔ 0 < m / Real.log a := by
  rcases lt_or_gt_of_ne ha1 with hlt | hgt
  · have hlog : Real.log a < 0 := Real.log_neg ha hlt
    rw [Real.sign_of_neg (sub_neg.mpr hlt)]
    refine ⟨fun hm ↦ div_pos_of_neg_of_neg ?_ hlog, fun hdiv ↦ Real.sign_of_neg ?_⟩
    · rcases lt_trichotomy m 0 with hmn | rfl | hmp
      · exact hmn
      · norm_num at hm
      · rw [Real.sign_of_pos hmp] at hm; norm_num at hm
    · have hmul : m / Real.log a * Real.log a < 0 := mul_neg_of_pos_of_neg hdiv hlog
      rwa [div_mul_cancel₀ _ hlog.ne] at hmul
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), div_pos_iff_of_pos_right (Real.log_pos hgt)]
    refine ⟨fun hm ↦ ?_, Real.sign_of_pos⟩
    rcases lt_trichotomy m 0 with hmn | rfl | hmp
    · rw [Real.sign_of_neg hmn] at hm; norm_num at hm
    · norm_num at hm
    · exact hmp

/-- When `1 < a`, the slope condition `{m | sign m = sign (a - 1)}` equals `(0, ∞)`. -/
theorem setOf_sign_eq_sign_sub_one_of_one_lt {a : ℝ} (ha : 1 < a) :
    {m : ℝ | Real.sign m = Real.sign (a - 1)} = Set.Ioi 0 := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi,
    sign_eq_sign_sub_one_iff_div_log_pos (zero_lt_one.trans ha) ha.ne',
    div_pos_iff_of_pos_right (Real.log_pos ha)]

/-- When `a < 1`, the slope condition `{m | sign m = sign (a - 1)}` equals `(-∞, 0)`. -/
theorem setOf_sign_eq_sign_sub_one_of_lt_one {a : ℝ} (ha1 : a < 1) :
    {m : ℝ | Real.sign m = Real.sign (a - 1)} = Set.Iio 0 := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_Iio, Real.sign_of_neg (sub_neg.mpr ha1)]
  refine ⟨fun hm ↦ ?_, Real.sign_of_neg⟩
  rcases lt_trichotomy m 0 with hmn | rfl | hmp
  · exact hmn
  · norm_num at hm
  · rw [Real.sign_of_pos hmp] at hm; norm_num at hm

/-- Classical Legendre-transformation pair for `x ↦ a ^ x` on `ℝ` and
`m ↦ (m / log a) * log (m / log a) - m / log a` on `{m | sign m = sign (a - 1)}` for `0 < a` and
`a ≠ 1`. -/
theorem isLegendrePairOn_rpow_const {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    IsLegendrePairOn (fun x : ℝ ↦ a ^ x)
      (fun m : ℝ ↦ (m / Real.log a) * Real.log (m / Real.log a) - m / Real.log a)
      Set.univ {m : ℝ | Real.sign m = Real.sign (a - 1)} := by
  have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ a ^ x * Real.log a)
    (xInv := fun m : ℝ ↦ Real.log (m / Real.log a) / Real.log a)
    (fun x _ ↦ (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt)
    (fun x _ ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ by rw [mul_div_cancel_right₀ _ hlog_ne, Real.log_rpow ha,
      mul_div_cancel_right₀ _ hlog_ne])
    (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · rw [Set.mem_ofPred_eq, sign_eq_sign_sub_one_iff_div_log_pos ha ha1,
      mul_div_cancel_right₀ _ hlog_ne]
    exact Real.rpow_pos_of_pos ha x
  · have hm_pos := (sign_eq_sign_sub_one_iff_div_log_pos ha ha1).mp hm
    rw [Real.rpow_def_of_pos ha, mul_div_cancel₀ _ hlog_ne, Real.exp_log hm_pos,
      div_mul_cancel₀ _ hlog_ne]
  · have hm_pos := (sign_eq_sign_sub_one_iff_div_log_pos ha ha1).mp hm
    rw [Real.rpow_def_of_pos ha, mul_div_cancel₀ _ hlog_ne, Real.exp_log hm_pos]; ring

/-- Variational convex Legendre–Fenchel pair for `x ↦ a ^ x` on `ℝ` and
`m ↦ (m / log a) * log (m / log a) - m / log a` on `{m | sign m = sign (a - 1)}` for `0 < a` and
`a ≠ 1`. -/
theorem isConvexLegendreOn_rpow_const {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    IsConvexLegendreOn (fun x : ℝ ↦ a ^ x)
      (fun m : ℝ ↦ (m / Real.log a) * Real.log (m / Real.log a) - m / Real.log a)
      Set.univ {m : ℝ | Real.sign m = Real.sign (a - 1)} :=
  (isLegendrePairOn_rpow_const ha ha1).isConvexLegendreOn Set.univ_nonempty (convexOn_rpow_left ha)

/-- Specializing `isLegendrePairOn_rpow_const` to `a = exp 1` recovers the classical Legendre pair
for `exp` on `ℝ` and `m ↦ m * log m - m` on `(0, ∞)`. -/
theorem isLegendrePairOn_exp_of_rpow_const :
    IsLegendrePairOn Real.exp (fun m : ℝ ↦ m * Real.log m - m) Set.univ (Set.Ioi 0) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hpair := isLegendrePairOn_rpow_const (Real.exp_pos 1) he1.ne'
  rw [setOf_sign_eq_sign_sub_one_of_one_lt he1] at hpair
  refine (hpair.congr_primal isOpen_univ fun x _ ↦ Real.exp_one_rpow x).congr_dual fun _ _ ↦ ?_
  simp [Real.log_exp]

/-! ### Logistic and Centered Logistic Functions -/

/-- Algebraic equivalence `1 / (1 + exp (-x)) = exp x / (1 + exp x)` of the two standard forms of
the logistic function. -/
theorem one_div_one_add_exp_neg_eq_exp_div (x : ℝ) :
    1 / (1 + Real.exp (-x)) = Real.exp x / (1 + Real.exp x) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    1 * (1 + Real.exp x) = Real.exp x + Real.exp x * Real.exp (-x) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    _ = Real.exp x * (1 + Real.exp (-x)) := by ring

/-- Identification of `1 / (1 + exp (-x))` with `Real.sigmoid x`. -/
theorem one_div_one_add_exp_neg_eq_sigmoid (x : ℝ) :
    1 / (1 + Real.exp (-x)) = Real.sigmoid x := by
  rw [Real.sigmoid_def, one_div]

private lemma logistic_ratio_sub {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (1 - 2 * m - √(1 - 4 * m)) / (2 * m) =
      ((1 - √(1 - 4 * m)) / 2) / (1 - (1 - √(1 - 4 * m)) / 2) := by
  have hr_pos : 0 < √(1 - 4 * m) := Real.sqrt_pos.mpr (by linarith [hm.2])
  rw [div_eq_div_iff (by linarith [hm.1]) (by linarith)]
  nlinarith [Real.sq_sqrt (by linarith [hm.2] : 0 ≤ 1 - 4 * m)]

private lemma logistic_ratio_add {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (1 - 2 * m + √(1 - 4 * m)) / (2 * m) =
      ((1 + √(1 - 4 * m)) / 2) / (1 - (1 + √(1 - 4 * m)) / 2) := by
  have hr_nonneg : 0 ≤ 1 - 4 * m := by linarith [hm.2]
  have hr_lt_one : √(1 - 4 * m) < 1 := by
    nlinarith [Real.sq_sqrt hr_nonneg, Real.sqrt_nonneg (1 - 4 * m), hm.1]
  rw [div_eq_div_iff (by linarith [hm.1]) (by linarith)]
  nlinarith [Real.sq_sqrt hr_nonneg]

private lemma sigmoid_logistic_sub {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Real.log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)) < 0 ∧
      Real.sigmoid (Real.log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m))) =
        (1 - √(1 - 4 * m)) / 2 := by
  have hr_nonneg : 0 ≤ 1 - 4 * m := by linarith [hm.2]
  have hr_pos : 0 < √(1 - 4 * m) := Real.sqrt_pos.mpr (by linarith [hm.2])
  have hr_lt_one : √(1 - 4 * m) < 1 := by
    nlinarith [Real.sq_sqrt hr_nonneg, Real.sqrt_nonneg (1 - 4 * m), hm.1]
  rw [logistic_ratio_sub hm]
  exact ⟨Real.log_neg (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)),
    Real.sigmoid_log_div_one_sub (by linarith) (by linarith)⟩

private lemma sigmoid_logistic_add {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < Real.log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)) ∧
      Real.sigmoid (Real.log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m))) =
        (1 + √(1 - 4 * m)) / 2 := by
  have hr_nonneg : 0 ≤ 1 - 4 * m := by linarith [hm.2]
  have hr_pos : 0 < √(1 - 4 * m) := Real.sqrt_pos.mpr (by linarith [hm.2])
  have hr_lt_one : √(1 - 4 * m) < 1 := by
    nlinarith [Real.sq_sqrt hr_nonneg, Real.sqrt_nonneg (1 - 4 * m), hm.1]
  rw [logistic_ratio_add hm]
  exact ⟨Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)),
    Real.sigmoid_log_div_one_sub (by linarith) (by linarith)⟩

/-- Classical Legendre-transformation pair for the convex branch of the logistic function
`x ↦ 1 / (1 + exp (-x))` on `(-∞, 0)` and
`m ↦ m * log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)) - (1 - √(1 - 4 * m)) / 2` on `(0, 1 / 4)`. -/
theorem isLegendrePairOn_logistic_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ 1 / (1 + Real.exp (-x)))
      (fun m : ℝ ↦
        m * Real.log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)) - (1 - √(1 - 4 * m)) / 2)
      (Set.Iio 0) (Set.Ioo 0 (1 / 4)) := by
  refine (IsLegendrePairOn.of_hasDerivAt_inv_dual (f := Real.sigmoid)
    (f' := fun x : ℝ ↦ Real.sigmoid x * (1 - Real.sigmoid x))
    (xInv := fun m : ℝ ↦ Real.log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)))
    (fun x _ ↦ Real.hasDerivAt_sigmoid x) (fun x hx ↦ ?_)
    (fun _ hm ↦ (sigmoid_logistic_sub hm).1) (fun x hx ↦ ?_)
    (fun m hm ↦ by
      rw [(sigmoid_logistic_sub hm).2]
      nlinarith [Real.sq_sqrt (by linarith [hm.2] : 0 ≤ 1 - 4 * m)])
    (fun _ hm ↦ by rw [(sigmoid_logistic_sub hm).2])).congr_primal isOpen_Iio
      fun x _ ↦ (one_div_one_add_exp_neg_eq_sigmoid x).symm
  · have hs0 : 0 < Real.sigmoid x := Real.sigmoid_pos x
    have hs2 : Real.sigmoid x < 1 / 2 := by
      have hlt := Real.sigmoid_strictMono hx; rw [Real.sigmoid_zero] at hlt; linarith
    exact ⟨by nlinarith, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs2.ne)]⟩
  · have hs0 : 0 < Real.sigmoid x := Real.sigmoid_pos x
    have hs2 : Real.sigmoid x < 1 / 2 := by
      have hlt := Real.sigmoid_strictMono hx; rw [Real.sigmoid_zero] at hlt; linarith
    have hm_mem : Real.sigmoid x * (1 - Real.sigmoid x) ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨by nlinarith, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs2.ne)]⟩
    have hsqrt : √(1 - 4 * (Real.sigmoid x * (1 - Real.sigmoid x))) =
        1 - 2 * Real.sigmoid x := by
      rw [show 1 - 4 * (Real.sigmoid x * (1 - Real.sigmoid x)) =
          (1 - 2 * Real.sigmoid x) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [logistic_ratio_sub hm_mem, hsqrt,
      show (1 - (1 - 2 * Real.sigmoid x)) / 2 / (1 - (1 - (1 - 2 * Real.sigmoid x)) / 2) =
        Real.sigmoid x / (1 - Real.sigmoid x) by ring]
    exact Real.log_sigmoid_div_one_sub x

/-- Classical Legendre-transformation pair for the concave branch of the logistic function
`x ↦ 1 / (1 + exp (-x))` on `(0, ∞)` and
`m ↦ m * log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)) - (1 + √(1 - 4 * m)) / 2` on `(0, 1 / 4)`. -/
theorem isLegendrePairOn_logistic_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ 1 / (1 + Real.exp (-x)))
      (fun m : ℝ ↦
        m * Real.log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)) - (1 + √(1 - 4 * m)) / 2)
      (Set.Ioi 0) (Set.Ioo 0 (1 / 4)) := by
  refine (IsLegendrePairOn.of_hasDerivAt_inv_dual (f := Real.sigmoid)
    (f' := fun x : ℝ ↦ Real.sigmoid x * (1 - Real.sigmoid x))
    (xInv := fun m : ℝ ↦ Real.log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)))
    (fun x _ ↦ Real.hasDerivAt_sigmoid x) (fun x hx ↦ ?_)
    (fun _ hm ↦ (sigmoid_logistic_add hm).1) (fun x hx ↦ ?_)
    (fun m hm ↦ by
      rw [(sigmoid_logistic_add hm).2]
      nlinarith [Real.sq_sqrt (by linarith [hm.2] : 0 ≤ 1 - 4 * m)])
    (fun _ hm ↦ by rw [(sigmoid_logistic_add hm).2])).congr_primal isOpen_Ioi
      fun x _ ↦ (one_div_one_add_exp_neg_eq_sigmoid x).symm
  · have hs1 : Real.sigmoid x < 1 := Real.sigmoid_lt_one x
    have hs2 : 1 / 2 < Real.sigmoid x := by
      have hlt := Real.sigmoid_strictMono hx; rw [Real.sigmoid_zero] at hlt; linarith
    exact ⟨by nlinarith, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs2.ne')]⟩
  · have hs1 : Real.sigmoid x < 1 := Real.sigmoid_lt_one x
    have hs2 : 1 / 2 < Real.sigmoid x := by
      have hlt := Real.sigmoid_strictMono hx; rw [Real.sigmoid_zero] at hlt; linarith
    have hm_mem : Real.sigmoid x * (1 - Real.sigmoid x) ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨by nlinarith, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs2.ne')]⟩
    have hsqrt : √(1 - 4 * (Real.sigmoid x * (1 - Real.sigmoid x))) =
        2 * Real.sigmoid x - 1 := by
      rw [show 1 - 4 * (Real.sigmoid x * (1 - Real.sigmoid x)) =
          (2 * Real.sigmoid x - 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [logistic_ratio_add hm_mem, hsqrt,
      show (1 + (2 * Real.sigmoid x - 1)) / 2 / (1 - (1 + (2 * Real.sigmoid x - 1)) / 2) =
        Real.sigmoid x / (1 - Real.sigmoid x) by ring]
    exact Real.log_sigmoid_div_one_sub x

/-- Algebraic decomposition
`(1 / 2) * ((1 - exp (-x)) / (1 + exp (-x))) = 1 / (1 + exp (-x)) - 1 / 2` relating the centered
logistic function to a vertical shift of the logistic curve. -/
theorem half_mul_one_sub_exp_neg_div_eq (x : ℝ) :
    (1 / 2 : ℝ) * ((1 - Real.exp (-x)) / (1 + Real.exp (-x))) =
      1 / (1 + Real.exp (-x)) - 1 / 2 := by
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Classical Legendre-transformation pair for the `x < 0` branch of
`x ↦ (1 / 2) * ((1 - exp (-x)) / (1 + exp (-x)))` on `(-∞, 0)` and
`m ↦ m * log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)) + √(1 - 4 * m) / 2` on `(0, 1 / 4)`. -/
theorem isLegendrePairOn_half_one_sub_exp_neg_div_Iio :
    IsLegendrePairOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ((1 - Real.exp (-x)) / (1 + Real.exp (-x))))
      (fun m : ℝ ↦ m * Real.log ((1 - 2 * m - √(1 - 4 * m)) / (2 * m)) + √(1 - 4 * m) / 2)
      (Set.Iio 0) (Set.Ioo 0 (1 / 4)) :=
  ((isLegendrePairOn_logistic_Iio.sub_const (1 / 2)).congr_primal isOpen_Iio
    fun x _ ↦ (half_mul_one_sub_exp_neg_div_eq x).symm).congr_dual fun _ _ ↦ by ring

/-- Classical Legendre-transformation pair for the `0 < x` branch of
`x ↦ (1 / 2) * ((1 - exp (-x)) / (1 + exp (-x)))` on `(0, ∞)` and
`m ↦ m * log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)) - √(1 - 4 * m) / 2` on `(0, 1 / 4)`. -/
theorem isLegendrePairOn_half_one_sub_exp_neg_div_Ioi :
    IsLegendrePairOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ((1 - Real.exp (-x)) / (1 + Real.exp (-x))))
      (fun m : ℝ ↦ m * Real.log ((1 - 2 * m + √(1 - 4 * m)) / (2 * m)) - √(1 - 4 * m) / 2)
      (Set.Ioi 0) (Set.Ioo 0 (1 / 4)) :=
  ((isLegendrePairOn_logistic_Ioi.sub_const (1 / 2)).congr_primal isOpen_Ioi
    fun x _ ↦ (half_mul_one_sub_exp_neg_div_eq x).symm).congr_dual fun _ _ ↦ by ring

/-! ### Natural Logarithm and `x * log x` -/

/-- Classical Legendre-transformation pair for `log` on `(0, ∞)` and `m ↦ 1 + log m` on
`(0, ∞)`. -/
theorem isLegendrePairOn_log :
    IsLegendrePairOn Real.log (fun m : ℝ ↦ 1 + Real.log m) (Set.Ioi 0) (Set.Ioi 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Inv.inv) (xInv := Inv.inv)
    (fun _ hx ↦ Real.hasDerivAt_log hx.ne') (fun _ hx ↦ inv_pos.mpr hx)
    (fun _ hm ↦ inv_pos.mpr hm) (fun x _ ↦ inv_inv x) (fun m _ ↦ inv_inv m)
    (fun m hm ↦ by rw [mul_inv_cancel₀ hm.ne', Real.log_inv, sub_neg_eq_add])

/-- Variational concave Legendre–Fenchel pair for `log` on `(0, ∞)` and `m ↦ 1 + log m` on
`(0, ∞)`. -/
theorem isConcaveLegendreOn_log :
    IsConcaveLegendreOn Real.log (fun m : ℝ ↦ 1 + Real.log m) (Set.Ioi 0) (Set.Ioi 0) :=
  isLegendrePairOn_log.isConcaveLegendreOn ⟨1, zero_lt_one⟩ strictConcaveOn_log_Ioi.concaveOn

/-- Classical Legendre-transformation pair for `x ↦ x * log x` on `(0, ∞)` and
`m ↦ exp (m - 1)` on `ℝ`. -/
theorem isLegendrePairOn_mul_log :
    IsLegendrePairOn (fun x : ℝ ↦ x * Real.log x) (fun m : ℝ ↦ Real.exp (m - 1))
      (Set.Ioi 0) Set.univ :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ Real.log x + 1) (xInv := fun m : ℝ ↦ Real.exp (m - 1))
    (fun _ hx ↦ Real.hasDerivAt_mul_log hx.ne') (fun _ _ ↦ Set.mem_univ _)
    (fun m _ ↦ Real.exp_pos (m - 1)) (fun _ hx ↦ by rw [add_sub_cancel_right, Real.exp_log hx])
    (fun m _ ↦ by rw [Real.log_exp, sub_add_cancel]) (fun m _ ↦ by rw [Real.log_exp]; ring)

/-- Variational convex Legendre–Fenchel pair for `x ↦ x * log x` on `(0, ∞)` and
`m ↦ exp (m - 1)` on `ℝ`. -/
theorem isConvexLegendreOn_mul_log :
    IsConvexLegendreOn (fun x : ℝ ↦ x * Real.log x) (fun m : ℝ ↦ Real.exp (m - 1))
      (Set.Ioi 0) Set.univ :=
  isLegendrePairOn_mul_log.isConvexLegendreOn ⟨1, zero_lt_one⟩
    (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))

/-- Reverse classical Legendre-transformation pair for `x ↦ exp (x - 1)` on `ℝ` and
`m ↦ m * log m` on `(0, ∞)`. -/
theorem isLegendrePairOn_exp_sub_one :
    IsLegendrePairOn (fun x : ℝ ↦ Real.exp (x - 1)) (fun m : ℝ ↦ m * Real.log m)
      Set.univ (Set.Ioi 0) := by
  refine isLegendrePairOn_mul_log.symm isOpen_Ioi ?_
  have hderiv : Set.EqOn (deriv (fun x : ℝ ↦ x * Real.log x)) (fun x : ℝ ↦ Real.log x + 1)
      (Set.Ioi 0) := fun _ hx ↦ (Real.hasDerivAt_mul_log hx.ne').deriv
  exact ((Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)).add
    continuousOn_const).congr hderiv

/-- Variational convex Legendre–Fenchel pair for `x ↦ exp (x - 1)` on `ℝ` and `m ↦ m * log m` on
`(0, ∞)`. -/
theorem isConvexLegendreOn_exp_sub_one :
    IsConvexLegendreOn (fun x : ℝ ↦ Real.exp (x - 1)) (fun m : ℝ ↦ m * Real.log m)
      Set.univ (Set.Ioi 0) := by
  refine isLegendrePairOn_exp_sub_one.isConvexLegendreOn Set.univ_nonempty
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by
    calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
      _ = a * (x - 1) + b * (y - 1) := by ring]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-! ### Logit and Rational-Logarithmic Functions -/

/-- Classical Legendre-transformation pair for the convex branch of the logit function
`x ↦ log (x / (1 - x))` on `(0, 1 / 2)` and
`m ↦ (m - √(m * (m - 4))) / 2 + log ((m - 2 + √(m * (m - 4))) / 2)` on `(4, ∞)`. -/
theorem isLegendrePairOn_logit_Ioo_left :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (x / (1 - x)))
      (fun m : ℝ ↦ (m - √(m * (m - 4))) / 2 + Real.log ((m - 2 + √(m * (m - 4))) / 2))
      (Set.Ioo 0 (1 / 2)) (Set.Ioi 4) := by
  have hsqrt : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      √(1 / (x * (1 - x)) * (1 / (x * (1 - x)) - 4)) = (1 - 2 * x) / (x * (1 - x)) := fun x hx ↦ by
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    rw [show 1 / (x * (1 - x)) * (1 / (x * (1 - x)) - 4) =
        ((1 - 2 * x) / (x * (1 - x))) ^ 2 by field_simp [hx.1.ne', hx1.ne']; ring,
      Real.sqrt_sq (div_nonneg (by linarith [hx.2]) (mul_pos hx.1 hx1).le)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (x * (1 - x))) (xInv := fun m : ℝ ↦ (m - √(m * (m - 4))) / (2 * m))
    (fun x hx ↦ hasDerivAt_log_div_one_sub hx.1.ne' (by linarith [hx.2]))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · rw [Set.mem_Ioi, lt_div_iff₀ (mul_pos hx.1 (by linarith [hx.2]))]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)]
  · have hm4 : 4 < m := hm
    have hr_pos : 0 < √(m * (m - 4)) := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    have hr_sq : √(m * (m - 4)) ^ 2 = m * (m - 4) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    have hr_lt : √(m * (m - 4)) < m := by nlinarith [hr_sq, hr_pos]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  · have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    rw [hsqrt x hx]; field_simp [hx.1.ne', hx1]; ring
  · have hm0 : 0 < m := by linarith [Set.mem_Ioi.mp hm]
    have hr_sq : √(m * (m - 4)) ^ 2 = m * (m - 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith [Set.mem_Ioi.mp hm]))
    rw [show (m - √(m * (m - 4))) / (2 * m) * (1 - (m - √(m * (m - 4))) / (2 * m)) = 1 / m by
      field_simp [hm0.ne']; nlinarith [hr_sq], one_div_one_div]
  · have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    rw [hsqrt x hx, show (1 / (x * (1 - x)) - 2 + (1 - 2 * x) / (x * (1 - x))) / 2 =
        (x / (1 - x))⁻¹ by rw [inv_div]; field_simp [hx.1.ne', hx1]; ring, Real.log_inv]
    field_simp [hx.1.ne', hx1]; ring

/-- Classical Legendre-transformation pair for the concave branch of the logit function
`x ↦ log (x / (1 - x))` on `(1 / 2, 1)` and
`m ↦ (m + √(m * (m - 4))) / 2 + log ((m - 2 - √(m * (m - 4))) / 2)` on `(4, ∞)`. -/
theorem isLegendrePairOn_logit_Ioo_right :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (x / (1 - x)))
      (fun m : ℝ ↦ (m + √(m * (m - 4))) / 2 + Real.log ((m - 2 - √(m * (m - 4))) / 2))
      (Set.Ioo (1 / 2) 1) (Set.Ioi 4) := by
  have hsqrt : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
      √(1 / (x * (1 - x)) * (1 / (x * (1 - x)) - 4)) = (2 * x - 1) / (x * (1 - x)) := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    rw [show 1 / (x * (1 - x)) * (1 / (x * (1 - x)) - 4) =
        ((2 * x - 1) / (x * (1 - x))) ^ 2 by field_simp [hx0.ne', hx1.ne']; ring,
      Real.sqrt_sq (div_nonneg (by linarith [hx.1]) (mul_pos hx0 hx1).le)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (x * (1 - x))) (xInv := fun m : ℝ ↦ (m + √(m * (m - 4))) / (2 * m))
    (fun x hx ↦ hasDerivAt_log_div_one_sub (by linarith [hx.1]) (by linarith [hx.2]))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · rw [Set.mem_Ioi, lt_div_iff₀ (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne')]
  · have hm4 : 4 < m := hm
    have hr_pos : 0 < √(m * (m - 4)) := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    have hr_sq : √(m * (m - 4)) ^ 2 = m * (m - 4) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    have hr_lt : √(m * (m - 4)) < m := by nlinarith [hr_sq, hr_pos]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  · have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    rw [hsqrt x hx]; field_simp [hx0, hx1]; ring
  · have hm0 : 0 < m := by linarith [Set.mem_Ioi.mp hm]
    have hr_sq : √(m * (m - 4)) ^ 2 = m * (m - 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith [Set.mem_Ioi.mp hm]))
    rw [show (m + √(m * (m - 4))) / (2 * m) * (1 - (m + √(m * (m - 4))) / (2 * m)) = 1 / m by
      field_simp [hm0.ne']; nlinarith [hr_sq], one_div_one_div]
  · have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    rw [hsqrt x hx, show (1 / (x * (1 - x)) - 2 - (2 * x - 1) / (x * (1 - x))) / 2 =
        (x / (1 - x))⁻¹ by rw [inv_div]; field_simp [hx0, hx1]; ring, Real.log_inv]
    field_simp [hx0, hx1]; ring

/-- Classical Legendre-transformation pair for `x ↦ log (x / (x + 1))` on `(-∞, -1)` and
`m ↦ -(√(m * (m + 4)) + m) / 2 + log ((m + 2 - √(m * (m + 4))) / 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_div_add_one_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (x / (x + 1)))
      (fun m : ℝ ↦ -(√(m * (m + 4)) + m) / 2 + Real.log ((m + 2 - √(m * (m + 4))) / 2))
      (Set.Iio (-1)) (Set.Ioi 0) := by
  have hsqrt : ∀ x ∈ Set.Iio (-1 : ℝ),
      √(1 / (x * (x + 1)) * (1 / (x * (x + 1)) + 4)) = -(2 * x + 1) / (x * (x + 1)) :=
    fun x hx ↦ by
      have hx_lt : x < -1 := hx
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x + 1 ≠ 0 := by linarith
      have hp : 0 < x * (x + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      rw [show 1 / (x * (x + 1)) * (1 / (x * (x + 1)) + 4) =
          (-(2 * x + 1) / (x * (x + 1))) ^ 2 by field_simp [hx0, hx1]; ring,
        Real.sqrt_sq (div_nonneg (by linarith) hp.le)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (x * (x + 1))) (xInv := fun m : ℝ ↦ -(√(m * (m + 4)) + m) / (2 * m))
    (fun x hx ↦ hasDerivAt_log_div_add_one (by linarith [Set.mem_Iio.mp hx])
      (by linarith [Set.mem_Iio.mp hx]))
    (fun _ hx ↦ one_div_pos.mpr (mul_pos_of_neg_of_neg
      (by linarith [Set.mem_Iio.mp hx]) (by linarith [Set.mem_Iio.mp hx])))
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hm0 : 0 < m := hm
    have hr_pos : 0 < √(m * (m + 4)) := Real.sqrt_pos.mpr (mul_pos hm0 (by linarith))
    have hr_sq : √(m * (m + 4)) ^ 2 = m * (m + 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith))
    have hm_lt : m < √(m * (m + 4)) := by nlinarith [hr_sq, hm0, hr_pos]
    rw [Set.mem_Iio, div_lt_iff₀ (by linarith)]; linarith
  · have hx0 : x ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    rw [hsqrt x hx]; field_simp [hx0, hx1]; ring
  · have hm0 : 0 < m := hm
    have hr_sq : √(m * (m + 4)) ^ 2 = m * (m + 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith))
    rw [show -(√(m * (m + 4)) + m) / (2 * m) * (-(√(m * (m + 4)) + m) / (2 * m) + 1) =
        1 / m by field_simp [hm0.ne']; nlinarith [hr_sq], one_div_one_div]
  · have hx0 : x ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    rw [hsqrt x hx, show (1 / (x * (x + 1)) + 2 - -(2 * x + 1) / (x * (x + 1))) / 2 =
        (x / (x + 1))⁻¹ by rw [inv_div]; field_simp [hx0, hx1]; ring, Real.log_inv]
    field_simp [hx0, hx1]; ring

/-- Classical Legendre-transformation pair for `x ↦ log (x / (x + 1))` on `(0, ∞)` and
`m ↦ (√(m * (m + 4)) - m) / 2 + log ((m + 2 + √(m * (m + 4))) / 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_div_add_one_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (x / (x + 1)))
      (fun m : ℝ ↦ (√(m * (m + 4)) - m) / 2 + Real.log ((m + 2 + √(m * (m + 4))) / 2))
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hsqrt : ∀ x ∈ Set.Ioi (0 : ℝ),
      √(1 / (x * (x + 1)) * (1 / (x * (x + 1)) + 4)) = (2 * x + 1) / (x * (x + 1)) := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hx1 : 0 < x + 1 := by linarith
    rw [show 1 / (x * (x + 1)) * (1 / (x * (x + 1)) + 4) =
        ((2 * x + 1) / (x * (x + 1))) ^ 2 by field_simp [hx0.ne', hx1.ne']; ring,
      Real.sqrt_sq (div_nonneg (by linarith) (mul_pos hx0 hx1).le)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (x * (x + 1))) (xInv := fun m : ℝ ↦ (√(m * (m + 4)) - m) / (2 * m))
    (fun x hx ↦ hasDerivAt_log_div_add_one hx.ne' (by linarith [Set.mem_Ioi.mp hx]))
    (fun _ hx ↦ one_div_pos.mpr (mul_pos hx (by linarith [Set.mem_Ioi.mp hx])))
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hm0 : 0 < m := hm
    have hr_pos : 0 < √(m * (m + 4)) := Real.sqrt_pos.mpr (mul_pos hm0 (by linarith))
    have hr_sq : √(m * (m + 4)) ^ 2 = m * (m + 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith))
    have hm_lt : m < √(m * (m + 4)) := by nlinarith [hr_sq, hm0, hr_pos]
    exact div_pos (by linarith) (by linarith)
  · have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    rw [hsqrt x hx]; field_simp [hx.ne', hx1]; ring
  · have hm0 : 0 < m := hm
    have hr_sq : √(m * (m + 4)) ^ 2 = m * (m + 4) :=
      Real.sq_sqrt (mul_nonneg hm0.le (by linarith))
    rw [show (√(m * (m + 4)) - m) / (2 * m) * ((√(m * (m + 4)) - m) / (2 * m) + 1) =
        1 / m by field_simp [hm0.ne']; nlinarith [hr_sq], one_div_one_div]
  · have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    rw [hsqrt x hx, show (1 / (x * (x + 1)) + 2 + (2 * x + 1) / (x * (x + 1))) / 2 =
        (x / (x + 1))⁻¹ by rw [inv_div]; field_simp [hx.ne', hx1]; ring, Real.log_inv]
    field_simp [hx.ne', hx1]; ring

/-! ### Algebraic-Logarithmic Combinations -/

/-- Classical Legendre-transformation pair for `x ↦ log x - 1 / x` on `(0, ∞)` and
`m ↦ √(1 + 4 * m) + log ((√(1 + 4 * m) - 1) / 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_sub_one_div :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log x - 1 / x)
      (fun m : ℝ ↦ √(1 + 4 * m) + Real.log ((√(1 + 4 * m) - 1) / 2))
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hsqrt : ∀ x : ℝ, 0 < x → √(1 + 4 * (x⁻¹ + (x ^ 2)⁻¹)) = 1 + 2 * x⁻¹ := fun x hx ↦ by
    rw [show 1 + 4 * (x⁻¹ + (x ^ 2)⁻¹) = (1 + 2 * x⁻¹) ^ 2 by field_simp [hx.ne']; ring,
      Real.sqrt_sq (by positivity)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x⁻¹ + (x ^ 2)⁻¹) (xInv := fun m : ℝ ↦ ((√(1 + 4 * m) - 1) / 2)⁻¹)
    (fun _ hx ↦ hasDerivAt_log_sub_one_div hx)
    (fun _ hx ↦ add_pos (inv_pos.mpr hx) (inv_pos.mpr (sq_pos_of_pos hx)))
    (fun m hm ↦ ?_) (fun x hx ↦ by rw [hsqrt x hx]; field_simp [hx.ne']; ring)
    (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hr1 : 1 < √(1 + 4 * m) := by
      nlinarith [Real.sq_sqrt (by linarith [Set.mem_Ioi.mp hm] : 0 ≤ 1 + 4 * m),
        Real.sqrt_nonneg (1 + 4 * m), Set.mem_Ioi.mp hm]
    exact inv_pos.mpr (by linarith)
  · rw [inv_inv, inv_pow, inv_inv]
    nlinarith [Real.sq_sqrt (by linarith [Set.mem_Ioi.mp hm] : 0 ≤ 1 + 4 * m)]
  · rw [hsqrt x hx, show (1 + 2 * x⁻¹ - 1) / 2 = x⁻¹ by ring, Real.log_inv]
    field_simp [hx.ne']; ring

/-- Variational concave Legendre–Fenchel pair for `x ↦ log x - 1 / x` on `(0, ∞)` and
`m ↦ √(1 + 4 * m) + log ((√(1 + 4 * m) - 1) / 2)` on `(0, ∞)`. -/
theorem isConcaveLegendreOn_log_sub_one_div :
    IsConcaveLegendreOn (fun x : ℝ ↦ Real.log x - 1 / x)
      (fun m : ℝ ↦ √(1 + 4 * m) + Real.log ((√(1 + 4 * m) - 1) / 2))
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine isLegendrePairOn_log_sub_one_div.isConcaveLegendreOn ⟨1, zero_lt_one⟩ ?_
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    isLegendrePairOn_log_sub_one_div.continuousOn
    (isLegendrePairOn_log_sub_one_div.differentiableOn.mono interior_subset) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  rw [(hasDerivAt_log_sub_one_div hx).deriv, (hasDerivAt_log_sub_one_div hy).deriv]
  exact add_le_add (inv_anti₀ hx hxy) (inv_anti₀ (sq_pos_of_pos hx)
    (pow_le_pow_left₀ hx.le hxy 2))

/-- Classical Legendre-transformation pair for `x ↦ log x + 2 * √x` on `(0, ∞)` and
`m ↦ (2 * m - 1 - √(1 + 4 * m)) / (2 * m) + 2 * log ((√(1 + 4 * m) - 1) / 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_add_two_mul_sqrt :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log x + 2 * √x)
      (fun m : ℝ ↦
        (2 * m - 1 - √(1 + 4 * m)) / (2 * m) + 2 * Real.log ((√(1 + 4 * m) - 1) / 2))
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hsqrt : ∀ x : ℝ, 0 < x → √(1 + 4 * (x⁻¹ + (√x)⁻¹)) = 1 + 2 * (√x)⁻¹ := fun x hx ↦ by
    have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
    rw [show x⁻¹ = ((√x)⁻¹) ^ 2 by rw [inv_pow, Real.sq_sqrt hx.le],
      show 1 + 4 * (((√x)⁻¹) ^ 2 + (√x)⁻¹) = (1 + 2 * (√x)⁻¹) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x⁻¹ + (√x)⁻¹) (xInv := fun m : ℝ ↦ (((√(1 + 4 * m) - 1) / 2) ^ 2)⁻¹)
    (fun _ hx ↦ hasDerivAt_log_add_two_mul_sqrt hx)
    (fun _ hx ↦ add_pos (inv_pos.mpr hx) (inv_pos.mpr (Real.sqrt_pos.mpr hx)))
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hr1 : 1 < √(1 + 4 * m) := by
      nlinarith [Real.sq_sqrt (by linarith [Set.mem_Ioi.mp hm] : 0 ≤ 1 + 4 * m),
        Real.sqrt_nonneg (1 + 4 * m), Set.mem_Ioi.mp hm]
    exact inv_pos.mpr (sq_pos_of_pos (by linarith))
  · rw [hsqrt x hx, show (1 + 2 * (√x)⁻¹ - 1) / 2 = (√x)⁻¹ by ring,
      inv_pow, Real.sq_sqrt hx.le, inv_inv]
  · have hr_sq : √(1 + 4 * m) ^ 2 = 1 + 4 * m := Real.sq_sqrt (by linarith [Set.mem_Ioi.mp hm])
    have hr1 : 1 < √(1 + 4 * m) := by
      nlinarith [hr_sq, Real.sqrt_nonneg (1 + 4 * m), Set.mem_Ioi.mp hm]
    have hu_pos : 0 < (√(1 + 4 * m) - 1) / 2 := by linarith
    rw [inv_inv, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hu_pos.le), inv_inv]
    nlinarith [hr_sq]
  · have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
    have hinv_sq : x⁻¹ = ((√x)⁻¹) ^ 2 := by rw [inv_pow, Real.sq_sqrt hx.le]
    have hmul : x * (x⁻¹ + (√x)⁻¹) = 1 + √x := by
      calc
        x * (x⁻¹ + (√x)⁻¹) = (√x) ^ 2 * (((√x)⁻¹) ^ 2 + (√x)⁻¹) := by
          rw [← hinv_sq, Real.sq_sqrt hx.le]
        _ = 1 + √x := by field_simp [hsq_pos.ne']
    have hfrac : (2 * (x⁻¹ + (√x)⁻¹) - 1 - (1 + 2 * (√x)⁻¹)) / (2 * (x⁻¹ + (√x)⁻¹)) =
        1 - √x := by
      rw [hinv_sq, div_eq_iff (by positivity)]
      field_simp [hsq_pos.ne']; ring
    rw [hsqrt x hx, hfrac, show (1 + 2 * (√x)⁻¹ - 1) / 2 = (√x)⁻¹ by ring,
      Real.log_inv, Real.log_sqrt hx.le, hmul]
    ring

/-- Variational concave Legendre–Fenchel pair for `x ↦ log x + 2 * √x` on `(0, ∞)` and
`m ↦ (2 * m - 1 - √(1 + 4 * m)) / (2 * m) + 2 * log ((√(1 + 4 * m) - 1) / 2)` on `(0, ∞)`. -/
theorem isConcaveLegendreOn_log_add_two_mul_sqrt :
    IsConcaveLegendreOn (fun x : ℝ ↦ Real.log x + 2 * √x)
      (fun m : ℝ ↦
        (2 * m - 1 - √(1 + 4 * m)) / (2 * m) + 2 * Real.log ((√(1 + 4 * m) - 1) / 2))
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine isLegendrePairOn_log_add_two_mul_sqrt.isConcaveLegendreOn ⟨1, zero_lt_one⟩ ?_
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    isLegendrePairOn_log_add_two_mul_sqrt.continuousOn
    (isLegendrePairOn_log_add_two_mul_sqrt.differentiableOn.mono interior_subset) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  rw [(hasDerivAt_log_add_two_mul_sqrt hx).deriv, (hasDerivAt_log_add_two_mul_sqrt hy).deriv]
  exact add_le_add (inv_anti₀ hx hxy) (inv_anti₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt hxy))

/-- Classical Legendre-transformation pair for the `0 < x < 1` branch of `x ↦ log x + x ^ 2 / 2`
on `(0, 1)` and `m ↦ (m ^ 2 + 2 - m * √(m ^ 2 - 4)) / 4 + log ((m + √(m ^ 2 - 4)) / 2)` on
`(2, ∞)`. -/
theorem isLegendrePairOn_log_add_sq_div_two_Ioo :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log x + x ^ 2 / 2)
      (fun m : ℝ ↦
        (m ^ 2 + 2 - m * √(m ^ 2 - 4)) / 4 + Real.log ((m + √(m ^ 2 - 4)) / 2))
      (Set.Ioo 0 1) (Set.Ioi 2) := by
  have hsqrt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, √((x⁻¹ + x) ^ 2 - 4) = x⁻¹ - x := fun x hx ↦ by
    have hinv_gt : x < x⁻¹ := hx.2.trans ((one_lt_inv₀ hx.1).mpr hx.2)
    rw [show (x⁻¹ + x) ^ 2 - 4 = (x⁻¹ - x) ^ 2 by field_simp [hx.1.ne']; ring,
      Real.sqrt_sq (by linarith)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x⁻¹ + x) (xInv := fun m : ℝ ↦ (m - √(m ^ 2 - 4)) / 2)
    (fun x hx ↦ (Real.hasDerivAt_log hx.1.ne').add
      (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ by rw [hsqrt x hx]; ring)
    (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := hx.1
    have hpos : 0 < (1 - x) ^ 2 / x := div_pos (sq_pos_of_pos (by linarith [hx.2])) hx0
    have hdiff : x⁻¹ + x - 2 = (1 - x) ^ 2 / x := by field_simp [hx0.ne']; ring
    rw [Set.mem_Ioi]; linarith
  · have hm2 : 2 < m := hm
    have hr_pos : 0 < √(m ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : √(m ^ 2 - 4) ^ 2 = m ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    exact ⟨by nlinarith [hr_sq, hr_pos], by nlinarith [hr_sq, hr_pos]⟩
  · have hm2 : 2 < m := hm
    have hr_pos : 0 < √(m ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : √(m ^ 2 - 4) ^ 2 = m ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hr_lt : √(m ^ 2 - 4) < m := by nlinarith [hr_sq, hr_pos]
    rw [show ((m - √(m ^ 2 - 4)) / 2)⁻¹ = (m + √(m ^ 2 - 4)) / 2 by
      rw [inv_eq_one_div, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [hr_sq]]; ring
  · rw [hsqrt x hx, show (x⁻¹ + x + (x⁻¹ - x)) / 2 = x⁻¹ by ring, Real.log_inv]
    field_simp [hx.1.ne']; ring

/-- Classical Legendre-transformation pair for the `1 < x` branch of `x ↦ log x + x ^ 2 / 2` on
`(1, ∞)` and `m ↦ (m ^ 2 + 2 + m * √(m ^ 2 - 4)) / 4 + log ((m - √(m ^ 2 - 4)) / 2)` on
`(2, ∞)`. -/
theorem isLegendrePairOn_log_add_sq_div_two_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log x + x ^ 2 / 2)
      (fun m : ℝ ↦
        (m ^ 2 + 2 + m * √(m ^ 2 - 4)) / 4 + Real.log ((m - √(m ^ 2 - 4)) / 2))
      (Set.Ioi 1) (Set.Ioi 2) := by
  have hsqrt : ∀ x ∈ Set.Ioi (1 : ℝ), √((x⁻¹ + x) ^ 2 - 4) = x - x⁻¹ := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    rw [show (x⁻¹ + x) ^ 2 - 4 = (x - x⁻¹) ^ 2 by field_simp [hx0.ne']; ring,
      Real.sqrt_sq (by linarith [Set.mem_Ioi.mp hx])]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x⁻¹ + x) (xInv := fun m : ℝ ↦ (m + √(m ^ 2 - 4)) / 2)
    (fun x hx ↦ (Real.hasDerivAt_log (zero_lt_one.trans hx).ne').add
      (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)))
    (fun x hx ↦ ?_)
    (fun m hm ↦ by
      have hm2 : 2 < m := hm
      have hr_pos : 0 < √(m ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
      rw [Set.mem_Ioi]; dsimp only; linarith)
    (fun x hx ↦ by rw [hsqrt x hx]; ring) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hpos : 0 < (x - 1) ^ 2 / x := div_pos (sq_pos_of_pos (by linarith)) hx0
    have hdiff : x⁻¹ + x - 2 = (x - 1) ^ 2 / x := by field_simp [hx0.ne']; ring
    rw [Set.mem_Ioi]; linarith
  · have hm2 : 2 < m := hm
    have hr_pos : 0 < √(m ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : √(m ^ 2 - 4) ^ 2 = m ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    rw [show ((m + √(m ^ 2 - 4)) / 2)⁻¹ = (m - √(m ^ 2 - 4)) / 2 by
      rw [inv_eq_one_div, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [hr_sq]]; ring
  · have hx0 : 0 < x := zero_lt_one.trans hx
    rw [hsqrt x hx, show (x⁻¹ + x - (x - x⁻¹)) / 2 = x⁻¹ by ring, Real.log_inv]
    field_simp [hx0.ne']; ring

/-- Classical Legendre-transformation pair for the `0 < x < 1` branch of
`x ↦ x * (log x) ^ 2 - 2 * x * log x + 2 * x` on `(0, 1)` and `m ↦ -2 * exp (-√m) * (√m + 1)` on
`(0, ∞)`. -/
theorem isLegendrePairOn_mul_log_sq_sub_Ioo :
    IsLegendrePairOn
      (fun x : ℝ ↦ x * (Real.log x) ^ 2 - 2 * x * Real.log x + 2 * x)
      (fun m : ℝ ↦ -2 * Real.exp (-√m) * (√m + 1))
      (Set.Ioo 0 1) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ (Real.log x) ^ 2) (xInv := fun m : ℝ ↦ Real.exp (-√m))
    (fun x hx ↦ hasDerivAt_mul_log_sq_sub hx.1.ne')
    (fun x hx ↦ sq_pos_of_neg (Real.log_neg hx.1 hx.2))
    (fun m hm ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.sqrt_pos.mpr hm))⟩)
    (fun x hx ↦ ?_) (fun _ hm ↦ by rw [Real.log_exp, neg_sq, Real.sq_sqrt hm.le])
    (fun _ hm ↦ by rw [Real.log_exp, neg_sq, Real.sq_sqrt hm.le]; ring)
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  rw [show (Real.log x) ^ 2 = (-Real.log x) ^ 2 by ring,
    Real.sqrt_sq (by linarith), neg_neg, Real.exp_log hx.1]

/-- Classical Legendre-transformation pair for the `1 < x` branch of
`x ↦ x * (log x) ^ 2 - 2 * x * log x + 2 * x` on `(1, ∞)` and `m ↦ 2 * exp (√m) * (√m - 1)` on
`(0, ∞)`. -/
theorem isLegendrePairOn_mul_log_sq_sub_Ioi :
    IsLegendrePairOn
      (fun x : ℝ ↦ x * (Real.log x) ^ 2 - 2 * x * Real.log x + 2 * x)
      (fun m : ℝ ↦ 2 * Real.exp (√m) * (√m - 1))
      (Set.Ioi 1) (Set.Ioi 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ (Real.log x) ^ 2) (xInv := fun m : ℝ ↦ Real.exp (√m))
    (fun x hx ↦ hasDerivAt_mul_log_sq_sub (zero_lt_one.trans hx).ne')
    (fun x hx ↦ sq_pos_of_pos (Real.log_pos hx))
    (fun m hm ↦ Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr hm))
    (fun x hx ↦ by rw [Real.sqrt_sq (Real.log_pos hx).le, Real.exp_log (zero_lt_one.trans hx)])
    (fun _ hm ↦ by rw [Real.log_exp, Real.sq_sqrt hm.le])
    (fun _ hm ↦ by rw [Real.log_exp, Real.sq_sqrt hm.le]; ring)

/-! ### Fermi–Dirac and Bose–Einstein Logarithmic-Exponential Functions -/

/-- Classical Legendre-transformation pair for `x ↦ log (1 + exp x)` on `ℝ` and the Fermi–Dirac
entropy dual `m ↦ m * log m + (1 - m) * log (1 - m)` on `(0, 1)`. -/
theorem isLegendrePairOn_log_one_add_exp :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (fun m : ℝ ↦ m * Real.log m + (1 - m) * Real.log (1 - m))
      Set.univ (Set.Ioo 0 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := Real.sigmoid) (xInv := fun m : ℝ ↦ Real.log (m / (1 - m)))
    (fun x _ ↦ Real.hasDerivAt_log_one_add_exp x)
    (fun x _ ↦ ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ Real.log_sigmoid_div_one_sub x) (fun _ hm ↦ Real.sigmoid_log_div_one_sub hm.1 hm.2)
    (fun m hm ↦ ?_)
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  rw [Real.exp_log (div_pos hm.1 hm1),
    show 1 + m / (1 - m) = (1 - m)⁻¹ by field_simp [hm1.ne']; ring,
    Real.log_inv, Real.log_div hm.1.ne' hm1.ne']; ring

/-- Variational convex Legendre–Fenchel pair for `x ↦ log (1 + exp x)` on `ℝ` and
`m ↦ m * log m + (1 - m) * log (1 - m)` on `(0, 1)`. -/
theorem isConvexLegendreOn_log_one_add_exp :
    IsConvexLegendreOn (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (fun m : ℝ ↦ m * Real.log m + (1 - m) * Real.log (1 - m))
      Set.univ (Set.Ioo 0 1) := by
  refine isLegendrePairOn_log_one_add_exp.isConvexLegendreOn Set.univ_nonempty ?_
  refine MonotoneOn.convexOn_of_deriv convex_univ isLegendrePairOn_log_one_add_exp.continuousOn
    (isLegendrePairOn_log_one_add_exp.differentiableOn.mono interior_subset) ?_
  rw [Real.deriv_log_one_add_exp]
  exact Real.sigmoid_monotone.monotoneOn _

/-- Classical Legendre-transformation pair for the Bose–Einstein potential
`x ↦ -log (1 - exp x)` on `(-∞, 0)` and `m ↦ m * log m - (1 + m) * log (1 + m)` on `(0, ∞)`. -/
theorem isLegendrePairOn_neg_log_one_sub_exp :
    IsLegendrePairOn (fun x : ℝ ↦ -Real.log (1 - Real.exp x))
      (fun m : ℝ ↦ m * Real.log m - (1 + m) * Real.log (1 + m))
      (Set.Iio 0) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ Real.exp x / (1 - Real.exp x)) (xInv := fun m : ℝ ↦ Real.log (m / (1 + m)))
    (fun _ hx ↦ hasDerivAt_neg_log_one_sub_exp hx)
    (fun x hx ↦ div_pos (Real.exp_pos x) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)))
    (fun m hm ↦ by
      have hm0 : 0 < m := hm
      exact Real.log_neg (div_pos hm0 (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hsub_pos : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)
    rw [show Real.exp x / (1 - Real.exp x) / (1 + Real.exp x / (1 - Real.exp x)) =
        Real.exp x by field_simp [hsub_pos.ne']; ring, Real.log_exp]
  · have hm0 : 0 < m := hm
    have hm1 : 0 < 1 + m := by linarith
    rw [Real.exp_log (div_pos hm0 hm1)]; field_simp [hm1.ne']; ring
  · have hm0 : 0 < m := hm
    have hm1 : 0 < 1 + m := by linarith
    rw [Real.exp_log (div_pos hm0 hm1),
      show 1 - m / (1 + m) = (1 + m)⁻¹ by field_simp [hm1.ne']; ring,
      Real.log_inv, Real.log_div hm0.ne' hm1.ne']; ring

/-- Variational convex Legendre–Fenchel pair for `x ↦ -log (1 - exp x)` on `(-∞, 0)` and
`m ↦ m * log m - (1 + m) * log (1 + m)` on `(0, ∞)`. -/
theorem isConvexLegendreOn_neg_log_one_sub_exp :
    IsConvexLegendreOn (fun x : ℝ ↦ -Real.log (1 - Real.exp x))
      (fun m : ℝ ↦ m * Real.log m - (1 + m) * Real.log (1 + m))
      (Set.Iio 0) (Set.Ioi 0) := by
  refine isLegendrePairOn_neg_log_one_sub_exp.isConvexLegendreOn ⟨-1, by norm_num⟩ ?_
  refine MonotoneOn.convexOn_of_deriv (convex_Iio 0)
    isLegendrePairOn_neg_log_one_sub_exp.continuousOn
    (isLegendrePairOn_neg_log_one_sub_exp.differentiableOn.mono interior_subset) ?_
  rw [isOpen_Iio.interior_eq]
  intro x hx y hy hxy
  have hx_sub : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)
  have hy_sub : 0 < 1 - Real.exp y := sub_pos.mpr (Real.exp_lt_one_iff.mpr hy)
  rw [(hasDerivAt_neg_log_one_sub_exp hx).deriv, (hasDerivAt_neg_log_one_sub_exp hy).deriv,
    show Real.exp x / (1 - Real.exp x) = (1 - Real.exp x)⁻¹ - 1 by field_simp [hx_sub.ne']; ring,
    show Real.exp y / (1 - Real.exp y) = (1 - Real.exp y)⁻¹ - 1 by field_simp [hy_sub.ne']; ring]
  exact sub_le_sub_right (inv_anti₀ hy_sub (sub_le_sub_left (Real.exp_le_exp.mpr hxy) 1)) 1

/-- Classical Legendre-transformation pair for `x ↦ log (1 - exp (-x))` on `(0, ∞)` and
`m ↦ (1 + m) * log (1 + m) - m * log m` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_one_sub_exp_neg :
    IsLegendrePairOn (fun x : ℝ ↦ Real.log (1 - Real.exp (-x)))
      (fun m : ℝ ↦ (1 + m) * Real.log (1 + m) - m * Real.log m)
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ Real.exp (-x) / (1 - Real.exp (-x)))
    (xInv := fun m : ℝ ↦ Real.log ((1 + m) / m))
    (fun _ hx ↦ hasDerivAt_log_one_sub_exp_neg hx)
    (fun x hx ↦ div_pos (Real.exp_pos (-x))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))))
    (fun m hm ↦ Real.log_pos ((one_lt_div hm).mpr (by linarith [Set.mem_Ioi.mp hm])))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hsub_pos : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    rw [show (1 + Real.exp (-x) / (1 - Real.exp (-x))) / (Real.exp (-x) / (1 - Real.exp (-x))) =
        Real.exp x by
      rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [← Real.exp_neg, neg_neg]]
      field_simp [hsub_pos.ne', hexp_pos.ne']; ring, Real.log_exp]
  · have hm0 : 0 < m := hm
    have hm1 : 0 < 1 + m := by linarith
    rw [Real.exp_neg, Real.exp_log (div_pos hm1 hm0), inv_div]; field_simp [hm1.ne']; ring
  · have hm0 : 0 < m := hm
    have hm1 : 0 < 1 + m := by linarith
    rw [Real.exp_neg, Real.exp_log (div_pos hm1 hm0), inv_div,
      show 1 - m / (1 + m) = (1 + m)⁻¹ by field_simp [hm1.ne']; ring,
      Real.log_inv, Real.log_div hm1.ne' hm0.ne']; ring

/-- Variational concave Legendre–Fenchel pair for `x ↦ log (1 - exp (-x))` on `(0, ∞)` and
`m ↦ (1 + m) * log (1 + m) - m * log m` on `(0, ∞)`. -/
theorem isConcaveLegendreOn_log_one_sub_exp_neg :
    IsConcaveLegendreOn (fun x : ℝ ↦ Real.log (1 - Real.exp (-x)))
      (fun m : ℝ ↦ (1 + m) * Real.log (1 + m) - m * Real.log m)
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine isLegendrePairOn_log_one_sub_exp_neg.isConcaveLegendreOn ⟨1, zero_lt_one⟩ ?_
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    isLegendrePairOn_log_one_sub_exp_neg.continuousOn
    (isLegendrePairOn_log_one_sub_exp_neg.differentiableOn.mono interior_subset) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  have hx_sub : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hy_sub : 0 < 1 - Real.exp (-y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
  rw [(hasDerivAt_log_one_sub_exp_neg hx).deriv, (hasDerivAt_log_one_sub_exp_neg hy).deriv,
    show Real.exp (-x) / (1 - Real.exp (-x)) = (1 - Real.exp (-x))⁻¹ - 1 by
      field_simp [hx_sub.ne']; ring,
    show Real.exp (-y) / (1 - Real.exp (-y)) = (1 - Real.exp (-y))⁻¹ - 1 by
      field_simp [hy_sub.ne']; ring]
  exact sub_le_sub_right
    (inv_anti₀ hx_sub (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1)) 1

end Papers.arxiv_2208_05043.LegendreTransform

end

end

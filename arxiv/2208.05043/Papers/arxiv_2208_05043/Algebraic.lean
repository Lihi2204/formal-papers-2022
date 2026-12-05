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

public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Legendre-Transformation Pairs for Algebraic Functions

This module formalizes all 17 algebraic Legendre-transformation pairs of Table 1, Part II in
Quinn T. Kolt, Steven J. Kilner, and David L. Farnsworth, *"A table of
Legendre-transformation pairs with methodologies for construction, authentication, and
approximation of pairs"* (`arXiv:2208.05043v1`).

Smooth pairs with invertible derivative are proved via `LegendreTransform.IsLegendrePairOn`
(with `LegendreTransform.IsConvexLegendreOn` or `LegendreTransform.IsConcaveLegendreOn` where
applicable), while nonsmooth or affine-branch convex pairs (`a * x - b`, `|x|`, the piecewise
linear function on `[-a, b]`, the unit ramp `max 0 x`, and `LegendreTransform.paperHuberLoss`)
are proved via `LegendreTransform.IsConvexLegendreOn` with exact `BddAbove` domain sharpness.

## Main declarations

* `LegendreTransform.isLegendrePairOn_rpow_div`, `LegendreTransform.isConvexLegendreOn_rpow_div`,
  `LegendreTransform.isLegendrePairOn_sqrt_one_sub_sq`,
  `LegendreTransform.isConcaveLegendreOn_sqrt_one_sub_sq`,
  `LegendreTransform.isLegendrePairOn_one_sub_rpow_inv`,
  `LegendreTransform.isConcaveLegendreOn_one_sub_rpow_inv`,
  `LegendreTransform.isLegendrePairOn_sqrt_sq_sub_one` — power, semicircle, `ℓ^p` curve, and
  two-branch hyperbola pairs.
* `LegendreTransform.isLegendrePairOn_cube_div_three_add_sq_div_two_Iio`,
  `LegendreTransform.isLegendrePairOn_cube_div_three_add_sq_div_two_Ioi`,
  `LegendreTransform.isLegendrePairOn_rpow_two_mul_add_one_add_rpow_add_one`,
  `LegendreTransform.isLegendrePairOn_sq_div_two_add_two_mul_rpow_three_div_two`,
  `LegendreTransform.isLegendrePairOn_pow_five_div_five_add_cube_div_three` — binomial power sums
  and specializations at `p = 1 / 2` and `p = 2`.
* `LegendreTransform.isConvexLegendreOn_mul_sub`, `LegendreTransform.isConvexLegendreOn_abs`,
  `LegendreTransform.isConvexLegendreOn_piecewise_linear_Icc`,
  `LegendreTransform.isConvexLegendreOn_max_zero_Ioc`,
  `LegendreTransform.isConvexLegendreOn_max_zero_Icc` — affine, `|x|`, piecewise linear, and
  unit-ramp variational pairs with sharpness of `BddAbove`.
* `LegendreTransform.isLegendrePairOn_div_one_sub_Iio`,
  `LegendreTransform.isLegendrePairOn_div_one_sub_Ioi`,
  `LegendreTransform.isLegendrePairOn_sq_div_add_one_Iio`,
  `LegendreTransform.isLegendrePairOn_sq_div_add_one_Ioi` — rational branches for `x / (1 - x)` and
  `x ^ 2 / (x + 1)`.
* `LegendreTransform.paperHuberLoss`, `LegendreTransform.convexOn_paperHuberLoss`,
  `LegendreTransform.isConvexLegendreOn_paperHuberLoss`,
  `LegendreTransform.bddAbove_range_mul_sub_paperHuberLoss_iff`,
  `LegendreTransform.isLegendrePairOn_quadratic`, `LegendreTransform.isLegendrePairOn_cubic` —
  Huber loss and general quadratic and cubic polynomial pairs.

## Source correspondence

* Table 1, Part II, , semicircle, `ℓ^p` curve, and hyperbola:
  `LegendreTransform.isLegendrePairOn_rpow_div`, `LegendreTransform.isConvexLegendreOn_rpow_div`,
  `LegendreTransform.isLegendrePairOn_sqrt_one_sub_sq`,
  `LegendreTransform.isConcaveLegendreOn_sqrt_one_sub_sq`,
  `LegendreTransform.isLegendrePairOn_one_sub_rpow_inv`,
  `LegendreTransform.isConcaveLegendreOn_one_sub_rpow_inv`,
  `LegendreTransform.isLegendrePairOn_sqrt_sq_sub_one_Ioi`,
  `LegendreTransform.isLegendrePairOn_sqrt_sq_sub_one_Iio`,
  `LegendreTransform.isLegendrePairOn_sqrt_sq_sub_one`.
* Table 1, Part II,  and  (with `p = 1 / 2`, `p = 2`):
  `LegendreTransform.isLegendrePairOn_cube_div_three_add_sq_div_two_Iio`,
  `LegendreTransform.isLegendrePairOn_cube_div_three_add_sq_div_two_Ioi`,
  `LegendreTransform.isLegendrePairOn_rpow_two_mul_add_one_add_rpow_add_one`,
  `LegendreTransform.isLegendrePairOn_sq_div_two_add_two_mul_rpow_three_div_two`,
  `LegendreTransform.isLegendrePairOn_pow_five_div_five_add_cube_div_three`.
* Table 1, Part II, affine, `|x|`, piecewise linear, and unit-ramp entries:
  `LegendreTransform.isConvexLegendreOn_mul_sub`,
  `LegendreTransform.bddAbove_range_mul_sub_affine_iff`,
  `LegendreTransform.isConvexLegendreOn_abs`, `LegendreTransform.bddAbove_range_mul_sub_abs_iff`,
  `LegendreTransform.isConvexLegendreOn_piecewise_linear_Icc`,
  `LegendreTransform.isConvexLegendreOn_max_zero_Icc`,
  `LegendreTransform.isConvexLegendreOn_max_zero_Ioc`,
  `LegendreTransform.bddAbove_range_mul_sub_max_zero_iff`.
* Table 1, Part II, rational functions, Huber loss, quadratic, and cubic entries:
  `LegendreTransform.isLegendrePairOn_div_one_sub_Iio`,
  `LegendreTransform.isLegendrePairOn_div_one_sub_Ioi`, `LegendreTransform.sq_div_add_one_eq`,
  `LegendreTransform.isLegendrePairOn_sq_div_add_one_Iio`,
  `LegendreTransform.isLegendrePairOn_sq_div_add_one_Ioi`, `LegendreTransform.paperHuberLoss`,
  `LegendreTransform.convexOn_paperHuberLoss`,
  `LegendreTransform.isConvexLegendreOn_paperHuberLoss`,
  `LegendreTransform.bddAbove_range_mul_sub_paperHuberLoss_iff`,
  `LegendreTransform.quadratic_dual_eq`, `LegendreTransform.isLegendrePairOn_quadratic`,
  `LegendreTransform.isLegendrePairOn_cubic`.

## Formalization Notes

Formalization note on Table 1, Part II (`arXiv:2208.05043v1`):
* For the unit ramp function `R(x) = max 0 x`, the notes column prints `0 < m ≤ 1`; at `m = 0`,
  `sup_x (0 * x - max 0 x) = 0` is also attained (for all `x ≤ 0`), so the exact effective domain
  is `0 ≤ m ≤ 1`. Both `Set.Ioc 0 1` (`isConvexLegendreOn_max_zero_Ioc`) and `Set.Icc 0 1`
  (`isConvexLegendreOn_max_zero_Icc`, `bddAbove_range_mul_sub_max_zero_iff`) are proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Internal algebraic and ray-unboundedness helpers -/

private lemma sq_rpow_three_div_two {u : ℝ} (hu : 0 ≤ u) :
    (u ^ 2) ^ ((3 : ℝ) / 2) = u ^ 3 := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu,
    show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma not_bddAbove_range_of_ray_pos {h : ℝ → ℝ} {a c d : ℝ} (hc : 0 < c)
    (hle : ∀ t, a ≤ t → c * t + d ≤ h t) : ¬ BddAbove (Set.range h) := by
  rintro ⟨B, hB⟩
  set t := max a ((B - d + 1) / c)
  have hct : B - d + 1 ≤ c * t := by rw [mul_comm]; exact (div_le_iff₀ hc).mp (le_max_right _ _)
  linarith [hle t (le_max_left _ _), hB ⟨t, rfl⟩]

private lemma not_bddAbove_range_of_ray_neg {h : ℝ → ℝ} {a c d : ℝ} (hc : 0 < c)
    (hle : ∀ t, a ≤ t → c * t + d ≤ h (-t)) : ¬ BddAbove (Set.range h) :=
  fun hb ↦ not_bddAbove_range_of_ray_pos hc hle
    (hb.mono (Set.range_comp_subset_range (fun t : ℝ ↦ -t) h))

/-! ### Power, radical, and `ℓ^p` curve pairs -/

/-- Classical Legendre-transformation pair `x ↦ x ^ p / p` and `m ↦ m ^ q / q` on `(0, ∞)` for
nonzero exponents `p ≠ 0`, `p ≠ 1` satisfying `1 / p + 1 / q = 1`. -/
theorem isLegendrePairOn_rpow_div {p q : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hpq : 1 / p + 1 / q = 1) :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ p / p) (fun m : ℝ ↦ m ^ q / q)
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hq0 : q ≠ 0 := by
    rintro rfl; simp only [div_zero, add_zero] at hpq
    exact hp1 (by field_simp [hp0] at hpq; linarith)
  have hpq_sum : p + q = p * q := by field_simp [hp0, hq0] at hpq; linarith
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ x ^ (p - 1)) (xInv := fun m : ℝ ↦ m ^ (q - 1))
    (fun x hx ↦ ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).div_const p).congr_deriv
      (mul_div_cancel_left₀ _ hp0))
    (fun _ hx ↦ Real.rpow_pos_of_pos hx _) (fun _ hm ↦ Real.rpow_pos_of_pos hm _)
    (fun x hx ↦ by
      rw [← Real.rpow_mul hx.le, show (p - 1) * (q - 1) = 1 by linarith [hpq_sum], Real.rpow_one])
    (fun m hm ↦ by
      rw [← Real.rpow_mul hm.le, show (q - 1) * (p - 1) = 1 by linarith [hpq_sum], Real.rpow_one])
    fun m hm ↦ ?_
  have hm1 : m * m ^ (q - 1) = m ^ q := by
    calc m * m ^ (q - 1) = m ^ (1 : ℝ) * m ^ (q - 1) := by rw [Real.rpow_one]
      _ = m ^ q := by rw [← Real.rpow_add hm, show (1 : ℝ) + (q - 1) = q by ring]
  have hm2 : (m ^ (q - 1)) ^ p = m ^ q := by
    rw [← Real.rpow_mul hm.le, show (q - 1) * p = q by linarith [hpq_sum]]
  rw [hm1, hm2]
  exact (calc m ^ q - m ^ q / p = m ^ q * (1 - 1 / p) := by ring
    _ = m ^ q * (1 / q) := by rw [show 1 - 1 / p = 1 / q by linarith [hpq]]
    _ = m ^ q / q := by ring).symm

/-- Variational convex Legendre–Fenchel pair `x ↦ x ^ p / p` and `m ↦ m ^ q / q` on `(0, ∞)` when
`1 < p` and `1 / p + 1 / q = 1`. -/
theorem isConvexLegendreOn_rpow_div {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    IsConvexLegendreOn (fun x : ℝ ↦ x ^ p / p) (fun m : ℝ ↦ m ^ q / q)
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hp0 : 0 < p := by linarith
  refine (isLegendrePairOn_rpow_div hp0.ne' hp.ne' hpq).isConvexLegendreOn ⟨1, zero_lt_one⟩ ?_
  have hconv := ((convexOn_rpow hp.le).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).smul
    (inv_nonneg.mpr hp0.le)
  simpa only [smul_eq_mul, inv_mul_eq_div] using hconv

private lemma hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x ((hasDerivAt_pow 2 x).const_sub 1)).congr_deriv
    (by field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring)

/-- Classical Legendre-transformation pair `x ↦ √(1 - x ^ 2)` on `(-1, 1)` and
`m ↦ -√(1 + m ^ 2)` on `ℝ`. -/
theorem isLegendrePairOn_sqrt_one_sub_sq :
    IsLegendrePairOn (fun x : ℝ ↦ √(1 - x ^ 2)) (fun m : ℝ ↦ -√(1 + m ^ 2))
      (Set.Ioo (-1) 1) Set.univ := by
  have hx_rad : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, √(1 + (-x / √(1 - x ^ 2)) ^ 2) = 1 / √(1 - x ^ 2) :=
    fun x hx ↦ by
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [show 1 + (-x / √(1 - x ^ 2)) ^ 2 = 1 / (1 - x ^ 2) by
        rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ -x / √(1 - x ^ 2)) (xInv := fun m : ℝ ↦ -m / √(1 + m ^ 2))
    (fun _ hx ↦ hasDerivAt_sqrt_one_sub_sq hx) (fun _ _ ↦ Set.mem_univ _)
    (fun m _ ↦ ?_) (fun x hx ↦ ?_) (fun m _ ↦ ?_) (fun x hx ↦ ?_)
  · have hden_pos : 0 < √(1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hlt : |m| < √(1 + m ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith)
    rw [Set.mem_Ioo, div_lt_one hden_pos, lt_div_iff₀ hden_pos]
    exact ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
  · have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [hx_rad x hx]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  · have hpos : 0 < 1 + m ^ 2 := by positivity
    rw [show 1 - (-m / √(1 + m ^ 2)) ^ 2 = 1 / (1 + m ^ 2) by
      rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  · have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [hx_rad x hx]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
    nlinarith [Real.sq_sqrt hpos.le]

/-- Variational concave Legendre–Fenchel pair `x ↦ √(1 - x ^ 2)` on `(-1, 1)` and
`m ↦ -√(1 + m ^ 2)` on `ℝ`. -/
theorem isConcaveLegendreOn_sqrt_one_sub_sq :
    IsConcaveLegendreOn (fun x : ℝ ↦ √(1 - x ^ 2)) (fun m : ℝ ↦ -√(1 + m ^ 2))
      (Set.Ioo (-1) 1) Set.univ := by
  have hpair := isLegendrePairOn_sqrt_one_sub_sq
  refine hpair.isConcaveLegendreOn ⟨0, by norm_num, by norm_num⟩ ?_
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo (-1) 1) hpair.continuousOn ?_).concaveOn
  rw [isOpen_Ioo.interior_eq]
  intro x hx y hy hxy
  rw [(hasDerivAt_sqrt_one_sub_sq hx).deriv, (hasDerivAt_sqrt_one_sub_sq hy).deriv]
  have hx_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hy_pos : 0 < √(1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  rw [div_lt_div_iff₀ hy_pos hx_pos]
  suffices hmul : x * √(1 - y ^ 2) < y * √(1 - x ^ 2) by linarith
  rcases le_or_gt x 0 with hx0 | hx0
  · rcases le_or_gt 0 y with hy0 | hy0
    · rcases eq_or_lt_of_le hx0 with rfl | hx_neg
      · simpa using mul_pos (by linarith : 0 < y) hx_pos
      · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hx_neg hy_pos) (mul_nonneg hy0 hx_pos.le)
    · have hsq_lt : ((-y) * √(1 - x ^ 2)) ^ 2 < ((-x) * √(1 - y ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2]),
          Real.sq_sqrt (by nlinarith [hy.1, hy.2])]; nlinarith
      linarith [lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hy_pos.le) hsq_lt]
  · have hy0 : 0 < y := lt_trans hx0 hxy
    have hsq_lt : (x * √(1 - y ^ 2)) ^ 2 < (y * √(1 - x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2]),
        Real.sq_sqrt (by nlinarith [hx.1, hx.2])]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hy0.le hx_pos.le) hsq_lt

private lemma hasDerivAt_one_sub_rpow_inv {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ico 0 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p))
      (-x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1)) x := by
  have hp0 : 0 < p := by linarith
  have h1sub : 0 < 1 - x ^ p :=
    sub_pos.mpr ((Real.rpow_lt_rpow hx.1 hx.2 hp0).trans_eq (Real.one_rpow p))
  have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - t ^ p) (-(p * x ^ (p - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inr hp.le)).const_sub 1
  refine ((Real.hasDerivAt_rpow_const (Or.inl h1sub.ne')).comp x hd_in).congr_deriv ?_
  calc ((1 / p) * (1 - x ^ p) ^ (1 / p - 1)) * -(p * x ^ (p - 1))
      = -(p * (1 / p)) * x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1) := by ring
    _ = -x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1) := by rw [mul_one_div_cancel hp0.ne', neg_one_mul]

/-- Classical Legendre-transformation pair `x ↦ (1 - x ^ p) ^ (1 / p)` on `[0, 1)` and
`m ↦ -(1 + (-m) ^ q) ^ (1 / q)` on `(-∞, 0]` for `1 < p` and `1 / p + 1 / q = 1`. -/
theorem isLegendrePairOn_one_sub_rpow_inv {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    IsLegendrePairOn (fun x : ℝ ↦ (1 - x ^ p) ^ (1 / p))
      (fun m : ℝ ↦ -(1 + (-m) ^ q) ^ (1 / q)) (Set.Ico 0 1) (Set.Iic 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    rintro rfl; simp only [div_zero, add_zero] at hpq; field_simp [hp0.ne'] at hpq; linarith
  have hpq_sum : p + q = p * q := by field_simp [hp0.ne', hq0] at hpq; linarith
  have hpq_mul : (p - 1) * (q - 1) = 1 := by linarith [hpq_sum]
  have hq_pos : 0 < q := by
    linarith [pos_of_mul_pos_right (by linarith : 0 < (p - 1) * (q - 1)) (by linarith : 0 ≤ p - 1)]
  have hD_pos : ∀ m : ℝ, m ≤ 0 → 0 < 1 + (-m) ^ q := fun m hm ↦ by
    linarith [Real.rpow_nonneg (neg_nonneg.mpr hm) q]
  have hdual_aux : ∀ m : ℝ, m ≤ 0 →
      1 - ((-m) ^ (q - 1) / (1 + (-m) ^ q) ^ (1 / p)) ^ p = (1 + (-m) ^ q)⁻¹ := fun m hm ↦ by
    have hnm : 0 ≤ -m := neg_nonneg.mpr hm
    have hDp_pos : 0 < (1 + (-m) ^ q) ^ (1 / p) := Real.rpow_pos_of_pos (hD_pos m hm) _
    rw [Real.div_rpow (Real.rpow_nonneg hnm _) hDp_pos.le, ← Real.rpow_mul hnm,
      ← Real.rpow_mul (hD_pos m hm).le, show (q - 1) * p = q by linarith [hpq_sum],
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    field_simp [(hD_pos m hm).ne']; ring
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ -x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1))
    (xInv := fun m : ℝ ↦ (-m) ^ (q - 1) / (1 + (-m) ^ q) ^ (1 / p))
    (fun _ hx ↦ hasDerivAt_one_sub_rpow_inv hp hx)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hxp_lt : x ^ p < 1 := (Real.rpow_lt_rpow hx.1 hx.2 hp0).trans_eq (Real.one_rpow p)
    rw [Set.mem_Iic]
    nlinarith [Real.rpow_nonneg hx.1 (p - 1), Real.rpow_nonneg (sub_pos.mpr hxp_lt).le (1 / p - 1)]
  · have hnm : 0 ≤ -m := neg_nonneg.mpr hm
    have hDp_pos : 0 < (1 + (-m) ^ q) ^ (1 / p) := Real.rpow_pos_of_pos (hD_pos m hm) _
    refine ⟨div_nonneg (Real.rpow_nonneg hnm _) hDp_pos.le, (div_lt_one hDp_pos).mpr ?_⟩
    rw [show (-m) ^ (q - 1) = ((-m) ^ q) ^ (1 / p) by
      rw [← Real.rpow_mul hnm]; congr 1; field_simp [hp0.ne']; linarith [hpq_sum]]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hnm _) (by linarith) (one_div_pos.mpr hp0)
  · have h1sub : 0 < 1 - x ^ p :=
      sub_pos.mpr ((Real.rpow_lt_rpow hx.1 hx.2 hp0).trans_eq (Real.one_rpow p))
    rw [show -(-x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1)) =
      x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1) by ring]
    have hnum : (x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1)) ^ (q - 1) =
        x * (1 - x ^ p) ^ (-1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg h1sub.le _),
        ← Real.rpow_mul hx.1, ← Real.rpow_mul h1sub.le, hpq_mul, Real.rpow_one]
      congr 2; field_simp [hp0.ne']; linarith [hpq_sum]
    have hq_term : (x ^ (p - 1) * (1 - x ^ p) ^ (1 / p - 1)) ^ q = x ^ p / (1 - x ^ p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg h1sub.le _),
        ← Real.rpow_mul hx.1, ← Real.rpow_mul h1sub.le,
        show (p - 1) * q = p by linarith [hpq_sum],
        show (1 / p - 1) * q = -1 by field_simp [hp0.ne']; linarith [hpq_sum],
        Real.rpow_neg_one, div_eq_mul_inv]
    rw [hnum, hq_term, show 1 + x ^ p / (1 - x ^ p) = (1 - x ^ p)⁻¹ by field_simp [h1sub.ne']; ring,
      ← Real.rpow_neg_one, ← Real.rpow_mul h1sub.le, show (-1 : ℝ) * (1 / p) = -1 / p by ring]
    exact mul_div_cancel_right₀ x (Real.rpow_pos_of_pos h1sub _).ne'
  · set D := 1 + (-m) ^ q
    have hDm : 0 < D := hD_pos m hm
    have hDp_pos : 0 < D ^ (1 / p) := Real.rpow_pos_of_pos hDm _
    have hx_pow_p1 : ((-m) ^ (q - 1) / D ^ (1 / p)) ^ (p - 1) = (-m) * D ^ (-(p - 1) / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (neg_nonneg.mpr hm) _) hDp_pos.le,
        ← Real.rpow_mul (neg_nonneg.mpr hm), ← Real.rpow_mul hDm.le,
        show (q - 1) * (p - 1) = 1 by linarith [hpq_sum], Real.rpow_one, div_eq_mul_inv,
        ← Real.rpow_neg hDm.le]; congr 2; ring
    have h_second : (D⁻¹) ^ (1 / p - 1) = D ^ ((p - 1) / p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hDm.le]; congr 1; field_simp [hp0.ne']; ring
    rw [hx_pow_p1, hdual_aux m hm, h_second]
    calc -((-m) * D ^ (-(p - 1) / p)) * D ^ ((p - 1) / p)
        = m * (D ^ (-(p - 1) / p) * D ^ ((p - 1) / p)) := by ring
      _ = m := by
        rw [← Real.rpow_add hDm, show -(p - 1) / p + (p - 1) / p = 0 by ring, Real.rpow_zero,
          mul_one]
  · set D := 1 + (-m) ^ q
    have hDm : 0 < D := hD_pos m hm
    have hDp_pos : 0 < D ^ (1 / p) := Real.rpow_pos_of_pos hDm _
    have hm_mul : m * (-m) ^ (q - 1) = -((-m) ^ q) := by
      rcases eq_or_lt_of_le hm with rfl | hm_neg
      · simp [Real.zero_rpow hq_pos.ne']
      · calc m * (-m) ^ (q - 1) = -((-m) ^ (1 : ℝ) * (-m) ^ (q - 1)) := by rw [Real.rpow_one]; ring
          _ = -((-m) ^ q) := by
            rw [← Real.rpow_add (neg_pos.mpr hm_neg), show (1 : ℝ) + (q - 1) = q by ring]
    rw [hdual_aux m hm, Real.inv_rpow hDm.le, ← one_div (D ^ (1 / p))]
    have hcomb : m * ((-m) ^ (q - 1) / D ^ (1 / p)) - 1 / D ^ (1 / p) = -D / D ^ (1 / p) := by
      rw [← mul_div_assoc, hm_mul]
      change -((-m) ^ q) / D ^ (1 / p) - 1 / D ^ (1 / p) = -(1 + (-m) ^ q) / D ^ (1 / p)
      field_simp [hDp_pos.ne']; ring
    rw [hcomb, neg_div]; congr 1; symm
    calc D / D ^ (1 / p) = D ^ (1 : ℝ) * D ^ (-(1 / p)) := by
          rw [Real.rpow_one, Real.rpow_neg hDm.le, div_eq_mul_inv]
      _ = D ^ (1 / q) := by
          rw [← Real.rpow_add hDm, show (1 : ℝ) + -(1 / p) = 1 / q by linarith [hpq]]

/-- Variational concave Legendre–Fenchel pair `x ↦ (1 - x ^ p) ^ (1 / p)` on `[0, 1)` and
`m ↦ -(1 + (-m) ^ q) ^ (1 / q)` on `(-∞, 0]` for `1 < p` and `1 / p + 1 / q = 1`. -/
theorem isConcaveLegendreOn_one_sub_rpow_inv {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    IsConcaveLegendreOn (fun x : ℝ ↦ (1 - x ^ p) ^ (1 / p))
      (fun m : ℝ ↦ -(1 + (-m) ^ q) ^ (1 / q)) (Set.Ico 0 1) (Set.Iic 0) := by
  have hp0 : 0 < p := by linarith
  have hpair := isLegendrePairOn_one_sub_rpow_inv hp hpq
  refine hpair.isConcaveLegendreOn ⟨0, le_rfl, zero_lt_one⟩ ?_
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico 0 1) hpair.continuousOn ?_).concaveOn
  rw [interior_Ico]
  intro x hx y hy hxy
  rw [(hasDerivAt_one_sub_rpow_inv hp ⟨hx.1.le, hx.2⟩).deriv,
    (hasDerivAt_one_sub_rpow_inv hp ⟨hy.1.le, hy.2⟩).deriv]
  have hxp : x ^ p < y ^ p := Real.rpow_lt_rpow hx.1.le hxy hp0
  have h1y : 0 < 1 - y ^ p :=
    sub_pos.mpr ((Real.rpow_lt_rpow hy.1.le hy.2 hp0).trans_eq (Real.one_rpow p))
  have h1x : 0 < 1 - x ^ p := by linarith
  have hr : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hf1 : x ^ (p - 1) < y ^ (p - 1) := Real.rpow_lt_rpow hx.1.le hxy (by linarith)
  have hf2 : (1 - x ^ p) ^ (1 / p - 1) < (1 - y ^ p) ^ (1 / p - 1) := by
    rw [show 1 / p - 1 = -(1 - 1 / p) by ring, Real.rpow_neg h1x.le, Real.rpow_neg h1y.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1y _) (Real.rpow_lt_rpow h1y.le (by linarith) hr)
  linarith [mul_lt_mul'' hf1 hf2 (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg h1x.le _)]

private lemma hasDerivAt_sqrt_sq_sub_one {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt (fun t : ℝ ↦ √(t ^ 2 - 1)) (x / √(x ^ 2 - 1)) x := by
  have hpos : 0 < x ^ 2 - 1 := by nlinarith [sq_abs x]
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x ((hasDerivAt_pow 2 x).sub_const 1)).congr_deriv
    (by field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring)

private lemma sqrt_sq_sub_one_identities {t : ℝ} (ht : 1 < |t|) :
    (t / √(t ^ 2 - 1)) / √((t / √(t ^ 2 - 1)) ^ 2 - 1) = t ∧
      √((t / √(t ^ 2 - 1)) ^ 2 - 1) = t * (t / √(t ^ 2 - 1)) - √(t ^ 2 - 1) := by
  have hpos : 0 < t ^ 2 - 1 := by nlinarith [sq_abs t]
  rw [show (t / √(t ^ 2 - 1)) ^ 2 - 1 = 1 / (t ^ 2 - 1) by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨by field_simp [(Real.sqrt_pos.mpr hpos).ne'], ?_⟩
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; nlinarith [Real.sq_sqrt hpos.le]

/-- Positive-branch Legendre-transformation pair `x ↦ √(x ^ 2 - 1)` and `m ↦ √(m ^ 2 - 1)` on
`(1, ∞)`. -/
theorem isLegendrePairOn_sqrt_sq_sub_one_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ √(x ^ 2 - 1)) (fun m : ℝ ↦ √(m ^ 2 - 1))
      (Set.Ioi 1) (Set.Ioi 1) := by
  have habs : ∀ t ∈ Set.Ioi (1 : ℝ), 1 < |t| := fun t ht ↦ lt_of_lt_of_le ht (le_abs_self t)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t / √(t ^ 2 - 1)) (Set.Ioi 1) (Set.Ioi 1) := fun t ht ↦ by
    have ht1 : 1 < t := ht
    have hpos : 0 < t ^ 2 - 1 := by nlinarith
    have hlt : √(t ^ 2 - 1) < t := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ t)]
      exact Real.sqrt_lt_sqrt hpos.le (by linarith)
    exact (one_lt_div (Real.sqrt_pos.mpr hpos)).mpr hlt
  exact IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x / √(x ^ 2 - 1)) (xInv := fun m : ℝ ↦ m / √(m ^ 2 - 1))
    (fun _ hx ↦ hasDerivAt_sqrt_sq_sub_one (habs _ hx)) hmaps hmaps
    (fun _ hx ↦ (sqrt_sq_sub_one_identities (habs _ hx)).1)
    (fun _ hm ↦ (sqrt_sq_sub_one_identities (habs _ hm)).1)
    (fun _ hx ↦ (sqrt_sq_sub_one_identities (habs _ hx)).2)

/-- Negative-branch Legendre-transformation pair `x ↦ √(x ^ 2 - 1)` and `m ↦ √(m ^ 2 - 1)` on
`(-∞, -1)`. -/
theorem isLegendrePairOn_sqrt_sq_sub_one_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ √(x ^ 2 - 1)) (fun m : ℝ ↦ √(m ^ 2 - 1))
      (Set.Iio (-1)) (Set.Iio (-1)) := by
  have habs : ∀ t ∈ Set.Iio (-1 : ℝ), 1 < |t| := fun t ht ↦ by
    have ht1 : t < -1 := ht; rw [abs_of_neg (by linarith)]; linarith
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t / √(t ^ 2 - 1)) (Set.Iio (-1)) (Set.Iio (-1)) :=
    fun t ht ↦ by
      have ht1 : t < -1 := ht
      have hpos : 0 < t ^ 2 - 1 := by nlinarith
      have hlt : √(t ^ 2 - 1) < -t := by
        conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ -t)]
        exact Real.sqrt_lt_sqrt hpos.le (by nlinarith)
      rw [Set.mem_Iio, div_lt_iff₀ (Real.sqrt_pos.mpr hpos)]; linarith
  exact IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x / √(x ^ 2 - 1)) (xInv := fun m : ℝ ↦ m / √(m ^ 2 - 1))
    (fun _ hx ↦ hasDerivAt_sqrt_sq_sub_one (habs _ hx)) hmaps hmaps
    (fun _ hx ↦ (sqrt_sq_sub_one_identities (habs _ hx)).1)
    (fun _ hm ↦ (sqrt_sq_sub_one_identities (habs _ hm)).1)
    (fun _ hx ↦ (sqrt_sq_sub_one_identities (habs _ hx)).2)

/-- Two-branch Legendre-transformation pair `x ↦ √(x ^ 2 - 1)` and `m ↦ √(m ^ 2 - 1)` on
`{x | 1 < |x|}` and `{m | 1 < |m|}`. -/
theorem isLegendrePairOn_sqrt_sq_sub_one :
    IsLegendrePairOn (fun x : ℝ ↦ √(x ^ 2 - 1)) (fun m : ℝ ↦ √(m ^ 2 - 1))
      {x : ℝ | 1 < |x|} {m : ℝ | 1 < |m|} := by
  have hset : {t : ℝ | 1 < |t|} = Set.Iio (-1) ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  rw [hset]
  exact isLegendrePairOn_sqrt_sq_sub_one_Iio.union isLegendrePairOn_sqrt_sq_sub_one_Ioi
    (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [Set.mem_Iio.mp ht1, Set.mem_Ioi.mp ht2])

/-! ### Binomial power sums (`x ^ 3 / 3 + x ^ 2 / 2` and `x ^ (2 * p + 1) / (2 * p + 1) + ...`) -/

private lemma hasDerivAt_cube_div_three_add_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 + t ^ 2 / 2) (x ^ 2 + x) x :=
  (((hasDerivAt_pow 3 x).div_const 3).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)

/-- Concave-branch Legendre-transformation pair for `x ↦ x ^ 3 / 3 + x ^ 2 / 2` on `(-∞, -1 / 2)`
and `m ↦ -1 / 12 - m / 2 - (1 + 4 * m) ^ (3 / 2) / 12` on `(-1 / 4, ∞)`. -/
theorem isLegendrePairOn_cube_div_three_add_sq_div_two_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2)
      (fun m : ℝ ↦ -1 / 12 - m / 2 - (1 + 4 * m) ^ ((3 : ℝ) / 2) / 12)
      (Set.Iio (-1 / 2)) (Set.Ioi (-1 / 4)) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x ^ 2 + x) (xInv := fun m : ℝ ↦ (-1 - √(1 + 4 * m)) / 2)
    (fun x _ ↦ hasDerivAt_cube_div_three_add_sq_div_two x)
    (fun x hx ↦ by
      have hx1 : x < -1 / 2 := hx
      rw [Set.mem_Ioi]; nlinarith [sq_pos_of_ne_zero (by linarith : 2 * x + 1 ≠ 0)])
    (fun m hm ↦ by
      have hm1 : -1 / 4 < m := hm
      rw [Set.mem_Iio]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 + 4 * m)])
    (fun x hx ↦ by
      have hx1 : x < -1 / 2 := hx
      rw [show 1 + 4 * (x ^ 2 + x) = (-(2 * x + 1)) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring)
    (fun m hm ↦ by
      have hm1 : -1 / 4 < m := hm; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + 4 * m)])
    fun x hx ↦ ?_
  have hx1 : x < -1 / 2 := hx
  rw [show 1 + 4 * (x ^ 2 + x) = (-(2 * x + 1)) ^ 2 by ring, sq_rpow_three_div_two (by linarith)]
  ring

/-- Convex-branch Legendre-transformation pair for `x ↦ x ^ 3 / 3 + x ^ 2 / 2` on `(-1 / 2, ∞)`
and `m ↦ -1 / 12 - m / 2 + (1 + 4 * m) ^ (3 / 2) / 12` on `(-1 / 4, ∞)`. -/
theorem isLegendrePairOn_cube_div_three_add_sq_div_two_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2)
      (fun m : ℝ ↦ -1 / 12 - m / 2 + (1 + 4 * m) ^ ((3 : ℝ) / 2) / 12)
      (Set.Ioi (-1 / 2)) (Set.Ioi (-1 / 4)) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x ^ 2 + x) (xInv := fun m : ℝ ↦ (-1 + √(1 + 4 * m)) / 2)
    (fun x _ ↦ hasDerivAt_cube_div_three_add_sq_div_two x)
    (fun x hx ↦ by
      have hx1 : -1 / 2 < x := hx
      rw [Set.mem_Ioi]; nlinarith [sq_pos_of_ne_zero (by linarith : 2 * x + 1 ≠ 0)])
    (fun m hm ↦ by
      have hm1 : -1 / 4 < m := hm
      rw [Set.mem_Ioi]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 + 4 * m)])
    (fun x hx ↦ by
      have hx1 : -1 / 2 < x := hx
      rw [show 1 + 4 * (x ^ 2 + x) = (2 * x + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring)
    (fun m hm ↦ by
      have hm1 : -1 / 4 < m := hm; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + 4 * m)])
    fun x hx ↦ ?_
  have hx1 : -1 / 2 < x := hx
  rw [show 1 + 4 * (x ^ 2 + x) = (2 * x + 1) ^ 2 by ring, sq_rpow_three_div_two (by linarith)]
  ring

/-- Classical Legendre-transformation pair for `x ↦ x ^ (2 * p + 1) / (2 * p + 1) +
x ^ (p + 1) / (p + 1)` on `(0, ∞)` and `m ↦ ((-1 + √(1 + 4 * m)) / 2) ^ (1 / p) *
(p / (2 * (2 * p + 1) * (p + 1))) * (4 * (p + 1) * m + 1 - √(1 + 4 * m))` on `(0, ∞)` for
`p ≠ -1 / 2`, `p ≠ -1`, and `p ≠ 0`. -/
theorem isLegendrePairOn_rpow_two_mul_add_one_add_rpow_add_one {p : ℝ}
    (hp_half : p ≠ -1 / 2) (hp_neg_one : p ≠ -1) (hp0 : p ≠ 0) :
    IsLegendrePairOn
      (fun x : ℝ ↦ x ^ (2 * p + 1) / (2 * p + 1) + x ^ (p + 1) / (p + 1))
      (fun m : ℝ ↦ ((-1 + √(1 + 4 * m)) / 2) ^ (1 / p) *
        (p / (2 * (2 * p + 1) * (p + 1))) * (4 * (p + 1) * m + 1 - √(1 + 4 * m)))
      (Set.Ioi 0) (Set.Ioi 0) := by
  have h2p1 : 2 * p + 1 ≠ 0 := fun h ↦ hp_half (by linarith)
  have hp1 : p + 1 ≠ 0 := fun h ↦ hp_neg_one (by linarith)
  have hx2p_eq : ∀ u : ℝ, 0 ≤ u → u ^ (2 * p) = (u ^ p) ^ 2 := fun u hu ↦ by
    rw [show 2 * p = p * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hu, Real.rpow_natCast]
  have hs_gt : ∀ m : ℝ, 0 < m → 1 < √(1 + 4 * m) := fun m hm ↦ by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hrad_x : ∀ x ∈ Set.Ioi (0 : ℝ), √(1 + 4 * (x ^ (2 * p) + x ^ p)) = 2 * x ^ p + 1 :=
    fun x hx ↦ by
      have hupos : 0 < x ^ p := Real.rpow_pos_of_pos hx p
      rw [show 1 + 4 * (x ^ (2 * p) + x ^ p) = (2 * x ^ p + 1) ^ 2 by rw [hx2p_eq x hx.le]; ring,
        Real.sqrt_sq (by linarith)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ x ^ (2 * p) + x ^ p)
    (xInv := fun m : ℝ ↦ ((-1 + √(1 + 4 * m)) / 2) ^ (1 / p)) (fun x hx ↦ ?_)
    (fun _ hx ↦ add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _))
    (fun m hm ↦ Real.rpow_pos_of_pos (by linarith [hs_gt m hm]) _)
    (fun x hx ↦ by
      rw [hrad_x x hx, show (-1 + (2 * x ^ p + 1)) / 2 = x ^ p by ring,
        ← Real.rpow_mul hx.le, mul_one_div_cancel hp0, Real.rpow_one])
    (fun m hm ↦ ?_) (fun x hx ↦ ?_)
  · exact (((Real.hasDerivAt_rpow_const (p := 2 * p + 1) (Or.inl hx.ne')).div_const
      (2 * p + 1)).congr_deriv
      (by rw [show 2 * p + 1 - 1 = 2 * p by ring, mul_div_cancel_left₀ _ h2p1])).add
      (((Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx.ne')).div_const
        (p + 1)).congr_deriv (by rw [show p + 1 - 1 = p by ring, mul_div_cancel_left₀ _ hp1]))
  · have hv : 0 < (-1 + √(1 + 4 * m)) / 2 := by linarith [hs_gt m hm]
    have hm0 : 0 < m := hm
    rw [hx2p_eq _ (Real.rpow_pos_of_pos hv _).le, ← Real.rpow_mul hv.le,
      one_div_mul_cancel hp0, Real.rpow_one]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + 4 * m)]
  · set u := x ^ p
    rw [hrad_x x hx, show (-1 + (2 * u + 1)) / 2 = u by ring, ← Real.rpow_mul hx.le,
      mul_one_div_cancel hp0, Real.rpow_one,
      show x ^ (2 * p + 1) = u ^ 2 * x by rw [Real.rpow_add hx, Real.rpow_one, hx2p_eq x hx.le],
      show x ^ (p + 1) = u * x by rw [Real.rpow_add hx, Real.rpow_one], hx2p_eq x hx.le]
    have hden : 2 * (2 * p + 1) * (p + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h2p1) hp1
    apply mul_right_cancel₀ hden
    have hL : x * (p / (2 * (2 * p + 1) * (p + 1))) *
        (4 * (p + 1) * (u ^ 2 + u) + 1 - (2 * u + 1)) * (2 * (2 * p + 1) * (p + 1)) =
        x * p * (4 * (p + 1) * (u ^ 2 + u) + 1 - (2 * u + 1)) := by
      calc _ = x * (4 * (p + 1) * (u ^ 2 + u) + 1 - (2 * u + 1)) *
            (p / (2 * (2 * p + 1) * (p + 1)) * (2 * (2 * p + 1) * (p + 1))) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hden]; ring
    have hR : (x * (u ^ 2 + u) - (u ^ 2 * x / (2 * p + 1) + u * x / (p + 1))) *
        (2 * (2 * p + 1) * (p + 1)) = x * (u ^ 2 + u) * (2 * (2 * p + 1) * (p + 1)) -
          u ^ 2 * x * (2 * (p + 1)) - u * x * (2 * (2 * p + 1)) := by
      calc _ = x * (u ^ 2 + u) * (2 * (2 * p + 1) * (p + 1)) -
            (u ^ 2 * x / (2 * p + 1) * (2 * p + 1)) * (2 * (p + 1)) -
            (u * x / (p + 1) * (p + 1)) * (2 * (2 * p + 1)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ h2p1, div_mul_cancel₀ _ hp1]
    rw [hL, hR]; ring

/-- Classical Legendre-transformation pair `x ↦ x ^ 2 / 2 + 2 * x ^ (3 / 2) / 3` and
`m ↦ (6 * m ^ 2 + 6 * m + 1 - (1 + 4 * m) ^ (3 / 2)) / 12` on `(0, ∞)`, deduced at `p = 1 / 2`. -/
theorem isLegendrePairOn_sq_div_two_add_two_mul_rpow_three_div_two :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 2 / 2 + 2 * x ^ ((3 : ℝ) / 2) / 3)
      (fun m : ℝ ↦ (6 * m ^ 2 + 6 * m + 1 - (1 + 4 * m) ^ ((3 : ℝ) / 2)) / 12)
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hbase := isLegendrePairOn_rpow_two_mul_add_one_add_rpow_add_one (p := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine (hbase.congr_primal isOpen_Ioi ?_).congr_dual ?_
  · intro x _; dsimp only
    rw [show 2 * ((1 : ℝ) / 2) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 by norm_num]; ring
  · intro m hm
    have hpos : 0 < 1 + 4 * m := by have hm0 : 0 < m := hm; linarith
    dsimp only
    rw [show (1 : ℝ) / ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hpos.le]

/-- Classical Legendre-transformation pair `x ↦ x ^ 5 / 5 + x ^ 3 / 3` and
`m ↦ ((-1 + √(1 + 4 * m)) / 2) ^ (1 / 2) * (1 / 15) * (12 * m + 1 - √(1 + 4 * m))` on `(0, ∞)`,
deduced at `p = 2`. -/
theorem isLegendrePairOn_pow_five_div_five_add_cube_div_three :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 5 / 5 + x ^ 3 / 3)
      (fun m : ℝ ↦ ((-1 + √(1 + 4 * m)) / 2) ^ ((1 : ℝ) / 2) * (1 / 15) *
        (12 * m + 1 - √(1 + 4 * m)))
      (Set.Ioi 0) (Set.Ioi 0) := by
  have hbase := isLegendrePairOn_rpow_two_mul_add_one_add_rpow_add_one (p := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  refine (hbase.congr_primal isOpen_Ioi ?_).congr_dual ?_
  · intro x _; dsimp only
    rw [show (2 : ℝ) * 2 + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  · intro m _; dsimp only; ring

/-! ### Affine, absolute-value, piecewise linear, and unit-ramp variational pairs -/

/-- Variational convex Legendre–Fenchel pair for `x ↦ a * x - b` on `ℝ` and the constant `b` on
the singleton slope domain `{a}`. -/
theorem isConvexLegendreOn_mul_sub (a b : ℝ) :
    IsConvexLegendreOn (fun x : ℝ ↦ a * x - b) (fun _ : ℝ ↦ b) Set.univ {a} := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m hm ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hm]
  exact ⟨by rintro _ ⟨x, -, rfl⟩; linarith,
    fun c hc ↦ le_trans (by ring_nf; exact le_rfl) (hc ⟨0, Set.mem_univ 0, rfl⟩)⟩

/-- Exact effective-domain characterization for `x ↦ a * x - b`: `{m * x - (a * x - b) | x : ℝ}`
is bounded above if and only if `m = a`. -/
theorem bddAbove_range_mul_sub_affine_iff {a b m : ℝ} :
    BddAbove (Set.range fun x : ℝ ↦ m * x - (a * x - b)) ↔ m = a := by
  refine ⟨fun hb ↦ ?_, fun h ↦ h ▸ ⟨b, by rintro _ ⟨x, rfl⟩; linarith⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_bddAbove_range_of_ray_neg (sub_pos.mpr hlt) (a := 0) (d := b)
      (fun t _ ↦ by linarith) hb
  · exact not_bddAbove_range_of_ray_pos (sub_pos.mpr hgt) (a := 0) (d := b)
      (fun t _ ↦ by linarith) hb

/-- Variational convex Legendre–Fenchel pair for `abs` on `ℝ` and `0` on `{m | |m| ≤ 1}`. -/
theorem isConvexLegendreOn_abs :
    IsConvexLegendreOn abs (fun _ : ℝ ↦ 0) Set.univ {m : ℝ | |m| ≤ 1} := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    have hmx : m * x ≤ |x| :=
      (le_abs_self (m * x)).trans ((abs_mul m x).le.trans
        (by simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg x)))
    linarith
  · exact fun c hc ↦ le_trans (by simp) (hc ⟨0, Set.mem_univ 0, rfl⟩)

/-- Exact effective-domain characterization for `abs`: `{m * x - |x| | x : ℝ}` is bounded above if
and only if `|m| ≤ 1`. -/
theorem bddAbove_range_mul_sub_abs_iff {m : ℝ} :
    BddAbove (Set.range fun x : ℝ ↦ m * x - |x|) ↔ |m| ≤ 1 := by
  refine ⟨fun hb ↦ ?_, fun hm ↦ by
    simpa only [Set.image_univ] using isConvexLegendreOn_abs.bddAbove hm⟩
  by_contra! hgt
  rcases lt_abs.mp hgt with hm1 | hm1
  · exact not_bddAbove_range_of_ray_pos (sub_pos.mpr hm1) (a := 0) (d := 0)
      (fun t ht ↦ by rw [abs_of_nonneg ht]; linarith) hb
  · exact not_bddAbove_range_of_ray_neg (by linarith : 0 < -m - 1) (a := 0) (d := 0)
      (fun t ht ↦ by rw [abs_neg, abs_of_nonneg ht]; linarith) hb

/-- Variational convex Legendre–Fenchel pair for the piecewise linear function
`x ↦ if x ≤ 0 then -c * x else x` on `[-a, b]` (`0 < a`, `0 < b`, `0 < c`) and
`m ↦ if m ≤ -c then -a * (m + c) else if m ≤ 1 then 0 else b * (m - 1)` on `ℝ`. -/
theorem isConvexLegendreOn_piecewise_linear_Icc {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    IsConvexLegendreOn (fun x : ℝ ↦ if x ≤ 0 then -c * x else x)
      (fun m : ℝ ↦ if m ≤ -c then -a * (m + c) else if m ≤ 1 then 0 else b * (m - 1))
      (Set.Icc (-a) b) Set.univ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-a) b := ⟨by linarith, by linarith⟩
  have hna_mem : -a ∈ Set.Icc (-a) b := ⟨le_rfl, by linarith⟩
  have hb_mem : b ∈ Set.Icc (-a) b := ⟨by linarith, le_rfl⟩
  rw [isConvexLegendreOn_iff]
  refine ⟨⟨0, h0_mem⟩, fun m _ ↦ ?_⟩
  by_cases hm1 : m ≤ -c
  · refine ⟨?_, fun u hu ↦ le_trans ?_ (hu ⟨-a, hna_mem, rfl⟩)⟩
    · rintro _ ⟨x, hx, rfl⟩; simp only [hm1, ↓reduceIte]
      by_cases hx0 : x ≤ 0 <;> simp only [hx0, ↓reduceIte] <;> nlinarith [hx.1]
    · have hna0 : -a ≤ 0 := by linarith
      simp only [hm1, hna0, ↓reduceIte]; linarith
  · by_cases hm2 : m ≤ 1
    · refine ⟨?_, fun u hu ↦ le_trans ?_ (hu ⟨0, h0_mem, rfl⟩)⟩
      · rintro _ ⟨x, _, rfl⟩; simp only [hm1, hm2, ↓reduceIte]
        by_cases hx0 : x ≤ 0 <;> simp only [hx0, ↓reduceIte] <;> nlinarith
      · simp only [hm1, hm2, le_rfl, ↓reduceIte]; linarith
    · refine ⟨?_, fun u hu ↦ le_trans ?_ (hu ⟨b, hb_mem, rfl⟩)⟩
      · rintro _ ⟨x, hx, rfl⟩; simp only [hm1, hm2, ↓reduceIte]
        by_cases hx0 : x ≤ 0 <;> simp only [hx0, ↓reduceIte] <;> nlinarith [hx.2]
      · simp only [hm1, hm2, not_le.mpr hb, ↓reduceIte]; linarith

/-- Variational convex Legendre–Fenchel pair for the unit ramp `x ↦ max 0 x` on `ℝ` and `0` on
`[0, 1]`. -/
theorem isConvexLegendreOn_max_zero_Icc :
    IsConvexLegendreOn (fun x : ℝ ↦ max 0 x) (fun _ : ℝ ↦ 0) Set.univ (Set.Icc 0 1) := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩; dsimp only
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_left hx]; nlinarith [hm.1]
    · rw [max_eq_right hx.le]; nlinarith [hm.2]
  · exact fun c hc ↦ le_trans (by simp) (hc ⟨0, Set.mem_univ 0, rfl⟩)

/-- Variational convex Legendre–Fenchel pair for the unit ramp `x ↦ max 0 x` on `ℝ` and `0` on
`(0, 1]`. -/
theorem isConvexLegendreOn_max_zero_Ioc :
    IsConvexLegendreOn (fun x : ℝ ↦ max 0 x) (fun _ : ℝ ↦ 0) Set.univ (Set.Ioc 0 1) :=
  isConvexLegendreOn_iff.mpr ⟨Set.univ_nonempty,
    fun _ hm ↦ isConvexLegendreOn_max_zero_Icc.isLUB (Set.Ioc_subset_Icc_self hm)⟩

/-- Exact effective-domain characterization for the unit ramp `x ↦ max 0 x`:
`{m * x - max 0 x | x : ℝ}` is bounded above if and only if `m ∈ Set.Icc 0 1`. -/
theorem bddAbove_range_mul_sub_max_zero_iff {m : ℝ} :
    BddAbove (Set.range fun x : ℝ ↦ m * x - max 0 x) ↔ m ∈ Set.Icc 0 1 := by
  refine ⟨fun hb ↦ ⟨?_, ?_⟩, fun hm ↦ by
    simpa only [Set.image_univ] using isConvexLegendreOn_max_zero_Icc.bddAbove hm⟩
  · by_contra! hm0
    exact not_bddAbove_range_of_ray_neg (neg_pos.mpr hm0) (a := 0) (d := 0)
      (fun t ht ↦ by rw [max_eq_left (by linarith : -t ≤ 0)]; linarith) hb
  · by_contra! hm1
    exact not_bddAbove_range_of_ray_pos (sub_pos.mpr hm1) (a := 0) (d := 0)
      (fun t ht ↦ by rw [max_eq_right ht]; linarith) hb

/-! ### Rational functions `x / (1 - x)` and `x ^ 2 / (x + 1)` -/

private lemma hasDerivAt_div_one_sub {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ t / (1 - t)) (1 / (1 - x) ^ 2) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  exact ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) h1x).congr_deriv
    (by field_simp [h1x]; ring)

/-- Left-branch Legendre-transformation pair for `x ↦ x / (1 - x)` on `(-∞, 1)` and
`m ↦ (√m - 1) ^ 2` on `(0, ∞)`. -/
theorem isLegendrePairOn_div_one_sub_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ x / (1 - x)) (fun m : ℝ ↦ (√m - 1) ^ 2)
      (Set.Iio 1) (Set.Ioi 0) := by
  have hrad : ∀ x ∈ Set.Iio (1 : ℝ), √(1 / (1 - x) ^ 2) = 1 / (1 - x) := fun x hx ↦ by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (sub_pos.mpr hx).le]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (1 - x) ^ 2) (xInv := fun m : ℝ ↦ 1 - 1 / √m)
    (fun _ hx ↦ hasDerivAt_div_one_sub hx.ne)
    (fun x hx ↦ by rw [Set.mem_Ioi]; exact div_pos zero_lt_one (sq_pos_of_pos (sub_pos.mpr hx)))
    (fun m hm ↦ by rw [Set.mem_Iio]; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr hm)])
    (fun x hx ↦ by rw [hrad x hx]; field_simp [(sub_pos.mpr hx).ne']; ring)
    (fun m hm ↦ by
      have hs : 0 < √m := Real.sqrt_pos.mpr hm
      field_simp [hs.ne']; nlinarith [Real.sq_sqrt hm.le])
    fun x hx ↦ by rw [hrad x hx]; field_simp [(sub_pos.mpr hx).ne']; ring

/-- Right-branch Legendre-transformation pair for `x ↦ x / (1 - x)` on `(1, ∞)` and
`m ↦ (√m + 1) ^ 2` on `(0, ∞)`. -/
theorem isLegendrePairOn_div_one_sub_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ x / (1 - x)) (fun m : ℝ ↦ (√m + 1) ^ 2)
      (Set.Ioi 1) (Set.Ioi 0) := by
  have hrad : ∀ x ∈ Set.Ioi (1 : ℝ), √(1 / (1 - x) ^ 2) = 1 / (x - 1) := fun x hx ↦ by
    rw [show (1 - x) ^ 2 = (x - 1) ^ 2 by ring, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (sub_pos.mpr hx).le]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 / (1 - x) ^ 2) (xInv := fun m : ℝ ↦ 1 + 1 / √m)
    (fun _ hx ↦ hasDerivAt_div_one_sub hx.ne')
    (fun x hx ↦ by
      rw [Set.mem_Ioi]; exact div_pos zero_lt_one (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)))
    (fun m hm ↦ by rw [Set.mem_Ioi]; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr hm)])
    (fun x hx ↦ by rw [hrad x hx]; field_simp [(sub_pos.mpr hx).ne']; ring)
    (fun m hm ↦ by
      have hs : 0 < √m := Real.sqrt_pos.mpr hm
      field_simp [hs.ne']; nlinarith [Real.sq_sqrt hm.le])
    fun x hx ↦ by
      have h : 0 < x - 1 := sub_pos.mpr hx
      have h1x : 1 - x ≠ 0 := by linarith
      rw [hrad x hx]; field_simp [h.ne', h1x]; ring

/-- Partial-fraction decomposition `x ^ 2 / (x + 1) = 1 / (x + 1) + x - 1` for `x ≠ -1`. -/
theorem sq_div_add_one_eq {x : ℝ} (hx : x ≠ -1) :
    x ^ 2 / (x + 1) = 1 / (x + 1) + x - 1 := by
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by linarith)
  field_simp [hx1]; ring

private lemma hasDerivAt_sq_div_add_one {x : ℝ} (hx : x ≠ -1) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / (t + 1)) (1 - 1 / (x + 1) ^ 2) x := by
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by linarith)
  exact ((hasDerivAt_pow 2 x).div ((hasDerivAt_id' x).add_const 1) hx1).congr_deriv
    (by field_simp [hx1]; ring)

/-- Left-branch Legendre-transformation pair for `x ↦ x ^ 2 / (x + 1)` on `(-∞, -1)` and
`m ↦ 2 - m + 2 * √(1 - m)` on `(-∞, 1)`. -/
theorem isLegendrePairOn_sq_div_add_one_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 2 / (x + 1)) (fun m : ℝ ↦ 2 - m + 2 * √(1 - m))
      (Set.Iio (-1)) (Set.Iio 1) := by
  have hrad : ∀ x ∈ Set.Iio (-1 : ℝ), √(1 - (1 - 1 / (x + 1) ^ 2)) = 1 / -(x + 1) := fun x hx ↦ by
    have hx1 : x < -1 := hx
    rw [show 1 - (1 - 1 / (x + 1) ^ 2) = 1 / (-(x + 1)) ^ 2 by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith : 0 ≤ -(x + 1))]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 - 1 / (x + 1) ^ 2) (xInv := fun m : ℝ ↦ -1 - 1 / √(1 - m))
    (fun _ hx ↦ hasDerivAt_sq_div_add_one hx.ne)
    (fun x hx ↦ by
      have hne : x + 1 ≠ 0 := by have hx1 : x < -1 := hx; linarith
      rw [Set.mem_Iio]; linarith [div_pos zero_lt_one (sq_pos_of_ne_zero hne)])
    (fun m hm ↦ by
      rw [Set.mem_Iio]; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hm))])
    (fun x hx ↦ by
      have h : 0 < -(x + 1) := by have hx1 : x < -1 := hx; linarith
      rw [hrad x hx]; field_simp [h.ne']; ring)
    (fun m hm ↦ by
      have h1m : 0 < 1 - m := sub_pos.mpr hm
      rw [show -1 - 1 / √(1 - m) + 1 = -(1 / √(1 - m)) by ring, neg_sq, one_div_pow,
        Real.sq_sqrt h1m.le]; field_simp [h1m.ne']; ring)
    fun x hx ↦ by
      have hx1 : x < -1 := hx
      have h : -(x + 1) ≠ 0 := by linarith
      have hx_ne : x + 1 ≠ 0 := by linarith
      rw [hrad x hx]; field_simp [h, hx_ne]; ring

/-- Right-branch Legendre-transformation pair for `x ↦ x ^ 2 / (x + 1)` on `(-1, ∞)` and
`m ↦ 2 - m - 2 * √(1 - m)` on `(-∞, 1)`. -/
theorem isLegendrePairOn_sq_div_add_one_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 2 / (x + 1)) (fun m : ℝ ↦ 2 - m - 2 * √(1 - m))
      (Set.Ioi (-1)) (Set.Iio 1) := by
  have hrad : ∀ x ∈ Set.Ioi (-1 : ℝ), √(1 - (1 - 1 / (x + 1) ^ 2)) = 1 / (x + 1) := fun x hx ↦ by
    have hx1 : -1 < x := hx
    rw [show 1 - (1 - 1 / (x + 1) ^ 2) = 1 / (x + 1) ^ 2 by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith : 0 ≤ x + 1)]
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 1 - 1 / (x + 1) ^ 2) (xInv := fun m : ℝ ↦ -1 + 1 / √(1 - m))
    (fun _ hx ↦ hasDerivAt_sq_div_add_one hx.ne')
    (fun x hx ↦ by
      have hne : x + 1 ≠ 0 := by have hx1 : -1 < x := hx; linarith
      rw [Set.mem_Iio]; linarith [div_pos zero_lt_one (sq_pos_of_ne_zero hne)])
    (fun m hm ↦ by
      rw [Set.mem_Ioi]; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hm))])
    (fun x hx ↦ by
      have h : x + 1 ≠ 0 := by have hx1 : -1 < x := hx; linarith
      rw [hrad x hx]; field_simp [h]; ring)
    (fun m hm ↦ by
      have h1m : 0 < 1 - m := sub_pos.mpr hm
      rw [show -1 + 1 / √(1 - m) + 1 = 1 / √(1 - m) by ring, one_div_pow, Real.sq_sqrt h1m.le]
      field_simp [h1m.ne']; ring)
    fun x hx ↦ by
      have h : x + 1 ≠ 0 := by have hx1 : -1 < x := hx; linarith
      rw [hrad x hx]; field_simp [h]; ring

/-! ### Huber loss, general quadratic, and general cubic polynomials -/

/-- Huber loss function with threshold `a`: quadratic `x ^ 2 / 2` for `|x| < a` and affine-linear
`a * |x| - a ^ 2 / 2` for `|x| ≥ a`. -/
def paperHuberLoss (a x : ℝ) : ℝ :=
  if |x| < a then x ^ 2 / 2 else a * |x| - a ^ 2 / 2

theorem paperHuberLoss_def (a x : ℝ) :
    paperHuberLoss a x = if |x| < a then x ^ 2 / 2 else a * |x| - a ^ 2 / 2 := by rfl

@[simp, grind =]
theorem paperHuberLoss_of_abs_lt {a x : ℝ} (h : |x| < a) :
    paperHuberLoss a x = x ^ 2 / 2 := by
  simp [paperHuberLoss_def, h]

@[simp, grind =]
theorem paperHuberLoss_of_le_abs {a x : ℝ} (h : a ≤ |x|) :
    paperHuberLoss a x = a * |x| - a ^ 2 / 2 := by
  simp [paperHuberLoss_def, not_lt.mpr h]

/-- On the closed quadratic region `|x| ≤ a`, `paperHuberLoss a x` agrees with `x ^ 2 / 2`. -/
theorem paperHuberLoss_of_abs_le {a x : ℝ} (h : |x| ≤ a) :
    paperHuberLoss a x = x ^ 2 / 2 := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact paperHuberLoss_of_abs_lt hlt
  · rw [paperHuberLoss_of_le_abs heq.symm.le, ← heq]; nlinarith [sq_abs x]

@[simp]
theorem paperHuberLoss_neg (a x : ℝ) : paperHuberLoss a (-x) = paperHuberLoss a x := by
  simp [paperHuberLoss_def]

private lemma mul_sub_half_sq_le_paperHuberLoss {a m x : ℝ} (hm : |m| ≤ a) :
    m * x - m ^ 2 / 2 ≤ paperHuberLoss a x := by
  have hm_bounds := abs_le.mp hm
  by_cases hlt : |x| < a
  · rw [paperHuberLoss_of_abs_lt hlt]; nlinarith [sq_nonneg (x - m)]
  · rw [paperHuberLoss_of_le_abs (not_lt.mp hlt)]
    rcases le_or_gt 0 x with hx0 | hx0
    · have hxa : a ≤ x := by simpa [abs_of_nonneg hx0] using not_lt.mp hlt
      rw [abs_of_nonneg hx0]; nlinarith [hm_bounds.1, hm_bounds.2]
    · have hxa : a ≤ -x := by simpa [abs_of_neg hx0] using not_lt.mp hlt
      rw [abs_of_neg hx0]; nlinarith [hm_bounds.1, hm_bounds.2]

private lemma exists_abs_le_eq_paperHuberLoss {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ m, |m| ≤ a ∧ m * x - m ^ 2 / 2 = paperHuberLoss a x := by
  by_cases hlt : |x| < a
  · exact ⟨x, hlt.le, by rw [paperHuberLoss_of_abs_lt hlt]; ring⟩
  · have hge : a ≤ |x| := not_lt.mp hlt
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ⟨a, by rw [abs_of_pos ha], by rw [paperHuberLoss_of_le_abs hge, abs_of_nonneg hx0]⟩
    · exact ⟨-a, by rw [abs_neg, abs_of_pos ha],
        by rw [paperHuberLoss_of_le_abs hge, abs_of_neg hx0]; ring⟩

/-- Global convexity of `paperHuberLoss a` on `ℝ` for `0 < a`. -/
theorem convexOn_paperHuberLoss {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ Set.univ (paperHuberLoss a) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨m, hm, hval⟩ := exists_abs_le_eq_paperHuberLoss ha (u * x + v * y)
  have hx_le := mul_sub_half_sq_le_paperHuberLoss hm (x := x)
  have hy_le := mul_sub_half_sq_le_paperHuberLoss hm (x := y)
  calc paperHuberLoss a (u * x + v * y)
      = m * (u * x + v * y) - (u + v) * (m ^ 2 / 2) := by rw [← hval, huv, one_mul]
    _ = u * (m * x - m ^ 2 / 2) + v * (m * y - m ^ 2 / 2) := by ring
    _ ≤ u * paperHuberLoss a x + v * paperHuberLoss a y :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le hu) (mul_le_mul_of_nonneg_left hy_le hv)

/-- Variational convex Legendre–Fenchel pair for `paperHuberLoss a` on `ℝ` and `m ↦ m ^ 2 / 2` on
`{m | |m| ≤ a}`. -/
theorem isConvexLegendreOn_paperHuberLoss (a : ℝ) :
    IsConvexLegendreOn (paperHuberLoss a) (fun m : ℝ ↦ m ^ 2 / 2)
      Set.univ {m : ℝ | |m| ≤ a} := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    linarith [mul_sub_half_sq_le_paperHuberLoss hm (x := x)]
  · intro c hc
    refine le_trans ?_ (hc ⟨m, Set.mem_univ m, rfl⟩)
    dsimp only; rw [paperHuberLoss_of_abs_le hm]; linarith

/-- Exact effective-domain characterization for `paperHuberLoss a` (`0 < a`):
`{m * x - paperHuberLoss a x | x : ℝ}` is bounded above if and only if `|m| ≤ a`. -/
theorem bddAbove_range_mul_sub_paperHuberLoss_iff {a m : ℝ} (ha : 0 < a) :
    BddAbove (Set.range fun x : ℝ ↦ m * x - paperHuberLoss a x) ↔ |m| ≤ a := by
  refine ⟨fun hb ↦ ?_, fun hm ↦ by
    simpa only [Set.image_univ] using (isConvexLegendreOn_paperHuberLoss a).bddAbove hm⟩
  by_contra! hgt
  rcases lt_abs.mp hgt with hma | hma
  · exact not_bddAbove_range_of_ray_pos (sub_pos.mpr hma) (a := a) (d := a ^ 2 / 2)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith
        rw [paperHuberLoss_of_le_abs (by rwa [abs_of_nonneg ht0]), abs_of_nonneg ht0]; linarith) hb
  · exact not_bddAbove_range_of_ray_neg (by linarith : 0 < -m - a) (a := a) (d := a ^ 2 / 2)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith
        rw [paperHuberLoss_neg, paperHuberLoss_of_le_abs (by rwa [abs_of_nonneg ht0]),
          abs_of_nonneg ht0]; linarith) hb

/-- Algebraic expansion of the quadratic Legendre dual `(m - b) ^ 2 / (4 * a) - c` for `a ≠ 0`. -/
theorem quadratic_dual_eq {a b c m : ℝ} (ha : a ≠ 0) :
    (m - b) ^ 2 / (4 * a) - c = (m ^ 2 - 2 * b * m + b ^ 2 - 4 * a * c) / (4 * a) := by
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  field_simp [h4a]; ring

/-- Classical Legendre-transformation pair for the general nondegenerate quadratic polynomial
`x ↦ a * x ^ 2 + b * x + c` (`a ≠ 0`) and `m ↦ (m - b) ^ 2 / (4 * a) - c` on `ℝ`. -/
theorem isLegendrePairOn_quadratic {a b c : ℝ} (ha : a ≠ 0) :
    IsLegendrePairOn (fun x : ℝ ↦ a * x ^ 2 + b * x + c)
      (fun m : ℝ ↦ (m - b) ^ 2 / (4 * a) - c) Set.univ Set.univ := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 2 * a * x + b) (xInv := fun m : ℝ ↦ (m - b) / (2 * a))
    (fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul a).add
      ((hasDerivAt_id' x).const_mul b)).add_const c |>.congr_deriv (by ring))
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ by field_simp [h2a]; ring)
    (fun m _ ↦ by field_simp [h2a]; ring)
    (fun x _ ↦ by field_simp [h4a]; ring)

/-- Classical Legendre-transformation pair for the general cubic polynomial
`x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d` (`0 < a`) on `(-b / (3 * a), ∞)` and
`m ↦ (1 / (27 * a ^ 2)) * (2 * (3 * a * (m - c) + b ^ 2) ^ (3 / 2) -
b * (9 * a * (m - c) + 2 * b ^ 2)) - d` on `((3 * a * c - b ^ 2) / (3 * a), ∞)`. -/
theorem isLegendrePairOn_cubic {a b c d : ℝ} (ha : 0 < a) :
    IsLegendrePairOn (fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d)
      (fun m : ℝ ↦ (1 / (27 * a ^ 2)) *
        (2 * (3 * a * (m - c) + b ^ 2) ^ ((3 : ℝ) / 2) -
          b * (9 * a * (m - c) + 2 * b ^ 2)) - d)
      (Set.Ioi (-b / (3 * a))) (Set.Ioi ((3 * a * c - b ^ 2) / (3 * a))) := by
  have h3a : 0 < 3 * a := by positivity
  have hx_lin : ∀ x ∈ Set.Ioi (-b / (3 * a)), 0 < 3 * a * x + b := fun x hx ↦ by
    linarith [(div_lt_iff₀ h3a).mp hx]
  have hm_disc : ∀ m ∈ Set.Ioi ((3 * a * c - b ^ 2) / (3 * a)), 0 < 3 * a * (m - c) + b ^ 2 :=
    fun m hm ↦ by linarith [(div_lt_iff₀ h3a).mp hm]
  have hdisc_x : ∀ x : ℝ, 3 * a * ((3 * a * x ^ 2 + 2 * b * x + c) - c) + b ^ 2 =
      (3 * a * x + b) ^ 2 := fun _ ↦ by ring
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x : ℝ ↦ 3 * a * x ^ 2 + 2 * b * x + c)
    (xInv := fun m : ℝ ↦ (-b + √(3 * a * (m - c) + b ^ 2)) / (3 * a))
    (fun x _ ↦ ((((hasDerivAt_pow 3 x).const_mul a).add
      ((hasDerivAt_pow 2 x).const_mul b)).add ((hasDerivAt_id' x).const_mul c)).add_const d
      |>.congr_deriv (by ring))
    (fun x hx ↦ by rw [Set.mem_Ioi, div_lt_iff₀ h3a]; nlinarith [sq_pos_of_pos (hx_lin x hx)])
    (fun m hm ↦ div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr (hm_disc m hm)]) h3a)
    (fun x hx ↦ by rw [hdisc_x x, Real.sqrt_sq (hx_lin x hx).le]; field_simp [h3a.ne']; ring)
    (fun m hm ↦ by
      set s := √(3 * a * (m - c) + b ^ 2)
      calc 3 * a * ((-b + s) / (3 * a)) ^ 2 + 2 * b * ((-b + s) / (3 * a)) + c
          = (s ^ 2 - b ^ 2) / (3 * a) + c := by field_simp [h3a.ne']; ring
        _ = m := by rw [Real.sq_sqrt (hm_disc m hm).le]; field_simp [h3a.ne']; ring)
    fun x hx ↦ by
      have h27a2 : 27 * a ^ 2 ≠ 0 := by positivity
      rw [hdisc_x x, sq_rpow_three_div_two (hx_lin x hx).le]; field_simp [h27a2]; ring

end Papers.arxiv_2208_05043.LegendreTransform

end

end

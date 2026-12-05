module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02118.RadialProperties

/-!
# Piecewise-Linear Nonconvex Example 3 (`arXiv:2209.02118v1`, Section 3)

Formalization of Example 3 (, `\eqref{radepiderex3}`) in Section 3 of Gulcin Dinc Yalcin and
Refail Kasimbeyli, *On radially
epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`),
establishing global `4`-Lipschitz continuity, radial epidifferentiability everywhere on `ℝ`, and
the complete 14-branch (plus `h = 0`) closed-form formula for the radial epiderivative of
`ex3Fun x = if x ≤ 0 then 4 * |x + 1| else |x - 1| + 3`. All declarations are proved under
standard Lean axioms.

## Main declarations

- `ex3Fun`, `ex3Fun_def`, `ex3Fun_apply`, `ex3Fun_le_zero`, `ex3Fun_gt_zero`.
- `lipschitzWith_ex3Fun`, `continuous_ex3Fun`, `isRadiallyEpidifferentiableAt_ex3Fun`.
- `radialEpideriv_ex3Fun`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 3, ):

- Example  (, ,
  `\eqref{radepiderex3}`): `ex3Fun`, `ex3Fun_def`, `ex3Fun_apply`, `ex3Fun_le_zero`,
  `ex3Fun_gt_zero`, `lipschitzWith_ex3Fun`, `continuous_ex3Fun`,
  `isRadiallyEpidifferentiableAt_ex3Fun`, `radialEpideriv_ex3Fun`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology NNReal
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private Lipschitz Ray Helpers -/

private lemma radialEpideriv_eq_of_lipschitz_attained {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {x₀ h a : ℝ}
    (hle : ∀ t : ℝ, 0 < t → a * t ≤ f (x₀ + t * h) - f x₀)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hat : f (x₀ + t₀ * h) - f x₀ = a * t₀) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h = (a : EReal) := by
  rw [radialEpideriv_eq_iInf_of_lipschitz hf x₀ h]
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ ⟨t₀, ht₀⟩).trans_eq ?_
    simp only [smul_eq_mul, hat, mul_div_cancel_right₀ _ ht₀.ne']
  · refine le_iInf fun ⟨t, ht⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    simp only [smul_eq_mul]
    exact (le_div_iff₀ ht).mpr (hle t ht)

private lemma radialEpideriv_eq_of_lipschitz_tendsto {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {x₀ h a : ℝ}
    (hle : ∀ t : ℝ, 0 < t → a * t ≤ f (x₀ + t * h) - f x₀)
    (htend : ∀ r : ℝ, a < r → ∃ t : ℝ, 0 < t ∧ (f (x₀ + t * h) - f x₀) / t < r) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h = (a : EReal) := by
  rw [radialEpideriv_eq_iInf_of_lipschitz hf x₀ h]
  refine le_antisymm ?_ ?_
  · by_contra hnot
    push Not at hnot
    obtain ⟨r, har, hr_inf⟩ := EReal.exists_between_coe_real hnot
    obtain ⟨t, ht, hlt⟩ := htend r (EReal.coe_lt_coe_iff.mp har)
    have hit : (⨅ s : {s : ℝ // 0 < s}, (((f (x₀ + s.1 • h) - f x₀) / s.1 : ℝ) : EReal)) ≤
        (((f (x₀ + t * h) - f x₀) / t : ℝ) : EReal) := by
      simpa only [smul_eq_mul] using
        iInf_le (fun s : {s : ℝ // 0 < s} ↦
          (((f (x₀ + s.1 • h) - f x₀) / s.1 : ℝ) : EReal)) ⟨t, ht⟩
    exact (hr_inf.trans_le hit).not_ge (EReal.coe_le_coe hlt.le)
  · refine le_iInf fun ⟨t, ht⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    simp only [smul_eq_mul]
    exact (le_div_iff₀ ht).mpr (hle t ht)

/-! ### Piecewise-Linear Nonconvex Function (`ex3Fun`) -/

/-- Piecewise-linear function `ex3Fun x = if x ≤ 0 then 4 * |x + 1| else |x - 1| + 3` on `ℝ`. -/
noncomputable def ex3Fun (x : ℝ) : ℝ :=
  if x ≤ 0 then 4 * |x + 1| else |x - 1| + 3

/-- Unapplied definitional equation for `ex3Fun`. -/
theorem ex3Fun_def : ex3Fun = fun x ↦ if x ≤ 0 then 4 * |x + 1| else |x - 1| + 3 := by rfl

/-- Pointwise evaluation formula for `ex3Fun`. -/
theorem ex3Fun_apply (x : ℝ) :
    ex3Fun x = if x ≤ 0 then 4 * |x + 1| else |x - 1| + 3 := by rfl

/-- Evaluation of `ex3Fun` on `x ≤ 0`. -/
@[simp, grind =]
theorem ex3Fun_le_zero {x : ℝ} (hx : x ≤ 0) : ex3Fun x = 4 * |x + 1| := by
  simp [ex3Fun_apply, hx]

/-- Evaluation of `ex3Fun` on `0 < x`. -/
@[simp, grind =]
theorem ex3Fun_gt_zero {x : ℝ} (hx : 0 < x) : ex3Fun x = |x - 1| + 3 := by
  simp [ex3Fun_apply, not_le.mpr hx]

private lemma ex3Fun_le_neg_one {x : ℝ} (hx : x ≤ -1) : ex3Fun x = -4 * x - 4 := by
  rw [ex3Fun_le_zero (by linarith), abs_of_nonpos (by linarith)]; ring

private lemma ex3Fun_Icc_neg_one_zero {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 0) :
    ex3Fun x = 4 * x + 4 := by
  rw [ex3Fun_le_zero hx2, abs_of_nonneg (by linarith)]; ring

private lemma ex3Fun_Icc_zero_one {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1) :
    ex3Fun x = -x + 4 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx0
  · rw [ex3Fun_le_zero le_rfl]; norm_num
  · rw [ex3Fun_gt_zero hx0, abs_of_nonpos (by linarith)]; ring

private lemma ex3Fun_ge_one {x : ℝ} (hx : 1 ≤ x) : ex3Fun x = x + 2 := by
  rw [ex3Fun_gt_zero (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma ex3Fun_ray_pos_ge {x₀ h m : ℝ} (hh : 0 < h)
    (h1 : ∀ x, x₀ ≤ x → x ≤ -1 → m * (x - x₀) ≤ -4 * x - 4 - ex3Fun x₀)
    (h2 : ∀ x, x₀ ≤ x → -1 ≤ x → x ≤ 0 → m * (x - x₀) ≤ 4 * x + 4 - ex3Fun x₀)
    (h3 : ∀ x, x₀ ≤ x → 0 ≤ x → x ≤ 1 → m * (x - x₀) ≤ -x + 4 - ex3Fun x₀)
    (h4 : ∀ x, x₀ ≤ x → 1 ≤ x → m * (x - x₀) ≤ x + 2 - ex3Fun x₀) :
    ∀ t : ℝ, 0 < t → (m * h) * t ≤ ex3Fun (x₀ + t * h) - ex3Fun x₀ := by
  intro t ht
  have hx₀x : x₀ ≤ x₀ + t * h := le_add_of_nonneg_right (mul_nonneg ht.le hh.le)
  have hmul : (m * h) * t = m * ((x₀ + t * h) - x₀) := by ring
  rw [hmul]
  rcases le_total (x₀ + t * h) (-1) with hx1 | hx1
  · rw [ex3Fun_le_neg_one hx1]; exact h1 _ hx₀x hx1
  · rcases le_total (x₀ + t * h) 0 with hx2 | hx2
    · rw [ex3Fun_Icc_neg_one_zero hx1 hx2]; exact h2 _ hx₀x hx1 hx2
    · rcases le_total (x₀ + t * h) 1 with hx3 | hx3
      · rw [ex3Fun_Icc_zero_one hx2 hx3]; exact h3 _ hx₀x hx2 hx3
      · rw [ex3Fun_ge_one hx3]; exact h4 _ hx₀x hx3

private lemma ex3Fun_ray_neg_ge {x₀ h m : ℝ} (hh : h < 0)
    (h1 : ∀ x, x ≤ x₀ → x ≤ -1 → m * (x - x₀) ≤ -4 * x - 4 - ex3Fun x₀)
    (h2 : ∀ x, x ≤ x₀ → -1 ≤ x → x ≤ 0 → m * (x - x₀) ≤ 4 * x + 4 - ex3Fun x₀)
    (h3 : ∀ x, x ≤ x₀ → 0 ≤ x → x ≤ 1 → m * (x - x₀) ≤ -x + 4 - ex3Fun x₀)
    (h4 : ∀ x, x ≤ x₀ → 1 ≤ x → m * (x - x₀) ≤ x + 2 - ex3Fun x₀) :
    ∀ t : ℝ, 0 < t → (m * h) * t ≤ ex3Fun (x₀ + t * h) - ex3Fun x₀ := by
  intro t ht
  have hx₀x : x₀ + t * h ≤ x₀ :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hh.le)
  have hmul : (m * h) * t = m * ((x₀ + t * h) - x₀) := by ring
  rw [hmul]
  rcases le_total (x₀ + t * h) (-1) with hx1 | hx1
  · rw [ex3Fun_le_neg_one hx1]; exact h1 _ hx₀x hx1
  · rcases le_total (x₀ + t * h) 0 with hx2 | hx2
    · rw [ex3Fun_Icc_neg_one_zero hx1 hx2]; exact h2 _ hx₀x hx1 hx2
    · rcases le_total (x₀ + t * h) 1 with hx3 | hx3
      · rw [ex3Fun_Icc_zero_one hx2 hx3]; exact h3 _ hx₀x hx2 hx3
      · rw [ex3Fun_ge_one hx3]; exact h4 _ hx₀x hx3

private lemma lipschitz_ex3Fun_le_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |ex3Fun x - ex3Fun y| ≤ 4 * |x - y| := by
  rw [ex3Fun_le_zero hx, ex3Fun_le_zero hy]
  have htri : abs (4 * |x + 1| - 4 * |y + 1|) = 4 * abs (|x + 1| - |y + 1|) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
  rw [htri]
  simpa only [add_sub_add_right_eq_sub] using
    mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x + 1) (y + 1)) (by norm_num)

private lemma lipschitz_ex3Fun_le_gt {x y : ℝ} (hx : x ≤ 0) (hy : 0 < y) :
    |ex3Fun x - ex3Fun y| ≤ 4 * |x - y| := by
  rw [ex3Fun_le_zero hx, ex3Fun_gt_zero hy]
  have h1 : abs (4 * |x + 1| - 4) ≤ 4 * |x| := by
    have htri : abs (4 * |x + 1| - 4) = 4 * abs (|x + 1| - |1|) := by
      rw [show 4 * |x + 1| - 4 = 4 * (|x + 1| - |1|) by norm_num; ring,
        abs_mul, abs_of_nonneg (by norm_num)]
    rw [htri]
    simpa only [add_sub_cancel_right] using
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x + 1) 1) (by norm_num)
  have h2 : abs (4 - (|y - 1| + 3)) ≤ |y| := by
    have heq : abs (4 - (|y - 1| + 3)) = abs (|(-1 : ℝ)| - |y - 1|) := by
      rw [show |(-1 : ℝ)| = 1 by norm_num]; congr 1; ring
    rw [heq]
    have hsub := abs_abs_sub_abs_le_abs_sub (-1) (y - 1)
    rw [show (-1 : ℝ) - (y - 1) = -y by ring] at hsub
    simpa only [abs_neg] using hsub
  have htri := abs_sub_le (4 * |x + 1|) 4 (|y - 1| + 3)
  have hsum : 4 * |x| + |y| ≤ 4 * |x - y| := by
    rw [abs_of_nonpos hx, abs_of_pos hy, abs_of_nonpos (by linarith)]; linarith
  linarith

/-- `ex3Fun` is globally `4`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_ex3Fun : LipschitzWith 4 ex3Fun := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · exact lipschitz_ex3Fun_le_le hx hy
  · rcases eq_or_lt_of_le hy with rfl | hy0
    · exact lipschitz_ex3Fun_le_le hx le_rfl
    · exact lipschitz_ex3Fun_le_gt hx hy0
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · exact lipschitz_ex3Fun_le_le le_rfl hy
    · rw [abs_sub_comm (ex3Fun x), abs_sub_comm x]
      exact lipschitz_ex3Fun_le_gt hy hx0
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · rcases eq_or_lt_of_le hy with rfl | hy0
      · simp
      · exact lipschitz_ex3Fun_le_gt le_rfl hy0
    · rcases eq_or_lt_of_le hy with rfl | hy0
      · rw [abs_sub_comm (ex3Fun x), abs_sub_comm x]
        exact lipschitz_ex3Fun_le_gt le_rfl hx0
      · rw [ex3Fun_gt_zero hx0, ex3Fun_gt_zero hy0]
        have heq : abs ((|x - 1| + 3) - (|y - 1| + 3)) = abs (|x - 1| - |y - 1|) := by
          congr 1; ring
        rw [heq]
        have hsub := abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
        rw [sub_sub_sub_cancel_right] at hsub
        linarith [abs_nonneg (x - y)]

/-- `ex3Fun` is continuous everywhere on `ℝ`. -/
theorem continuous_ex3Fun : Continuous ex3Fun :=
  lipschitzWith_ex3Fun.continuous

/-- `ex3Fun` is radially epidifferentiable at every point `x₀ : ℝ`. -/
theorem isRadiallyEpidifferentiableAt_ex3Fun (x₀ : ℝ) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex3Fun z : EReal)) x₀ := by
  refine isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt ?_
  rw [isLowerLipschitzAt_coe_iff_sub]
  refine ⟨4, by norm_num, fun x ↦ ?_⟩
  have hdist := lipschitzWith_ex3Fun.dist_le_mul x x₀
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hdist
  rw [Real.norm_eq_abs]
  linarith [(abs_le.mp hdist).1]

private lemma ex3Fun_branch_lt_neg_one {x₀ h : ℝ} (hx₀ : x₀ < -1) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun (fun t ht ↦ ?_)
      zero_lt_one ?_
    · rw [ex3Fun_le_neg_one (by nlinarith), ex3Fun_le_neg_one hx₀.le]; ring_nf; rfl
    · rw [one_mul, ex3Fun_le_neg_one (by linarith), ex3Fun_le_neg_one hx₀.le]; ring
  · simpa using radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex3Fun x₀)
  · refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
      (ex3Fun_ray_pos_ge hh (fun x _ hx1 ↦ by rw [ex3Fun_le_neg_one hx₀.le]; linarith)
        (fun x _ hx1 _ ↦ by rw [ex3Fun_le_neg_one hx₀.le]; linarith)
        (fun x _ hx2 _ ↦ by rw [ex3Fun_le_neg_one hx₀.le]; linarith)
        (fun x _ hx3 ↦ by rw [ex3Fun_le_neg_one hx₀.le]; linarith))
      (t₀ := (-1 - x₀) / h) (div_pos (by linarith) hh) ?_
    have hpt : x₀ + (-1 - x₀) / h * h = -1 := by field_simp [hh.ne']; ring
    rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_le_neg_one hx₀.le]
    field_simp [hh.ne']; ring

private lemma ex3Fun_branch_eq_neg_one_pos {h : ℝ} (hh : 0 < h) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) h = (h : EReal) := by
  have hray : ∀ t : ℝ, 0 < t → h * t ≤ ex3Fun (-1 + t * h) - ex3Fun (-1) := by
    simpa only [one_mul] using ex3Fun_ray_pos_ge (m := 1) hh
      (fun x hx0 hx1 ↦ by rw [ex3Fun_le_neg_one le_rfl]; linarith)
      (fun x hx0 _ _ ↦ by rw [ex3Fun_le_neg_one le_rfl]; linarith)
      (fun x _ _ hx3 ↦ by rw [ex3Fun_le_neg_one le_rfl]; linarith)
      (fun x _ hx3 ↦ by rw [ex3Fun_le_neg_one le_rfl]; linarith)
  refine radialEpideriv_eq_of_lipschitz_tendsto lipschitzWith_ex3Fun hray fun r hr ↦ ?_
  let t : ℝ := max (2 / h + 1) (2 / (r - h))
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hx_ge : 1 ≤ -1 + t * h := by
    have ht1 : 2 / h + 1 ≤ t := le_max_left _ _
    have hmul : 2 + h ≤ t * h := by
      calc 2 + h = (2 / h + 1) * h := by field_simp [hh.ne']
        _ ≤ t * h := mul_le_mul_of_nonneg_right ht1 hh.le
    linarith
  refine ⟨t, ht, ?_⟩
  rw [ex3Fun_ge_one hx_ge, ex3Fun_le_neg_one le_rfl]
  have hdiv_lt : 1 / t < r - h := by
    have ht2 : 2 / (r - h) ≤ t := le_max_right _ _
    have hr_pos : 0 < r - h := sub_pos.mpr hr
    have h1 : 2 / t ≤ r - h := by
      rw [div_le_iff₀ ht]
      exact (div_le_iff₀ hr_pos).mp ht2 |>.trans_eq (by ring)
    have h12 : 1 / t < 2 / t := by rw [div_lt_div_iff_of_pos_right ht]; norm_num
    linarith
  have heq : (-1 + t * h + 2 - (-4 * (-1) - 4)) / t = h + 1 / t := by
    field_simp [ht.ne']; ring
  linarith

private lemma ex3Fun_branch_Ioo_neg_one_neg_two_thirds_pos {x₀ h : ℝ}
    (hx₀_gt : -1 < x₀) (hx₀_lt : x₀ < -2 / 3) (hh : 0 < h) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = (h : EReal) := by
  have hray : ∀ t : ℝ, 0 < t → h * t ≤ ex3Fun (x₀ + t * h) - ex3Fun x₀ := by
    simpa only [one_mul] using ex3Fun_ray_pos_ge (m := 1) hh
      (fun x hx0 hx1 ↦ by linarith)
      (fun x hx0 _ _ ↦ by
        rw [ex3Fun_Icc_neg_one_zero hx₀_gt.le (by linarith)]; linarith)
      (fun x _ _ hx3 ↦ by
        rw [ex3Fun_Icc_neg_one_zero hx₀_gt.le (by linarith)]; linarith)
      (fun x _ hx3 ↦ by
        rw [ex3Fun_Icc_neg_one_zero hx₀_gt.le (by linarith)]; linarith)
  refine radialEpideriv_eq_of_lipschitz_tendsto lipschitzWith_ex3Fun hray fun r hr ↦ ?_
  let c : ℝ := -3 * x₀ - 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have h1x₀ : 0 < 1 - x₀ := by linarith
  have hr_pos : 0 < r - h := sub_pos.mpr hr
  let t : ℝ := max ((1 - x₀) / h + 1) ((c + 1) / (r - h))
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hx_ge : 1 ≤ x₀ + t * h := by
    have ht1 : (1 - x₀) / h + 1 ≤ t := le_max_left _ _
    have hmul : 1 - x₀ + h ≤ t * h := by
      calc 1 - x₀ + h = ((1 - x₀) / h + 1) * h := by field_simp [hh.ne']
        _ ≤ t * h := mul_le_mul_of_nonneg_right ht1 hh.le
    linarith
  refine ⟨t, ht, ?_⟩
  rw [ex3Fun_ge_one hx_ge, ex3Fun_Icc_neg_one_zero hx₀_gt.le (by linarith)]
  have hc_lt : c / t < r - h := by
    have ht2 : (c + 1) / (r - h) ≤ t := le_max_right _ _
    have h1 : (c + 1) / t ≤ r - h := by
      rw [div_le_iff₀ ht]
      exact (div_le_iff₀ hr_pos).mp ht2 |>.trans_eq (by ring)
    have hsplit : (c + 1) / t = c / t + 1 / t := by ring
    linarith [show (0 : ℝ) < 1 / t by positivity]
  have heq : (x₀ + t * h + 2 - (4 * x₀ + 4)) / t = h + c / t := by
    dsimp only [c]; field_simp [ht.ne']; ring
  linarith

private lemma ex3Fun_branch_Ico_neg_two_thirds_zero_pos {x₀ h : ℝ}
    (hx₀_ge : -2 / 3 ≤ x₀) (hx₀_lt : x₀ < 0) (hh : 0 < h) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
      ((-(1 + 4 * x₀) * h / (1 - x₀) : ℝ) : EReal) := by
  let m : ℝ := -(1 + 4 * x₀) / (1 - x₀)
  have h1x₀ : 0 < 1 - x₀ := by linarith
  have heq_a : m * h = -(1 + 4 * x₀) * h / (1 - x₀) := by dsimp only [m]; ring
  rw [← heq_a]
  refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
    (ex3Fun_ray_pos_ge hh
      (fun x hx0 hx1 ↦ by linarith)
      (fun x hx0 _ _ ↦ by
        rw [ex3Fun_Icc_neg_one_zero (by linarith) hx₀_lt.le]
        have hm : m ≤ 4 := by dsimp only [m]; rw [div_le_iff₀ h1x₀]; linarith
        nlinarith)
      (fun x hx0 _ hx3 ↦ by
        rw [ex3Fun_Icc_neg_one_zero (by linarith) hx₀_lt.le]
        have hnum : -(1 + 4 * x₀) * (x - x₀) ≤ (-x - 4 * x₀) * (1 - x₀) := by
          have hfac : (-x - 4 * x₀) * (1 - x₀) - -(1 + 4 * x₀) * (x - x₀) =
              (1 - x) * (-5 * x₀) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x _ hx3 ↦ by
        rw [ex3Fun_Icc_neg_one_zero (by linarith) hx₀_lt.le]
        have hnum : -(1 + 4 * x₀) * (x - x₀) ≤ (x + 2 - (4 * x₀ + 4)) * (1 - x₀) := by
          have hfac : (x + 2 - (4 * x₀ + 4)) * (1 - x₀) - -(1 + 4 * x₀) * (x - x₀) =
              (x - 1) * (2 + 3 * x₀) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith))
    (t₀ := (1 - x₀) / h) (div_pos h1x₀ hh) ?_
  have hpt : x₀ + (1 - x₀) / h * h = 1 := by field_simp [hh.ne']; ring
  rw [hpt, ex3Fun_ge_one le_rfl, ex3Fun_Icc_neg_one_zero (by linarith) hx₀_lt.le]
  dsimp only [m]; field_simp [hh.ne', h1x₀.ne']; ring

private lemma ex3Fun_branch_Ioo_zero_one_neg {x₀ h : ℝ}
    (hx₀_gt : 0 < x₀) (hx₀_lt : x₀ < 1) (hh : h < 0) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
      (((4 - x₀) * h / (x₀ + 1) : ℝ) : EReal) := by
  let m : ℝ := (4 - x₀) / (x₀ + 1)
  have h1x₀ : 0 < x₀ + 1 := by linarith
  have heq_a : m * h = (4 - x₀) * h / (x₀ + 1) := by dsimp only [m]; ring
  rw [← heq_a]
  refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
    (ex3Fun_ray_neg_ge hh
      (fun x hx0 hx1 ↦ by
        rw [ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]
        have hnum : (4 - x₀) * (x - x₀) ≤ (-4 * x - 4 - (-x₀ + 4)) * (x₀ + 1) := by
          have hfac : (-4 * x - 4 - (-x₀ + 4)) * (x₀ + 1) - (4 - x₀) * (x - x₀) =
              (-x - 1) * (3 * x₀ + 8) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x hx0 hx1 _ ↦ by
        rw [ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]
        have hnum : (4 - x₀) * (x - x₀) ≤ (4 * x + 4 - (-x₀ + 4)) * (x₀ + 1) := by
          have hfac : (4 * x + 4 - (-x₀ + 4)) * (x₀ + 1) - (4 - x₀) * (x - x₀) =
              5 * x₀ * (x + 1) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x hx0 _ _ ↦ by
        rw [ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]
        have hm : 0 ≤ m := div_nonneg (by linarith) h1x₀.le
        nlinarith)
      (fun x hx0 _ ↦ by linarith))
    (t₀ := (-1 - x₀) / h) (div_pos_of_neg_of_neg (by linarith) hh) ?_
  have hpt : x₀ + (-1 - x₀) / h * h = -1 := by rw [div_mul_cancel₀ _ hh.ne]; ring
  rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]
  dsimp only [m]
  have hh_ne : h ≠ 0 := hh.ne
  field_simp; ring

private lemma ex3Fun_branch_gt_one_neg {x₀ h : ℝ} (hx₀_gt : 1 < x₀) (hh : h < 0) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
      (((2 + x₀) * h / (1 + x₀) : ℝ) : EReal) := by
  let m : ℝ := (2 + x₀) / (1 + x₀)
  have h1x₀ : 0 < 1 + x₀ := by linarith
  have heq_a : m * h = (2 + x₀) * h / (1 + x₀) := by dsimp only [m]; ring
  rw [← heq_a]
  refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
    (ex3Fun_ray_neg_ge hh
      (fun x hx0 hx1 ↦ by
        rw [ex3Fun_ge_one hx₀_gt.le]
        have hnum : (2 + x₀) * (x - x₀) ≤ (-4 * x - 4 - (x₀ + 2)) * (1 + x₀) := by
          have hfac : (-4 * x - 4 - (x₀ + 2)) * (1 + x₀) - (2 + x₀) * (x - x₀) =
              (-x - 1) * (5 * x₀ + 6) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x hx0 hx1 _ ↦ by
        rw [ex3Fun_ge_one hx₀_gt.le]
        have hnum : (2 + x₀) * (x - x₀) ≤ (4 * x + 4 - (x₀ + 2)) * (1 + x₀) := by
          have hfac : (4 * x + 4 - (x₀ + 2)) * (1 + x₀) - (2 + x₀) * (x - x₀) =
              (x + 1) * (2 + 3 * x₀) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x hx0 _ hx3 ↦ by
        rw [ex3Fun_ge_one hx₀_gt.le]
        have hnum : (2 + x₀) * (x - x₀) ≤ (-x + 4 - (x₀ + 2)) * (1 + x₀) := by
          have hfac : (-x + 4 - (x₀ + 2)) * (1 + x₀) - (2 + x₀) * (x - x₀) =
              (1 - x) * (3 + 2 * x₀) + (x₀ - 1) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1x₀]
        linarith)
      (fun x hx0 _ ↦ by
        rw [ex3Fun_ge_one hx₀_gt.le]
        have hm : 1 ≤ m := by dsimp only [m]; rw [le_div_iff₀ h1x₀]; linarith
        nlinarith))
    (t₀ := (-1 - x₀) / h) (div_pos_of_neg_of_neg (by linarith) hh) ?_
  have hpt : x₀ + (-1 - x₀) / h * h = -1 := by rw [div_mul_cancel₀ _ hh.ne]; ring
  rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_ge_one hx₀_gt.le]
  dsimp only [m]
  have hh_ne : h ≠ 0 := hh.ne
  field_simp; ring

/-- Complete 14-branch piecewise formula (together with `h = 0`) for
`radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h`. -/
theorem radialEpideriv_ex3Fun (x₀ h : ℝ) :
    (x₀ < -1 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal)) ∧
    (x₀ = -1 ∧ h ≤ 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal)) ∧
    (x₀ = -1 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (-1 < x₀ ∧ x₀ < -2 / 3 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (-2 / 3 ≤ x₀ ∧ x₀ < 0 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
        (((-(1 + 4 * x₀) * h / (1 - x₀) : ℝ) : EReal))) ∧
    (-1 < x₀ ∧ x₀ < 0 ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((4 * h : ℝ) : EReal)) ∧
    (x₀ = 0 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-h : ℝ) : EReal)) ∧
    (x₀ = 0 ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((4 * h : ℝ) : EReal)) ∧
    (0 < x₀ ∧ x₀ < 1 ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
        ((((4 - x₀) * h / (x₀ + 1) : ℝ) : EReal))) ∧
    (0 < x₀ ∧ x₀ < 1 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-h : ℝ) : EReal)) ∧
    (x₀ = 1 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (x₀ = 1 ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((3 * h / 2 : ℝ) : EReal)) ∧
    (1 < x₀ ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (1 < x₀ ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h =
        ((((2 + x₀) * h / (1 + x₀) : ℝ) : EReal))) ∧
    (h = 0 →
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = 0) := by
  refine ⟨ex3Fun_branch_lt_neg_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, hh⟩
    rcases eq_or_lt_of_le hh with rfl | hh
    · simpa using radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex3Fun (-1))
    · refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun (fun t ht ↦ ?_)
        zero_lt_one ?_
      · rw [ex3Fun_le_neg_one (by nlinarith), ex3Fun_le_neg_one le_rfl]; ring_nf; rfl
      · rw [one_mul, ex3Fun_le_neg_one (by linarith), ex3Fun_le_neg_one le_rfl]; ring
  · rintro ⟨rfl, hh⟩
    exact ex3Fun_branch_eq_neg_one_pos hh
  · rintro ⟨hx₀_gt, hx₀_lt, hh⟩
    exact ex3Fun_branch_Ioo_neg_one_neg_two_thirds_pos hx₀_gt hx₀_lt hh
  · rintro ⟨hx₀_ge, hx₀_lt, hh⟩
    exact ex3Fun_branch_Ico_neg_two_thirds_zero_pos hx₀_ge hx₀_lt hh
  · rintro ⟨hx₀_gt, hx₀_lt, hh⟩
    refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
      (ex3Fun_ray_neg_ge (m := 4) hh
        (fun x hx0 hx1 ↦ by
          rw [ex3Fun_Icc_neg_one_zero hx₀_gt.le hx₀_lt.le]; linarith)
        (fun x hx0 _ _ ↦ by
          rw [ex3Fun_Icc_neg_one_zero hx₀_gt.le hx₀_lt.le]; linarith)
        (fun x hx0 _ _ ↦ by linarith)
        (fun x hx0 _ ↦ by linarith))
      (t₀ := (-1 - x₀) / h) (div_pos_of_neg_of_neg (by linarith) hh) ?_
    have hpt : x₀ + (-1 - x₀) / h * h = -1 := by rw [div_mul_cancel₀ _ hh.ne]; ring
    rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_Icc_neg_one_zero hx₀_gt.le hx₀_lt.le]
    rw [mul_assoc, mul_div_cancel₀ _ hh.ne]; ring
  · rintro ⟨rfl, hh⟩
    have h1 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 h = ((-1 * h : ℝ) : EReal) :=
      radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
        (ex3Fun_ray_pos_ge (x₀ := 0) (m := -1) hh
          (fun x hx0 hx1 ↦ by linarith)
          (fun x hx0 _ _ ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num; linarith)
          (fun x hx0 _ _ ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num)
          (fun x _ hx3 ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num; linarith))
        (t₀ := 1 / h) (div_pos zero_lt_one hh) (by
          have hpt : 0 + 1 / h * h = 1 := by rw [zero_add, div_mul_cancel₀ _ hh.ne']
          rw [hpt, ex3Fun_ge_one le_rfl, ex3Fun_le_zero le_rfl]
          norm_num; field_simp)
    simpa only [neg_one_mul] using h1
  · rintro ⟨rfl, hh⟩
    refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
      (ex3Fun_ray_neg_ge (x₀ := 0) (m := 4) hh
        (fun x hx0 hx1 ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num; linarith)
        (fun x hx0 _ _ ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num)
        (fun x hx0 hx2 _ ↦ by rw [ex3Fun_le_zero le_rfl]; norm_num; linarith)
        (fun x hx0 _ ↦ by linarith))
      (t₀ := -1 / h) (div_pos_of_neg_of_neg (by norm_num) hh) (by
        have hpt : 0 + -1 / h * h = -1 := by rw [zero_add, div_mul_cancel₀ _ hh.ne]
        rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_le_zero le_rfl]
        norm_num; rw [mul_assoc, mul_div_cancel₀ _ hh.ne]; ring)
  · rintro ⟨hx₀_gt, hx₀_lt, hh⟩
    exact ex3Fun_branch_Ioo_zero_one_neg hx₀_gt hx₀_lt hh
  · rintro ⟨hx₀_gt, hx₀_lt, hh⟩
    have h1 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-1 * h : ℝ) : EReal) :=
      radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
        (ex3Fun_ray_pos_ge (x₀ := x₀) (m := -1) hh
          (fun x hx0 _ ↦ by linarith)
          (fun x hx0 _ _ ↦ by linarith)
          (fun x hx0 _ _ ↦ by
            rw [ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]; linarith)
          (fun x _ hx3 ↦ by
            rw [ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]; linarith))
        (t₀ := (1 - x₀) / h) (div_pos (by linarith) hh) (by
          have hpt : x₀ + (1 - x₀) / h * h = 1 := by rw [div_mul_cancel₀ _ hh.ne']; ring
          rw [hpt, ex3Fun_ge_one le_rfl, ex3Fun_Icc_zero_one hx₀_gt.le hx₀_lt.le]
          rw [mul_assoc, mul_div_cancel₀ _ hh.ne']; ring)
    simpa only [neg_one_mul] using h1
  · rintro ⟨rfl, hh⟩
    have h1 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 h = ((1 * h : ℝ) : EReal) :=
      radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
        (ex3Fun_ray_pos_ge (x₀ := 1) (m := 1) hh
          (fun x hx0 _ ↦ by linarith)
          (fun x hx0 _ _ ↦ by linarith)
          (fun x hx0 _ hx3 ↦ by rw [ex3Fun_ge_one le_rfl]; linarith)
          (fun x _ _ ↦ by rw [ex3Fun_ge_one le_rfl]; linarith))
        (t₀ := 1) zero_lt_one (by
          rw [one_mul, ex3Fun_ge_one (by linarith), ex3Fun_ge_one le_rfl]; ring)
    simpa only [one_mul] using h1
  · rintro ⟨rfl, hh⟩
    have heq_a : (3 / 2 : ℝ) * h = 3 * h / 2 := by ring
    rw [← heq_a]
    refine radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
      (ex3Fun_ray_neg_ge (x₀ := 1) (m := 3 / 2) hh
        (fun x hx0 hx1 ↦ by rw [ex3Fun_ge_one le_rfl]; linarith)
        (fun x hx0 hx1 _ ↦ by rw [ex3Fun_ge_one le_rfl]; linarith)
        (fun x hx0 _ _ ↦ by rw [ex3Fun_ge_one le_rfl]; linarith)
        (fun x hx0 hx3 ↦ by rw [ex3Fun_ge_one le_rfl]; linarith))
      (t₀ := -2 / h) (div_pos_of_neg_of_neg (by norm_num) hh) ?_
    have hpt : 1 + -2 / h * h = -1 := by rw [div_mul_cancel₀ _ hh.ne]; ring
    rw [hpt, ex3Fun_le_neg_one le_rfl, ex3Fun_ge_one le_rfl]
    rw [mul_assoc, mul_div_cancel₀ _ hh.ne]; ring
  · rintro ⟨hx₀_gt, hh⟩
    have h1 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((1 * h : ℝ) : EReal) :=
      radialEpideriv_eq_of_lipschitz_attained lipschitzWith_ex3Fun
        (ex3Fun_ray_pos_ge (x₀ := x₀) (m := 1) hh
          (fun x hx0 _ ↦ by linarith)
          (fun x hx0 _ _ ↦ by linarith)
          (fun x hx0 _ hx3 ↦ by linarith)
          (fun x _ _ ↦ by rw [ex3Fun_ge_one hx₀_gt.le]; linarith))
        (t₀ := 1) zero_lt_one (by
          rw [one_mul, ex3Fun_ge_one (by linarith), ex3Fun_ge_one hx₀_gt.le]; ring)
    simpa only [one_mul] using h1
  · rintro ⟨hx₀_gt, hh⟩
    exact ex3Fun_branch_gt_one_neg hx₀_gt hh
  · rintro rfl
    exact radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex3Fun x₀)

end Papers.arxiv_2209_02118

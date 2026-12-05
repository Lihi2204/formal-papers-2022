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
# Piecewise Examples 1 and 2 of Radial Epiderivatives (`arXiv:2209.02118v1`, Section 3)

Formalization of Example 1 and Example 2 in Section 3 of Gulcin Dinc Yalcin and Refail
Kasimbeyli, *On radially
epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`),
contrasting a discontinuous lower semicontinuous piecewise-linear function (`ex1Fun`) that is
lower Lipschitz and radially epidifferentiable everywhere with its upper-semicontinuous jump
variant (`ex2Fun`) that fails lower semicontinuity, lower Lipschitzness, and radial
epidifferentiability at `x₀ = 1`. All declarations are proved under standard Lean axioms.

## Main declarations

- **Example 1**: `ex1Fun`, `ex1Fun_def`, `ex1Fun_apply`, `ex1Fun_lt_one`, `ex1Fun_ge_one`,
  `isLowerLipschitzAt_ex1Fun`, `isRadiallyEpidifferentiableAt_ex1Fun`,
  `not_continuousAt_ex1Fun_one`, `not_locallyLipschitz_ex1Fun_one`, `lowerSemicontinuous_ex1Fun`,
  `radialEpideriv_ex1Fun`.
- **Example 2**: `ex2Fun`, `ex2Fun_def`, `ex2Fun_apply`, `ex2Fun_le_one`, `ex2Fun_gt_one`,
  `radialEpideriv_ex2Fun_ne_one`, `isRadiallyEpidifferentiableAt_ex2Fun_of_ne_one`,
  `radialEpideriv_ex2Fun_one_neg`, `radialEpideriv_ex2Fun_one_pos`,
  `radialEpideriv_ex2Fun_one_zero`, `not_isRadiallyEpidifferentiableAt_ex2Fun_one`,
  `not_isLowerLipschitzAt_ex2Fun_one`, `not_lowerSemicontinuousAt_ex2Fun_one`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 3, ):

- Example : `ex1Fun`, `ex1Fun_def`, `ex1Fun_apply`, `ex1Fun_lt_one`,
  `ex1Fun_ge_one`, `isLowerLipschitzAt_ex1Fun`, `isRadiallyEpidifferentiableAt_ex1Fun`,
  `not_continuousAt_ex1Fun_one`, `not_locallyLipschitz_ex1Fun_one`, `lowerSemicontinuous_ex1Fun`,
  `radialEpideriv_ex1Fun`.
- Example : `ex2Fun`, `ex2Fun_def`, `ex2Fun_apply`,
  `ex2Fun_le_one`, `ex2Fun_gt_one`, `radialEpideriv_ex2Fun_ne_one`,
  `isRadiallyEpidifferentiableAt_ex2Fun_of_ne_one`, `radialEpideriv_ex2Fun_one_neg`,
  `radialEpideriv_ex2Fun_one_pos`, `radialEpideriv_ex2Fun_one_zero`,
  `not_isRadiallyEpidifferentiableAt_ex2Fun_one`, `not_isLowerLipschitzAt_ex2Fun_one`,
  `not_lowerSemicontinuousAt_ex2Fun_one`.

## Formalization Notes

In Example  at `x₀ = 1` and `h = 0`, the displayed formula states
`f₂ʳ(1; h) = -h` for `h ≤ 0`, which evaluates to `0` at `h = 0`. Because
`f₂(1 + 1/(n+1)) = 1 + 1/(n+1) → 1 < 2 = f₂(1)`, the closed radial cone to `epigraph f₂` at
`(1, 2)` contains `(0, y)` for every `y : ℝ`, so `radialEpideriv` at `x₀ = 1`, `h = 0` equals
`⊥` rather than `0` (`radialEpideriv_ex2Fun_one_zero`), while the `-h` formula holds for `h < 0`
(`radialEpideriv_ex2Fun_one_neg`).
-/

public section

open Filter Set
open scoped Topology NNReal
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private One-Dimensional Cone and Ray Helpers -/

private lemma lower_bound_real_of_cone {f : ℝ → ℝ} {x₀ h m : ℝ} (hh : 0 < h ∨ h < 0)
    (hray : ∀ x : ℝ, (0 < h → x₀ < x → m * (x - x₀) ≤ f x - f x₀) ∧
      (h < 0 → x < x₀ → m * (x - x₀) ≤ f x - f x₀)) :
    ((m * h : ℝ) : EReal) ≤ radialEpideriv (fun z ↦ (f z : EReal)) x₀ h := by
  rw [radialEpideriv_coe]
  refine le_sInf ?_
  rintro z ⟨y, rfl, hy⟩
  rw [EReal.coe_le_coe_iff]
  rw [mem_closedRadialCone_iff_exists_seq] at hy
  rcases hy with ⟨l, p, hl, hp, hlim⟩
  have hp1 : Tendsto (fun n ↦ l n * ((p n).1 - x₀)) atTop (𝓝 h) :=
    ((continuous_fst.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl
  have hp2 : Tendsto (fun n ↦ l n * ((p n).2 - f x₀)) atTop (𝓝 y) :=
    ((continuous_snd.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl
  have hprod : Tendsto (fun n ↦ m * (l n * ((p n).1 - x₀))) atTop (𝓝 (m * h)) :=
    tendsto_const_nhds.mul hp1
  refine le_of_tendsto_of_tendsto hprod hp2 ?_
  rcases hh with hh_pos | hh_neg
  · filter_upwards [hp1.eventually (Ioi_mem_nhds hh_pos)] with n hn
    have hxn : x₀ < (p n).1 := by
      have hpos : 0 < (p n).1 - x₀ := (mul_pos_iff_of_pos_left (hl n)).mp hn
      linarith
    have hfn : f (p n).1 ≤ (p n).2 := EReal.coe_le_coe_iff.mp (hp n)
    have hineq : m * ((p n).1 - x₀) ≤ (p n).2 - f x₀ :=
      ((hray (p n).1).1 hh_pos hxn).trans (sub_le_sub_right hfn _)
    nlinarith [hl n]
  · filter_upwards [hp1.eventually (Iio_mem_nhds hh_neg)] with n hn
    have hxn : (p n).1 < x₀ := by
      have hneg : (p n).1 - x₀ < 0 := by nlinarith [hl n]
      linarith
    have hfn : f (p n).1 ≤ (p n).2 := EReal.coe_le_coe_iff.mp (hp n)
    have hineq : m * ((p n).1 - x₀) ≤ (p n).2 - f x₀ :=
      ((hray (p n).1).2 hh_neg hxn).trans (sub_le_sub_right hfn _)
    nlinarith [hl n]

private lemma lower_bound_real_global {f : ℝ → ℝ} {x₀ h m : ℝ}
    (hle : ∀ x : ℝ, m * (x - x₀) ≤ f x - f x₀) :
    ((m * h : ℝ) : EReal) ≤ radialEpideriv (fun z ↦ (f z : EReal)) x₀ h := by
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | m * p.1 ≤ p.2}
  have hC : IsClosed C := isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  have hcone : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : ℝ × ℝ⦄, v ∈ C → c • v ∈ C := fun c hc v hv ↦ by
    have hv' : m * v.1 ≤ v.2 := hv
    change m * (c * v.1) ≤ c * v.2
    nlinarith
  have hsub : closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀) ⊆ C := by
    refine closedRadialCone_subset_of_sub_mem hC hcone fun p hp ↦ ?_
    have hp' : f p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
    change m * (p.1 - x₀) ≤ p.2 - f x₀
    exact (hle p.1).trans (sub_le_sub_right hp' _)
  rw [radialEpideriv_coe]
  exact le_sInf fun z ⟨y, hy_eq, hy⟩ ↦ hy_eq ▸ EReal.coe_le_coe (hsub hy)

private lemma radialEpideriv_le_of_attained {f : ℝ → ℝ} {x₀ h a t₀ : ℝ}
    (ht₀ : 0 < t₀) (hat : f (x₀ + t₀ * h) - f x₀ = a * t₀) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤ (a : EReal) := by
  rw [radialEpideriv_le_iff (f := fun z ↦ (f z : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe]
  have hmem : (x₀ + t₀ * h, f (x₀ + t₀ * h)) ∈ epigraph (fun z ↦ (f z : EReal)) := by
    simp [mem_epigraph_iff]
  have hsub : (t₀ * h, a * t₀) ∈
      closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀) := by
    simpa [add_sub_cancel_left, hat] using sub_mem_closedRadialCone hmem (x₀, f x₀)
  have hscaled := smul_mem_closedRadialCone hsub (inv_pos.mpr ht₀).le
  convert hscaled using 1
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [ht₀.ne']

private lemma radialEpideriv_le_of_seq {f : ℝ → ℝ} {x₀ h a : ℝ}
    {l x : ℕ → ℝ} (hl : ∀ n, 0 < l n)
    (hx : Tendsto (fun n ↦ l n * (x n - x₀)) atTop (𝓝 h))
    (hy : Tendsto (fun n ↦ l n * (f (x n) - f x₀)) atTop (𝓝 a)) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤ (a : EReal) := by
  rw [radialEpideriv_le_iff (f := fun z ↦ (f z : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe,
    mem_closedRadialCone_iff_exists_seq]
  refine ⟨l, fun n ↦ (x n, f (x n)), hl, fun n ↦ by simp [mem_epigraph_iff], ?_⟩
  exact (hx.prodMk_nhds hy).congr fun n ↦ by ext <;> simp [smul_eq_mul]

private lemma radialEpideriv_eq_of_ray_ineq_pos_neg {f : ℝ → ℝ} {x₀ h m : ℝ}
    (hh : 0 < h ∨ h < 0)
    (hray : ∀ x : ℝ, (0 < h → x₀ < x → m * (x - x₀) ≤ f x - f x₀) ∧
      (h < 0 → x < x₀ → m * (x - x₀) ≤ f x - f x₀))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hat : f (x₀ + t₀ * h) - f x₀ = m * (t₀ * h)) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h = ((m * h : ℝ) : EReal) :=
  le_antisymm (radialEpideriv_le_of_attained ht₀ (hat.trans (by ring)))
    (lower_bound_real_of_cone hh hray)

/-! ### Piecewise Jump-Down Example (`ex1Fun`) -/

section Example1

/-- Piecewise function `ex1Fun x = if x < 1 then -x + 3 else x` on `ℝ`. -/
noncomputable def ex1Fun (x : ℝ) : ℝ :=
  if x < 1 then -x + 3 else x

/-- Unapplied definitional equation for `ex1Fun`. -/
theorem ex1Fun_def : ex1Fun = fun x ↦ if x < 1 then -x + 3 else x := by rfl

/-- Pointwise evaluation formula for `ex1Fun`. -/
theorem ex1Fun_apply (x : ℝ) : ex1Fun x = if x < 1 then -x + 3 else x := by rfl

/-- Evaluation of `ex1Fun` on `x < 1`. -/
@[simp, grind =]
theorem ex1Fun_lt_one {x : ℝ} (hx : x < 1) : ex1Fun x = -x + 3 := by
  simp [ex1Fun_apply, hx]

/-- Evaluation of `ex1Fun` on `1 ≤ x`. -/
@[simp, grind =]
theorem ex1Fun_ge_one {x : ℝ} (hx : 1 ≤ x) : ex1Fun x = x := by
  simp [ex1Fun_apply, not_lt.mpr hx]

/-- `ex1Fun` is lower Lipschitz at every point `x₀ : ℝ`. -/
theorem isLowerLipschitzAt_ex1Fun (x₀ : ℝ) :
    IsLowerLipschitzAt (fun z ↦ (ex1Fun z : EReal)) x₀ := by
  rw [isLowerLipschitzAt_coe_iff_sub]
  rcases lt_trichotomy x₀ 1 with hx₀ | rfl | hx₀
  · refine ⟨max 1 ((2 - x₀) / (1 - x₀)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
    have h1_le : (1 : ℝ) ≤ max 1 ((2 - x₀) / (1 - x₀)) := le_max_left _ _
    have h2_le : (2 - x₀) / (1 - x₀) ≤ max 1 ((2 - x₀) / (1 - x₀)) := le_max_right _ _
    rw [ex1Fun_lt_one hx₀, Real.norm_eq_abs]
    by_cases hx : x < 1
    · rw [ex1Fun_lt_one hx]
      have hsub : -|x - x₀| ≤ -(x - x₀) := by linarith [le_abs_self (x - x₀)]
      nlinarith [abs_nonneg (x - x₀)]
    · have hx1 : 1 ≤ x := not_lt.mp hx
      rw [ex1Fun_ge_one hx1]
      have hpos : 0 < 1 - x₀ := sub_pos.mpr hx₀
      have habs : 1 - x₀ ≤ |x - x₀| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hmul : (2 - x₀) / (1 - x₀) * (1 - x₀) ≤ max 1 ((2 - x₀) / (1 - x₀)) * |x - x₀| :=
        mul_le_mul h2_le habs hpos.le (by linarith)
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [ex1Fun_ge_one le_rfl, Real.norm_eq_abs]
    by_cases hx : x < 1
    · rw [ex1Fun_lt_one hx]
      linarith [neg_abs_le (x - 1)]
    · rw [ex1Fun_ge_one (not_lt.mp hx)]
      linarith [neg_abs_le (x - 1)]
  · have hpos : 0 < x₀ - 1 := sub_pos.mpr hx₀
    refine ⟨1 + |x₀ - 2| / (x₀ - 1), by positivity, fun x ↦ ?_⟩
    rw [ex1Fun_ge_one hx₀.le, Real.norm_eq_abs]
    by_cases hx : x < 1
    · rw [ex1Fun_lt_one hx]
      have habs : x₀ - 1 ≤ |x - x₀| := by
        rw [abs_of_neg (by linarith)]
        linarith
      have hrate : (x₀ - 2) / (x₀ - 1) ≤ 1 + |x₀ - 2| / (x₀ - 1) := by
        have h1 : x₀ - 2 ≤ |x₀ - 2| := le_abs_self _
        have h2 : (x₀ - 2) / (x₀ - 1) ≤ |x₀ - 2| / (x₀ - 1) :=
          div_le_div_of_nonneg_right h1 hpos.le
        linarith
      have hmul : (x₀ - 2) / (x₀ - 1) * (x₀ - 1) ≤ (1 + |x₀ - 2| / (x₀ - 1)) * |x - x₀| :=
        mul_le_mul hrate habs hpos.le (by positivity)
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
    · rw [ex1Fun_ge_one (not_lt.mp hx)]
      have h1 : (1 : ℝ) ≤ 1 + |x₀ - 2| / (x₀ - 1) := le_add_of_nonneg_right (by positivity)
      nlinarith [neg_abs_le (x - x₀), abs_nonneg (x - x₀)]

/-- `ex1Fun` is radially epidifferentiable at every point `x₀ : ℝ`. -/
theorem isRadiallyEpidifferentiableAt_ex1Fun (x₀ : ℝ) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex1Fun z : EReal)) x₀ :=
  isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt (isLowerLipschitzAt_ex1Fun x₀)

/-- `ex1Fun` is not continuous at `1` (its left limit is `2 ≠ 1 = ex1Fun 1`). -/
theorem not_continuousAt_ex1Fun_one : ¬ ContinuousAt ex1Fun 1 := by
  intro hcont
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcomp : Tendsto (fun n ↦ ex1Fun (s n)) atTop (𝓝 (ex1Fun 1)) :=
    hcont.tendsto.comp hs_lim
  have hval : Tendsto (fun n ↦ ex1Fun (s n)) atTop (𝓝 2) := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine h2.congr fun n ↦ ?_
    have hs_lt : s n < 1 := by
      dsimp only [s]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [ex1Fun_lt_one hs_lt]
    dsimp only [s]; ring
  have heq : ex1Fun 1 = 2 := tendsto_nhds_unique hcomp hval
  rw [ex1Fun_ge_one le_rfl] at heq
  norm_num at heq

/-- `ex1Fun` does not satisfy a Lipschitz condition on any neighborhood of `1`. -/
theorem not_locallyLipschitz_ex1Fun_one :
    ¬ ∃ (K : ℝ≥0) (s : Set ℝ), s ∈ 𝓝 (1 : ℝ) ∧ LipschitzOnWith K ex1Fun s := by
  rintro ⟨K, s, hs, hlip⟩
  exact not_continuousAt_ex1Fun_one (hlip.continuousOn.continuousAt hs)

/-- `ex1Fun` is lower semicontinuous everywhere on `ℝ`. -/
theorem lowerSemicontinuous_ex1Fun : LowerSemicontinuous ex1Fun :=
  fun x₀ ↦ lowerSemicontinuousAt_of_radiallyEpidiff (isRadiallyEpidifferentiableAt_ex1Fun x₀)

/-- Complete piecewise formula for `radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h`. -/
theorem radialEpideriv_ex1Fun (x₀ h : ℝ) :
    (x₀ ≤ 1 ∧ h < 0 →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h = ((-h : ℝ) : EReal)) ∧
    (x₀ < 1 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h =
        ((((x₀ - 2) * h / (1 - x₀) : ℝ) : EReal))) ∧
    (x₀ = 1 ∧ 0 < h →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (1 < x₀ →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h = (h : EReal)) ∧
    (h = 0 →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hx₀, hh⟩
    refine le_antisymm ?_ ?_
    · let l : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      let x : ℕ → ℝ := fun n ↦ x₀ + ((n : ℝ) + 1) * h
      refine radialEpideriv_le_of_seq (l := l) (x := x) (fun n ↦ by positivity) ?_ ?_
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [l, x]; field_simp [hn]; ring
      · have h0 : Tendsto (fun n : ℕ ↦ -h + (3 - x₀ - ex1Fun x₀) * (1 / ((n : ℝ) + 1)))
            atTop (𝓝 (-h)) := by
          simpa only [mul_zero, add_zero] using
            tendsto_const_nhds.add
              (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        refine h0.congr fun n ↦ ?_
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hx_lt : x n < 1 := by dsimp only [x]; nlinarith
        rw [ex1Fun_lt_one hx_lt]
        dsimp only [l, x]; field_simp [hn]; ring
    · have hlow := lower_bound_real_of_cone (f := ex1Fun) (x₀ := x₀) (h := h) (m := -1)
        (Or.inr hh) fun x ↦ ⟨fun hh_pos _ ↦ by linarith, fun _ hxx₀ ↦ by
          have hx1 : x < 1 := hxx₀.trans_le hx₀
          rw [ex1Fun_lt_one hx1]
          rcases lt_or_eq_of_le hx₀ with hx_lt | rfl
          · rw [ex1Fun_lt_one hx_lt]; linarith
          · rw [ex1Fun_ge_one le_rfl]; linarith⟩
      simpa only [neg_one_mul] using hlow
  · rintro ⟨hx₀, hh⟩
    let m : ℝ := (x₀ - 2) / (1 - x₀)
    have h1x₀ : 1 - x₀ ≠ 0 := (sub_pos.mpr hx₀).ne'
    have heq_m : m * h = (x₀ - 2) * h / (1 - x₀) := by dsimp only [m]; ring
    rw [← heq_m]
    refine radialEpideriv_eq_of_ray_ineq_pos_neg (Or.inl hh) (fun x ↦ ⟨fun _ hxx₀ ↦ ?_,
      fun hh_neg _ ↦ by linarith⟩) (t₀ := (1 - x₀) / h) (div_pos (sub_pos.mpr hx₀) hh) ?_
    · rw [ex1Fun_lt_one hx₀]
      by_cases hx : x < 1
      · rw [ex1Fun_lt_one hx]
        have hm_lt : m < -1 := by
          dsimp only [m]
          rw [div_lt_iff₀ (sub_pos.mpr hx₀)]
          linarith
        nlinarith
      · rw [ex1Fun_ge_one (not_lt.mp hx)]
        have hx1 : 1 ≤ x := not_lt.mp hx
        have hnum : (x₀ - 2) * (x - x₀) ≤ (x + x₀ - 3) * (1 - x₀) := by
          have hfac : (x + x₀ - 3) * (1 - x₀) - (x₀ - 2) * (x - x₀) =
              (x - 1) * (3 - 2 * x₀) := by ring
          nlinarith
        dsimp only [m]
        rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hx₀)]
        linarith
    · have hpt : x₀ + (1 - x₀) / h * h = 1 := by field_simp [hh.ne']; ring
      rw [hpt, ex1Fun_ge_one le_rfl, ex1Fun_lt_one hx₀]
      dsimp only [m]; field_simp [hh.ne', h1x₀]; ring
  · rintro ⟨rfl, hh⟩
    have h1 := radialEpideriv_eq_of_ray_ineq_pos_neg (f := ex1Fun) (x₀ := 1) (h := h) (m := 1)
      (Or.inl hh) (fun x ↦ ⟨fun _ hx1 ↦ by
        rw [ex1Fun_ge_one hx1.le, ex1Fun_ge_one le_rfl]; ring_nf; rfl,
        fun hh_neg _ ↦ by linarith⟩) (t₀ := 1) zero_lt_one (by
          rw [one_mul, ex1Fun_ge_one (by linarith), ex1Fun_ge_one le_rfl]; ring)
    simpa only [one_mul] using h1
  · intro hx₀
    have hlow : (h : EReal) ≤ radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h := by
      have hge : ∀ x : ℝ, 1 * (x - x₀) ≤ ex1Fun x - ex1Fun x₀ := fun x ↦ by
        rw [ex1Fun_ge_one hx₀.le]
        by_cases hx : x < 1
        · rw [ex1Fun_lt_one hx]; linarith
        · rw [ex1Fun_ge_one (not_lt.mp hx)]; linarith
      simpa only [one_mul] using lower_bound_real_global hge
    refine le_antisymm ?_ hlow
    rcases le_or_gt 0 h with hh | hh
    · refine radialEpideriv_le_of_attained (t₀ := 1) zero_lt_one ?_
      rw [one_mul, ex1Fun_ge_one (by linarith), ex1Fun_ge_one hx₀.le]
      ring
    · let t₀ : ℝ := (x₀ - 1) / (-2 * h)
      have ht₀ : 0 < t₀ := div_pos (sub_pos.mpr hx₀) (by linarith)
      refine radialEpideriv_le_of_attained ht₀ ?_
      have hx_ge : 1 ≤ x₀ + t₀ * h := by
        have hth : t₀ * h = -(x₀ - 1) / 2 := by
          dsimp only [t₀]
          calc (x₀ - 1) / (-2 * h) * h = (-(x₀ - 1) / 2) * (h / h) := by ring
            _ = -(x₀ - 1) / 2 := by rw [div_self hh.ne, mul_one]
        linarith
      rw [ex1Fun_ge_one hx_ge, ex1Fun_ge_one hx₀.le]
      ring
  · rintro rfl
    exact radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex1Fun x₀)

end Example1

/-! ### Non-Lower-Semicontinuous Jump Example (`ex2Fun`) -/

section Example2

/-- Piecewise function `ex2Fun x = if x ≤ 1 then -x + 3 else x` on `ℝ`. -/
noncomputable def ex2Fun (x : ℝ) : ℝ :=
  if x ≤ 1 then -x + 3 else x

/-- Unapplied definitional equation for `ex2Fun`. -/
theorem ex2Fun_def : ex2Fun = fun x ↦ if x ≤ 1 then -x + 3 else x := by rfl

/-- Pointwise evaluation formula for `ex2Fun`. -/
theorem ex2Fun_apply (x : ℝ) : ex2Fun x = if x ≤ 1 then -x + 3 else x := by rfl

/-- Evaluation of `ex2Fun` on `x ≤ 1`. -/
@[simp, grind =]
theorem ex2Fun_le_one {x : ℝ} (hx : x ≤ 1) : ex2Fun x = -x + 3 := by
  simp [ex2Fun_apply, hx]

/-- Evaluation of `ex2Fun` on `1 < x`. -/
@[simp, grind =]
theorem ex2Fun_gt_one {x : ℝ} (hx : 1 < x) : ex2Fun x = x := by
  simp [ex2Fun_apply, not_le.mpr hx]

private lemma closure_epigraph_ex2Fun_eq :
    closure (epigraph (fun z ↦ (ex2Fun z : EReal))) =
      epigraph (fun z ↦ (ex1Fun z : EReal)) := by
  have hepi1 : epigraph (fun z ↦ (ex1Fun z : EReal)) =
      {p : ℝ × ℝ | p.1 ≤ 1 ∧ -p.1 + 3 ≤ p.2} ∪
        {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ p.2} := by
    ext ⟨x, y⟩
    simp only [mem_epigraph_iff, EReal.coe_le_coe_iff, mem_union, mem_ofPred_eq]
    rcases lt_trichotomy x 1 with hx | rfl | hx
    · rw [ex1Fun_lt_one hx]
      constructor
      · intro h; exact Or.inl ⟨hx.le, h⟩
      · rintro (⟨_, h⟩ | ⟨h1, _⟩)
        · exact h
        · linarith
    · rw [ex1Fun_ge_one le_rfl]
      constructor
      · intro h; exact Or.inr ⟨le_rfl, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    · rw [ex1Fun_ge_one hx.le]
      constructor
      · intro h; exact Or.inr ⟨hx.le, h⟩
      · rintro (⟨h1, _⟩ | ⟨_, h⟩)
        · linarith
        · exact h
  have hclosed1 : IsClosed (epigraph (fun z ↦ (ex1Fun z : EReal))) := by
    rw [hepi1]
    exact ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (continuous_fst.neg.add continuous_const) continuous_snd)).union
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_snd))
  have hsub1 : epigraph (fun z ↦ (ex2Fun z : EReal)) ⊆
      epigraph (fun z ↦ (ex1Fun z : EReal)) := by
    rintro ⟨x, y⟩ hmem
    rw [mem_epigraph_iff, EReal.coe_le_coe_iff] at hmem ⊢
    rcases lt_trichotomy x 1 with hx | rfl | hx
    · rw [ex2Fun_le_one hx.le] at hmem; rw [ex1Fun_lt_one hx]; exact hmem
    · rw [ex2Fun_le_one le_rfl] at hmem; rw [ex1Fun_ge_one le_rfl]; linarith
    · rw [ex2Fun_gt_one hx] at hmem; rw [ex1Fun_ge_one hx.le]; exact hmem
  refine Subset.antisymm (closure_minimal hsub1 hclosed1) ?_
  rintro ⟨x, y⟩ hmem
  rw [mem_epigraph_iff, EReal.coe_le_coe_iff] at hmem
  rcases eq_or_ne x 1 with rfl | hx_ne
  · rw [ex1Fun_ge_one le_rfl] at hmem
    let s : ℕ → ℝ × ℝ := fun n ↦
      (1 + 1 / ((n : ℝ) + 1), max y (1 + 1 / ((n : ℝ) + 1)))
    have hs_mem : ∀ n : ℕ, s n ∈ epigraph (fun z ↦ (ex2Fun z : EReal)) := fun n ↦ by
      rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
      have hgt : 1 < (s n).1 := by
        dsimp only [s]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [ex2Fun_gt_one hgt]
      exact le_max_right _ _
    have hs_lim : Tendsto s atTop (𝓝 (1, y)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Tendsto (fun n : ℕ ↦ max y (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 y) := by
        simpa only [max_eq_left hmem] using (tendsto_const_nhds (x := y)).max h1
      exact h1.prodMk_nhds h2
    exact mem_closure_of_tendsto hs_lim (Filter.Eventually.of_forall hs_mem)
  · refine subset_closure ?_
    rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
    rcases lt_or_gt_of_ne hx_ne with hx | hx
    · rwa [ex2Fun_le_one hx.le, ← ex1Fun_lt_one hx]
    · rwa [ex2Fun_gt_one hx, ← ex1Fun_ge_one hx.le]

/-- At every point `x₀ ≠ 1`, `ex2Fun` has the same radial epiderivative as `ex1Fun`. -/
theorem radialEpideriv_ex2Fun_ne_one {x₀ : ℝ} (hx₀ : x₀ ≠ 1) (h : ℝ) :
    radialEpideriv (fun z ↦ (ex2Fun z : EReal)) x₀ h =
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) x₀ h := by
  have heq : ex2Fun x₀ = ex1Fun x₀ := by
    rcases lt_or_gt_of_ne hx₀ with hx | hx
    · rw [ex2Fun_le_one hx.le, ex1Fun_lt_one hx]
    · rw [ex2Fun_gt_one hx, ex1Fun_ge_one hx.le]
  rw [radialEpideriv_coe, radialEpideriv_coe, heq,
    ← closedRadialCone_closure (epigraph (fun z ↦ (ex2Fun z : EReal))) (x₀, ex1Fun x₀),
    closure_epigraph_ex2Fun_eq]

/-- At every point `x₀ ≠ 1`, `ex2Fun` is radially epidifferentiable. -/
theorem isRadiallyEpidifferentiableAt_ex2Fun_of_ne_one {x₀ : ℝ} (hx₀ : x₀ ≠ 1) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex2Fun z : EReal)) x₀ := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
  rw [radialEpideriv_ex2Fun_ne_one hx₀ h]
  exact ⟨(isRadiallyEpidifferentiableAt_ex1Fun x₀).radialEpideriv_ne_bot h,
    (isRadiallyEpidifferentiableAt_ex1Fun x₀).radialEpideriv_ne_top h⟩

/-- At `x₀ = 1` and `h < 0`, the radial epiderivative of `ex2Fun` equals `-h`. -/
theorem radialEpideriv_ex2Fun_one_neg {h : ℝ} (hh : h < 0) :
    radialEpideriv (fun z ↦ (ex2Fun z : EReal)) 1 h = ((-h : ℝ) : EReal) := by
  have h1 := radialEpideriv_eq_of_ray_ineq_pos_neg (f := ex2Fun) (x₀ := 1) (h := h) (m := -1)
    (Or.inr hh) (fun x ↦ ⟨fun hh_pos _ ↦ by linarith, fun _ hx1 ↦ by
      rw [ex2Fun_le_one hx1.le, ex2Fun_le_one le_rfl]; linarith⟩)
    (t₀ := 1) zero_lt_one (by
      rw [one_mul, ex2Fun_le_one (by linarith), ex2Fun_le_one le_rfl]; ring)
  simpa only [neg_one_mul] using h1

/-- At `x₀ = 1` and `0 < h`, the radial epiderivative of `ex2Fun` equals `⊥`. -/
theorem radialEpideriv_ex2Fun_one_pos {h : ℝ} (hh : 0 < h) :
    radialEpideriv (fun z ↦ (ex2Fun z : EReal)) 1 h = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).mpr fun r ↦ ?_
  let y : ℝ := r - 1
  have hmem : (h, y) ∈ closedRadialCone (epigraph (fun z ↦ (ex2Fun z : EReal))) (1, ex2Fun 1) := by
    let l : ℝ := max 1 (h - y)
    have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hly : h - y ≤ l := le_max_right _ _
    have hx_gt : 1 < 1 + h / l := lt_add_of_pos_right 1 (div_pos hh hl)
    have hp_mem : (1 + h / l, 2 + y / l) ∈ epigraph (fun z ↦ (ex2Fun z : EReal)) := by
      rw [mem_epigraph_iff, EReal.coe_le_coe_iff, ex2Fun_gt_one hx_gt]
      have hdiv : (h - y) / l ≤ 1 := (div_le_one hl).mpr hly
      have hsub_div : h / l - y / l = (h - y) / l := by ring
      linarith
    refine subset_closure ⟨l, (1 + h / l, 2 + y / l), hl.le, hp_mem, ?_⟩
    rw [ex2Fun_le_one le_rfl]
    ext
    · change h = l * (1 + h / l - 1)
      field_simp [hl.ne']; ring
    · change y = l * (2 + y / l - (-1 + 3))
      field_simp [hl.ne']; ring
  have hle := (radialEpideriv_le_iff (f := fun z ↦ (ex2Fun z : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr (by simpa only [EReal.toReal_coe] using hmem)
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [y]; linarith))

/-- At `x₀ = 1` and `h = 0`, the radial epiderivative of `ex2Fun` equals `⊥` and is not `0`,
witnessing the failure of the `-h` branch at `h = 0`. -/
theorem radialEpideriv_ex2Fun_one_zero :
    radialEpideriv (fun z ↦ (ex2Fun z : EReal)) 1 0 = ⊥ ∧
      radialEpideriv (fun z ↦ (ex2Fun z : EReal)) 1 0 ≠ (0 : EReal) := by
  have hbot : radialEpideriv (fun z ↦ (ex2Fun z : EReal)) 1 0 = ⊥ := by
    refine (EReal.eq_bot_iff_forall_lt _).mpr fun r ↦ ?_
    let y : ℝ := r - 1
    have hmem :
        (0, y) ∈ closedRadialCone (epigraph (fun z ↦ (ex2Fun z : EReal))) (1, ex2Fun 1) := by
      rw [mem_closedRadialCone_iff_exists_seq]
      let l : ℝ := max 1 (1 - y)
      have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1y_le_l : 1 - y ≤ l := le_max_right _ _
      let x : ℕ → ℝ := fun n ↦ 1 + 1 / (l * ((n : ℝ) + 1))
      refine ⟨fun _ ↦ l, fun n ↦ (x n, 2 + y / l), fun _ ↦ hl, fun n ↦ ?_, ?_⟩
      · rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
        have hx_gt : 1 < x n := by
          dsimp only [x]
          linarith [show (0 : ℝ) < 1 / (l * ((n : ℝ) + 1)) by positivity]
        rw [ex2Fun_gt_one hx_gt]
        have hinv_le : 1 / (l * ((n : ℝ) + 1)) ≤ 1 / l := by
          refine one_div_le_one_div_of_le hl ?_
          exact le_mul_of_one_le_right hl.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
        have hstep : 1 / l ≤ 1 + y / l := by
          rw [← sub_nonneg]
          have heq : 1 + y / l - 1 / l = (l + y - 1) / l := by field_simp [hl.ne']
          rw [heq]
          exact div_nonneg (by linarith) hl.le
        dsimp only [x]; linarith
      · have h1 : Tendsto (fun n : ℕ ↦ l * (x n - 1)) atTop (𝓝 (0 : ℝ)) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ ?_
          dsimp only [x]; field_simp [hl.ne']; ring
        have h2 : Tendsto (fun _ : ℕ ↦ l * (2 + y / l - ex2Fun 1)) atTop (𝓝 y) := by
          rw [ex2Fun_le_one le_rfl]
          refine tendsto_const_nhds.congr fun _ ↦ ?_
          field_simp [hl.ne']; ring
        exact (h1.prodMk_nhds h2).congr fun n ↦ by ext <;> simp [smul_eq_mul]
    have hle := (radialEpideriv_le_iff (f := fun z ↦ (ex2Fun z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr (by simpa only [EReal.toReal_coe] using hmem)
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [y]; linarith))
  exact ⟨hbot, by rw [hbot]; exact EReal.bot_ne_zero⟩

/-- `ex2Fun` is not radially epidifferentiable at `1`. -/
theorem not_isRadiallyEpidifferentiableAt_ex2Fun_one :
    ¬ IsRadiallyEpidifferentiableAt (fun z ↦ (ex2Fun z : EReal)) 1 :=
  fun hf ↦ hf.radialEpideriv_ne_bot 0 radialEpideriv_ex2Fun_one_zero.1

/-- `ex2Fun` is not lower Lipschitz at `1`. -/
theorem not_isLowerLipschitzAt_ex2Fun_one :
    ¬ IsLowerLipschitzAt (fun z ↦ (ex2Fun z : EReal)) 1 :=
  fun hf ↦ not_isRadiallyEpidifferentiableAt_ex2Fun_one
    (isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt hf)

/-- `ex2Fun` is not lower semicontinuous at `1` (its right limit is `1 < 2 = ex2Fun 1`). -/
theorem not_lowerSemicontinuousAt_ex2Fun_one : ¬ LowerSemicontinuousAt ex2Fun 1 := by
  intro hlsc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hlsc (3 / 2) (by change 3 / 2 < ex2Fun 1; rw [ex2Fun_le_one le_rfl]; norm_num))
  let x : ℝ := 1 + min (δ / 2) (1 / 4)
  have hpos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hx_ball : x ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
    rw [show x - 1 = min (δ / 2) (1 / 4) by dsimp only [x]; ring, abs_of_pos hpos]
    linarith
  have hgt : 3 / 2 < ex2Fun x := hball hx_ball
  rw [ex2Fun_gt_one (lt_add_of_pos_right 1 hpos)] at hgt
  linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]

end Example2

end Papers.arxiv_2209_02118

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09947.LinearNorm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Minimum of $\|V + \mu I\|$ and Certified Bounds

Formalization of  and the asymmetry calculation around $\mu_0 \pm 5$ in
Section 2 of Thomas Ransford and Nathan Walsh, *Norms of polynomials of the
Volterra operator* (`arXiv:2206.09947v2`, `manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.existsUnique_volterraMinRadius`,
  `Papers.arxiv_2206_09947.volterraMinRadius`,
  `Papers.arxiv_2206_09947.volterraMinRadius_def`,
  `Papers.arxiv_2206_09947.volterraMinRadius_mem_Ioo`,
  `Papers.arxiv_2206_09947.volterraMinRadius_add_tan_eq_zero`.
- `Papers.arxiv_2206_09947.volterraMinShift`,
  `Papers.arxiv_2206_09947.volterraMinShift_def`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_volterraMinShift`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_volterraMinShift_lt`,
  `Papers.arxiv_2206_09947.isLeast_range_norm_volterraL2CLM_add_smul_one`.
- `Papers.arxiv_2206_09947.volterraMinShift_mem_Ioo`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_volterraMinShift_mem_Ioo`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_volterraMinShift_sub_five_lt_add_five`.

## Source correspondence

- `manuscript2.tex`, Section 2:
  -  and $\mu_0 \pm 5$ asymmetry (lines 227–233): all declarations above.

## Formalization notes

None.
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2206_09947

open MeasureTheory

section GlobalMinimum

private lemma cos_neg_of_mem_Ioo_pi_div_two_pi {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) : Real.cos x < 0 := by
  have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - x)
    ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩
  rw [Real.cos_pi_sub] at hpos; linarith

private lemma hasDerivAt_cot_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt Real.cot (-1 / Real.sin φ ^ 2) φ := by
  have hsin : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  have hcot : Real.cot = fun x ↦ Real.cos x / Real.sin x :=
    funext fun x ↦ Real.cot_eq_cos_div_sin x
  rw [hcot]
  convert (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin using 1
  linear_combination (Real.sin_sq_add_cos_sq φ) / Real.sin φ ^ 2

private lemma strictAntiOn_cot_Ioo : StrictAntiOn Real.cot (Set.Ioo 0 Real.pi) := by
  have hcont : ContinuousOn Real.cot (Set.Ioo 0 Real.pi) :=
    (ContinuousOn.div Real.continuous_cos.continuousOn Real.continuous_sin.continuousOn
      fun x (hx : x ∈ Set.Ioo 0 Real.pi) ↦ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').congr
      fun x _ ↦ Real.cot_eq_cos_div_sin x
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hasDerivAt_cot_mem_Ioo hx).deriv]
  exact div_neg_of_neg_of_pos (by norm_num)
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))

private lemma strictAntiOn_cot_div_id :
    StrictAntiOn (fun φ : ℝ ↦ Real.cot φ / φ) (Set.Ioo 0 Real.pi) := by
  have hcont : ContinuousOn (fun φ : ℝ ↦ Real.cot φ / φ) (Set.Ioo 0 Real.pi) :=
    ((ContinuousOn.div Real.continuous_cos.continuousOn Real.continuous_sin.continuousOn
      fun x (hx : x ∈ Set.Ioo 0 Real.pi) ↦
        (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').congr
      fun x _ ↦ Real.cot_eq_cos_div_sin x).div continuousOn_id
      fun x (hx : x ∈ Set.Ioo 0 Real.pi) ↦ hx.1.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hcont fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  have hsin : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  have hd : HasDerivAt (fun x : ℝ ↦ Real.cot x / x)
      (-(φ + Real.sin φ * Real.cos φ) / (φ ^ 2 * Real.sin φ ^ 2)) φ := by
    convert (hasDerivAt_cot_mem_Ioo hφ).div (hasDerivAt_id' φ) hφ.1.ne' using 1
    rw [Real.cot_eq_cos_div_sin]; field_simp [hφ.1.ne', hsin]; ring
  rw [hd.deriv]
  have hnum : 0 < φ + Real.sin φ * Real.cos φ := by
    rcases le_or_gt φ (Real.pi / 2) with hle | hgt
    · have := mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hle⟩)
      linarith [hφ.1]
    · have hsc : |Real.sin φ * Real.cos φ| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one φ) (Real.abs_cos_le_one φ)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hlt1 : 1 < φ := by linarith [Real.pi_gt_three]
      linarith [(abs_le.1 hsc).1]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 hnum)
    (mul_pos (sq_pos_of_pos hφ.1) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)))

private lemma strictMonoOn_add_tan_Ioo :
    StrictMonoOn (fun ρ : ℝ ↦ ρ + Real.tan ρ) (Set.Ioo (Real.pi / 2) Real.pi) := by
  have hcos_ne : ∀ x ∈ Set.Ioo (Real.pi / 2) Real.pi, Real.cos x ≠ 0 := fun x hx ↦
    (cos_neg_of_mem_Ioo_pi_div_two_pi hx).ne
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ + Real.tan ρ) (Set.Ioo (Real.pi / 2) Real.pi) :=
    continuousOn_id.add (Real.continuousOn_tan.mono fun x hx ↦ hcos_ne x hx)
  refine strictMonoOn_of_deriv_pos (convex_Ioo (Real.pi / 2) Real.pi) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hd : HasDerivAt (fun ρ : ℝ ↦ ρ + Real.tan ρ) (1 + 1 / Real.cos x ^ 2) x :=
    (hasDerivAt_id x).add (Real.hasDerivAt_tan (hcos_ne x hx))
  rw [hd.deriv]; positivity

private lemma tan_pi_div_two_add (t : ℝ) : Real.tan (Real.pi / 2 + t) = -Real.cot t := by
  rw [show Real.pi / 2 + t = Real.pi / 2 - (-t) by ring, Real.tan_pi_div_two_sub, Real.tan_neg,
    inv_neg, Real.tan_inv_eq_cot]

/-- Existence and uniqueness of $\rho_0 \in (\pi/2, \pi)$ solving $\rho_0 + \tan \rho_0 = 0$. -/
theorem existsUnique_volterraMinRadius :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ ρ + Real.tan ρ = 0 := by
  let a : ℝ := Real.pi / 2 + 1 / 4
  let b : ℝ := 3 * Real.pi / 4
  have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_gt_three]
  have ha_mem : a ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith [Real.pi_gt_three]⟩
  have hb_mem : b ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by dsimp only [b]; linarith [Real.pi_pos], by dsimp only [b]; linarith [Real.pi_pos]⟩
  have ha_neg : a + Real.tan a < 0 := by
    dsimp only [a]; rw [tan_pi_div_two_add, Real.cot_eq_cos_div_sin]
    have hsin0 : 0 < Real.sin (1 / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsin_lt : Real.sin (1 / 4) < 1 / 4 := Real.sin_lt (by norm_num)
    have hcos_gt : 31 / 32 ≤ Real.cos (1 / 4) := by
      have := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ)); linarith
    have hcot_gt : 31 / 8 < Real.cos (1 / 4) / Real.sin (1 / 4) := by
      rw [lt_div_iff₀ hsin0]; nlinarith
    linarith [Real.pi_lt_four]
  have hb_pos : 0 < b + Real.tan b := by
    dsimp only [b]
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.tan_pi_sub,
      Real.tan_pi_div_four]
    linarith [Real.pi_gt_three]
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ρ + Real.tan ρ) (Set.Icc a b) :=
    continuousOn_id.add (Real.continuousOn_tan.mono fun x hx ↦
      (cos_neg_of_mem_Ioo_pi_div_two_pi ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩).ne)
  obtain ⟨ρ₀, hρ₀_icc, hρ₀_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨ha_mem.1.trans_le hρ₀_icc.1, hρ₀_icc.2.trans_lt hb_mem.2⟩
  refine ⟨ρ₀, ⟨hρ₀_mem, hρ₀_eq⟩, fun ρ' ⟨hρ'_mem, hρ'_eq⟩ ↦ ?_⟩
  exact strictMonoOn_add_tan_Ioo.injOn hρ'_mem hρ₀_mem (hρ'_eq.trans hρ₀_eq.symm)

/-- The unique root $\rho_0 \in (\pi / 2, \pi)$ of $\rho_0 + \tan \rho_0 = 0$. -/
noncomputable def volterraMinRadius : ℝ :=
  Classical.choose existsUnique_volterraMinRadius.exists

/-- Defining formula for `volterraMinRadius`. -/
theorem volterraMinRadius_def :
    volterraMinRadius = Classical.choose existsUnique_volterraMinRadius.exists := by rfl

private lemma volterraMinRadius_spec :
    volterraMinRadius ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
      volterraMinRadius + Real.tan volterraMinRadius = 0 :=
  Classical.choose_spec existsUnique_volterraMinRadius.exists

/-- `volterraMinRadius` lies in $(\pi / 2, \pi)$. -/
theorem volterraMinRadius_mem_Ioo : volterraMinRadius ∈ Set.Ioo (Real.pi / 2) Real.pi :=
  volterraMinRadius_spec.1

/-- Characteristic equation $\rho_0 + \tan \rho_0 = 0$ for `volterraMinRadius`. -/
theorem volterraMinRadius_add_tan_eq_zero :
    volterraMinRadius + Real.tan volterraMinRadius = 0 :=
  volterraMinRadius_spec.2

/-- The unique minimizing shift $\mu_0 = -1 / \rho_0^2 \in \mathbb{R}$ for
$\mu \mapsto \|V + \mu I\|$. -/
noncomputable def volterraMinShift : ℝ :=
  -1 / volterraMinRadius ^ 2

/-- Defining formula for `volterraMinShift`. -/
theorem volterraMinShift_def : volterraMinShift = -1 / volterraMinRadius ^ 2 := by rfl

private lemma volterraLinearRadius_volterraMinShift :
    volterraLinearRadius (volterraMinShift : ℂ) = volterraMinRadius := by
  have hmem := volterraMinRadius_mem_Ioo
  have hρ₀ : 0 < volterraMinRadius := Real.pi_div_two_pos.trans hmem.1
  rw [volterraLinearRadius_eq_iff]
  refine ⟨hρ₀, ?_, ?_⟩
  · simpa using ⟨hρ₀, hmem.2⟩
  · simp only [Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero, div_one, Complex.ofReal_re]
    have htan : Real.tan volterraMinRadius = -volterraMinRadius := by
      linarith [volterraMinRadius_add_tan_eq_zero]
    rw [← Real.tan_inv_eq_cot, htan, volterraMinShift_def]; field_simp [hρ₀.ne']

/-- Exact minimal norm $\|V + \mu_0 I\| = \sqrt{\mu_0^2 - \mu_0}$. -/
theorem norm_volterraL2CLM_add_volterraMinShift :
    ‖volterraL2CLM ℂ + (volterraMinShift : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      Real.sqrt (volterraMinShift ^ 2 - volterraMinShift) := by
  rw [norm_volterraL2CLM_add_smul_one, volterraLinearRadius_volterraMinShift, Complex.ofReal_re,
    volterraMinShift_def]
  congr 1; ring

private lemma norm_volterraL2CLM_add_re_lt_of_im_ne_zero {μ : ℂ} (hβ : μ.im ≠ 0) :
    ‖volterraL2CLM ℂ + (μ.re : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ <
      ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  have hmid : V + (μ.re : ℂ) • Iop =
      ((1 / 2 : ℝ) : ℂ) • ((V + μ • Iop) + (V + star μ • Iop)) := by
    have hsum : μ + star μ = ((2 * μ.re : ℝ) : ℂ) := by
      rw [Complex.star_def]; apply Complex.ext <;> simp; ring
    have h1 : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    have h2 : ((1 / 2 : ℝ) : ℂ) * μ + ((1 / 2 : ℝ) : ℂ) * star μ = (μ.re : ℂ) := by
      rw [← mul_add, hsum]; push_cast; ring
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
    rw [show ((1 / 2 : ℝ) : ℂ) • V + (((1 / 2 : ℝ) : ℂ) * μ) • Iop +
        (((1 / 2 : ℝ) : ℂ) • V + (((1 / 2 : ℝ) : ℂ) * star μ) • Iop) =
        (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • V +
          (((1 / 2 : ℝ) : ℂ) * μ + ((1 / 2 : ℝ) : ℂ) * star μ) • Iop by module,
      h1, one_smul, h2]
  have hle : ‖V + (μ.re : ℂ) • Iop‖ ≤ ‖V + μ • Iop‖ := by
    calc ‖V + (μ.re : ℂ) • Iop‖
        = (1 / 2 : ℝ) * ‖(V + μ • Iop) + (V + star μ • Iop)‖ := by
          rw [hmid, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (‖V + μ • Iop‖ + ‖V + star μ • Iop‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖V + μ • Iop‖ := by rw [norm_volterraL2CLM_add_star_smul_one μ]; ring
  rw [norm_volterraL2CLM_add_smul_one, norm_volterraL2CLM_add_smul_one,
    Complex.ofReal_re] at hle ⊢
  let ρ₁ : ℝ := volterraLinearRadius (μ.re : ℂ)
  let ρ₂ : ℝ := volterraLinearRadius μ
  have hρ₁ : 0 < ρ₁ := volterraLinearRadius_pos _
  have hρ₂ : 0 < ρ₂ := volterraLinearRadius_pos _
  have hsq := (Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ μ.re ^ 2 + 1 / ρ₂ ^ 2)).1 hle
  have hρ_le : ρ₂ ≤ ρ₁ := by
    have hsq_le := (one_div_le_one_div (sq_pos_of_pos hρ₁) (sq_pos_of_pos hρ₂)).1
      (by linarith : 1 / ρ₁ ^ 2 ≤ 1 / ρ₂ ^ 2)
    nlinarith [hρ₁, hρ₂]
  have hρ_ne : ρ₂ ≠ ρ₁ := by
    intro heq
    have hβρ₂ : μ.im ^ 2 * ρ₂ ^ 2 < 1 := volterraLinearRadius_sq_mul_im_sq_lt_one μ
    have hden_lt : 1 - μ.im ^ 2 * ρ₂ ^ 2 < 1 := by
      linarith [mul_pos (sq_pos_of_ne_zero hβ) (sq_pos_of_pos hρ₂)]
    let φ₂ : ℝ := ρ₂ / (1 - μ.im ^ 2 * ρ₂ ^ 2)
    have hφ₁_mem : ρ₁ ∈ Set.Ioo 0 Real.pi := by
      simpa using volterraLinearRadius_angle_mem_Ioo (μ.re : ℂ)
    have hlt_φ : ρ₁ < φ₂ := by
      rw [← heq]; exact (lt_div_iff₀ (sub_pos.2 hβρ₂)).2 (mul_lt_of_lt_one_right hρ₂ hden_lt)
    have hcot_lt := strictAntiOn_cot_Ioo hφ₁_mem (volterraLinearRadius_angle_mem_Ioo μ) hlt_φ
    have hcot₁ : Real.cot ρ₁ = μ.re * ρ₁ := by
      simpa using cot_volterraLinearRadius_angle_eq (μ.re : ℂ)
    have hcot₂ : Real.cot φ₂ = μ.re * ρ₂ := cot_volterraLinearRadius_angle_eq μ
    rw [hcot₁, hcot₂, heq] at hcot_lt; exact lt_irrefl _ hcot_lt
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hinv := (one_div_lt_one_div (sq_pos_of_pos hρ₁) (sq_pos_of_pos hρ₂)).2
    (pow_lt_pow_left₀ (lt_of_le_of_ne hρ_le hρ_ne) hρ₂.le two_ne_zero)
  linarith

private lemma realRadius_mul_sin_lt_minRadius {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 Real.pi)
    (hne : ρ ≠ volterraMinRadius) :
    ρ * Real.sin ρ < volterraMinRadius * Real.sin volterraMinRadius := by
  let m : ℝ → ℝ := fun x ↦ x * Real.sin x
  let ρ₀ : ℝ := volterraMinRadius
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi := volterraMinRadius_mem_Ioo
  have hρ₀_eq : ρ₀ + Real.tan ρ₀ = 0 := volterraMinRadius_add_tan_eq_zero
  have hm_deriv : ∀ x : ℝ, HasDerivAt m (Real.sin x + x * Real.cos x) x := fun x ↦ by
    convert (hasDerivAt_id' x).mul (Real.hasDerivAt_sin x) using 1; ring
  have hmono : StrictMonoOn m (Set.Ioc 0 ρ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ρ₀) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hm_deriv x).deriv]
    rcases le_or_gt x (Real.pi / 2) with hle | hgt
    · have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (hle.trans_lt (by linarith [Real.pi_pos]))
      have hcos : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hle⟩
      nlinarith [hx.1]
    · have hx_mem : x ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨hgt, hx.2.trans hρ₀_mem.2⟩
      have hcos : Real.cos x < 0 := cos_neg_of_mem_Ioo_pi_div_two_pi hx_mem
      have htan : x + Real.tan x < 0 := by
        rw [← hρ₀_eq]; exact strictMonoOn_add_tan_Ioo hx_mem hρ₀_mem hx.2
      rw [show Real.sin x + x * Real.cos x = Real.cos x * (x + Real.tan x) by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne]; ring]
      exact mul_pos_of_neg_of_neg hcos htan
  have hanti : StrictAntiOn m (Set.Ico ρ₀ Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico ρ₀ Real.pi) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ico] at hx; rw [(hm_deriv x).deriv]
    have hx_mem : x ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨hρ₀_mem.1.trans hx.1, hx.2⟩
    have hcos : Real.cos x < 0 := cos_neg_of_mem_Ioo_pi_div_two_pi hx_mem
    have htan : 0 < x + Real.tan x := by
      rw [← hρ₀_eq]; exact strictMonoOn_add_tan_Ioo hρ₀_mem hx_mem hx.1
    rw [show Real.sin x + x * Real.cos x = Real.cos x * (x + Real.tan x) by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne]; ring]
    exact mul_neg_of_neg_of_pos hcos htan
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hρ.1, hlt.le⟩ ⟨Real.pi_div_two_pos.trans hρ₀_mem.1, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, hρ₀_mem.2⟩ ⟨hgt.le, hρ.2⟩ hgt

private lemma norm_volterraL2CLM_add_ofReal_eq_inv (α : ℝ) :
    let ρ := volterraLinearRadius (α : ℂ)
    ‖volterraL2CLM ℂ + (α : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      (ρ * Real.sin ρ)⁻¹ := by
  intro ρ
  have hρ0 : 0 < ρ := volterraLinearRadius_pos _
  have hφ_mem : ρ ∈ Set.Ioo 0 Real.pi := by
    simpa using volterraLinearRadius_angle_mem_Ioo (α : ℂ)
  have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
  have hcot : Real.cot ρ = α * ρ := by simpa using cot_volterraLinearRadius_angle_eq (α : ℂ)
  have hα : α = Real.cos ρ / (ρ * Real.sin ρ) := by
    rw [Real.cot_eq_cos_div_sin] at hcot; field_simp [hρ0.ne', hsin.ne'] at hcot ⊢; linarith
  have hsq : α ^ 2 + 1 / ρ ^ 2 = ((ρ * Real.sin ρ)⁻¹) ^ 2 := by
    rw [hα]; field_simp [hρ0.ne', hsin.ne']; linear_combination Real.cos_sq_add_sin_sq ρ
  rw [norm_volterraL2CLM_add_smul_one, Complex.ofReal_re]
  change Real.sqrt (α ^ 2 + 1 / ρ ^ 2) = _
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma norm_volterraL2CLM_add_volterraMinShift_lt_ofReal {α : ℝ}
    (hα : α ≠ volterraMinShift) :
    ‖volterraL2CLM ℂ + (volterraMinShift : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ <
      ‖volterraL2CLM ℂ + (α : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  have h0 := norm_volterraL2CLM_add_ofReal_eq_inv volterraMinShift
  have h1 := norm_volterraL2CLM_add_ofReal_eq_inv α
  rw [volterraLinearRadius_volterraMinShift] at h0
  rw [h0, h1]
  let ρ := volterraLinearRadius (α : ℂ)
  have hρ_mem : ρ ∈ Set.Ioo 0 Real.pi := by
    simpa using volterraLinearRadius_angle_mem_Ioo (α : ℂ)
  have hρ_ne : ρ ≠ volterraMinRadius := by
    intro heq
    have hcot1 : Real.cot ρ = α * ρ := by simpa using cot_volterraLinearRadius_angle_eq (α : ℂ)
    have hcot0 : Real.cot volterraMinRadius = volterraMinShift * volterraMinRadius := by
      simpa [volterraLinearRadius_volterraMinShift] using
        cot_volterraLinearRadius_angle_eq (volterraMinShift : ℂ)
    rw [heq] at hcot1
    exact hα (mul_right_cancel₀ (Real.pi_div_two_pos.trans volterraMinRadius_mem_Ioo.1).ne'
      (hcot1.symm.trans hcot0))
  have hsin_pos : 0 < ρ * Real.sin ρ :=
    mul_pos hρ_mem.1 (Real.sin_pos_of_pos_of_lt_pi hρ_mem.1 hρ_mem.2)
  exact (inv_lt_inv₀ (mul_pos (Real.pi_div_two_pos.trans volterraMinRadius_mem_Ioo.1)
    (Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans volterraMinRadius_mem_Ioo.1)
      volterraMinRadius_mem_Ioo.2)) hsin_pos).2 (realRadius_mul_sin_lt_minRadius hρ_mem hρ_ne)

/-- Strict global uniqueness of the minimum: for every
$\mu \neq \mu_0$, $\|V + \mu_0 I\| < \|V + \mu I\|$. -/
theorem norm_volterraL2CLM_add_volterraMinShift_lt {μ : ℂ} (hμ : μ ≠ (volterraMinShift : ℂ)) :
    ‖volterraL2CLM ℂ + (volterraMinShift : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ <
      ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  by_cases hβ : μ.im = 0
  · have hμ_re : μ = (μ.re : ℂ) := by apply Complex.ext <;> simp [hβ]
    rw [hμ_re]
    exact norm_volterraL2CLM_add_volterraMinShift_lt_ofReal fun h ↦ hμ (by rw [hμ_re, h])
  · have hle : ‖volterraL2CLM ℂ + (volterraMinShift : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
        ‖volterraL2CLM ℂ + (μ.re : ℂ) •
          (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
      rcases eq_or_ne μ.re volterraMinShift with h | hne
      · rw [h]
      · exact (norm_volterraL2CLM_add_volterraMinShift_lt_ofReal hne).le
    exact hle.trans_lt (norm_volterraL2CLM_add_re_lt_of_im_ne_zero hβ)

/-- `Real.sqrt (volterraMinShift ^ 2 - volterraMinShift)` is the least value in the range of
$\mu \mapsto \|V + \mu I\|$. -/
theorem isLeast_range_norm_volterraL2CLM_add_smul_one :
    IsLeast
      (Set.range fun μ : ℂ ↦
        ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖)
      (Real.sqrt (volterraMinShift ^ 2 - volterraMinShift)) := by
  refine ⟨⟨(volterraMinShift : ℂ), norm_volterraL2CLM_add_volterraMinShift⟩, ?_⟩
  rintro _ ⟨μ, rfl⟩
  rw [← norm_volterraL2CLM_add_volterraMinShift]
  rcases eq_or_ne μ (volterraMinShift : ℂ) with rfl | hne
  · rfl
  · exact (norm_volterraL2CLM_add_volterraMinShift_lt hne).le

private noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

private lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  unfold sinTaylor cosTaylor
  convert HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.range n) ↦
    (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 * k + 1).factorial : ℝ))) using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp

private lemma hasDerivAt_cosTaylor_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hsum : ∀ t : ℝ, cosTaylor (n + 1) t = 1 + ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := fun t ↦ by
    unfold cosTaylor; rw [Finset.sum_range_succ']; simp [add_comm]
  have hd_term : ∀ k ∈ Finset.range n, HasDerivAt
      (fun t ↦ (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (-((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) x := fun k _ ↦ by
    convert (((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      ((2 * (k + 1)).factorial : ℝ)) using 1
    have hfac : (2 * (k + 1)).factorial = (2 * (k + 1)) * (2 * k + 1).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hfac]; push_cast
    field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)]; ring
  refine ((hasDerivAt_const x (1 : ℝ)).add (HasDerivAt.fun_sum hd_term)).congr_deriv ?_
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum)
  unfold sinTaylor; rw [zero_add, ← Finset.sum_neg_distrib]

private lemma sin_cos_taylor_alternating :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ (-1 : ℝ) ^ m * (Real.cos x - cosTaylor m x) ∧
      0 ≤ (-1 : ℝ) ^ m * (Real.sin x - sinTaylor m x)
  | 0, x, hx => by
      simp only [pow_zero, one_mul, cosTaylor, sinTaylor, Finset.range_zero, Finset.sum_empty,
        sub_zero]
      exact ⟨Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans (by linarith [Real.pi_gt_three])⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [Real.pi_gt_three]))⟩
  | m + 1, x, hx => by
      let fc : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m + 1) * (Real.cos t - cosTaylor (m + 1) t)
      let fs : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m + 1) * (Real.sin t - sinTaylor (m + 1) t)
      have hfc0 : fc 0 = 0 := by
        have hc0 : cosTaylor (m + 1) 0 = 1 := by
          unfold cosTaylor; rw [Finset.sum_range_succ']; simp
        simp [fc, hc0]
      have hfc_d : ∀ t : ℝ, HasDerivAt fc ((-1 : ℝ) ^ m * (Real.sin t - sinTaylor m t)) t :=
        fun t ↦ by
          convert ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylor_succ m t)).const_mul
            ((-1 : ℝ) ^ (m + 1)) using 1
          rw [pow_succ]; ring
      have hfc_mono : MonotoneOn fc (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ ↦ (hfc_d t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hfc_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [(hfc_d t).deriv]
            exact (sin_cos_taylor_alternating m (interior_subset ht)).2
      have hfc_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fc t := fun t ht ↦ by
        linarith [hfc_mono ⟨le_rfl, zero_le_one⟩ ht ht.1, hfc0]
      have hfs0 : fs 0 = 0 := by
        have hs0 : sinTaylor (m + 1) 0 = 0 := by
          unfold sinTaylor; exact Finset.sum_eq_zero fun k _ ↦ by simp
        simp [fs, hs0]
      have hfs_d : ∀ t : ℝ, HasDerivAt fs (fc t) t := fun t ↦ by
        convert ((Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylor (m + 1) t)).const_mul
          ((-1 : ℝ) ^ (m + 1)) using 1
      have hfs_mono : MonotoneOn fs (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ ↦ (hfs_d t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hfs_d t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by rw [(hfs_d t).deriv]; exact hfc_nn t (interior_subset ht)
      exact ⟨hfc_nn x hx, by linarith [hfs_mono ⟨le_rfl, zero_le_one⟩ hx hx.1, hfs0]⟩

private lemma volterraMinRadius_tight_bounds :
    (3.14159265358979323846 / 2 + 151136 / 330019 : ℝ) < volterraMinRadius ∧
      volterraMinRadius < (3.14159265358979323847 / 2 + 39670 / 86623 : ℝ) := by
  let s₁ : ℝ := 151136 / 330019
  let s₂ : ℝ := 39670 / 86623
  have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [s₁], by norm_num [s₁]⟩
  have hs₂_mem : s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [s₂], by norm_num [s₂]⟩
  have hc6_s₁ : cosTaylor 6 s₁ ≤ Real.cos s₁ := by
    have := (sin_cos_taylor_alternating 6 hs₁_mem).1; norm_num at this; linarith
  have hs7_s₁ : Real.sin s₁ ≤ sinTaylor 7 s₁ := by
    have := (sin_cos_taylor_alternating 7 hs₁_mem).2; norm_num at this; linarith
  have hc7_s₂ : Real.cos s₂ ≤ cosTaylor 7 s₂ := by
    have := (sin_cos_taylor_alternating 7 hs₂_mem).1; norm_num at this; linarith
  have hs6_s₂ : sinTaylor 6 s₂ ≤ Real.sin s₂ := by
    have := (sin_cos_taylor_alternating 6 hs₂_mem).2; norm_num at this; linarith
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have h1_mem : Real.pi / 2 + s₁ ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by linarith [show (0 : ℝ) < s₁ by norm_num [s₁]], by linarith [Real.pi_gt_three, hs₁_mem.2]⟩
  have h2_mem : Real.pi / 2 + s₂ ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by linarith [show (0 : ℝ) < s₂ by norm_num [s₂]], by linarith [Real.pi_gt_three, hs₂_mem.2]⟩
  have h1_neg : (Real.pi / 2 + s₁) + Real.tan (Real.pi / 2 + s₁) < 0 := by
    have hsin1 : 0 < Real.sin s₁ := Real.sin_pos_of_pos_of_lt_pi (by norm_num [s₁])
      (by linarith [Real.pi_gt_three, hs₁_mem.2])
    rw [tan_pi_div_two_add, Real.cot_eq_cos_div_sin, ← sub_eq_add_neg, sub_neg, lt_div_iff₀ hsin1]
    have hnum1 : (3.14159265358979323847 / 2 + s₁) * sinTaylor 7 s₁ < cosTaylor 6 s₁ := by
      unfold sinTaylor cosTaylor
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [s₁, Nat.factorial]
    have hle1 : (Real.pi / 2 + s₁) * Real.sin s₁ ≤
        (3.14159265358979323847 / 2 + s₁) * sinTaylor 7 s₁ :=
      mul_le_mul (by linarith) hs7_s₁ hsin1.le (by norm_num [s₁])
    linarith
  have h2_pos : 0 < (Real.pi / 2 + s₂) + Real.tan (Real.pi / 2 + s₂) := by
    have hsin2 : 0 < Real.sin s₂ := Real.sin_pos_of_pos_of_lt_pi (by norm_num [s₂])
      (by linarith [Real.pi_gt_three, hs₂_mem.2])
    rw [tan_pi_div_two_add, Real.cot_eq_cos_div_sin, ← sub_eq_add_neg, sub_pos, div_lt_iff₀ hsin2]
    have hs6_pos : 0 ≤ sinTaylor 6 s₂ := by
      unfold sinTaylor
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [s₂, Nat.factorial]
    have hnum2 : cosTaylor 7 s₂ < (3.14159265358979323846 / 2 + s₂) * sinTaylor 6 s₂ := by
      unfold sinTaylor cosTaylor
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [s₂, Nat.factorial]
    have hle2 : (3.14159265358979323846 / 2 + s₂) * sinTaylor 6 s₂ ≤
        (Real.pi / 2 + s₂) * Real.sin s₂ :=
      mul_le_mul (by linarith) hs6_s₂ hs6_pos (by linarith [Real.pi_pos, hs₂_mem.1])
    linarith
  rw [← volterraMinRadius_add_tan_eq_zero] at h1_neg h2_pos
  have hlo := (strictMonoOn_add_tan_Ioo.lt_iff_lt h1_mem volterraMinRadius_mem_Ioo).1 h1_neg
  have hhi := (strictMonoOn_add_tan_Ioo.lt_iff_lt volterraMinRadius_mem_Ioo h2_mem).1 h2_pos
  exact ⟨by linarith, by linarith⟩

private lemma volterraMinShift_tight_bounds :
    -1 / (3.14159265358979323846 / 2 + 151136 / 330019 : ℝ) ^ 2 < volterraMinShift ∧
      volterraMinShift < -1 / (3.14159265358979323847 / 2 + 39670 / 86623 : ℝ) ^ 2 := by
  obtain ⟨hr_lo, hr_hi⟩ := volterraMinRadius_tight_bounds
  have hρ_pos : 0 < volterraMinRadius := Real.pi_div_two_pos.trans volterraMinRadius_mem_Ioo.1
  have hinv1 := one_div_lt_one_div_of_lt (by norm_num)
    (pow_lt_pow_left₀ hr_lo (by norm_num) two_ne_zero)
  have hinv2 := one_div_lt_one_div_of_lt (sq_pos_of_pos hρ_pos)
    (pow_lt_pow_left₀ hr_hi hρ_pos.le two_ne_zero)
  rw [volterraMinShift_def, neg_div, neg_div, neg_div]
  exact ⟨by linarith, by linarith⟩

/-- Certified decimal interval for the minimizing shift
$\mu_0 \in (-0.2429626851, -0.2429626850)$. -/
theorem volterraMinShift_mem_Ioo :
    volterraMinShift ∈ Set.Ioo (-(2429626851 : ℝ) / 10 ^ 10) (-(2429626850 : ℝ) / 10 ^ 10) := by
  obtain ⟨hm_lo, hm_hi⟩ := volterraMinShift_tight_bounds
  exact ⟨by norm_num at hm_lo ⊢; linarith, by norm_num at hm_hi ⊢; linarith⟩

/-- Certified decimal interval for the global minimal norm
$\|V + \mu_0 I\| \in (0.5495393993, 0.5495393994)$. -/
theorem norm_volterraL2CLM_add_volterraMinShift_mem_Ioo :
    ‖volterraL2CLM ℂ + (volterraMinShift : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ∈
      Set.Ioo ((5495393993 : ℝ) / 10 ^ 10) ((5495393994 : ℝ) / 10 ^ 10) := by
  obtain ⟨hm_lo, hm_hi⟩ := volterraMinShift_tight_bounds
  let m_lo : ℝ := -1 / (3.14159265358979323846 / 2 + 151136 / 330019 : ℝ) ^ 2
  let m_hi : ℝ := -1 / (3.14159265358979323847 / 2 + 39670 / 86623 : ℝ) ^ 2
  have hm_neg : m_hi < 0 := by dsimp only [m_hi]; norm_num
  have hquad_lo : m_hi ^ 2 - m_hi < volterraMinShift ^ 2 - volterraMinShift := by
    have : 0 < m_hi - volterraMinShift := by dsimp only [m_hi]; linarith
    have : m_hi + volterraMinShift - 1 < 0 := by dsimp only [m_hi]; linarith
    nlinarith [show (volterraMinShift ^ 2 - volterraMinShift) - (m_hi ^ 2 - m_hi) =
      -(m_hi - volterraMinShift) * (m_hi + volterraMinShift - 1) by ring]
  have hquad_hi : volterraMinShift ^ 2 - volterraMinShift < m_lo ^ 2 - m_lo := by
    have : 0 < volterraMinShift - m_lo := by dsimp only [m_lo]; linarith
    have : volterraMinShift + m_lo - 1 < 0 := by dsimp only [m_lo]; linarith
    nlinarith [show (m_lo ^ 2 - m_lo) - (volterraMinShift ^ 2 - volterraMinShift) =
      -(volterraMinShift - m_lo) * (volterraMinShift + m_lo - 1) by ring]
  have hnum_lo : ((5495393993 : ℝ) / 10 ^ 10) ^ 2 < m_hi ^ 2 - m_hi := by
    dsimp only [m_hi]; norm_num
  have hnum_hi : m_lo ^ 2 - m_lo < ((5495393994 : ℝ) / 10 ^ 10) ^ 2 := by
    dsimp only [m_lo]; norm_num
  rw [norm_volterraL2CLM_add_volterraMinShift]
  exact ⟨Real.lt_sqrt_of_sq_lt (hnum_lo.trans hquad_lo),
    (Real.sqrt_lt' (by norm_num)).2 (hquad_hi.trans hnum_hi)⟩

/-- Asymmetry of $\alpha \mapsto \|V + \alpha I\|$ about the minimizer $\mu_0$:
$\|V + (\mu_0 - 5) I\| < \|V + (\mu_0 + 5) I\|$. -/
theorem norm_volterraL2CLM_add_volterraMinShift_sub_five_lt_add_five :
    ‖volterraL2CLM ℂ + ((volterraMinShift - 5 : ℝ) : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ <
      ‖volterraL2CLM ℂ + ((volterraMinShift + 5 : ℝ) : ℂ) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  have hμ₀ := volterraMinShift_mem_Ioo
  let α₁ : ℝ := volterraMinShift - 5
  let α₂ : ℝ := volterraMinShift + 5
  let ρ₁ : ℝ := volterraLinearRadius (α₁ : ℂ)
  let ρ₂ : ℝ := volterraLinearRadius (α₂ : ℂ)
  have hρ₁_mem : ρ₁ ∈ Set.Ioo 0 Real.pi := by
    simpa using volterraLinearRadius_angle_mem_Ioo (α₁ : ℂ)
  have hρ₂_mem : ρ₂ ∈ Set.Ioo 0 Real.pi := by
    simpa using volterraLinearRadius_angle_mem_Ioo (α₂ : ℂ)
  have hcot₁ : Real.cot ρ₁ = α₁ * ρ₁ := by simpa using cot_volterraLinearRadius_angle_eq (α₁ : ℂ)
  have hcot₂ : Real.cot ρ₂ = α₂ * ρ₂ := by simpa using cot_volterraLinearRadius_angle_eq (α₂ : ℂ)
  have h3_mem : (3 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by norm_num, Real.pi_gt_three⟩
  have hρ₁_gt : 3 < ρ₁ := by
    have hsin3 : 0 < Real.sin 3 := Real.sin_pos_of_pos_of_lt_pi h3_mem.1 h3_mem.2
    have hcos_lt : Real.cos 3 < -0.9 := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi - 3)
      rw [Real.cos_pi_sub] at hc
      have hsq : (Real.pi - 3) ^ 2 ≤ (3.15 - 3) ^ 2 := by
        nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
      linarith
    have hsin_gt : 0.14 < Real.sin 3 := by
      have hpi_mem : Real.pi - 3 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩
      have hs := (sin_cos_taylor_alternating 2 hpi_mem).2
      rw [Real.sin_pi_sub] at hs
      have hs_val : sinTaylor 2 (Real.pi - 3) ≤ Real.sin 3 := by norm_num at hs; linarith
      have hval : 0.14 < sinTaylor 2 (Real.pi - 3) := by
        unfold sinTaylor
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hlo : 0.1415 ≤ Real.pi - 3 := by linarith [Real.pi_gt_d4]
        have hhi : Real.pi - 3 ≤ 0.142 := by linarith [Real.pi_lt_d4]
        norm_num [Nat.factorial]
        nlinarith [sq_nonneg (Real.pi - 3)]
      linarith
    have hcot3 : α₁ * 3 < Real.cot 3 := by
      rw [Real.cot_eq_cos_div_sin, lt_div_iff₀ hsin3]
      have hα₁ : α₁ < -5.24 := by dsimp only [α₁]; linarith [hμ₀.2]
      have hprod : α₁ * 3 * Real.sin 3 < -5.24 * 3 * 0.14 := by nlinarith
      linarith [Real.neg_one_le_cos 3]
    have hG : Real.cot ρ₁ / ρ₁ < Real.cot 3 / 3 := by
      rw [hcot₁, mul_div_cancel_right₀ _ hρ₁_mem.1.ne']
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 hcot3
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hG; exact lt_irrefl _ hG
    · have := strictAntiOn_cot_div_id hρ₁_mem h3_mem hlt; linarith
  have h0445_mem : (0.445 : ℝ) ∈ Set.Ioo 0 Real.pi :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have hρ₂_lt : ρ₂ < 0.445 := by
    have hc := (sin_cos_taylor_alternating 3
      (⟨by norm_num, by norm_num⟩ : (0.445 : ℝ) ∈ Set.Icc 0 1)).1
    have hs := (sin_cos_taylor_alternating 2
      (⟨by norm_num, by norm_num⟩ : (0.445 : ℝ) ∈ Set.Icc 0 1)).2
    have hcos_lt : Real.cos 0.445 ≤ cosTaylor 3 0.445 := by norm_num at hc; linarith
    have hsin_gt : sinTaylor 2 0.445 ≤ Real.sin 0.445 := by norm_num at hs; linarith
    have hsin_pos : 0 < Real.sin 0.445 := Real.sin_pos_of_pos_of_lt_pi h0445_mem.1 h0445_mem.2
    have hcot_bound : Real.cot 0.445 < α₂ * 0.445 := by
      rw [Real.cot_eq_cos_div_sin, div_lt_iff₀ hsin_pos]
      have hc_val : cosTaylor 3 0.445 < 0.903 := by
        unfold cosTaylor
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
      have hs_val : 0.43 < sinTaylor 2 0.445 := by
        unfold sinTaylor
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
      have hα₂ : 4.757 < α₂ := by dsimp only [α₂]; linarith [hμ₀.1]
      nlinarith
    have hG : Real.cot 0.445 / 0.445 < Real.cot ρ₂ / ρ₂ := by
      rw [hcot₂, mul_div_cancel_right₀ _ hρ₂_mem.1.ne']
      exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.445)).2 hcot_bound
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq] at hG; exact lt_irrefl _ hG
    · have := strictAntiOn_cot_div_id h0445_mem hρ₂_mem hlt; linarith
  rw [norm_volterraL2CLM_add_smul_one, norm_volterraL2CLM_add_smul_one, Complex.ofReal_re,
    Complex.ofReal_re]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h1 : α₁ ^ 2 < 5.2429626851 ^ 2 := by
    have : -5.2429626851 < α₁ ∧ α₁ < 0 :=
      ⟨by dsimp only [α₁]; linarith [hμ₀.1], by dsimp only [α₁]; linarith [hμ₀.2]⟩
    nlinarith
  have h2 : 1 / ρ₁ ^ 2 < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  have h3 : 4.7570373149 ^ 2 < α₂ ^ 2 := by
    have : 4.7570373149 < α₂ := by dsimp only [α₂]; linarith [hμ₀.1]
    nlinarith
  have h4 : 1 / (0.445 : ℝ) ^ 2 < 1 / ρ₂ ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hρ₂_mem.1)
      (pow_lt_pow_left₀ hρ₂_lt hρ₂_mem.1.le two_ne_zero)
  linarith [show (5.2429626851 : ℝ) ^ 2 + 1 / 9 < 4.7570373149 ^ 2 + 1 / (0.445 : ℝ) ^ 2 by
    norm_num]

end GlobalMinimum

end Papers.arxiv_2206_09947

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "A Newman type bound
   for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the
   unit circle", arXiv:2209.06689, https://arxiv.org/abs/2209.06689, DOI:
   https://doi.org/10.1007/s00365-023-09622-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06689.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Poisson Kernel Level-Set Estimates (Section 2, Lemmas 1 and 2)

Subinterval lower and upper bounds for the unit Poisson kernel `unitPoissonKernel v x` in terms
of Komarov's Section 2 threshold function `komarovT ρ h`, formalizing Lemma 1
and Lemma 2 from Mikhail A. Komarov, *A Newman type bound for
$L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the unit
circle* (`arXiv:2209.06689`, `main.tex`, Section 2, lines 367–454).

## Main declarations

* `lemma1EndpointMinus`, `lemma1EndpointPlus`, `lemma1Segment`, `lemma1StarSegment`: the
  level-set segment `S(h) = [x_-, x_+]` and the uniform core segment `S^*` from Lemma 1.
* `lemma1Segment_subset_Ioo`, `lemma1_poisson_ge`: on `S(h)`, `h ≤ unitPoissonKernel v x`
  whenever `‖v‖ = 1` and `komarovT ρ h ≤ v.re` (Lemma 1, part 1).
* `lemma1StarSegment_subset`, `lemma1StarSegment_gt_one_sub_three_mul`,
  `lemma1StarSegment_subset_Ioo_zero_one`, `lemma1_volume_SStar_gt`: inclusion `S^* ⊆ S(h)`,
  pointwise bound `1 - 3 * ρ < x`, containment `S^* ⊆ (0, 1)`, and Lebesgue measure lower bound
  `5 * ρ / 4 < volume.real S^*` (Lemma 1, part 2).
* `lemma2_poisson_lt`: endpoint upper bound `unitPoissonKernel v x < s` whenever `‖v‖ = 1`,
  `|v.re| < komarovT ρ h`, `0 < s < 4 * h / (3 * ρ)`, and `1 - 3 * s * ρ / (4 * h) ≤ |x|`
  (Lemma 2).

## Source correspondence

* `main.tex`, Section 2 (`lines 367–425`):
  `lemma1EndpointMinus`, `lemma1EndpointPlus`, `lemma1Segment`, `lemma1StarSegment`,
  `lemma1Segment_subset_Ioo`, `lemma1_poisson_ge`, `lemma1StarSegment_subset`,
  `lemma1StarSegment_gt_one_sub_three_mul`, `lemma1StarSegment_subset_Ioo_zero_one`,
  `lemma1_volume_SStar_gt`.
* `main.tex`, Section 2 (`lines 429–454`): `lemma2_poisson_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06689

open scoped Real

section Lemma1Definitions

/-- Left endpoint `x_-(h) = (√(h^2 - 2 ρ h + ρ^2 h^2) - (1 - ρ h)) / (h + 1)` of Komarov's
Lemma 1 level-set segment `S(h)`. -/
noncomputable def lemma1EndpointMinus (ρ h : ℝ) : ℝ :=
  (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) - (1 - ρ * h)) / (h + 1)

/-- Definitional unfolding of `lemma1EndpointMinus`. -/
theorem lemma1EndpointMinus_def (ρ h : ℝ) :
    lemma1EndpointMinus ρ h =
      (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) - (1 - ρ * h)) / (h + 1) := by
  rw [lemma1EndpointMinus]

/-- Evaluation lemma for `lemma1EndpointMinus`. -/
@[simp, grind =]
theorem lemma1EndpointMinus_apply (ρ h : ℝ) :
    lemma1EndpointMinus ρ h =
      (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) - (1 - ρ * h)) / (h + 1) := by
  rw [lemma1EndpointMinus]

/-- Right endpoint `x_+(h) = (√(h^2 - 2 ρ h + ρ^2 h^2) + (1 - ρ h)) / (h + 1)` of Komarov's
Lemma 1 level-set segment `S(h)`. -/
noncomputable def lemma1EndpointPlus (ρ h : ℝ) : ℝ :=
  (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) + (1 - ρ * h)) / (h + 1)

/-- Definitional unfolding of `lemma1EndpointPlus`. -/
theorem lemma1EndpointPlus_def (ρ h : ℝ) :
    lemma1EndpointPlus ρ h =
      (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) + (1 - ρ * h)) / (h + 1) := by
  rw [lemma1EndpointPlus]

/-- Evaluation lemma for `lemma1EndpointPlus`. -/
@[simp, grind =]
theorem lemma1EndpointPlus_apply (ρ h : ℝ) :
    lemma1EndpointPlus ρ h =
      (Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) + (1 - ρ * h)) / (h + 1) := by
  rw [lemma1EndpointPlus]

/-- Komarov's Lemma 1 level-set segment `S(h) = [x_-(h), x_+(h)]`. -/
noncomputable def lemma1Segment (ρ h : ℝ) : Set ℝ :=
  Set.Icc (lemma1EndpointMinus ρ h) (lemma1EndpointPlus ρ h)

/-- Definitional unfolding of `lemma1Segment`. -/
theorem lemma1Segment_def (ρ h : ℝ) :
    lemma1Segment ρ h = Set.Icc (lemma1EndpointMinus ρ h) (lemma1EndpointPlus ρ h) := by
  rw [lemma1Segment]

/-- Membership characterization for `lemma1Segment`. -/
@[simp, grind =]
theorem mem_lemma1Segment_iff (ρ h x : ℝ) :
    x ∈ lemma1Segment ρ h ↔ lemma1EndpointMinus ρ h ≤ x ∧ x ≤ lemma1EndpointPlus ρ h := by
  rw [lemma1Segment]
  exact Iff.rfl

/-- Komarov's `h`-independent core segment `S^* = [(√(1 - 3 ρ^2) - ρ) / (1 + 2 ρ), 1 - ρ]`
from Lemma 1. -/
noncomputable def lemma1StarSegment (ρ : ℝ) : Set ℝ :=
  Set.Icc ((Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ)) (1 - ρ)

/-- Definitional unfolding of `lemma1StarSegment`. -/
theorem lemma1StarSegment_def (ρ : ℝ) :
    lemma1StarSegment ρ = Set.Icc ((Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ)) (1 - ρ) := by
  rw [lemma1StarSegment]

/-- Membership characterization for `lemma1StarSegment`. -/
@[simp, grind =]
theorem mem_lemma1StarSegment_iff (ρ x : ℝ) :
    x ∈ lemma1StarSegment ρ ↔
      (Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ) ≤ x ∧ x ≤ 1 - ρ := by
  rw [lemma1StarSegment]
  exact Iff.rfl

end Lemma1Definitions

section Lemma1Helpers

private lemma mul_komarovT_eq_sqrt {ρ h : ℝ} (hρ₀ : 0 < ρ) (hh : 1 ≤ h) :
    h * komarovT ρ h = Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) := by
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hh_sq : 1 ≤ h ^ 2 := by nlinarith
  have hnonneg : 0 ≤ h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by
    have h1 : 0 ≤ (h - ρ) ^ 2 + ρ ^ 2 * (h ^ 2 - 1) := by positivity
    linarith
  have hT_nonneg : 0 ≤ komarovT ρ h := by
    rw [komarovT_def]
    exact Real.sqrt_nonneg _
  have hsq : (h * komarovT ρ h) ^ 2 = h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by
    rw [mul_pow, sq_komarovT_eq hρ₀.le hh]
    field_simp [hh_pos.ne']
    ring
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq hnonneg (mul_nonneg hh_pos.le hT_nonneg)]
  nlinarith [hsq]

private lemma one_sub_mul_le_sqrt_radicand {ρ h : ℝ} (hh : 1 ≤ h) :
    1 - ρ * h ≤ Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) := by
  have hh_sq : 1 ≤ h ^ 2 := by nlinarith
  have hsq : (1 - ρ * h) ^ 2 ≤ h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by nlinarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma sqrt_radicand_lt_mul_one_add {ρ h : ℝ} (hρ₀ : 0 < ρ) (hh : 1 ≤ h) :
    Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2) < h * (1 + ρ) := by
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith [mul_pos hρ₀ hh_pos]

private lemma sqrt_one_sub_le_one_sub_half {t : ℝ} (ht : t ≤ 1) :
    Real.sqrt (1 - t) ≤ 1 - t / 2 := by
  have hsq : Real.sqrt (1 - t) ^ 2 ≤ (1 - t / 2) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg t]
  nlinarith [Real.sqrt_nonneg (1 - t)]

end Lemma1Helpers

section Lemma1

/-- For `0 < ρ ≤ 1 / 4` and `h ∈ [1, (2 * ρ)⁻¹]`, the segment `lemma1Segment ρ h` lies inside
`(-1, 1)`. -/
theorem lemma1Segment_subset_Ioo {ρ h : ℝ} (hρ₀ : 0 < ρ) (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) :
    lemma1Segment ρ h ⊆ Set.Ioo (-1 : ℝ) 1 := by
  intro x hx
  rw [mem_lemma1Segment_iff] at hx
  have hh1 : 0 < h + 1 := by linarith [hh.1]
  have hlo : 0 ≤ lemma1EndpointMinus ρ h := by
    rw [lemma1EndpointMinus_def]
    exact div_nonneg (sub_nonneg.mpr (one_sub_mul_le_sqrt_radicand hh.1)) hh1.le
  have hhi : lemma1EndpointPlus ρ h < 1 := by
    rw [lemma1EndpointPlus_def, div_lt_one hh1]
    linarith [sqrt_radicand_lt_mul_one_add hρ₀ hh.1]
  exact ⟨by linarith, by linarith⟩

/-- Komarov's Lemma 1 (part 1): if `‖v‖ = 1`, `0 < ρ ≤ 1 / 4`, `h ∈ [1, (2 * ρ)⁻¹]`, and
`komarovT ρ h ≤ v.re`, then `h ≤ unitPoissonKernel v x` for every `x ∈ lemma1Segment ρ h`. -/
theorem lemma1_poisson_ge {v : ℂ} (hv : ‖v‖ = 1) {ρ h : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4)
    (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) (hv_re : komarovT ρ h ≤ v.re)
    {x : ℝ} (hx : x ∈ lemma1Segment ρ h) :
    h ≤ unitPoissonKernel v x := by
  have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := lemma1Segment_subset_Ioo hρ₀ hh hx
  have hxv : (x : ℂ) ≠ v := by
    intro h_eq
    have hnorm : ‖(x : ℂ)‖ = 1 := h_eq ▸ hv
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact (abs_lt.mpr hx_ioo).ne hnorm
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  have hh1 : 0 < h + 1 := by linarith
  rw [unitPoissonKernel_ge_iff_sq_le hv hh_pos hxv]
  set R : ℝ := Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2)
  have hR_eq : h * komarovT ρ h = R := mul_komarovT_eq_sqrt hρ₀ hh.1
  have hR_le_hd : R ≤ h * v.re := by
    rw [← hR_eq]
    exact mul_le_mul_of_nonneg_left hv_re hh_pos.le
  have hR_ge : 1 - ρ * h ≤ R := one_sub_mul_le_sqrt_radicand hh.1
  have hR_sq : R ^ 2 = h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by
    rw [Real.sq_sqrt]
    nlinarith [hh.1, hρ₀, hρ₁]
  rw [mem_lemma1Segment_iff, lemma1EndpointMinus_def, lemma1EndpointPlus_def] at hx
  have hx_lo : R - (1 - ρ * h) ≤ (h + 1) * x := by
    have := (div_le_iff₀ hh1).mp hx.1
    linarith
  have hx_hi : (h + 1) * x ≤ R + (1 - ρ * h) := by
    have := (le_div_iff₀ hh1).mp hx.2
    linarith
  have habs_sq : ((h + 1) * x - h * v.re) ^ 2 ≤ (h * v.re - R + (1 - ρ * h)) ^ 2 := by
    nlinarith
  have hkey : (h * v.re - R + (1 - ρ * h)) ^ 2 ≤ h ^ 2 * (v.re ^ 2 - 1) + 1 := by
    have hfactor :
        (h ^ 2 * (v.re ^ 2 - 1) + 1) - (h * v.re - R + (1 - ρ * h)) ^ 2 =
          2 * (h * v.re - R) * (R - (1 - ρ * h)) +
            (R ^ 2 - (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2)) := by ring
    have hprod : 0 ≤ 2 * (h * v.re - R) * (R - (1 - ρ * h)) := by nlinarith
    linarith [hfactor, hprod, hR_sq]
  have hrew :
      (x - h * v.re / (h + 1)) ^ 2 = ((h + 1) * x - h * v.re) ^ 2 / (h + 1) ^ 2 := by
    field_simp [hh1.ne']
  rw [hrew]
  exact div_le_div_of_nonneg_right (habs_sq.trans hkey) (sq_nonneg _)

/-- Komarov's Lemma 1 (part 2, inclusion `\label{S*}`): for `0 < ρ ≤ 1 / 4` and
`h ∈ [1, (2 * ρ)⁻¹]`, the core segment `lemma1StarSegment ρ` is contained in
`lemma1Segment ρ h`. -/
theorem lemma1StarSegment_subset {ρ h : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4)
    (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) :
    lemma1StarSegment ρ ⊆ lemma1Segment ρ h := by
  intro x hx
  rw [mem_lemma1StarSegment_iff] at hx
  rw [mem_lemma1Segment_iff, lemma1EndpointMinus_def, lemma1EndpointPlus_def]
  have hh1 : 0 < h + 1 := by linarith [hh.1]
  have h2ρ1 : 0 < 1 + 2 * ρ := by linarith
  have h2ρh : 2 * ρ * h ≤ 1 := by
    have h2 : h ≤ 1 / (2 * ρ) := by simpa only [one_div] using hh.2
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp h2
    linarith
  set R : ℝ := Real.sqrt (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2)
  set S₀ : ℝ := Real.sqrt (1 - 3 * ρ ^ 2)
  have hR_sq : R ^ 2 = h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by
    rw [Real.sq_sqrt]
    nlinarith [hh.1]
  have hS₀_sq : S₀ ^ 2 = 1 - 3 * ρ ^ 2 := by
    rw [Real.sq_sqrt]
    nlinarith
  have hleft : (R - (1 - ρ * h)) / (h + 1) ≤ (S₀ - ρ) / (1 + 2 * ρ) := by
    rw [div_le_div_iff₀ hh1 h2ρ1]
    have hlin : (1 - ρ * h) * (1 + 2 * ρ) - ρ * (h + 1) = (1 + ρ) * (1 - 2 * ρ * h) := by ring
    suffices hgoal : R * (1 + 2 * ρ) ≤ S₀ * (h + 1) + (1 + ρ) * (1 - 2 * ρ * h) by linarith
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hS₀_nonneg : 0 ≤ S₀ := Real.sqrt_nonneg _
    have hrhs_nonneg : 0 ≤ S₀ * (h + 1) + (1 + ρ) * (1 - 2 * ρ * h) := by nlinarith
    have hpoly :
        (S₀ * (h + 1) + (1 + ρ) * (1 - 2 * ρ * h)) ^ 2 - (R * (1 + 2 * ρ)) ^ 2 =
          2 * (h + 1) * (1 - 2 * ρ * h) * (S₀ * (1 + ρ) + (1 + ρ - ρ ^ 2)) +
            (S₀ ^ 2 - (1 - 3 * ρ ^ 2)) * (h + 1) ^ 2 -
            (R ^ 2 - (h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2)) * (1 + 2 * ρ) ^ 2 := by ring
    have hpos_term :
        0 ≤ 2 * (h + 1) * (1 - 2 * ρ * h) * (S₀ * (1 + ρ) + (1 + ρ - ρ ^ 2)) := by
      have h1 : 0 ≤ 1 - 2 * ρ * h := by linarith
      have hquad : 0 ≤ 1 + ρ - ρ ^ 2 := by nlinarith
      have h2 : 0 ≤ S₀ * (1 + ρ) + (1 + ρ - ρ ^ 2) := by nlinarith
      positivity
    rw [hS₀_sq, hR_sq] at hpoly
    have hsq_le : (R * (1 + 2 * ρ)) ^ 2 ≤ (S₀ * (h + 1) + (1 + ρ) * (1 - 2 * ρ * h)) ^ 2 := by
      linarith [hpoly, hpos_term]
    nlinarith
  have hright : 1 - ρ ≤ (R + (1 - ρ * h)) / (h + 1) := by
    rw [le_div_iff₀ hh1]
    suffices hgoal : h - ρ ≤ R by linarith
    have hh_sq : 1 ≤ h ^ 2 := by nlinarith [hh.1]
    have hsq : (h - ρ) ^ 2 ≤ h ^ 2 - 2 * ρ * h + ρ ^ 2 * h ^ 2 := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨hleft.trans hx.1, hx.2.trans hright⟩

/-- Every point `x ∈ lemma1StarSegment ρ` satisfies `1 - 3 * ρ < x` for `0 < ρ ≤ 1 / 4`. -/
theorem lemma1StarSegment_gt_one_sub_three_mul {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4)
    {x : ℝ} (hx : x ∈ lemma1StarSegment ρ) :
    1 - 3 * ρ < x := by
  rw [mem_lemma1StarSegment_iff] at hx
  have h2ρ1 : 0 < 1 + 2 * ρ := by linarith
  have hlt_left : 1 - 3 * ρ < (Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ) := by
    rw [lt_div_iff₀ h2ρ1]
    suffices hsqrt : 1 - 6 * ρ ^ 2 < Real.sqrt (1 - 3 * ρ ^ 2) by linarith
    have hpos : 0 < 1 - 6 * ρ ^ 2 := by nlinarith
    rw [Real.lt_sqrt hpos.le]
    have h4ρ2 : 4 * ρ ^ 2 < 1 := by nlinarith
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ₀
    nlinarith
  exact hlt_left.trans_le hx.1

/-- For `0 < ρ ≤ 1 / 4`, the core segment `lemma1StarSegment ρ` lies inside `(0, 1)`. -/
theorem lemma1StarSegment_subset_Ioo_zero_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4) :
    lemma1StarSegment ρ ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hgt : 1 - 3 * ρ < x := lemma1StarSegment_gt_one_sub_three_mul hρ₀ hρ₁ hx
  rw [mem_lemma1StarSegment_iff] at hx
  exact ⟨by linarith, by linarith⟩

/-- Komarov's Lemma 1 (part 2, measure bound `\label{S*}`): for `0 < ρ ≤ 1 / 4`,
`5 * ρ / 4 < MeasureTheory.volume.real (lemma1StarSegment ρ)`. -/
theorem lemma1_volume_SStar_gt {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4) :
    (5 * ρ / 4 : ℝ) < MeasureTheory.volume.real (lemma1StarSegment ρ) := by
  have h2ρ1 : 0 < 1 + 2 * ρ := by linarith
  have hsqrt_lt : Real.sqrt (1 - 3 * ρ ^ 2) < 1 - 3 * ρ ^ 2 / 2 := by
    have hrhs_pos : 0 < 1 - 3 * ρ ^ 2 / 2 := by nlinarith
    rw [Real.sqrt_lt' hrhs_pos]
    have hρ4_pos : 0 < ρ ^ 4 := pow_pos hρ₀ 4
    nlinarith
  have hle_endpoints : (Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ) ≤ 1 - ρ := by
    rw [div_le_iff₀ h2ρ1]
    nlinarith
  rw [lemma1StarSegment_def, Real.volume_real_Icc_of_le hle_endpoints]
  have hdiff_gt :
      ρ * (4 - ρ) / (2 + 4 * ρ) <
        (1 - ρ) - (Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ) := by
    rw [lt_sub_iff_add_lt, div_add_div _ _ (by positivity) h2ρ1.ne', div_lt_iff₀ (by positivity)]
    nlinarith [hsqrt_lt]
  have hquad_ge : 5 * ρ / 4 ≤ ρ * (4 - ρ) / (2 + 4 * ρ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact hquad_ge.trans_lt hdiff_gt

end Lemma1

section Lemma2

/-- Komarov's Lemma 2: if `‖v‖ = 1`, `0 < ρ ≤ 1 / 4`,
`h ∈ [1, (2 * ρ)⁻¹]`, `|v.re| < komarovT ρ h`, `0 < s < 4 * h / (3 * ρ)`, and `x ∈ [-1, 1]`
satisfies `1 - 3 * s * ρ / (4 * h) ≤ |x|`, then `unitPoissonKernel v x < s`. -/
theorem lemma2_poisson_lt {v : ℂ} (hv : ‖v‖ = 1) {ρ h : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 4)
    (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) (hv_re : |v.re| < komarovT ρ h)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 4 * h / (3 * ρ))
    {x : ℝ} (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) (hx_end : 1 - 3 * s * ρ / (4 * h) ≤ |x|) :
    unitPoissonKernel v x < s := by
  have _ := hρ₁
  have _ := hs₁
  have _ := hx_icc
  by_contra! hle
  have hT_lt_one : komarovT ρ h < 1 := komarovT_lt_one hh
  have hxv : (x : ℂ) ≠ v := by
    intro h_eq
    have hnorm : ‖(x : ℂ)‖ = 1 := h_eq ▸ hv
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hre_eq : v.re = x := by
      have := congrArg Complex.re h_eq
      simpa using this.symm
    rw [hre_eq, hnorm] at hv_re
    linarith
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  have hs1 : 0 < s + 1 := by linarith
  have hsq_le :
      (x - s * v.re / (s + 1)) ^ 2 ≤ (s ^ 2 * (v.re ^ 2 - 1) + 1) / (s + 1) ^ 2 :=
    (unitPoissonKernel_ge_iff_sq_le hv hs₀ hxv).mp hle
  have h2ρh : 2 * ρ * h ≤ 1 := by
    have h2 : h ≤ 1 / (2 * ρ) := by simpa only [one_div] using hh.2
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp h2
    linarith
  have hρ_sq_le : ρ ^ 2 ≤ ρ / (2 * h) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h2ρh, hρ₀]
  have hre_sq_lt : v.re ^ 2 < 1 - 3 * ρ / (2 * h) := by
    have h1 : v.re ^ 2 < komarovT ρ h ^ 2 := by
      rw [← sq_abs v.re]
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _),
        abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hv_re)]; exact hv_re)
    rw [sq_komarovT_eq hρ₀.le hh.1] at h1
    have hdiv_eq : ρ / (2 * h) - 2 * ρ / h = -(3 * ρ / (2 * h)) := by ring
    linarith
  by_cases hcase : 2 * h < 3 * s ^ 2 * ρ
  · have hnum_neg : s ^ 2 * (v.re ^ 2 - 1) + 1 < 0 := by
      have h2 : 1 < 3 * s ^ 2 * ρ / (2 * h) := (one_lt_div (by positivity)).mpr hcase
      have h3 : s ^ 2 * (v.re ^ 2 - 1) < s ^ 2 * (-(3 * ρ / (2 * h))) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hs₀)
      have h4 : s ^ 2 * (-(3 * ρ / (2 * h))) = -(3 * s ^ 2 * ρ / (2 * h)) := by ring
      linarith
    have hrhs_neg : (s ^ 2 * (v.re ^ 2 - 1) + 1) / (s + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hs1)
    linarith [sq_nonneg (x - s * v.re / (s + 1))]
  · push Not at hcase
    have ht1_le : 3 * ρ / (2 * h) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [h2ρh, hρ₀, hh.1]
    have ht2_le : 3 * s ^ 2 * ρ / (2 * h) ≤ 1 :=
      (div_le_one (by positivity)).mpr hcase
    have hnum_lt : s ^ 2 * (v.re ^ 2 - 1) + 1 < 1 - 3 * s ^ 2 * ρ / (2 * h) := by
      have h3 : s ^ 2 * (v.re ^ 2 - 1) < s ^ 2 * (-(3 * ρ / (2 * h))) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hs₀)
      have h4 : s ^ 2 * (-(3 * ρ / (2 * h))) = -(3 * s ^ 2 * ρ / (2 * h)) := by ring
      linarith
    have hsq1 :
        (x - s * v.re / (s + 1)) ^ 2 <
          (Real.sqrt (1 - 3 * s ^ 2 * ρ / (2 * h)) / (s + 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      exact hsq_le.trans_lt (div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos hs1))
    have habs1 : |x - s * v.re / (s + 1)| < Real.sqrt (1 - 3 * s ^ 2 * ρ / (2 * h)) / (s + 1) := by
      have hrhs_nonneg : 0 ≤ Real.sqrt (1 - 3 * s ^ 2 * ρ / (2 * h)) / (s + 1) := by positivity
      rw [abs_lt]
      exact ⟨by nlinarith, by nlinarith⟩
    have habs_re : |v.re| < Real.sqrt (1 - 3 * ρ / (2 * h)) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      exact hre_sq_lt
    have habs2 : |s * v.re / (s + 1)| < s * Real.sqrt (1 - 3 * ρ / (2 * h)) / (s + 1) := by
      rw [abs_div, abs_mul, abs_of_pos hs₀, abs_of_pos hs1, div_lt_div_iff_of_pos_right hs1]
      exact mul_lt_mul_of_pos_left habs_re hs₀
    have htri : |x| ≤ |x - s * v.re / (s + 1)| + |s * v.re / (s + 1)| := by
      simpa using abs_add_le (x - s * v.re / (s + 1)) (s * v.re / (s + 1))
    have hsqrt1 :
        Real.sqrt (1 - 3 * ρ / (2 * h)) ≤ 1 - 3 * ρ / (4 * h) := by
      have := sqrt_one_sub_le_one_sub_half ht1_le
      have heq : 1 - 3 * ρ / (2 * h) / 2 = 1 - 3 * ρ / (4 * h) := by ring
      linarith
    have hsqrt2 :
        Real.sqrt (1 - 3 * s ^ 2 * ρ / (2 * h)) ≤ 1 - 3 * s ^ 2 * ρ / (4 * h) := by
      have := sqrt_one_sub_le_one_sub_half ht2_le
      have heq : 1 - 3 * s ^ 2 * ρ / (2 * h) / 2 = 1 - 3 * s ^ 2 * ρ / (4 * h) := by ring
      linarith
    have hcomb :
        (Real.sqrt (1 - 3 * s ^ 2 * ρ / (2 * h)) + s * Real.sqrt (1 - 3 * ρ / (2 * h))) / (s + 1) ≤
          1 - 3 * s * ρ / (4 * h) := by
      rw [div_le_iff₀ hs1]
      have hmul_s :
          s * Real.sqrt (1 - 3 * ρ / (2 * h)) ≤ s * (1 - 3 * ρ / (4 * h)) :=
        mul_le_mul_of_nonneg_left hsqrt1 hs₀.le
      have halg :
          (1 - 3 * s ^ 2 * ρ / (4 * h)) + s * (1 - 3 * ρ / (4 * h)) =
            (1 - 3 * s * ρ / (4 * h)) * (s + 1) := by ring
      linarith
    have hx_lt : |x| < 1 - 3 * s * ρ / (4 * h) := by
      have hadd := add_lt_add habs1 habs2
      rw [← add_div] at hadd
      exact htri.trans_lt (hadd.trans_le hcomb)
    linarith

end Lemma2

end Papers.arxiv_2209_06689

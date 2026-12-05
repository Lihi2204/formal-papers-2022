module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Constant sign Green's function of a second order perturbed periodic
   problem", arXiv:2201.09843, https://arxiv.org/abs/2201.09843. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09843.GeneralDelta1Neg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 5 (Part II): Positivity Regions and the `δ₂ = 0` Corollary

This module formalizes Sections 5.4 and 5.5 of `arXiv:2201.09843v1`:
- Sharp characterization of strict positivity of `G_{M, δ₁, δ₂}` for `M = m² > 0`, `m ∈ (0, π)`,
  and `δ₂ ∈ (g(M), M)` (Theorem 5.6, , `greenFun_pos_iff_of_pos`).
- Sharp characterization of strict positivity of `G_{M, δ₁, δ₂}` for `M = -m² < 0`, `m > 0`,
  and `δ₂ ∈ (g(M), M)` (Theorem 5.7, `Cabada-Somoza-Yousfi.tex:867-875`,
  `greenFun_pos_iff_of_neg`).
- Sharp characterization of strict positivity of `G_{0, δ₁, δ₂}` for `δ₂ ∈ (-8, 0)`
  (Theorem 5.8, `Cabada-Somoza-Yousfi.tex:919-928`, `greenFun_zero_pos_iff`).
- Particular case `δ₂ = 0` for `M ≠ 0` (Corollary 5.9, ,
  `greenFun_delta2_zero_pos_iff` and `greenFun_delta2_zero_neg_iff`, with the sign-corrected
  positive denominator `e^m - 1` in item 2) and counterexample `erratum_cor5_9_counterexample`.
- Non-vacuity witnesses (`nonvacuous_pos_region_witness`, `nonvacuous_neg_region_witness`) on
  interior parameter triples `(M, δ₁, δ₂)`.

## Main declarations

* `Papers.arxiv_2201_09843.greenFun_pos_iff_of_pos`
* `Papers.arxiv_2201_09843.greenFun_pos_iff_of_neg`
* `Papers.arxiv_2201_09843.greenFun_zero_pos_iff`
* `Papers.arxiv_2201_09843.greenFun_delta2_zero_pos_iff`
* `Papers.arxiv_2201_09843.greenFun_delta2_zero_neg_iff`
* `Papers.arxiv_2201_09843.erratum_cor5_9_counterexample`
* `Papers.arxiv_2201_09843.nonvacuous_pos_region_witness`
* `Papers.arxiv_2201_09843.nonvacuous_neg_region_witness`

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- Theorem 5.6: `greenFun_pos_iff_of_pos`.
- Theorem 5.7 (`Cabada-Somoza-Yousfi.tex:867-875`): `greenFun_pos_iff_of_neg`.
- Theorem 5.8 (`Cabada-Somoza-Yousfi.tex:919-928`): `greenFun_zero_pos_iff`.
- Corollary 5.9: `greenFun_delta2_zero_pos_iff`, `greenFun_delta2_zero_neg_iff`,
  and `erratum_cor5_9_counterexample`.

## Formalization Notes

- Corollary 5.9, item 2 (`Cabada-Somoza-Yousfi.tex:972`) writes `2 m e^{m/2} / (1 - e^m) < 0`
  instead of `2 m e^{m/2} / (e^m - 1) > 0` for the upper bound on `|δ₁|`. See
  `README.md#formalization-notes` and `erratum_cor5_9_counterexample`.
-/

open Set

namespace Papers.arxiv_2201_09843

/-! ### 1. Auxiliary Trigonometric and Hyperbolic Extremum Lemmas -/

private theorem one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  field_simp
  nlinarith

private theorem one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hgt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  field_simp
  nlinarith

private theorem sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hge1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  refine div_nonneg ?_ (by norm_num)
  field_simp
  nlinarith

private theorem trig_half_shift_bounds {m x : ℝ} (hm : 0 < m) (hmpi : m < Real.pi)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (m / 2) ∧ Real.cos (m / 2) ≤ Real.cos (m * (1 / 2 - x)) ∧
      Real.cos (m * (1 / 2 - x)) ≤ 1 := by
  refine ⟨cos_half_pos_of_lt_pi hm hmpi, ?_, Real.cos_le_one _⟩
  have heq : Real.cos (m * (1 / 2 - x)) = Real.cos (m * |1 / 2 - x|) := by
    rcases le_total (1 / 2 : ℝ) x with hle | hle
    · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
    · rw [abs_of_nonneg (by linarith)]
  rw [heq]
  have habs : |1 / 2 - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)

private theorem cosh_le_cosh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hx_le : x ≤ y := (abs_le.mp hxy).2
  have hnx_le : -x ≤ y := by linarith [(abs_le.mp hxy).1]
  have hexp_x : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hx_le
  have hexp_nx : Real.exp (-x) ≤ Real.exp y := Real.exp_le_exp.mpr hnx_le
  have hprod : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp y - Real.exp (-x)) :=
    mul_nonneg (sub_nonneg.mpr hexp_x) (sub_nonneg.mpr hexp_nx)
  have hinv_x : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv_y : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-y)]

private theorem hyp_half_shift_bounds {m x : ℝ} (hm : 0 < m) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ Real.cosh (m * (1 / 2 - x)) ∧ Real.cosh (m * (1 / 2 - x)) ≤ Real.cosh (m / 2) := by
  refine ⟨one_le_cosh_real _, cosh_le_cosh_of_abs_le ?_⟩
  rw [abs_mul, abs_of_pos hm]
  have habs : |1 / 2 - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  nlinarith

private theorem trig_linear_comb_le_iff {m A B C₀ : ℝ}
    (hm0 : 0 < m) (hmpi : m < Real.pi) (hA : 0 < A) (hB : 0 ≤ B) :
    (∀ t ∈ Icc (0 : ℝ) 1, A * Real.cos (m * (1 / 2 - t)) - B * Real.sin (m * (1 / 2 - t)) < C₀) ↔
      if B * Real.cos (m / 2) ≤ A * Real.sin (m / 2) then
        Real.sqrt (A ^ 2 + B ^ 2) < C₀
      else
        A * Real.cos (m / 2) + B * Real.sin (m / 2) < C₀ := by
  have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm0 hmpi
  have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm0 hmpi
  set R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hR2 : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  set α : ℝ := Real.arccos (A / R)
  have hAR_pos : 0 < A / R := div_pos hA hR
  have hAR_le : A / R ≤ 1 := by
    rw [div_le_one hR]
    nlinarith [sq_nonneg B, sq_nonneg (R - A)]
  have hα_nonneg : 0 ≤ α := Real.arccos_nonneg _
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hAR_pos
  have hcosα : Real.cos α = A / R := Real.cos_arccos (by linarith) hAR_le
  have hsinα : Real.sin α = B / R := by
    rw [Real.sin_arccos]
    have h1 : 1 - (A / R) ^ 2 = (B / R) ^ 2 := by
      field_simp [hR.ne']
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hB hR.le)]
  have hrepr : ∀ θ : ℝ, A * Real.cos θ - B * Real.sin θ = R * Real.cos (θ + α) := fun θ ↦ by
    rw [Real.cos_add]
    have hA_eq : A = R * Real.cos α := by rw [hcosα]; field_simp [hR.ne']
    have hB_eq : B = R * Real.sin α := by rw [hsinα]; field_simp [hR.ne']
    rw [hA_eq, hB_eq]; ring
  have hcrit_iff : B * Real.cos (m / 2) ≤ A * Real.sin (m / 2) ↔ α ≤ m / 2 := by
    have hiff1 : B * Real.cos (m / 2) ≤ A * Real.sin (m / 2) ↔
        Real.sin α * Real.cos (m / 2) ≤ Real.cos α * Real.sin (m / 2) := by
      rw [hsinα, hcosα]
      have hdiv : (B / R) * Real.cos (m / 2) ≤ (A / R) * Real.sin (m / 2) ↔
          (B * Real.cos (m / 2)) / R ≤ (A * Real.sin (m / 2)) / R := by
        constructor <;> intro h <;> linarith [show (B / R) * Real.cos (m / 2) =
          (B * Real.cos (m / 2)) / R by ring, show (A / R) * Real.sin (m / 2) =
          (A * Real.sin (m / 2)) / R by ring]
      rw [hdiv, div_le_div_iff_of_pos_right hR]
    rw [hiff1]
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      have hsub_pos : 0 < α - m / 2 := by linarith
      have hsub_lt : α - m / 2 < Real.pi := by linarith
      have hsin_sub : 0 < Real.sin (α - m / 2) := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
      rw [Real.sin_sub] at hsin_sub
      linarith
    · intro hle
      have hsub_nonneg : 0 ≤ m / 2 - α := by linarith
      have hsub_le : m / 2 - α ≤ Real.pi := by linarith
      have hsin_sub : 0 ≤ Real.sin (m / 2 - α) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hsub_nonneg hsub_le
      rw [Real.sin_sub] at hsin_sub
      linarith
  split_ifs with hcond
  · have hα_le : α ≤ m / 2 := hcrit_iff.mp hcond
    constructor
    · intro hall
      set t₀ : ℝ := 1 / 2 + α / m
      have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by
        have h1 : 0 ≤ α / m := div_nonneg hα_nonneg hm0.le
        have h2 : α / m ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 2)]
          linarith
        dsimp [t₀]; constructor <;> linarith
      have hpt := hall t₀ ht₀
      rw [hrepr] at hpt
      have e : m * (1 / 2 - t₀) + α = 0 := by
        dsimp [t₀]; field_simp [hm0.ne']; ring
      rw [e, Real.cos_zero, mul_one] at hpt
      exact hpt
    · intro hRC t _
      rw [hrepr]
      have hle1 : R * Real.cos (m * (1 / 2 - t) + α) ≤ R * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) hR.le
      linarith
  · push Not at hcond
    have hα_gt : m / 2 < α := by
      by_contra hle
      exact (not_le.mpr hcond) (hcrit_iff.mpr (not_lt.mp hle))
    have hend : A * Real.cos (m / 2) + B * Real.sin (m / 2) = R * Real.cos (α - m / 2) := by
      have h := hrepr (-(m / 2))
      have hcos_neg : Real.cos (-(m / 2)) = Real.cos (m / 2) := Real.cos_neg _
      have hsin_neg : Real.sin (-(m / 2)) = -Real.sin (m / 2) := Real.sin_neg _
      have hsub_eq : -(m / 2) + α = α - m / 2 := by ring
      rw [hcos_neg, hsin_neg, hsub_eq] at h
      linarith
    rw [hend]
    constructor
    · intro hall
      have hpt := hall 1 ⟨zero_le_one, le_rfl⟩
      rw [hrepr] at hpt
      have e : m * (1 / 2 - 1) + α = α - m / 2 := by ring
      rwa [e] at hpt
    · intro hRC t ht
      rw [hrepr]
      have harg_ge : α - m / 2 ≤ m * (1 / 2 - t) + α := by nlinarith [ht.2]
      have harg_le : m * (1 / 2 - t) + α ≤ Real.pi := by nlinarith [ht.1]
      have hcos_le : Real.cos (m * (1 / 2 - t) + α) ≤ Real.cos (α - m / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) harg_le harg_ge
      have hmul : R * Real.cos (m * (1 / 2 - t) + α) ≤ R * Real.cos (α - m / 2) :=
        mul_le_mul_of_nonneg_left hcos_le hR.le
      linarith

private theorem hyp_linear_comb_gt_iff {m A B C₀ : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hB : 0 ≤ B) (hC0 : 0 ≤ C₀) :
    (∀ t ∈ Icc (0 : ℝ) 1, C₀ < A * Real.cosh (m * (1 / 2 - t)) + B * Real.sinh (m * (1 / 2 - t))) ↔
      if A * Real.sinh (m / 2) ≤ B * Real.cosh (m / 2) then
        C₀ < A * Real.cosh (m / 2) - B * Real.sinh (m / 2)
      else
        C₀ < Real.sqrt (A ^ 2 - B ^ 2) := by
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hch : 1 < Real.cosh (m / 2) := one_lt_cosh_of_pos (by positivity)
  split_ifs with hcond
  · constructor
    · intro hall
      have hpt := hall 1 ⟨zero_le_one, le_rfl⟩
      have e : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e, Real.cosh_neg, Real.sinh_neg] at hpt
      linarith
    · intro hlt t ht
      set u : ℝ := m * (1 - t)
      have hu_nonneg : 0 ≤ u := mul_nonneg hm.le (sub_nonneg.mpr ht.2)
      have harg : m * (1 / 2 - t) = -(m / 2) + u := by dsimp [u]; ring
      rw [harg, Real.cosh_add, Real.sinh_add, Real.cosh_neg, Real.sinh_neg]
      have hdecomp :
          A * (Real.cosh (m / 2) * Real.cosh u + -Real.sinh (m / 2) * Real.sinh u) +
            B * (-Real.sinh (m / 2) * Real.cosh u + Real.cosh (m / 2) * Real.sinh u) =
          (A * Real.cosh (m / 2) - B * Real.sinh (m / 2)) * Real.cosh u +
            (B * Real.cosh (m / 2) - A * Real.sinh (m / 2)) * Real.sinh u := by ring
      rw [hdecomp]
      have hcu : 1 ≤ Real.cosh u := one_le_cosh_real u
      have hsu : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu_nonneg
      have hc1 : 0 < A * Real.cosh (m / 2) - B * Real.sinh (m / 2) := by linarith
      nlinarith
  · push Not at hcond
    have hsh_lt_ch : Real.sinh (m / 2) < Real.cosh (m / 2) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp (-(m / 2)) := Real.exp_pos _
      linarith
    have hBA : B < A := by nlinarith
    set R : ℝ := Real.sqrt (A ^ 2 - B ^ 2)
    have hR2 : R ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt (by nlinarith)
    have hR : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
    have hAB_pos : 0 < A + B := by linarith
    have hAmB_pos : 0 < A - B := by linarith
    set α : ℝ := Real.log ((A + B) / R)
    have hexpα : Real.exp α = (A + B) / R := Real.exp_log (div_pos hAB_pos hR)
    have hexp_negα : Real.exp (-α) = (A - B) / R := by
      rw [Real.exp_neg, hexpα]
      field_simp [hR.ne', hAB_pos.ne']
      linarith
    have hcoshα : Real.cosh α = A / R := by
      rw [Real.cosh_eq, hexpα, hexp_negα]
      field_simp [hR.ne']; ring
    have hsinhα : Real.sinh α = B / R := by
      rw [Real.sinh_eq, hexpα, hexp_negα]
      field_simp [hR.ne']; ring
    have hrepr : ∀ θ : ℝ, A * Real.cosh θ + B * Real.sinh θ = R * Real.cosh (θ + α) := fun θ ↦ by
      rw [Real.cosh_add]
      have hA_eq : A = R * Real.cosh α := by rw [hcoshα]; field_simp [hR.ne']
      have hB_eq : B = R * Real.sinh α := by rw [hsinhα]; field_simp [hR.ne']
      rw [hA_eq, hB_eq]; ring
    have hα_nonneg : 0 ≤ α := by
      apply Real.log_nonneg
      rw [one_le_div hR]
      nlinarith
    have hα_lt : α < m / 2 := by
      have h2α_lt : 2 * α < m := by
        rw [← Real.exp_lt_exp]
        have he2 : Real.exp (2 * α) = Real.exp α * Real.exp α := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he2, hexpα]
        have hquot : ((A + B) / R) * ((A + B) / R) = (A + B) / (A - B) := by
          field_simp [hR.ne', hAmB_pos.ne']
          linarith
        rw [hquot, div_lt_iff₀ hAmB_pos]
        have hexpm : Real.exp m = Real.cosh (m / 2) ^ 2 + Real.sinh (m / 2) ^ 2 +
            2 * Real.cosh (m / 2) * Real.sinh (m / 2) := by
          have e1 : m = m / 2 + m / 2 := by ring
          rw [e1, Real.exp_add, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
          field_simp [Real.exp_ne_zero (m / 2)]
          ring
        have hid : Real.cosh (m / 2) ^ 2 - Real.sinh (m / 2) ^ 2 = 1 :=
          Real.cosh_sq_sub_sinh_sq (m / 2)
        nlinarith [sq_pos_of_pos hsh]
      linarith
    constructor
    · intro hall
      set t₀ : ℝ := 1 / 2 + α / m
      have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by
        have h1 : 0 ≤ α / m := div_nonneg hα_nonneg hm.le
        have h2 : α / m ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
          linarith
        dsimp [t₀]; constructor <;> linarith
      have hpt := hall t₀ ht₀
      rw [hrepr] at hpt
      have e : m * (1 / 2 - t₀) + α = 0 := by
        dsimp [t₀]; field_simp [hm.ne']; ring
      rw [e, Real.cosh_zero, mul_one] at hpt
      exact hpt
    · intro hCR t _
      rw [hrepr]
      have hge1 : R * 1 ≤ R * Real.cosh (m * (1 / 2 - t) + α) :=
        mul_le_mul_of_nonneg_left (one_le_cosh_real _) hR.le
      linarith

/-! ### 2. Sharp Positivity Characterization for `M = m² > 0` (Theorem 5.6) -/

private theorem greenFun_pos_iff_of_pos_nonneg {m δ₁ δ₂ : ℝ}
    (hm0 : 0 < m) (hmpi : m < Real.pi)
    (hδ₂_gt : posLowerBound (m ^ 2) < δ₂) (hδ₂_lt : δ₂ < m ^ 2) (hδ₁ : 0 ≤ δ₁) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ δ₂ t s) ↔
      if posSplitBound (m ^ 2) < δ₂ then
        δ₁ < m * (Real.cos (m / 2) / Real.sin (m / 2))
      else
        δ₁ < Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) / m := by
  have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm0 hmpi
  have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm0 hmpi
  have hcos1 : Real.cos (m / 2) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (m / 2), sq_pos_of_pos hsin]
  have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 - δ₂ := by linarith
  have hdiag_iff :
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ δ₂ t s) ↔
      (∀ t ∈ Icc (0 : ℝ) 1,
        0 < (m ^ 2 - δ₂) * Real.cos (m / 2) +
          δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) := by
    constructor
    · intro hpos t ht
      have htt := hpos t ht t ht
      rw [greenFun_of_sq_pos hm0, greenFunPos_def] at htt
      simp only [le_refl, ↓reduceIte] at htt
      have e : m * (1 / 2 + t - t) = m / 2 := by ring
      rw [e] at htt
      have hfac := pos_of_mul_pos_right htt hpref.le
      have hmul := mul_pos hfac hmd
      have hsimp : (Real.cos (m / 2) +
          (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) / (m ^ 2 - δ₂)) *
          (m ^ 2 - δ₂) =
          (m ^ 2 - δ₂) * Real.cos (m / 2) +
          δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t)) := by
        field_simp [hmd.ne']; ring
      linarith
    · intro hall t ht s hs
      rw [greenFun_of_sq_pos hm0, greenFunPos_def]
      refine mul_pos hpref ?_
      have hcos_ge : Real.cos (m / 2) ≤
          (if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s))) := by
        split_ifs with hst
        · have heq : m * (1 / 2 + s - t) = m * (1 / 2 - (t - s)) := by ring
          rw [heq]
          exact (trig_half_shift_bounds hm0 hmpi ⟨by linarith, by linarith [ht.2, hs.1]⟩).2.1
        · push Not at hst
          have heq : m * (1 / 2 + t - s) = m * (1 / 2 - (s - t)) := by ring
          rw [heq]
          exact (trig_half_shift_bounds hm0 hmpi ⟨by linarith, by linarith [hs.2, ht.1]⟩).2.1
      have hquot_pos : 0 < Real.cos (m / 2) +
          (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) /
            (m ^ 2 - δ₂) := by
        have htop := hall t ht
        have hdiv := div_pos htop hmd
        have heq : ((m ^ 2 - δ₂) * Real.cos (m / 2) +
            δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) /
            (m ^ 2 - δ₂) =
            Real.cos (m / 2) +
            (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) /
              (m ^ 2 - δ₂) := by
          field_simp [hmd.ne']; ring
        linarith
      linarith
  rw [hdiag_iff]
  clear hdiag_iff
  rw [posSplitBound_of_sq_pos hm0]
  rcases le_or_gt 0 δ₂ with hδ₂_nonneg | hδ₂_neg
  · have hpos_sq : 0 < m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2 := by positivity
    have hsplit_lt : -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) < δ₂ :=
      lt_of_lt_of_le (neg_lt_zero.mpr hpos_sq) hδ₂_nonneg
    simp only [hsplit_lt, ↓reduceIte]
    constructor
    · intro hall
      have h1 := hall 1 ⟨zero_le_one, le_rfl⟩
      have e : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e, Real.cos_neg, Real.sin_neg] at h1
      rw [mul_div_assoc', lt_div_iff₀ hsin]
      nlinarith [sq_pos_of_pos hm0]
    · intro hlt t ht
      rw [mul_div_assoc', lt_div_iff₀ hsin] at hlt
      have h1 : m * δ₁ * Real.sin (m / 2) < m ^ 2 * Real.cos (m / 2) := by
        nlinarith [sq_pos_of_pos hm0]
      have hcos_t : Real.cos (m / 2) ≤ Real.cos (m * (1 / 2 - t)) :=
        (trig_half_shift_bounds hm0 hmpi ht).2.1
      have hsin_t : -Real.sin (m / 2) ≤ Real.sin (m * (1 / 2 - t)) := by
        rw [← Real.sin_neg]
        apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith [ht.1])
        nlinarith [ht.2]
      have hB : 0 ≤ m * δ₁ := by positivity
      nlinarith
  · set A : ℝ := -δ₂
    set B : ℝ := m * δ₁
    set C₀ : ℝ := (m ^ 2 - δ₂) * Real.cos (m / 2)
    have hA : 0 < A := by dsimp [A]; linarith
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hC₀ : 0 < C₀ := mul_pos hmd hcos
    have heq_comb :
        (∀ t ∈ Icc (0 : ℝ) 1,
          0 < (m ^ 2 - δ₂) * Real.cos (m / 2) +
            δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) ↔
        (∀ t ∈ Icc (0 : ℝ) 1,
          A * Real.cos (m * (1 / 2 - t)) - B * Real.sin (m * (1 / 2 - t)) < C₀) := by
      constructor <;> intro h t ht <;> have := h t ht <;> dsimp [A, B, C₀] at * <;> linarith
    rw [heq_comb, trig_linear_comb_le_iff hm0 hmpi hA hB]
    have hdisc_pos : 0 < -(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2 := by
      rw [posLowerBound_of_sq_pos hm0] at hδ₂_gt
      have hsub1 : 0 < 1 - Real.cos (m / 2) := by linarith
      rw [div_lt_iff₀ hsub1] at hδ₂_gt
      have hlin : -δ₂ < (m ^ 2 - δ₂) * Real.cos (m / 2) := by linarith
      nlinarith
    have hR_iff : Real.sqrt (A ^ 2 + B ^ 2) < C₀ ↔
        δ₁ < Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) / m := by
      rw [lt_div_iff₀ hm0]
      constructor
      · intro hlt
        have h1 : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 < C₀ ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hC₀]; exact hlt)
        have hsq : A ^ 2 + B ^ 2 < C₀ ^ 2 := by linarith
        have hsq2 : (δ₁ * m) ^ 2 < -(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2 := by
          dsimp [A, B, C₀] at hsq; linarith
        rw [← Real.sqrt_sq (mul_nonneg hδ₁ hm0.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq2
      · intro hlt
        have hsq2 : (δ₁ * m) ^ 2 < -(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2 := by
          have := Real.sq_sqrt hdisc_pos.le
          have hpos_r : 0 < Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) :=
            Real.sqrt_pos.mpr hdisc_pos
          nlinarith [mul_nonneg hδ₁ hm0.le]
        have hsq : A ^ 2 + B ^ 2 < C₀ ^ 2 := by
          dsimp [A, B, C₀]; linarith
        rw [← Real.sqrt_sq hC₀.le]
        exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hend_iff : A * Real.cos (m / 2) + B * Real.sin (m / 2) < C₀ ↔
        δ₁ < m * (Real.cos (m / 2) / Real.sin (m / 2)) := by
      dsimp [A, B, C₀]
      rw [mul_div_assoc', lt_div_iff₀ hsin]
      constructor
      · intro hlt
        nlinarith [sq_pos_of_pos hm0]
      · intro hlt
        nlinarith [sq_pos_of_pos hm0]
    have hpos_sin2 : 0 < Real.sin (m / 2) ^ 2 := sq_pos_of_pos hsin
    have hsplit_iff : -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) < δ₂ ↔
        (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) <
          m * (Real.cos (m / 2) / Real.sin (m / 2)) := by
      have hR_eq : m * (Real.cos (m / 2) / Real.sin (m / 2)) =
          (m * Real.cos (m / 2)) / Real.sin (m / 2) := by ring
      rw [hR_eq, lt_div_iff₀ hsin]
      have hrew : (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) * Real.sin (m / 2) <
          m * Real.cos (m / 2) ↔ -δ₂ * Real.sin (m / 2) ^ 2 < m ^ 2 * Real.cos (m / 2) ^ 2 := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hm0 hcos)]
        constructor <;> intro h <;> linarith [show -δ₂ * Real.sin (m / 2) * Real.sin (m / 2) =
          -δ₂ * Real.sin (m / 2) ^ 2 by ring, show m * Real.cos (m / 2) * (m * Real.cos (m / 2)) =
          m ^ 2 * Real.cos (m / 2) ^ 2 by ring]
      have hR2_eq : -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) =
          -(m ^ 2 * Real.cos (m / 2) ^ 2) / Real.sin (m / 2) ^ 2 := by ring
      rw [hrew, hR2_eq, div_lt_iff₀ hpos_sin2]
      constructor <;> intro h <;> linarith
    have hcond_iff : B * Real.cos (m / 2) ≤ A * Real.sin (m / 2) ↔
        δ₁ ≤ (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) := by
      dsimp [A, B]
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hm0 hcos)]
      constructor <;> intro h <;> linarith [show δ₁ * (m * Real.cos (m / 2)) =
        m * δ₁ * Real.cos (m / 2) by ring]
    have hrad_le_tan :
        Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) / m ≤
          (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) ↔
        δ₂ ≤ -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) := by
      set s : ℝ := Real.sin (m / 2)
      set c : ℝ := Real.cos (m / 2)
      have hs : 0 < s := hsin
      have hc : 0 < c := hcos
      have hid : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (m / 2)
      have hrew : Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) / m ≤
          (-δ₂ / m) * (s / c) ↔
          Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c ≤ -δ₂ * s := by
        rw [div_mul_div_comm, div_le_div_iff₀ hm0 (mul_pos hm0 hc)]
        constructor <;> intro h <;> nlinarith [hm0]
      rw [hrew]
      have hsq_iff :
          Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c ≤ -δ₂ * s ↔
          (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c ^ 2 ≤ (-δ₂ * s) ^ 2 := by
        have h1 : 0 ≤ Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c :=
          mul_nonneg (Real.sqrt_nonneg _) hc.le
        have h2 : 0 ≤ -δ₂ * s := mul_nonneg (by linarith) hs.le
        have hsq_r : Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) ^ 2 =
            -(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2 := Real.sq_sqrt hdisc_pos.le
        constructor
        · intro h
          have hpow := pow_le_pow_left₀ h1 h 2
          calc (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c ^ 2
              = (Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c) ^ 2 := by
                rw [mul_pow, hsq_r]
            _ ≤ (-δ₂ * s) ^ 2 := hpow
        · intro h
          have hpow : (Real.sqrt (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c) ^ 2 ≤
              (-δ₂ * s) ^ 2 := by rw [mul_pow, hsq_r]; exact h
          nlinarith
      rw [hsq_iff]
      have hpoly : (-(δ₂ ^ 2) + c ^ 2 * (m ^ 2 - δ₂) ^ 2) * c ^ 2 - (-δ₂ * s) ^ 2 =
          ((m ^ 2 - δ₂) * c ^ 2 - δ₂) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) := by
        linear_combination (-(δ₂ * c ^ 2 * m ^ 2) + δ₂ ^ 2 * c ^ 2) * hid
      have hpos_fac : 0 < (m ^ 2 - δ₂) * c ^ 2 - δ₂ := by
        nlinarith [sq_pos_of_pos hc]
      have hR2_eq : -(m ^ 2 * (c / s) ^ 2) = -(m ^ 2 * c ^ 2) / s ^ 2 := by ring
      rw [hR2_eq, le_div_iff₀ hpos_sin2]
      constructor
      · intro hle
        have hprod_le : ((m ^ 2 - δ₂) * c ^ 2 - δ₂) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) ≤ 0 := by
          linarith
        have hfac_le : m ^ 2 * c ^ 2 + δ₂ * s ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right hprod_le hpos_fac
        linarith
      · intro hle
        have hfac_le : m ^ 2 * c ^ 2 + δ₂ * s ^ 2 ≤ 0 := by linarith
        have hprod_le : ((m ^ 2 - δ₂) * c ^ 2 - δ₂) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos_fac.le hfac_le
        linarith
    by_cases hk : B * Real.cos (m / 2) ≤ A * Real.sin (m / 2) <;>
      by_cases hcrit : -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) < δ₂ <;>
      simp only [hk, hcrit, ↓reduceIte]
    · rw [hR_iff]
      have hgt_tan : (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) <
          Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) / m := by
        by_contra hle
        exact (not_le.mpr hcrit) (hrad_le_tan.mp (not_lt.mp hle))
      have htan_lt := hsplit_iff.mp hcrit
      have hcrit_le := hcond_iff.mp hk
      exact ⟨fun _ ↦ lt_of_le_of_lt hcrit_le htan_lt, fun _ ↦ lt_of_le_of_lt hcrit_le hgt_tan⟩
    · exact hR_iff
    · exact hend_iff
    · rw [hend_iff]
      have hcrit_gt : (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) < δ₁ := by
        by_contra hle
        exact hk (hcond_iff.mpr (not_lt.mp hle))
      have hle_tan := hrad_le_tan.mpr (not_lt.mp hcrit)
      have htan_ge : m * (Real.cos (m / 2) / Real.sin (m / 2)) ≤
          (-δ₂ / m) * (Real.sin (m / 2) / Real.cos (m / 2)) := by
        by_contra hlt
        exact hcrit (hsplit_iff.mpr (not_le.mp hlt))
      exact ⟨fun h ↦ absurd (lt_trans (lt_of_le_of_lt htan_ge hcrit_gt) h) (lt_irrefl _),
        fun h ↦ absurd (lt_trans (lt_of_le_of_lt hle_tan hcrit_gt) h) (lt_irrefl _)⟩

/-- Sharp characterization of strict positivity of `G_{m², δ₁, δ₂}` for `m ∈ (0, π)` and
`δ₂ ∈ (g(m²), m²)` (Theorem 5.6, ). -/
public theorem greenFun_pos_iff_of_pos {m δ₁ δ₂ : ℝ}
    (hm0 : 0 < m) (hmpi : m < Real.pi)
    (hδ₂_gt : posLowerBound (m ^ 2) < δ₂) (hδ₂_lt : δ₂ < m ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ δ₂ t s) ↔
      if posSplitBound (m ^ 2) < δ₂ then
        |δ₁| < m * (Real.cos (m / 2) / Real.sin (m / 2))
      else
        |δ₁| < Real.sqrt (-(δ₂ ^ 2) + Real.cos (m / 2) ^ 2 * (m ^ 2 - δ₂) ^ 2) / m := by
  rcases le_total 0 δ₁ with hge | hle
  · rw [abs_of_nonneg hge]
    exact greenFun_pos_iff_of_pos_nonneg hm0 hmpi hδ₂_gt hδ₂_lt hge
  · rw [abs_of_nonpos hle]
    have hsym_iff :
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ δ₂ t s) ↔
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) (-δ₁) δ₂ t s) := by
      constructor
      · intro h t ht s hs
        have hsym := greenFun_symm (m ^ 2) (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · intro h t ht s hs
        rw [greenFun_symm (m ^ 2) δ₁ δ₂ t s]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hsym_iff]
    exact greenFun_pos_iff_of_pos_nonneg hm0 hmpi hδ₂_gt hδ₂_lt (neg_nonneg.mpr hle)

/-! ### 3. Sharp Positivity Characterization for `M = -m² < 0` (Theorem 5.7) -/

private theorem greenFun_pos_iff_of_neg_nonneg {m δ₁ δ₂ : ℝ}
    (hm : 0 < m) (hδ₂_gt : posLowerBound (-(m ^ 2)) < δ₂) (hδ₂_lt : δ₂ < -(m ^ 2)) (hδ₁ : 0 ≤ δ₁) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) δ₁ δ₂ t s) ↔
      if δ₂ ≤ posSplitBound (-(m ^ 2)) then
        δ₁ < Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) / m
      else
        δ₁ < m * (Real.cosh (m / 2) / Real.sinh (m / 2)) := by
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hch : 1 < Real.cosh (m / 2) := one_lt_cosh_of_pos (by positivity)
  have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
  have hmd_neg : m ^ 2 + δ₂ < 0 := by linarith
  have hmd_pos : 0 < -(m ^ 2 + δ₂) := by linarith
  have hdiag_iff :
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) δ₁ δ₂ t s) ↔
      (∀ t ∈ Icc (0 : ℝ) 1,
        -(m ^ 2 + δ₂) * Real.cosh (m / 2) <
          (-δ₂) * Real.cosh (m * (1 / 2 - t)) + m * δ₁ * Real.sinh (m * (1 / 2 - t))) := by
    constructor
    · intro hpos t ht
      have htt := hpos t ht t ht
      rw [greenFun_of_neg_sq hm, greenFunNeg_def] at htt
      simp only [le_refl, ↓reduceIte] at htt
      have e : m * (1 / 2 + t - t) = m / 2 := by ring
      rw [e] at htt
      have hfac := pos_of_mul_pos_right htt hpref.le
      have hsimp : (-Real.cosh (m / 2) +
          (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) /
            (m ^ 2 + δ₂)) * (m ^ 2 + δ₂) =
          -(m ^ 2 + δ₂) * Real.cosh (m / 2) -
          ((-δ₂) * Real.cosh (m * (1 / 2 - t)) + m * δ₁ * Real.sinh (m * (1 / 2 - t))) := by
        field_simp [hmd_neg.ne]; ring
      nlinarith
    · intro hall t ht s hs
      rw [greenFun_of_neg_sq hm, greenFunNeg_def]
      refine mul_pos hpref ?_
      have hcosh_le :
          (if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))) ≤
            Real.cosh (m / 2) := by
        split_ifs with hst
        · have heq : m * (1 / 2 + s - t) = m * (1 / 2 - (t - s)) := by ring
          rw [heq]
          exact (hyp_half_shift_bounds hm ⟨by linarith, by linarith [ht.2, hs.1]⟩).2
        · push Not at hst
          have heq : m * (1 / 2 + t - s) = m * (1 / 2 - (s - t)) := by ring
          rw [heq]
          exact (hyp_half_shift_bounds hm ⟨by linarith, by linarith [hs.2, ht.1]⟩).2
      have hquot_pos : 0 < -Real.cosh (m / 2) +
          (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) /
            (m ^ 2 + δ₂) := by
        have htop := hall t ht
        have hdiv := div_pos_of_neg_of_neg (by linarith :
          -(m ^ 2 + δ₂) * Real.cosh (m / 2) -
            ((-δ₂) * Real.cosh (m * (1 / 2 - t)) + m * δ₁ * Real.sinh (m * (1 / 2 - t))) < 0)
          hmd_neg
        have heq : (-(m ^ 2 + δ₂) * Real.cosh (m / 2) -
            ((-δ₂) * Real.cosh (m * (1 / 2 - t)) + m * δ₁ * Real.sinh (m * (1 / 2 - t)))) /
            (m ^ 2 + δ₂) =
            -Real.cosh (m / 2) +
            (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) /
              (m ^ 2 + δ₂) := by
          field_simp [hmd_neg.ne]; ring
        linarith
      linarith
  rw [hdiag_iff, posSplitBound_of_neg_sq hm]
  clear hdiag_iff
  set A : ℝ := -δ₂
  set B : ℝ := m * δ₁
  set C₀ : ℝ := -(m ^ 2 + δ₂) * Real.cosh (m / 2)
  have hA : 0 < A := by dsimp [A]; linarith [sq_pos_of_pos hm]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hch_pos : 0 < Real.cosh (m / 2) := by linarith
  have hC₀_pos : 0 < C₀ := mul_pos hmd_pos hch_pos
  rw [hyp_linear_comb_gt_iff hm hA hB hC₀_pos.le]
  have hdisc_pos : 0 < δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2 := by
    rw [posLowerBound_of_neg_sq hm] at hδ₂_gt
    have hsub1 : 0 < Real.cosh (m / 2) - 1 := by linarith
    rw [div_lt_iff₀ hsub1] at hδ₂_gt
    have hlin : -(m ^ 2 + δ₂) * Real.cosh (m / 2) < -δ₂ := by linarith
    have hprod_nn : 0 ≤ -(m ^ 2 + δ₂) * Real.cosh (m / 2) := mul_nonneg hmd_pos.le hch_pos.le
    nlinarith
  have hR_iff : C₀ < Real.sqrt (A ^ 2 - B ^ 2) ↔
      δ₁ < Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) / m := by
    rw [lt_div_iff₀ hm]
    constructor
    · intro hlt
      have hAB_nn : 0 ≤ A ^ 2 - B ^ 2 := by
        by_contra hneg
        push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hlt
        linarith
      have hsq : C₀ ^ 2 < A ^ 2 - B ^ 2 := by
        have := Real.sq_sqrt hAB_nn
        nlinarith
      have hsq2 : (δ₁ * m) ^ 2 < δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2 := by
        dsimp [A, B, C₀] at hsq; linarith
      rw [← Real.sqrt_sq (mul_nonneg hδ₁ hm.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq2
    · intro hlt
      have hsq2 : (δ₁ * m) ^ 2 < δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2 := by
        have := Real.sq_sqrt hdisc_pos.le
        have hpos_r : 0 < Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) :=
          Real.sqrt_pos.mpr hdisc_pos
        nlinarith [mul_nonneg hδ₁ hm.le]
      have hsq : C₀ ^ 2 < A ^ 2 - B ^ 2 := by
        dsimp [A, B, C₀]; linarith
      rw [← Real.sqrt_sq hC₀_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hend_iff : C₀ < A * Real.cosh (m / 2) - B * Real.sinh (m / 2) ↔
      δ₁ < m * (Real.cosh (m / 2) / Real.sinh (m / 2)) := by
    dsimp [A, B, C₀]
    rw [mul_div_assoc', lt_div_iff₀ hsh]
    constructor
    · intro hlt
      nlinarith [sq_pos_of_pos hm]
    · intro hlt
      nlinarith [sq_pos_of_pos hm]
  have hcond_iff : A * Real.sinh (m / 2) ≤ B * Real.cosh (m / 2) ↔
      (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) ≤ δ₁ := by
    dsimp [A, B]
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hm hch_pos)]
    constructor <;> intro h <;> linarith [show δ₁ * (m * Real.cosh (m / 2)) =
      m * δ₁ * Real.cosh (m / 2) by ring]
  have hpos_sh2 : 0 < Real.sinh (m / 2) ^ 2 := sq_pos_of_pos hsh
  have hsplit_iff : -(m ^ 2 * (Real.cosh (m / 2) / Real.sinh (m / 2)) ^ 2) < δ₂ ↔
      (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) <
        m * (Real.cosh (m / 2) / Real.sinh (m / 2)) := by
    have hR_eq : m * (Real.cosh (m / 2) / Real.sinh (m / 2)) =
        (m * Real.cosh (m / 2)) / Real.sinh (m / 2) := by ring
    rw [hR_eq, lt_div_iff₀ hsh]
    have hrew : (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) * Real.sinh (m / 2) <
        m * Real.cosh (m / 2) ↔ -δ₂ * Real.sinh (m / 2) ^ 2 < m ^ 2 * Real.cosh (m / 2) ^ 2 := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hm hch_pos)]
      constructor <;> intro h <;> linarith [show -δ₂ * Real.sinh (m / 2) * Real.sinh (m / 2) =
        -δ₂ * Real.sinh (m / 2) ^ 2 by ring, show m * Real.cosh (m / 2) * (m * Real.cosh (m / 2)) =
        m ^ 2 * Real.cosh (m / 2) ^ 2 by ring]
    rw [hrew, div_pow, ← mul_div_assoc, neg_lt, lt_div_iff₀ hpos_sh2]
  have hrad_le_tanh :
      Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) / m ≤
        (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) ↔
      δ₂ ≤ -(m ^ 2 * (Real.cosh (m / 2) / Real.sinh (m / 2)) ^ 2) := by
    set s : ℝ := Real.sinh (m / 2)
    set c : ℝ := Real.cosh (m / 2)
    have hs : 0 < s := hsh
    have hc : 0 < c := hch_pos
    have hid : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (m / 2)
    have hrew : Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) / m ≤
        (-δ₂ / m) * (s / c) ↔
        Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c ≤ -δ₂ * s := by
      rw [div_mul_div_comm, div_le_div_iff₀ hm (mul_pos hm hc)]
      constructor <;> intro h <;> nlinarith [hm]
    rw [hrew]
    have hsq_iff :
        Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c ≤ -δ₂ * s ↔
        (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c ^ 2 ≤ (-δ₂ * s) ^ 2 := by
      have h1 : 0 ≤ Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c :=
        mul_nonneg (Real.sqrt_nonneg _) hc.le
      have h2 : 0 ≤ -δ₂ * s := mul_nonneg (by linarith) hs.le
      have hsq_r : Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) ^ 2 =
          δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2 := Real.sq_sqrt hdisc_pos.le
      constructor
      · intro h
        have hpow := pow_le_pow_left₀ h1 h 2
        calc (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c ^ 2
            = (Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c) ^ 2 := by
              rw [mul_pow, hsq_r]
          _ ≤ (-δ₂ * s) ^ 2 := hpow
      · intro h
        have hpow : (Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c) ^ 2 ≤
            (-δ₂ * s) ^ 2 := by rw [mul_pow, hsq_r]; exact h
        nlinarith
    rw [hsq_iff]
    have hc2 : c ^ 2 = 1 + s ^ 2 := by linarith [hid]
    have hpoly : (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * c ^ 2) * c ^ 2 - (-δ₂ * s) ^ 2 =
        -(δ₂ + (m ^ 2 + δ₂) * c ^ 2) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) := by
      rw [hc2]; ring
    have hneg_sum : 0 < -(δ₂ + (m ^ 2 + δ₂) * c ^ 2) := by
      nlinarith [sq_pos_of_pos hc]
    have hR_eq : -(m ^ 2 * (c / s) ^ 2) = -(m ^ 2 * c ^ 2) / s ^ 2 := by ring
    rw [hR_eq, le_div_iff₀ hpos_sh2]
    constructor
    · intro hle
      have hprod_le : -(δ₂ + (m ^ 2 + δ₂) * c ^ 2) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) ≤ 0 := by
        linarith
      have hfac_le : m ^ 2 * c ^ 2 + δ₂ * s ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hprod_le hneg_sum
      linarith
    · intro hle
      have hfac_le : m ^ 2 * c ^ 2 + δ₂ * s ^ 2 ≤ 0 := by linarith
      have hprod_le : -(δ₂ + (m ^ 2 + δ₂) * c ^ 2) * (m ^ 2 * c ^ 2 + δ₂ * s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hneg_sum.le hfac_le
      linarith
  by_cases hk : A * Real.sinh (m / 2) ≤ B * Real.cosh (m / 2) <;>
    by_cases hcrit : δ₂ ≤ -(m ^ 2 * (Real.cosh (m / 2) / Real.sinh (m / 2)) ^ 2) <;>
    simp only [hk, hcrit, ↓reduceIte]
  · rw [hend_iff]
    have hle_tanh := hrad_le_tanh.mpr hcrit
    have htanh_ge : m * (Real.cosh (m / 2) / Real.sinh (m / 2)) ≤
        (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) := by
      by_contra hlt
      exact (not_lt.mpr hcrit) (hsplit_iff.mpr (not_le.mp hlt))
    have hcrit_le := hcond_iff.mp hk
    exact ⟨fun h ↦ absurd (lt_of_le_of_lt (le_trans htanh_ge hcrit_le) h) (lt_irrefl _),
      fun h ↦ absurd (lt_of_le_of_lt (le_trans hle_tanh hcrit_le) h) (lt_irrefl _)⟩
  · exact hend_iff
  · exact hR_iff
  · rw [hR_iff]
    have hgt_tanh : (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) <
        Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) / m := by
      by_contra hle
      exact hcrit (hrad_le_tanh.mp (not_lt.mp hle))
    have htanh_lt := hsplit_iff.mp (not_le.mp hcrit)
    have hcrit_lt : δ₁ < (-δ₂ / m) * (Real.sinh (m / 2) / Real.cosh (m / 2)) := by
      by_contra hle
      exact hk (hcond_iff.mpr (not_lt.mp hle))
    exact ⟨fun _ ↦ lt_trans hcrit_lt htanh_lt, fun _ ↦ lt_trans hcrit_lt hgt_tanh⟩

/-- Sharp characterization of strict positivity of `G_{-m², δ₁, δ₂}` for `m > 0` and
`δ₂ ∈ (g(-m²), -m²)` (Theorem 5.7, `Cabada-Somoza-Yousfi.tex:867-875`). -/
public theorem greenFun_pos_iff_of_neg {m δ₁ δ₂ : ℝ}
    (hm : 0 < m) (hδ₂_gt : posLowerBound (-(m ^ 2)) < δ₂) (hδ₂_lt : δ₂ < -(m ^ 2)) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) δ₁ δ₂ t s) ↔
      if δ₂ ≤ posSplitBound (-(m ^ 2)) then
        |δ₁| < Real.sqrt (δ₂ ^ 2 - (m ^ 2 + δ₂) ^ 2 * Real.cosh (m / 2) ^ 2) / m
      else
        |δ₁| < m * (Real.cosh (m / 2) / Real.sinh (m / 2)) := by
  rcases le_total 0 δ₁ with hge | hle
  · rw [abs_of_nonneg hge]
    exact greenFun_pos_iff_of_neg_nonneg hm hδ₂_gt hδ₂_lt hge
  · rw [abs_of_nonpos hle]
    have hsym_iff :
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) δ₁ δ₂ t s) ↔
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (-(m ^ 2)) (-δ₁) δ₂ t s) := by
      constructor
      · intro h t ht s hs
        have hsym := greenFun_symm (-(m ^ 2)) (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · intro h t ht s hs
        rw [greenFun_symm (-(m ^ 2)) δ₁ δ₂ t s]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hsym_iff]
    exact greenFun_pos_iff_of_neg_nonneg hm hδ₂_gt hδ₂_lt (neg_nonneg.mpr hle)

/-! ### 4. Sharp Positivity Characterization for `M = 0` (Theorem 5.8) -/

private theorem greenFun_zero_pos_iff_nonneg {δ₁ δ₂ : ℝ}
    (hδ₂_gt : -8 < δ₂) (hδ₂_lt : δ₂ < 0) (hδ₁ : 0 ≤ δ₁) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 δ₁ δ₂ t s) ↔
      if δ₂ < -4 then
        δ₁ < (1 / 2) * Real.sqrt (-8 * δ₂ - δ₂ ^ 2)
      else
        δ₁ < 2 := by
  have hδ₂_ne : δ₂ ≠ 0 := hδ₂_lt.ne
  have hdisc : 0 < -8 * δ₂ - δ₂ ^ 2 := by nlinarith
  have hquad : ∀ t : ℝ,
      -1 / δ₂ - t * (1 - t) / 2 + δ₁ * (t - 1 / 2) / δ₂ =
        (1 / 2) * (t - (1 / 2 - δ₁ / δ₂)) ^ 2 +
          ((-8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2) / (8 * δ₂ ^ 2)) := fun t ↦ by
    field_simp [hδ₂_ne]; ring
  have hval_one : greenFun 0 δ₁ δ₂ 1 1 = (-2 + δ₁) / (2 * δ₂) := by
    rw [greenFun_zero, greenFunZero_eq_add_delta1, greenFunZero_zero_eq_abs hδ₂_ne]
    field_simp [hδ₂_ne]; ring
  have hdiag_iff :
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 δ₁ δ₂ t s) ↔
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < -1 / δ₂ - t * (1 - t) / 2 + δ₁ * (t - 1 / 2) / δ₂) := by
    constructor
    · intro hpos t ht
      have htt := hpos t ht t ht
      rw [greenFun_zero, greenFunZero_eq_add_delta1, greenFunZero_zero_eq_abs hδ₂_ne] at htt
      simp only [sub_self, abs_zero] at htt
      linarith
    · intro hall t ht s hs
      rw [greenFun_zero, greenFunZero_eq_add_delta1, greenFunZero_zero_eq_abs hδ₂_ne]
      have habs : 0 ≤ |t - s| * (1 - |t - s|) :=
        mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ⟨by linarith [ht.1, hs.2],
          by linarith [ht.2, hs.1]⟩))
      have htop := hall t ht
      linarith
  rw [hdiag_iff]
  split_ifs with hlt4
  · constructor
    · intro hall
      rcases lt_or_ge δ₁ (-(δ₂ / 2)) with hsmall | hlarge
      · set c : ℝ := 1 / 2 - δ₁ / δ₂
        have hc : c ∈ Icc (0 : ℝ) 1 := by
          have h1 : 0 ≤ -(δ₁ / δ₂) := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hδ₁ hδ₂_lt.le)
          have h2 : -(δ₁ / δ₂) < 1 / 2 := by
            have : -(δ₁ / δ₂) = δ₁ / (-δ₂) := by ring
            rw [this, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
            linarith
          dsimp [c]; constructor <;> linarith
        have hpt := hall c hc
        rw [hquad c] at hpt
        have hsq0 : (c - (1 / 2 - δ₁ / δ₂)) ^ 2 = 0 := by dsimp [c]; ring
        rw [hsq0, mul_zero, zero_add, div_pos_iff] at hpt
        rcases hpt with ⟨hnum, _⟩ | ⟨_, hden⟩
        · have hsq : (2 * δ₁) ^ 2 < -8 * δ₂ - δ₂ ^ 2 := by linarith
          have hrad : 2 * δ₁ < Real.sqrt (-8 * δ₂ - δ₂ ^ 2) := by
            rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * δ₁)]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          linarith
        · linarith [sq_pos_of_ne_zero hδ₂_ne]
      · exfalso
        have hpt := hall 1 ⟨zero_le_one, le_rfl⟩
        have h1 : -1 / δ₂ - 1 * (1 - 1) / 2 + δ₁ * (1 - 1 / 2) / δ₂ = (-2 + δ₁) / (2 * δ₂) := by
          field_simp [hδ₂_ne]; ring
        rw [h1, div_pos_iff] at hpt
        rcases hpt with ⟨_, hden⟩ | ⟨hnum, _⟩
        · linarith
        · linarith
    · intro hlt t _
      rw [hquad t]
      have hsq_nonneg : 0 ≤ (1 / 2) * (t - (1 / 2 - δ₁ / δ₂)) ^ 2 := by positivity
      have hrad : 2 * δ₁ < Real.sqrt (-8 * δ₂ - δ₂ ^ 2) := by linarith
      have hsq : (2 * δ₁) ^ 2 < -8 * δ₂ - δ₂ ^ 2 := by
        have := Real.sq_sqrt hdisc.le
        have hpos_r : 0 < Real.sqrt (-8 * δ₂ - δ₂ ^ 2) := Real.sqrt_pos.mpr hdisc
        nlinarith
      have hnum : 0 < -8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2 := by linarith
      have hdiv : 0 < (-8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2) / (8 * δ₂ ^ 2) :=
        div_pos hnum (by positivity)
      linarith
  · push Not at hlt4
    constructor
    · intro hall
      have hpt := hall 1 ⟨zero_le_one, le_rfl⟩
      have h1 : -1 / δ₂ - 1 * (1 - 1) / 2 + δ₁ * (1 - 1 / 2) / δ₂ = (-2 + δ₁) / (2 * δ₂) := by
        field_simp [hδ₂_ne]; ring
      rw [h1, div_pos_iff] at hpt
      rcases hpt with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
    · intro hlt t ht
      rcases lt_or_ge δ₁ (-(δ₂ / 2)) with hsmall | hlarge
      · rw [hquad t]
        have hsq_nonneg : 0 ≤ (1 / 2) * (t - (1 / 2 - δ₁ / δ₂)) ^ 2 := by positivity
        have hnum : 0 < -8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2 := by nlinarith
        have hdiv : 0 < (-8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2) / (8 * δ₂ ^ 2) :=
          div_pos hnum (by positivity)
        linarith
      · rw [hquad t]
        have hc_ge1 : 1 ≤ 1 / 2 - δ₁ / δ₂ := by
          have : -(δ₁ / δ₂) = δ₁ / (-δ₂) := by ring
          have hdiv : 1 / 2 ≤ δ₁ / (-δ₂) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
            linarith
          linarith
        have hsq_ge : (1 - (1 / 2 - δ₁ / δ₂)) ^ 2 ≤ (t - (1 / 2 - δ₁ / δ₂)) ^ 2 := by
          nlinarith [ht.2]
        have h1_val :
            (1 / 2) * (1 - (1 / 2 - δ₁ / δ₂)) ^ 2 +
              ((-8 * δ₂ - δ₂ ^ 2 - 4 * δ₁ ^ 2) / (8 * δ₂ ^ 2)) = (-2 + δ₁) / (2 * δ₂) := by
          field_simp [hδ₂_ne]; ring
        have hpos1 : 0 < (-2 + δ₁) / (2 * δ₂) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith

/-- Sharp characterization of strict positivity of `G_{0, δ₁, δ₂}` for `δ₂ ∈ (-8, 0)`
(Theorem 5.8, `Cabada-Somoza-Yousfi.tex:919-928`). -/
public theorem greenFun_zero_pos_iff {δ₁ δ₂ : ℝ}
    (hδ₂_gt : -8 < δ₂) (hδ₂_lt : δ₂ < 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 δ₁ δ₂ t s) ↔
      if δ₂ < -4 then
        |δ₁| < (1 / 2) * Real.sqrt (-8 * δ₂ - δ₂ ^ 2)
      else
        |δ₁| < 2 := by
  rcases le_total 0 δ₁ with hge | hle
  · rw [abs_of_nonneg hge]
    exact greenFun_zero_pos_iff_nonneg hδ₂_gt hδ₂_lt hge
  · rw [abs_of_nonpos hle]
    have hsym_iff :
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 δ₁ δ₂ t s) ↔
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun 0 (-δ₁) δ₂ t s) := by
      constructor
      · intro h t ht s hs
        have hsym := greenFun_symm 0 (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · intro h t ht s hs
        rw [greenFun_symm 0 δ₁ δ₂ t s]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hsym_iff]
    exact greenFun_zero_pos_iff_nonneg hδ₂_gt hδ₂_lt (neg_nonneg.mpr hle)

/-! ### 5. Particular Case `δ₂ = 0` (Corollary 5.9) and Non-Vacuity Witnesses -/

/-- Strict positivity of `G_{m², δ₁, 0}` for `m > 0` (Corollary 5.9, item 1, ):
`G_{m², δ₁, 0} > 0` on `[0, 1] × [0, 1]` if and only if `m ∈ (0, π)` and `|δ₁| < m cot(m / 2)`. -/
public theorem greenFun_delta2_zero_pos_iff {m δ₁ : ℝ} (hm : 0 < m) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ 0 t s) ↔
      m < Real.pi ∧ |δ₁| < m * (Real.cos (m / 2) / Real.sin (m / 2)) := by
  constructor
  · intro hpos
    have hmpi : m < Real.pi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have h00 := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
        have h11 := hpos 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
        rw [greenFun_of_sq_pos hm, greenFunPos_def] at h00 h11
        have e : Real.pi * (1 / 2 + 0 - 0) = Real.pi / 2 := by ring
        have e' : Real.pi * (1 / 2 + 1 - 1) = Real.pi / 2 := by ring
        have e0 : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
        have e1 : Real.pi * (1 / 2 - 1) = -(Real.pi / 2) := by ring
        rw [e, e0, Real.cos_pi_div_two, Real.sin_pi_div_two] at h00
        rw [e', e1, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at h11
        norm_num at h00 h11
        have hsum := add_pos h00 h11
        ring_nf at hsum
        exact lt_irrefl 0 hsum
      · by_cases hsin0 : Real.sin (m / 2) = 0
        · have h00 := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
          rw [greenFun_of_sq_pos hm, greenFunPos_def, hsin0] at h00
          simp at h00
        · have hNR : IsNonResonant (m ^ 2) 0 := by
            rw [isNonResonant_iff]
            refine ⟨(sq_pos_of_pos hm).ne, fun k hk hMk ↦ hsin0 ?_⟩
            have hmw : m = 2 * (k : ℝ) * Real.pi := by
              have hpos_w : 0 < 2 * (k : ℝ) * Real.pi := by positivity
              have hsq_w : m ^ 2 = (2 * (k : ℝ) * Real.pi) ^ 2 := by linarith
              nlinarith
            have heq : m / 2 = (k : ℝ) * Real.pi := by linarith
            rw [heq, Real.sin_nat_mul_pi]
          have hcs0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun (m ^ 2) 0 0 t s := by
            intro t ht s hs
            have hsym := greenFun_add_symm_eq_two_mul_zero (m ^ 2) δ₁ 0 t s
            have h1 := hpos t ht s hs
            have h2 := hpos (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
              (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
            linarith
          have hpi_lt_m : Real.pi ^ 2 < m ^ 2 := by nlinarith [Real.pi_pos]
          exact absurd (Or.inl hcs0) (not_constant_sign_delta1_zero_of_gt_pi_sq hpi_lt_m hNR)
    refine ⟨hmpi, ?_⟩
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm hmpi
    have hcos1 : Real.cos (m / 2) < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (m / 2), sq_pos_of_pos hsin]
    have hlow : posLowerBound (m ^ 2) < 0 := by
      rw [posLowerBound_of_sq_pos hm]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hm]) (by linarith)
    have hsplit : posSplitBound (m ^ 2) < 0 := by
      rw [posSplitBound_of_sq_pos hm]
      have : 0 < m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2 := by positivity
      linarith
    have hiff := greenFun_pos_iff_of_pos (δ₁ := δ₁) hm hmpi hlow (sq_pos_of_pos hm)
    simp only [hsplit, ↓reduceIte] at hiff
    exact hiff.mp hpos
  · rintro ⟨hmpi, hlt⟩
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm hmpi
    have hcos1 : Real.cos (m / 2) < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (m / 2), sq_pos_of_pos hsin]
    have hlow : posLowerBound (m ^ 2) < 0 := by
      rw [posLowerBound_of_sq_pos hm]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hm]) (by linarith)
    have hsplit : posSplitBound (m ^ 2) < 0 := by
      rw [posSplitBound_of_sq_pos hm]
      have : 0 < m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2 := by positivity
      linarith
    have hiff := greenFun_pos_iff_of_pos (δ₁ := δ₁) hm hmpi hlow (sq_pos_of_pos hm)
    simp only [hsplit, ↓reduceIte] at hiff
    exact hiff.mpr hlt

/-- Strict negativity of `G_{-m², δ₁, 0}` for `m > 0` (Corollary 5.9, item 2, ,
repaired with the positive denominator `e^m - 1`): `G_{-m², δ₁, 0} < 0` on `[0, 1] × [0, 1]` if and
only if `|δ₁| < 2 m e^{m / 2} / (e^m - 1)`. -/
public theorem greenFun_delta2_zero_neg_iff {m δ₁ : ℝ} (hm : 0 < m) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun (-(m ^ 2)) δ₁ 0 t s < 0) ↔
      |δ₁| < 2 * m * Real.exp (m / 2) / (Real.exp m - 1) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hM_lt : -(m ^ 2) < Real.pi ^ 2 := by nlinarith [sq_pos_of_pos Real.pi_pos]
  have hup : 0 < negUpperBound (-(m ^ 2)) := by
    rw [negUpperBound_of_neg_sq hm]
    have hexp_pos : 0 < Real.exp (m / 2) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp m - 2 * Real.exp (m / 2) := by
      have hexp : Real.exp m = Real.exp (m / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hne : Real.exp (m / 2) ≠ 1 := by
        intro h; linarith [Real.exp_injective (h.trans Real.exp_zero.symm)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    positivity
  have hiff := greenFun_neg_iff_of_ne_zero (δ₁ := δ₁) hM_lt (neg_ne_zero.mpr hm2.ne')
    (neg_lt_zero.mpr hm2) hup
  have hval : 2 * (-(m ^ 2) - 0) * greenFun (-(m ^ 2)) 0 0 1 (1 / 2) =
      2 * m * Real.exp (m / 2) / (Real.exp m - 1) := by
    rw [greenFun_of_neg_sq hm, greenFunNeg_def]
    have hle12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    simp only [hle12, ↓reduceIte]
    have e : m * (1 / 2 + 1 / 2 - 1) = 0 := by ring
    have e1 : m * (1 / 2 - 1) = -(m / 2) := by ring
    rw [e, e1, Real.cosh_zero, Real.sinh_eq, Real.exp_neg]
    have hexp : Real.exp m = Real.exp (m / 2) * Real.exp (m / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : Real.exp (m / 2) ≠ 0 := Real.exp_ne_zero _
    have hgt1 : 1 < Real.exp (m / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have hexp2_ne : Real.exp (m / 2) * Real.exp (m / 2) - 1 ≠ 0 := by nlinarith
    rw [hexp]
    field_simp [hm.ne', hne, hexp2_ne]
    ring
  rwa [hval] at hiff

/-- Explicit counterexample to the literal sign in Corollary 5.9, item 2
(`Cabada-Somoza-Yousfi.tex:972`): at `m = 1` and `δ₁ = 0`, `G_{-1, 0, 0} < 0` on `[0, 1] × [0, 1]`,
yet `|δ₁| = 0 > 2 m e^{m / 2} / (1 - e^m)`. -/
public theorem erratum_cor5_9_counterexample :
    let m : ℝ := 1
    let δ₁ : ℝ := 0
    0 < m ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun (-(m ^ 2)) δ₁ 0 t s < 0) ∧
      2 * m * Real.exp (m / 2) / (1 - Real.exp m) < |δ₁| := by
  dsimp only
  have hm : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨hm, ?_, ?_⟩
  · exact (greenFun_delta2_zero_neg_iff hm).mpr (by
      simp only [abs_zero]
      exact div_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hm]))
  · simp only [abs_zero]
    exact div_neg_of_pos_of_neg (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hm])

/-- Non-vacuity witness for the positive Green's function region: at `(M, δ₁, δ₂) = (1, 0, 0)`,
all hypotheses of Theorem 5.6 hold and `G_{1, 0, 0}(t, s) > 0` for all
`(t, s) ∈ [0, 1] × [0, 1]`. -/
public theorem nonvacuous_pos_region_witness :
    let m : ℝ := 1
    let δ₁ : ℝ := 0
    let δ₂ : ℝ := 0
    0 < m ∧ m < Real.pi ∧ posLowerBound (m ^ 2) < δ₂ ∧ δ₂ < m ^ 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun (m ^ 2) δ₁ δ₂ t s := by
  dsimp only
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hmpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hsin : 0 < Real.sin (1 / 2) := sin_half_pos_of_lt_pi hm hmpi
  have hcos : 0 < Real.cos (1 / 2) := cos_half_pos_of_lt_pi hm hmpi
  have hcos1 : Real.cos (1 / 2) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (1 / 2), sq_pos_of_pos hsin]
  have hlow : posLowerBound ((1 : ℝ) ^ 2) < 0 := by
    rw [posLowerBound_of_sq_pos hm]
    exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  refine ⟨hm, hmpi, hlow, by norm_num, ?_⟩
  exact (greenFun_delta2_zero_pos_iff hm).mpr
    ⟨hmpi, by rw [abs_zero]; exact mul_pos hm (div_pos hcos hsin)⟩

/-- Non-vacuity witness for the negative Green's function region: at `(M, δ₁, δ₂) = (-1, 0, 0)`,
all hypotheses of Theorem 5.4 hold and `G_{-1, 0, 0}(t, s) < 0` for all
`(t, s) ∈ [0, 1] × [0, 1]`. -/
public theorem nonvacuous_neg_region_witness :
    let M : ℝ := -1
    let δ₁ : ℝ := 0
    let δ₂ : ℝ := 0
    M < Real.pi ^ 2 ∧ M ≠ 0 ∧ M < δ₂ ∧ δ₂ < negUpperBound M ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s < 0 := by
  dsimp only
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hup : 0 < negUpperBound (-1) := by
    have heq : (-1 : ℝ) = -(1 ^ 2) := by norm_num
    rw [heq, negUpperBound_of_neg_sq hm]
    have hden : 0 < 1 + Real.exp 1 - 2 * Real.exp (1 / 2) := by
      have hexp : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hne : Real.exp (1 / 2) ≠ 1 := by
        intro h; linarith [Real.exp_injective (h.trans Real.exp_zero.symm)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    positivity
  refine ⟨by nlinarith [sq_pos_of_pos Real.pi_pos], by norm_num, by norm_num, hup, ?_⟩
  have heq : (-1 : ℝ) = -(1 ^ 2) := by norm_num
  rw [heq]
  exact (greenFun_delta2_zero_neg_iff hm).mpr
    (by rw [abs_zero]; exact div_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hm]))

end Papers.arxiv_2201_09843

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

public import Papers.arxiv_2201_09843.Delta1Zero

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 5 (Part I): Sign Dichotomies, Vanishing Locus for `δ₁ > 0`, and Negativity Regions

This module formalizes Sections 5.2 and 5.3 of `arXiv:2201.09843v1`:
- Sign dichotomy when `G_{M, 0, δ₂}` has strict constant sign (Corollary 5.1,
  , `sign_dichotomy_of_delta1_zero_pos`,
  `sign_dichotomy_of_delta1_zero_neg`).
- Persistence of sign changes for all `δ₁ ∈ ℝ` (Lemma 5.2, `Cabada-Somoza-Yousfi.tex:665-667`,
  `sign_change_of_delta1_zero_sign_change`).
- Vanishing locus for constant-sign `G_{M, δ₁, δ₂}` with `δ₁ > 0` (Lemma 5.3,
  , `vanish_right_or_diag_of_delta1_pos`).
- Sharp characterization of strict negativity of `G_{M, δ₁, δ₂}` for `M ≠ 0` (Theorem 5.4,
  `Cabada-Somoza-Yousfi.tex:714-717`, `greenFun_neg_iff_of_ne_zero`) and for `M = 0`
  (Theorem 5.5, , `greenFun_zero_neg_iff`).

## Main declarations

* `Papers.arxiv_2201_09843.sign_dichotomy_of_delta1_zero_pos`
* `Papers.arxiv_2201_09843.sign_dichotomy_of_delta1_zero_neg`
* `Papers.arxiv_2201_09843.sign_change_of_delta1_zero_sign_change`
* `Papers.arxiv_2201_09843.vanish_right_or_diag_of_delta1_pos`
* `Papers.arxiv_2201_09843.greenFun_neg_iff_of_ne_zero`
* `Papers.arxiv_2201_09843.greenFun_zero_neg_iff`

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- Corollary 5.1: `sign_dichotomy_of_delta1_zero_pos`,
  `sign_dichotomy_of_delta1_zero_neg`.
- Lemma 5.2 (`Cabada-Somoza-Yousfi.tex:665-667`): `sign_change_of_delta1_zero_sign_change`.
- Lemma 5.3: `vanish_right_or_diag_of_delta1_pos`.
- Theorem 5.4 (`Cabada-Somoza-Yousfi.tex:714-717`): `greenFun_neg_iff_of_ne_zero`.
- Theorem 5.5: `greenFun_zero_neg_iff`.

## Formalization Notes

None in these results (see `README.md#formalization-notes` for Theorem 4.10 and Corollary 5.9).
-/

open Set

namespace Papers.arxiv_2201_09843

/-! ### 1. Sign Dichotomy and Sign-Change Persistence (Corollary 5.1 and Lemma 5.2) -/

/-- Sign dichotomy for `G_{M, δ₁, δ₂}` when `G_{M, 0, δ₂} > 0` on `[0, 1] × [0, 1]`
(Corollary 5.1, item 1, ). -/
public theorem sign_dichotomy_of_delta1_zero_pos {M δ₂ : ℝ} (δ₁ : ℝ)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < greenFun M 0 δ₂ t s) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M δ₁ δ₂ t s) ∨
      ((∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, 0 < greenFun M δ₁ δ₂ t₁ s₁) ∧
       (∃ t₂ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t₂ s₂ < 0)) := by
  by_cases hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M δ₁ δ₂ t s
  · exact Or.inl hnonneg
  · push Not at hnonneg
    rcases hnonneg with ⟨t₂, ht₂, s₂, hs₂, hlt₂⟩
    right
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
      ⟨t₂, ht₂, s₂, hs₂, hlt₂⟩⟩
    have hsym := greenFun_add_symm_eq_two_mul_zero M δ₁ δ₂ (1 / 2) (1 / 2)
    norm_num at hsym
    have hmid := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith

/-- Sign dichotomy for `G_{M, δ₁, δ₂}` when `G_{M, 0, δ₂} < 0` on `[0, 1] × [0, 1]`
(Corollary 5.1, item 2, ). -/
public theorem sign_dichotomy_of_delta1_zero_neg {M δ₂ : ℝ} (δ₁ : ℝ)
    (hneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M 0 δ₂ t s < 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s ≤ 0) ∨
      ((∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, 0 < greenFun M δ₁ δ₂ t₁ s₁) ∧
       (∃ t₂ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t₂ s₂ < 0)) := by
  by_cases hnonpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s ≤ 0
  · exact Or.inl hnonpos
  · push Not at hnonpos
    rcases hnonpos with ⟨t₁, ht₁, s₁, hs₁, hgt₁⟩
    right
    refine ⟨⟨t₁, ht₁, s₁, hs₁, hgt₁⟩,
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    have hsym := greenFun_add_symm_eq_two_mul_zero M δ₁ δ₂ (1 / 2) (1 / 2)
    norm_num at hsym
    have hmid := hneg (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith

/-- Persistence of sign changes for all `δ₁ ∈ ℝ` (Lemma 5.2, `Cabada-Somoza-Yousfi.tex:665-667`):
if `G_{M, 0, δ₂}` changes sign on `[0, 1] × [0, 1]`, then `G_{M, δ₁, δ₂}` also changes sign on
`[0, 1] × [0, 1]` for every `δ₁ ∈ ℝ`. -/
public theorem sign_change_of_delta1_zero_sign_change {M δ₂ : ℝ} (δ₁ : ℝ)
    (hpos : ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, 0 < greenFun M 0 δ₂ t₁ s₁)
    (hneg : ∃ t₂ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, greenFun M 0 δ₂ t₂ s₂ < 0) :
    (∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ s₁ ∈ Icc (0 : ℝ) 1, 0 < greenFun M δ₁ δ₂ t₁ s₁) ∧
      (∃ t₂ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t₂ s₂ < 0) := by
  constructor
  · rcases hpos with ⟨t₁, ht₁, s₁, hs₁, hp⟩
    have hsum := greenFun_add_symm_eq_two_mul_zero M δ₁ δ₂ t₁ s₁
    rcases lt_or_ge 0 (greenFun M δ₁ δ₂ t₁ s₁) with hlt | hge
    · exact ⟨t₁, ht₁, s₁, hs₁, hlt⟩
    · refine ⟨1 - t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
        1 - s₁, ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩, ?_⟩
      linarith
  · rcases hneg with ⟨t₂, ht₂, s₂, hs₂, hn⟩
    have hsum := greenFun_add_symm_eq_two_mul_zero M δ₁ δ₂ t₂ s₂
    rcases lt_or_ge (greenFun M δ₁ δ₂ t₂ s₂) 0 with hlt | hge
    · exact ⟨t₂, ht₂, s₂, hs₂, hlt⟩
    · refine ⟨1 - t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
        1 - s₂, ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩, ?_⟩
      linarith

/-! ### 2. Vanishing Locus for `δ₁ > 0` (Lemma 5.3) -/

private theorem isPeriodicNonResonant_of_lt_pi_sq {M : ℝ} (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0) :
    IsPeriodicNonResonant M := by
  rw [isPeriodicNonResonant_iff]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; norm_num at hk; exact hM0 hk
  · have hNR := (isNonResonant_iff M (M + 1)).mp
      (isNonResonant_of_lt_pi_sq hM (by linarith))
    exact hNR.2 k (Nat.pos_of_ne_zero hk0) hk

private theorem greenFun_zero_sub_one_eq {M δ₁ δ₂ s : ℝ}
    (hM_lt : M < Real.pi ^ 2) (hδ : δ₂ ≠ M)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    greenFun M δ₁ δ₂ 0 s - greenFun M δ₁ δ₂ 1 s = δ₁ / (M - δ₂) := by
  by_cases hM : M = 0
  · subst hM
    have hδ0 : δ₂ ≠ 0 := hδ
    rw [greenFun_zero, greenFun_zero, greenFunZero_def, greenFunZero_def]
    split_ifs with h1 h2 h3
    · have hs0 : s = 0 := le_antisymm h1 hs.1
      subst hs0; field_simp; ring
    · linarith [hs.2]
    · field_simp; ring
    · linarith [hs.2]
  · have hP : IsPeriodicNonResonant M := isPeriodicNonResonant_of_lt_pi_sq hM_lt hM
    have h0 := greenFun_eq_add_omega1 (δ₁ := δ₁) (δ₂ := δ₂) (t := 0) (s := s) hM
    have h1 := greenFun_eq_add_omega1 (δ₁ := δ₁) (δ₂ := δ₂) (t := 1) (s := s) hM
    rw [h0, h1, omega1_zero hP, omega1_one hP]
    have hbd : greenFun M 0 δ₂ 0 s = greenFun M 0 δ₂ 1 s := by
      rcases lt_trichotomy M 0 with hneg | rfl | hpos
      · rw [greenFun_of_neg hneg, greenFun_of_neg hneg, greenFunNeg_def, greenFunNeg_def]
        set m := Real.sqrt (-M)
        have h1' : m * (1 / 2 - 1) = -(m * (1 / 2 - 0)) := by ring
        rw [h1', Real.cosh_neg]
        split_ifs with c1 c2 c3
        · have hs0 : s = 0 := le_antisymm c1 hs.1
          subst hs0
          have e : m * (1 / 2 + 0 - 1) = -(m * (1 / 2 + 0 - 0)) := by ring
          rw [e, Real.cosh_neg]; ring
        · linarith [hs.2]
        · have e : m * (1 / 2 + s - 1) = -(m * (1 / 2 + 0 - s)) := by ring
          rw [e, Real.cosh_neg]; ring
        · linarith [hs.2]
      · exact absurd rfl hM
      · rw [greenFun_of_pos hpos, greenFun_of_pos hpos, greenFunPos_def, greenFunPos_def]
        set m := Real.sqrt M
        have h1' : m * (1 / 2 - 1) = -(m * (1 / 2 - 0)) := by ring
        rw [h1', Real.cos_neg]
        split_ifs with c1 c2 c3
        · have hs0 : s = 0 := le_antisymm c1 hs.1
          subst hs0
          have e : m * (1 / 2 + 0 - 1) = -(m * (1 / 2 + 0 - 0)) := by ring
          rw [e, Real.cos_neg]; ring
        · linarith [hs.2]
        · have e : m * (1 / 2 + s - 1) = -(m * (1 / 2 + 0 - s)) := by ring
          rw [e, Real.cos_neg]; ring
        · linarith [hs.2]
    rw [hbd]; ring

/-- Vanishing locus of constant-sign `G_{M, δ₁, δ₂}` for `δ₁ > 0` (Lemma 5.3,
): if `M < π²`, `δ₁ > 0`, `δ₂ ≠ M`, and `G_{M, δ₁, δ₂}` has constant sign
on `[0, 1] × [0, 1]` and vanishes at `(t₀, s₀) ∈ [0, 1] × [0, 1]`, then `t₀ = 1` or `t₀ = s₀`. -/
public theorem vanish_right_or_diag_of_delta1_pos {M δ₁ δ₂ t₀ s₀ : ℝ}
    (hM : M < Real.pi ^ 2) (hδ₁ : 0 < δ₁) (hδ : δ₂ ≠ M)
    (hcs : (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M δ₁ δ₂ t s) ∨
           (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s ≤ 0))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hvan : greenFun M δ₁ δ₂ t₀ s₀ = 0) :
    t₀ = 1 ∨ t₀ = s₀ := by
  have hloc := vanish_point_of_constant_sign hM hδ hcs ht₀ hs₀ hvan
  rcases hloc with rfl | rfl | rfl
  · exfalso
    have hNR : IsNonResonant M δ₂ := isNonResonant_of_lt_pi_sq hM hδ
    have hint := integral_greenFun_t (δ₁ := δ₁) hNR hs₀
    have hjump := greenFun_zero_sub_one_eq (δ₁ := δ₁) hM hδ hs₀
    rw [hvan, zero_sub] at hjump
    have hMd : M - δ₂ ≠ 0 := sub_ne_zero.mpr hδ.symm
    rcases hcs with hge | hle
    · have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s₀ :=
        intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hge t ht s₀ hs₀
      rw [hint] at hint_nonneg
      have hpos_inv : 0 < 1 / (M - δ₂) := lt_of_le_of_ne hint_nonneg (one_div_ne_zero hMd).symm
      have hpos_div : 0 < δ₁ / (M - δ₂) := by
        have : δ₁ / (M - δ₂) = δ₁ * (1 / (M - δ₂)) := by ring
        rw [this]; exact mul_pos hδ₁ hpos_inv
      have h1_neg : greenFun M δ₁ δ₂ 1 s₀ < 0 := by linarith
      linarith [hge 1 ⟨zero_le_one, le_rfl⟩ s₀ hs₀]
    · have hint_nonpos : (∫ t in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s₀) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
          neg_nonneg.mpr (hle t ht s₀ hs₀)
      rw [hint] at hint_nonpos
      have hneg_inv : 1 / (M - δ₂) < 0 := lt_of_le_of_ne hint_nonpos (one_div_ne_zero hMd)
      have hneg_div : δ₁ / (M - δ₂) < 0 := by
        have : δ₁ / (M - δ₂) = δ₁ * (1 / (M - δ₂)) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg hδ₁ hneg_inv
      have h1_pos : 0 < greenFun M δ₁ δ₂ 1 s₀ := by linarith
      linarith [hle 1 ⟨zero_le_one, le_rfl⟩ s₀ hs₀]
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### 3. Sharp Negativity Characterizations (Theorems 5.4 and 5.5) -/

private theorem greenFun_delta1_zero_le_one_half_of_neg_nonneg {M δ₂ t s : ℝ}
    (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0)
    (hδ₂_gt : M < δ₂) (hδ₂_nonneg : 0 ≤ δ₂)
    (ht : t ∈ Icc (0 : ℝ) 1) (_ : s ∈ Icc (0 : ℝ) 1) :
    greenFun M 0 δ₂ t s ≤ greenFun M 0 δ₂ 1 (1 / 2) := by
  rcases lt_or_gt_of_ne hM0 with hneg | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
    rw [← hsq, greenFun_of_neg_sq hm, greenFun_of_neg_sq hm, greenFunNeg_def, greenFunNeg_def]
    refine mul_le_mul_of_nonneg_left ?_ hpref.le
    have hmd_pos : 0 < m ^ 2 + δ₂ := by linarith
    have hquot : 0 ≤ δ₂ / (m ^ 2 + δ₂) := div_nonneg hδ₂_nonneg hmd_pos.le
    have hcosh_min : 1 ≤ if s ≤ t then Real.cosh (m * (1 / 2 + s - t))
        else Real.cosh (m * (1 / 2 + t - s)) := by
      rw [← apply_ite Real.cosh]; exact Real.one_le_cosh _
    have hif_one : (if (1 / 2 : ℝ) ≤ 1 then Real.cosh (m * (1 / 2 + 1 / 2 - 1))
        else Real.cosh (m * (1 / 2 + 1 - 1 / 2))) = 1 := by
      split_ifs with h
      · have : m * (1 / 2 + 1 / 2 - 1) = 0 := by ring
        rw [this, Real.cosh_zero]
      · norm_num at h
    have hcosh_t : Real.cosh (m * (1 / 2 - t)) ≤ Real.cosh (m * (1 / 2 - 1)) := by
      refine Real.cosh_le_cosh.mpr ?_
      have e1 : |m * (1 / 2 - 1)| = m / 2 := by
        have : m * (1 / 2 - 1) = -(m / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      rw [e1, abs_mul, abs_of_pos hm]
      have habs : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      nlinarith
    have e1 : (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * 0 * Real.sinh (m * (1 / 2 - t))) /
        (m ^ 2 + δ₂) = (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)) := by ring
    have e2 : (δ₂ * Real.cosh (m * (1 / 2 - 1)) - m * 0 * Real.sinh (m * (1 / 2 - 1))) /
        (m ^ 2 + δ₂) = (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - 1)) := by ring
    rw [hif_one, e1, e2]
    have hmul : (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - t)) ≤
        (δ₂ / (m ^ 2 + δ₂)) * Real.cosh (m * (1 / 2 - 1)) :=
      mul_le_mul_of_nonneg_left hcosh_t hquot
    linarith
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hpref : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
    rw [← hsq, greenFun_of_sq_pos hm, greenFun_of_sq_pos hm, greenFunPos_def, greenFunPos_def]
    refine mul_le_mul_of_nonneg_left ?_ hpref.le
    have hmd_neg : m ^ 2 - δ₂ < 0 := by linarith
    have hδ_pos : 0 < δ₂ := lt_trans hpos hδ₂_gt
    have hquot : δ₂ / (m ^ 2 - δ₂) < 0 := div_neg_of_pos_of_neg hδ_pos hmd_neg
    have hcos_max : (if s ≤ t then Real.cos (m * (1 / 2 + s - t))
        else Real.cos (m * (1 / 2 + t - s))) ≤ 1 := by
      rw [← apply_ite Real.cos]; exact Real.cos_le_one _
    have hif_one : (if (1 / 2 : ℝ) ≤ 1 then Real.cos (m * (1 / 2 + 1 / 2 - 1))
        else Real.cos (m * (1 / 2 + 1 - 1 / 2))) = 1 := by
      split_ifs with h
      · have : m * (1 / 2 + 1 / 2 - 1) = 0 := by ring
        rw [this, Real.cos_zero]
      · norm_num at h
    have hcos_t : Real.cos (m * (1 / 2 - 1)) ≤ Real.cos (m * (1 / 2 - t)) := by
      have e1 : Real.cos (m * (1 / 2 - 1)) = Real.cos (m / 2) := by
        have : m * (1 / 2 - 1) = -(m / 2) := by ring
        rw [this, Real.cos_neg]
      have e2 : Real.cos (m * (1 / 2 - t)) = Real.cos (m * |1 / 2 - t|) := by
        rcases le_total (1 / 2 : ℝ) t with hle | hle
        · rw [abs_of_nonpos (by linarith), ← Real.cos_neg]; congr 1; ring
        · rw [abs_of_nonneg (by linarith)]
      rw [e1, e2]
      have habs : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
    have e1 : (δ₂ * Real.cos (m * (1 / 2 - t)) + m * 0 * Real.sin (m * (1 / 2 - t))) /
        (m ^ 2 - δ₂) = (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)) := by ring
    have e2 : (δ₂ * Real.cos (m * (1 / 2 - 1)) + m * 0 * Real.sin (m * (1 / 2 - 1))) /
        (m ^ 2 - δ₂) = (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - 1)) := by ring
    rw [hif_one, e1, e2]
    have hmul : (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - t)) ≤
        (δ₂ / (m ^ 2 - δ₂)) * Real.cos (m * (1 / 2 - 1)) :=
      mul_le_mul_of_nonpos_left hcos_t hquot.le
    linarith

private theorem greenFun_neg_of_lt_zero_subcase {M δ₁ δ₂ : ℝ}
    (hδ₂_gt : M < δ₂) (hδ₂_lt0 : δ₂ < 0) (hδ₁ : 0 ≤ δ₁)
    (hlt : δ₁ < 2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s < 0 := by
  set m := Real.sqrt (-M)
  have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
  have hsq : -(m ^ 2) = M := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -M)]
  have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
  have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hpref : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
  have hmd : 0 < m ^ 2 + δ₂ := by linarith
  set A : ℝ := -δ₂ / (m ^ 2 + δ₂)
  set B : ℝ := m * δ₁ / (m ^ 2 + δ₂)
  have hA : 0 < A := div_pos (by linarith) hmd
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hm.le hδ₁) hmd.le
  have hend_bound : -1 < A * Real.cosh (m / 2) - B * Real.sinh (m / 2) := by
    have hval1 : greenFun M 0 δ₂ 1 (1 / 2) =
        (1 / (2 * m * Real.sinh (m / 2))) * (-1 - A * Real.cosh (m / 2)) := by
      rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
      split_ifs with h
      · dsimp [A]
        have e1 : m * (1 / 2 + 1 / 2 - 1) = 0 := by ring
        have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
        rw [e1, e2, Real.cosh_zero, Real.cosh_neg]
        have hsh0 : Real.sinh (m / 2) ≠ 0 := hsh.ne'
        have hm0 : m ≠ 0 := hm.ne'
        have hmd0 : m ^ 2 + δ₂ ≠ 0 := hmd.ne'
        field_simp; ring
      · exfalso; norm_num at h
    rw [hval1] at hlt
    have h2 : 2 * (M - δ₂) * ((1 / (2 * m * Real.sinh (m / 2))) * (-1 - A * Real.cosh (m / 2))) =
        (m ^ 2 + δ₂) * (1 + A * Real.cosh (m / 2)) / (m * Real.sinh (m / 2)) := by
      have hMd : M - δ₂ = -(m ^ 2 + δ₂) := by linarith
      rw [hMd]
      have hsh0 : Real.sinh (m / 2) ≠ 0 := hsh.ne'
      have hm0 : m ≠ 0 := hm.ne'
      field_simp; ring
    rw [h2, lt_div_iff₀ (mul_pos hm hsh)] at hlt
    have hB_lt : B * Real.sinh (m / 2) < 1 + A * Real.cosh (m / 2) := by
      have h1 : B * Real.sinh (m / 2) = (δ₁ * (m * Real.sinh (m / 2))) / (m ^ 2 + δ₂) := by
        dsimp [B]; ring
      rw [h1, div_lt_iff₀ hmd]
      linarith
    linarith
  intro t ht s _
  rw [← hsq, greenFun_of_neg_sq hm, greenFunNeg_def]
  refine mul_neg_of_pos_of_neg hpref ?_
  have hcosh_min : 1 ≤ if s ≤ t then Real.cosh (m * (1 / 2 + s - t))
      else Real.cosh (m * (1 / 2 + t - s)) := by
    rw [← apply_ite Real.cosh]; exact Real.one_le_cosh _
  have hcomb : -1 < A * Real.cosh (m * (1 / 2 - t)) + B * Real.sinh (m * (1 / 2 - t)) := by
    rcases le_or_gt B A with hBA | hAB
    · set x : ℝ := m * (1 / 2 - t)
      have hsinh_ge : -Real.sinh |x| ≤ Real.sinh x := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          linarith [Real.sinh_nonneg_iff.mpr hx]
        · rw [abs_of_nonpos hx, Real.sinh_neg]; linarith
      have hcosh_eq : Real.cosh x = Real.cosh |x| := (Real.cosh_abs x).symm
      have hexp_eq : Real.cosh |x| - Real.sinh |x| = Real.exp (-|x|) := by
        rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
      have h1 : A * (Real.cosh |x| - Real.sinh |x|) ≤ A * Real.cosh x + B * Real.sinh x := by
        have hB_sinh : -A * Real.sinh |x| ≤ B * Real.sinh x := by
          have : -A * Real.sinh |x| = A * (-Real.sinh |x|) := by ring
          have hsn : 0 ≤ Real.sinh |x| := Real.sinh_nonneg_iff.mpr (abs_nonneg x)
          nlinarith
        nlinarith [hcosh_eq]
      rw [hexp_eq] at h1
      have hexp_pos : 0 < A * Real.exp (-|x|) := mul_pos hA (Real.exp_pos _)
      linarith
    · rcases le_total t (1 / 2 : ℝ) with ht_le | ht_ge
      · have hx_nonneg : 0 ≤ m * (1 / 2 - t) := mul_nonneg hm.le (by linarith)
        have hc1 : 1 ≤ Real.cosh (m * (1 / 2 - t)) := Real.one_le_cosh _
        have hs0 : 0 ≤ Real.sinh (m * (1 / 2 - t)) := Real.sinh_nonneg_iff.mpr hx_nonneg
        nlinarith
      · set v : ℝ := m * (t - 1 / 2)
        set w : ℝ := m * (1 - t)
        have hv_nonneg : 0 ≤ v := mul_nonneg hm.le (by linarith)
        have hw_nonneg : 0 ≤ w := mul_nonneg hm.le (sub_nonneg.mpr ht.2)
        have hvw : v + w = m / 2 := by dsimp [v, w]; ring
        have harg : m * (1 / 2 - t) = -v := by dsimp [v]; ring
        rw [harg, Real.cosh_neg, Real.sinh_neg]
        have hadd : A * Real.cosh (m / 2) - B * Real.sinh (m / 2) =
            (A * Real.cosh v - B * Real.sinh v) * Real.cosh w +
              (A * Real.sinh v - B * Real.cosh v) * Real.sinh w := by
          rw [← hvw, Real.cosh_add, Real.sinh_add]; ring
        have hsv_lt_cv : Real.sinh v < Real.cosh v := Real.sinh_lt_cosh v
        have hsv_nonneg : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.mpr hv_nonneg
        have hsw_nonneg : 0 ≤ Real.sinh w := Real.sinh_nonneg_iff.mpr hw_nonneg
        have hcw_ge1 : 1 ≤ Real.cosh w := Real.one_le_cosh w
        have hterm2_nonpos : (A * Real.sinh v - B * Real.cosh v) * Real.sinh w ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hsw_nonneg
        have hprod_gt : -1 < (A * Real.cosh v - B * Real.sinh v) * Real.cosh w := by linarith
        by_contra hle
        push Not at hle
        have hprod_le : (A * Real.cosh v - B * Real.sinh v) * Real.cosh w ≤ -1 := by
          nlinarith
        linarith
  have hrew :
      (-if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))) +
      (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) / (m ^ 2 + δ₂) =
      (-if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))) -
        (A * Real.cosh (m * (1 / 2 - t)) + B * Real.sinh (m * (1 / 2 - t))) := by
    dsimp [A, B]
    have hmd0 : m ^ 2 + δ₂ ≠ 0 := hmd.ne'
    field_simp; ring
  have hneg_cosh : -(if s ≤ t then Real.cosh (m * (1 / 2 + s - t))
      else Real.cosh (m * (1 / 2 + t - s))) ≤ -1 := neg_le_neg hcosh_min
  rw [hrew]; linarith

private theorem greenFun_neg_iff_of_ne_zero_nonneg {M δ₁ δ₂ : ℝ}
    (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0)
    (hδ₂_gt : M < δ₂) (hδ₁ : 0 ≤ δ₁) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s < 0) ↔
      δ₁ < 2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) := by
  have hP : IsPeriodicNonResonant M := isPeriodicNonResonant_of_lt_pi_sq hM hM0
  have hMd_neg : M - δ₂ < 0 := by linarith
  have h2Md_neg : 2 * (M - δ₂) < 0 := by linarith
  have hval_one_half :
      greenFun M δ₁ δ₂ 1 (1 / 2) = greenFun M 0 δ₂ 1 (1 / 2) - δ₁ / (2 * (M - δ₂)) := by
    rw [greenFun_eq_add_omega1 hM0, omega1_one hP]
    field_simp [hMd_neg.ne]; ring
  constructor
  · intro hneg
    have hpt := hneg 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hval_one_half] at hpt
    have hmul : 0 < (greenFun M 0 δ₂ 1 (1 / 2) - δ₁ / (2 * (M - δ₂))) * (2 * (M - δ₂)) :=
      mul_pos_of_neg_of_neg hpt h2Md_neg
    have hsimp : (greenFun M 0 δ₂ 1 (1 / 2) - δ₁ / (2 * (M - δ₂))) * (2 * (M - δ₂)) =
        2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) - δ₁ := by
      field_simp [hMd_neg.ne]
    linarith
  · intro hlt
    rcases lt_or_ge δ₂ 0 with hδ₂_lt0 | hδ₂_nonneg
    · exact greenFun_neg_of_lt_zero_subcase hδ₂_gt hδ₂_lt0 hδ₁ hlt
    · intro t ht s hs
      rw [greenFun_eq_add_omega1 hM0]
      have hle_G0 := greenFun_delta1_zero_le_one_half_of_neg_nonneg hM hM0 hδ₂_gt hδ₂_nonneg ht hs
      have hw_le : -(1 / 2 : ℝ) ≤ omega1 M t := by
        have hone : -(1 / 2 : ℝ) = -1 / 2 := by ring
        rw [hone, ← omega1_one hP]
        exact (omega1_strictAntiOn hM hM0).antitoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2
      have hquot_nonpos : δ₁ / (M - δ₂) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ₁ hMd_neg.le
      have hterm : δ₁ * omega1 M t / (M - δ₂) ≤ -(δ₁ / (2 * (M - δ₂))) := by
        have h1 : (δ₁ / (M - δ₂)) * omega1 M t ≤ (δ₁ / (M - δ₂)) * (-(1 / 2)) :=
          mul_le_mul_of_nonpos_left hw_le hquot_nonpos
        have h2 : δ₁ * omega1 M t / (M - δ₂) = (δ₁ / (M - δ₂)) * omega1 M t := by ring
        have h3 : (δ₁ / (M - δ₂)) * (-(1 / 2)) = -(δ₁ / (2 * (M - δ₂))) := by
          field_simp [hMd_neg.ne]
        linarith
      have htop_neg : greenFun M 0 δ₂ 1 (1 / 2) - δ₁ / (2 * (M - δ₂)) < 0 := by
        have hnum : 0 < 2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) - δ₁ := by linarith
        have hdiv : (2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) - δ₁) / (2 * (M - δ₂)) < 0 :=
          div_neg_of_pos_of_neg hnum h2Md_neg
        have heq : (2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) - δ₁) / (2 * (M - δ₂)) =
            greenFun M 0 δ₂ 1 (1 / 2) - δ₁ / (2 * (M - δ₂)) := by
          field_simp [hMd_neg.ne]
        linarith
      linarith

/-- Sharp characterization of strict negativity of `G_{M, δ₁, δ₂}` for `M < π²`, `M ≠ 0`, and
`δ₂ ∈ (M, f(M))` (Theorem 5.4, `Cabada-Somoza-Yousfi.tex:714-717`). -/
public theorem greenFun_neg_iff_of_ne_zero {M δ₁ δ₂ : ℝ}
    (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0)
    (hδ₂_gt : M < δ₂) (hδ₂_lt : δ₂ < negUpperBound M) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s < 0) ↔
      |δ₁| < 2 * (M - δ₂) * greenFun M 0 δ₂ 1 (1 / 2) := by
  have _ := hδ₂_lt
  rcases le_total 0 δ₁ with hge | hle
  · rw [abs_of_nonneg hge]
    exact greenFun_neg_iff_of_ne_zero_nonneg hM hM0 hδ₂_gt hge
  · rw [abs_of_nonpos hle]
    have hsym_iff :
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s < 0) ↔
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M (-δ₁) δ₂ t s < 0) := by
      constructor
      · intro h t ht s hs
        have hsym := greenFun_symm M (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · intro h t ht s hs
        rw [greenFun_symm M δ₁ δ₂ t s]
        exact h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hsym_iff]
    exact greenFun_neg_iff_of_ne_zero_nonneg hM hM0 hδ₂_gt (neg_nonneg.mpr hle)

private theorem greenFun_zero_neg_iff_nonneg {δ₁ δ₂ : ℝ}
    (hδ₂_pos : 0 < δ₂) (hδ₁ : 0 ≤ δ₁) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun 0 δ₁ δ₂ t s < 0) ↔
      δ₁ < 2 - δ₂ / 4 := by
  have hval_one_half : greenFun 0 δ₁ δ₂ 1 (1 / 2) = (-8 + δ₂ + 4 * δ₁) / (8 * δ₂) := by
    rw [greenFun_zero, greenFunZero_eq_add_delta1, greenFunZero_zero_eq_abs hδ₂_pos.ne']
    field_simp [hδ₂_pos.ne']; ring
  constructor
  · intro hneg
    have hpt := hneg 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hval_one_half, div_lt_iff₀ (by positivity : 0 < 8 * δ₂)] at hpt
    linarith
  · intro hlt t ht s hs
    rw [greenFun_zero, greenFunZero_eq_add_delta1, greenFunZero_zero_eq_abs hδ₂_pos.ne']
    have habs : |t - s| ∈ Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
    have h1 : |t - s| * (1 - |t - s|) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (|t - s| - 1 / 2)]
    have hquad : -t * (1 - t) / 2 + δ₁ * (t - 1 / 2) / δ₂ ≤ δ₁ / (2 * δ₂) := by
      have hid : δ₁ / (2 * δ₂) - (-t * (1 - t) / 2 + δ₁ * (t - 1 / 2) / δ₂) =
          (1 - t) * (t / 2 + δ₁ / δ₂) := by
        field_simp [hδ₂_pos.ne']; ring
      have hnonneg : 0 ≤ (1 - t) * (t / 2 + δ₁ / δ₂) :=
        mul_nonneg (sub_nonneg.mpr ht.2)
          (add_nonneg (by linarith [ht.1]) (div_nonneg hδ₁ hδ₂_pos.le))
      linarith
    have htop : -1 / δ₂ + 1 / 8 + δ₁ / (2 * δ₂) < 0 := by
      have heq : -1 / δ₂ + 1 / 8 + δ₁ / (2 * δ₂) = (-8 + δ₂ + 4 * δ₁) / (8 * δ₂) := by
        field_simp [hδ₂_pos.ne']; ring
      rw [heq, div_lt_iff₀ (by positivity : 0 < 8 * δ₂)]
      linarith
    linarith

/-- Sharp characterization of strict negativity of `G_{0, δ₁, δ₂}` for `δ₂ ∈ (0, 8)`
(Theorem 5.5, ). -/
public theorem greenFun_zero_neg_iff {δ₁ δ₂ : ℝ}
    (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 8) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun 0 δ₁ δ₂ t s < 0) ↔
      |δ₁| < 2 - δ₂ / 4 := by
  have _ := hδ₂_lt
  rcases le_total 0 δ₁ with hge | hle
  · rw [abs_of_nonneg hge]
    exact greenFun_zero_neg_iff_nonneg hδ₂_pos hge
  · rw [abs_of_nonpos hle]
    have hsym_iff :
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun 0 δ₁ δ₂ t s < 0) ↔
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun 0 (-δ₁) δ₂ t s < 0) := by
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
    exact greenFun_zero_neg_iff_nonneg hδ₂_pos (neg_nonneg.mpr hle)

end Papers.arxiv_2201_09843

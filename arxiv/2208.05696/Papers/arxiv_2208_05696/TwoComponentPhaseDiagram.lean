/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05696.Defs
public import Papers.arxiv_2208_05696.TwoComponent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fig. 1 Two-Component Normalized Coupling-Ratio Phase Diagram

Formalizes the complete normalized coupling-ratio phase diagram Fig. 1 (`\label{zong}`) for
`g₁₂ > 0` and `g₁₂ < 0`, including the BB, DD, DB (density-dip), and BD (density-hump) parameter
regions, exact component-polarity wedges, and non-existence of non-trivial vector solitons along the
red dotted boundary curves away from the integrable Manakov point.

## Main declarations

* `Papers.«arxiv-2208.05696».twoComponent_ratio_eqs`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1b_DD_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1b_BB_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1b_DB_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1b_BD_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1a_BB_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1a_DD_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1a_BD_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1a_DB_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1_polarity_regions`,
  `Papers.«arxiv-2208.05696».twoComponent_fig1_boundary_no_nontrivial_soliton`: Normalized ratio
  phase diagram Fig. 1 (`\label{zong}`), component polarities, and red dotted boundary curves.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines
104–120 and Fig. 1 `\label{zong}`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Algebraic Sign and Density-Coefficient Helpers -/

private theorem mul_neg_left_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_neg_of_pos_of_neg ha hb⟩

private theorem mul_pos_neg_iff {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_pos_of_neg_of_neg ha hb⟩

private theorem mul_neg_neg_iff {a b : ℝ} (ha : a < 0) : a * b < 0 ↔ 0 < b :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_neg_of_neg_of_pos ha hb⟩

private theorem div_pos_pos_iff {a b : ℝ} (hb : 0 < b) : 0 < a / b ↔ 0 < a :=
  ⟨fun h ↦ by have := mul_pos h hb; rwa [div_mul_cancel₀ _ hb.ne'] at this, fun ha ↦ div_pos ha hb⟩

private theorem div_neg_pos_iff {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 :=
  ⟨fun h ↦ by have := mul_neg_of_neg_of_pos h hb; rwa [div_mul_cancel₀ _ hb.ne'] at this,
    fun ha ↦ div_neg_of_neg_of_pos ha hb⟩

private theorem div_pos_neg_iff {a b : ℝ} (hb : b < 0) : 0 < a / b ↔ a < 0 :=
  ⟨fun h ↦ by have := mul_neg_of_pos_of_neg h hb; rwa [div_mul_cancel₀ _ hb.ne] at this,
    fun ha ↦ div_pos_of_neg_of_neg ha hb⟩

private theorem div_neg_neg_iff {a b : ℝ} (hb : b < 0) : a / b < 0 ↔ 0 < a :=
  ⟨fun h ↦ by have := mul_pos_of_neg_of_neg h hb; rwa [div_mul_cancel₀ _ hb.ne] at this,
    fun ha ↦ div_neg_of_pos_of_neg ha hb⟩

private theorem density_coeff_eq (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ)
    (hpar : ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) +
        w ^ 2 = 0) :
    k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2 =
      ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) * (k₁.sign * f 0 ^ 2) := by
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  rw [((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg k₁ k₂ f w).mp hpar).1]
  field_simp [hden]; ring

/-! ### 2. Fig. 1 (`\label{zong}`) Normalized Coupling-Ratio Phase Diagram -/

/-- Expression of the two-component parameter ratios in terms of normalized coupling ratios
`r₁ = g₁₁ / g₁₂` and `r₂ = g₂₂ / g₁₂` for `g₁₂ ≠ 0`. -/
theorem twoComponent_ratio_eqs (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ ≠ 0) :
    (g₁₁ - g₁₂) / (g₂₂ - g₁₂) = (g₁₁ / g₁₂ - 1) / (g₂₂ / g₁₂ - 1) ∧
    (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) =
      g₁₂ * ((1 - (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) / (g₂₂ / g₁₂ - 1)) :=
  ⟨by field_simp [hg₁₂], by field_simp [hg₁₂]⟩

private theorem ratio_same_quad_iff {r₁ r₂ : ℝ} (hr₂ : r₂ ≠ 1) :
    (0 < (r₁ - 1) / (r₂ - 1) ∧ (1 - r₁ * r₂) / (r₂ - 1) < 0) ↔
      (1 < r₁ ∧ 1 < r₂) ∨ (r₁ < 1 ∧ r₂ < 1 ∧ r₁ * r₂ < 1) := by
  rcases lt_or_gt_of_ne hr₂ with hr₂_lt | hr₂_gt
  · have hden : r₂ - 1 < 0 := sub_neg.mpr hr₂_lt
    rw [div_pos_neg_iff hden, div_neg_neg_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨sub_neg.mp h1, hr₂_lt, sub_pos.mp h2⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h1, _, h3⟩)
    · linarith
    · exact ⟨sub_neg.mpr h1, sub_pos.mpr h3⟩
  · have hden : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt
    rw [div_pos_pos_iff hden, div_neg_pos_iff hden]
    refine ⟨fun ⟨h1, _⟩ ↦ Or.inl ⟨sub_pos.mp h1, hr₂_gt⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, h, _⟩)
    · exact ⟨sub_pos.mpr h1, sub_neg.mpr (by nlinarith)⟩
    · linarith

private theorem ratio_neg_quad_iff {r₁ r₂ : ℝ} (hr₂ : r₂ ≠ 1) :
    (0 < (r₁ - 1) / (r₂ - 1) ∧ 0 < (1 - r₁ * r₂) / (r₂ - 1)) ↔
      r₁ < 0 ∧ r₂ < 0 ∧ 1 < r₁ * r₂ := by
  rcases lt_or_gt_of_ne hr₂ with hr₂_lt | hr₂_gt
  · have hden : r₂ - 1 < 0 := sub_neg.mpr hr₂_lt
    rw [div_pos_neg_iff hden, div_pos_neg_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, _, h3⟩ ↦ ⟨sub_neg.mpr (by linarith), sub_neg.mpr h3⟩⟩
    have hr₁ : r₁ < 1 := sub_neg.mp h1
    have hprod : 1 < r₁ * r₂ := sub_neg.mp h2
    refine ⟨?_, ?_, hprod⟩ <;> { by_contra hge; push Not at hge; nlinarith }
  · have hden : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt
    rw [div_pos_pos_iff hden, div_pos_pos_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨_, h2, _⟩ ↦ by linarith⟩
    have hr₁ : 1 < r₁ := sub_pos.mp h1
    have hprod : r₁ * r₂ < 1 := sub_pos.mp h2
    nlinarith

private theorem ratio_opp_neg_iff {r₁ r₂ : ℝ} (hr₂ : r₂ ≠ 1) :
    ((r₁ - 1) / (r₂ - 1) < 0 ∧ (1 - r₁ * r₂) / (r₂ - 1) < 0) ↔
      (r₁ < 1 ∧ 1 < r₂ ∧ 1 < r₁ * r₂) ∨ (1 < r₁ ∧ r₂ < 1 ∧ r₁ * r₂ < 1) := by
  rcases lt_or_gt_of_ne hr₂ with hr₂_lt | hr₂_gt
  · have hden : r₂ - 1 < 0 := sub_neg.mpr hr₂_lt
    rw [div_neg_neg_iff hden, div_neg_neg_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨sub_pos.mp h1, hr₂_lt, sub_pos.mp h2⟩, ?_⟩
    rintro (⟨_, h, _⟩ | ⟨h1, _, h3⟩)
    · linarith
    · exact ⟨sub_pos.mpr h1, sub_pos.mpr h3⟩
  · have hden : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt
    rw [div_neg_pos_iff hden, div_neg_pos_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_neg.mp h1, hr₂_gt, sub_neg.mp h2⟩, ?_⟩
    rintro (⟨h1, _, h3⟩ | ⟨_, h, _⟩)
    · exact ⟨sub_neg.mpr h1, sub_neg.mpr h3⟩
    · linarith

private theorem ratio_opp_pos_iff {r₁ r₂ : ℝ} (hr₂ : r₂ ≠ 1) :
    ((r₁ - 1) / (r₂ - 1) < 0 ∧ 0 < (1 - r₁ * r₂) / (r₂ - 1)) ↔
      (r₁ < 1 ∧ 1 < r₂ ∧ r₁ * r₂ < 1) ∨ (1 < r₁ ∧ r₂ < 1 ∧ 1 < r₁ * r₂) := by
  rcases lt_or_gt_of_ne hr₂ with hr₂_lt | hr₂_gt
  · have hden : r₂ - 1 < 0 := sub_neg.mpr hr₂_lt
    rw [div_neg_neg_iff hden, div_pos_neg_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨sub_pos.mp h1, hr₂_lt, sub_neg.mp h2⟩, ?_⟩
    rintro (⟨_, h, _⟩ | ⟨h1, _, h3⟩)
    · linarith
    · exact ⟨sub_pos.mpr h1, sub_neg.mpr h3⟩
  · have hden : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt
    rw [div_neg_pos_iff hden, div_pos_pos_iff hden]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_neg.mp h1, hr₂_gt, sub_pos.mp h2⟩, ?_⟩
    rintro (⟨h1, _, h3⟩ | ⟨_, h, _⟩)
    · exact ⟨sub_neg.mpr h1, sub_pos.mpr h3⟩
    · linarith

private theorem twoComponent_mixed_signed_iff (g₁₁ g₁₂ g₂₂ s : ℝ) (hg : g₂₂ ≠ g₁₂) :
    (∃ (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) + w ^ 2 = 0) ∧
      0 < s * (k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2)) ↔
      (g₁₁ - g₁₂) / (g₂₂ - g₁₂) < 0 ∧
      0 < s * (((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) *
        ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) := by
  constructor
  · rintro ⟨k₁, k₂, f, w, hk, hf₀, hf₁, hw, hpar, hmod⟩
    have hpar' : ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * ![f 0, f 1] j ^ 2)) +
          w ^ 2 = 0 := fun i ↦ by simpa [Fin.sum_univ_two] using hpar i
    have hf₀_pos : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf₀
    have hcoeff := density_coeff_eq g₁₁ g₁₂ g₂₂ hg k₁ k₂ f w hpar
    cases k₁ <;> cases k₂
    · exact absurd rfl hk
    · have hreg := (twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ (f 0) hg hf₀).mp
        ⟨f 1, w, hf₁, hw, hpar'⟩
      simp only [SolitonKind.sign_bright, SolitonKind.sign_dark, one_mul, neg_one_mul]
        at hcoeff hmod
      rw [hcoeff, ← mul_assoc, mul_pos_iff_of_pos_right hf₀_pos] at hmod
      exact ⟨hreg.1, by nlinarith⟩
    · have hreg := (twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ (f 0) hg hf₀).mp
        ⟨f 1, w, hf₁, hw, hpar'⟩
      simp only [SolitonKind.sign_dark, SolitonKind.sign_bright, neg_one_mul, one_mul]
        at hcoeff hmod
      rw [hcoeff, show s * (((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) * -f 0 ^ 2) =
        (-s * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) * f 0 ^ 2 by ring,
        mul_pos_iff_of_pos_right hf₀_pos] at hmod
      exact ⟨hreg.1, by nlinarith⟩
    · exact absurd rfl hk
  · rintro ⟨hA, hBC⟩
    have hB_ne : (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) ≠ 0 := by
      intro h0; simp [h0] at hBC
    rcases lt_or_gt_of_ne hB_ne with hB | hB
    · obtain ⟨f₁, w, hf₁, hw, hpar⟩ :=
        (twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ 1 hg one_ne_zero).mpr ⟨hA, hB⟩
      have hcoeff := density_coeff_eq g₁₁ g₁₂ g₂₂ hg .dark .bright ![1, f₁] w hpar
      simp only [SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, neg_one_mul, one_mul] at hcoeff ⊢
      refine ⟨.dark, .bright, ![1, f₁], w, by decide, by simp, by simp [hf₁], hw, hpar, ?_⟩
      simp only [SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, neg_one_mul, one_mul]
      have hsc : 0 < (-s) * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) := by
        have : s * (((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) *
            ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) =
            (-((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂))) *
              ((-s) * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) := by ring
        rw [this, mul_pos_iff_of_pos_left (neg_pos.mpr hB)] at hBC
        exact hBC
      convert hsc using 1; rw [hcoeff]; ring
    · obtain ⟨f₁, w, hf₁, hw, hpar⟩ :=
        (twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ 1 hg one_ne_zero).mpr ⟨hA, hB⟩
      have hcoeff := density_coeff_eq g₁₁ g₁₂ g₂₂ hg .bright .dark ![1, f₁] w hpar
      simp only [SolitonKind.sign_bright, SolitonKind.sign_dark, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, one_mul, neg_one_mul] at hcoeff ⊢
      refine ⟨.bright, .dark, ![1, f₁], w, by decide, by simp, by simp [hf₁], hw, hpar, ?_⟩
      simp only [SolitonKind.sign_bright, SolitonKind.sign_dark, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, one_mul, neg_one_mul]
      have hsc : 0 < s * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) := by
        have : s * (((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) *
            ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) =
            ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) *
              (s * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂))) := by ring
        rw [this, mul_pos_iff_of_pos_left hB] at hBC
        exact hBC
      convert hsc using 1; rw [hcoeff]; ring

private theorem ratio_mixed_regions_iff {r₁ r₂ : ℝ} (hr₂ : r₂ ≠ 1) :
    ((r₁ - 1) / (r₂ - 1) < 0 ∧
      ((1 - r₁ * r₂) / (r₂ - 1)) * ((r₁ + r₂ - 2) / (r₂ - 1)) < 0 ↔
      (r₁ < 1 ∧ 1 < r₂ ∧ r₁ + r₂ < 2) ∨ (r₁ < 1 ∧ 1 < r₂ ∧ 1 < r₁ * r₂) ∨
      (1 < r₁ ∧ r₂ < 1 ∧ 1 < r₁ * r₂) ∨ (1 < r₁ ∧ r₂ < 1 ∧ r₁ + r₂ < 2)) ∧
    ((r₁ - 1) / (r₂ - 1) < 0 ∧
      0 < ((1 - r₁ * r₂) / (r₂ - 1)) * ((r₁ + r₂ - 2) / (r₂ - 1)) ↔
      (r₁ < 1 ∧ 1 < r₂ ∧ 2 < r₁ + r₂ ∧ r₁ * r₂ < 1) ∨
      (1 < r₁ ∧ r₂ < 1 ∧ 2 < r₁ + r₂ ∧ r₁ * r₂ < 1)) := by
  have hden_ne : r₂ - 1 ≠ 0 := sub_ne_zero.mpr hr₂
  have hsq : 0 < (r₂ - 1) ^ 2 := sq_pos_of_ne_zero hden_ne
  have hopp : (r₁ - 1) / (r₂ - 1) < 0 ↔ (r₁ < 1 ∧ 1 < r₂) ∨ (1 < r₁ ∧ r₂ < 1) := by
    rcases lt_or_gt_of_ne hr₂ with h | h
    · rw [div_neg_neg_iff (sub_neg.mpr h)]
      exact ⟨fun h1 ↦ Or.inr ⟨sub_pos.mp h1, h⟩, by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith⟩
    · rw [div_neg_pos_iff (sub_pos.mpr h)]
      exact ⟨fun h1 ↦ Or.inl ⟨sub_neg.mp h1, h⟩, by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith⟩
  have hrew : ((1 - r₁ * r₂) / (r₂ - 1)) * ((r₁ + r₂ - 2) / (r₂ - 1)) =
      ((1 - r₁ * r₂) * (r₁ + r₂ - 2)) / (r₂ - 1) ^ 2 := by field_simp [hden_ne]
  rw [hopp, hrew, div_neg_pos_iff hsq, div_pos_pos_iff hsq]
  refine ⟨⟨fun ⟨ho, hp⟩ ↦ ?_, ?_⟩, ⟨fun ⟨ho, hp⟩ ↦ ?_, ?_⟩⟩
  · have hrel : r₁ * r₂ + 1 < r₁ + r₂ := by rcases ho with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
    rcases mul_neg_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases ho with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b, by linarith⟩
      · exact Or.inr (Or.inr (Or.inr ⟨a, b, by linarith⟩))
    · rcases ho with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inl ⟨a, b, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, b, by linarith⟩))
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
    · have : r₁ * r₂ + 1 < r₁ + r₂ := by nlinarith
      exact ⟨Or.inl ⟨a, b⟩, mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
    · have : r₁ * r₂ + 1 < r₁ + r₂ := by nlinarith
      exact ⟨Or.inl ⟨a, b⟩, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    · have : r₁ * r₂ + 1 < r₁ + r₂ := by nlinarith
      exact ⟨Or.inr ⟨a, b⟩, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    · have : r₁ * r₂ + 1 < r₁ + r₂ := by nlinarith
      exact ⟨Or.inr ⟨a, b⟩, mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  · have hrel : r₁ * r₂ + 1 < r₁ + r₂ := by rcases ho with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
    rcases mul_pos_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ho with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b, by linarith, by linarith⟩
      · exact Or.inr ⟨a, b, by linarith, by linarith⟩
    · linarith
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact ⟨Or.inl ⟨a, b⟩, mul_pos (by linarith) (by linarith)⟩
    · exact ⟨Or.inr ⟨a, b⟩, mul_pos (by linarith) (by linarith)⟩

private theorem twoComponent_fig1_ratio_rew (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ ≠ 0) :
    (g₁₁ - g₁₂) / (g₂₂ - g₁₂) = (g₁₁ / g₁₂ - 1) / (g₂₂ / g₁₂ - 1) ∧
    ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) =
      g₁₂ * (((1 - (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) / (g₂₂ / g₁₂ - 1)) *
        ((g₁₁ / g₁₂ + g₂₂ / g₁₂ - 2) / (g₂₂ / g₁₂ - 1))) := by
  obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hg₁₂
  have e3 : (g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂) =
      (g₁₁ / g₁₂ + g₂₂ / g₁₂ - 2) / (g₂₂ / g₁₂ - 1) := by field_simp [hg₁₂]
  exact ⟨e1, by rw [e2, e3]; ring⟩

/-- Fig. 1(b) (`g₁₂ > 0`) DD region classification in normalized ratios `(r₁, r₂)`. -/
theorem twoComponent_fig1b_DD_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : 0 < g₁₂) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) < 0) ↔
      (1 < g₁₁ / g₁₂ ∧ 1 < g₂₂ / g₁₂) ∨
      (g₁₁ / g₁₂ < 1 ∧ g₂₂ / g₁₂ < 1 ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) := by
  obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hg₁₂.ne'
  rw [e1, e2, mul_neg_left_iff hg₁₂]; exact ratio_same_quad_iff hr₂

/-- Fig. 1(b) (`g₁₂ > 0`) BB region classification in normalized ratios `(r₁, r₂)`. -/
theorem twoComponent_fig1b_BB_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : 0 < g₁₂) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) ↔
      g₁₁ / g₁₂ < 0 ∧ g₂₂ / g₁₂ < 0 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂) := by
  obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hg₁₂.ne'
  rw [e1, e2, mul_pos_iff_of_pos_left hg₁₂]; exact ratio_neg_quad_iff hr₂

/-- Fig. 1(b) (`g₁₂ > 0`) mixed DB (density-dip) region classification in normalized ratios. -/
theorem twoComponent_fig1b_DB_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : 0 < g₁₂) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (∃ (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) + w ^ 2 = 0) ∧
      k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2 < 0) ↔
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ g₁₁ / g₁₂ + g₂₂ / g₁₂ < 2) ∨
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ g₁₁ / g₁₂ + g₂₂ / g₁₂ < 2) := by
  have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hg₁₂.ne'])
  have hneg : ∀ x : ℝ, (0 < (-1) * x ↔ x < 0) :=
    fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff := twoComponent_mixed_signed_iff g₁₁ g₁₂ g₂₂ (-1) hg
  simp_rw [hneg] at hiff; rw [hiff]
  obtain ⟨e1, e2⟩ := twoComponent_fig1_ratio_rew g₁₁ g₁₂ g₂₂ hg₁₂.ne'
  rw [e1, e2, mul_neg_left_iff hg₁₂]; exact (ratio_mixed_regions_iff hr₂).1

/-- Fig. 1(b) (`g₁₂ > 0`) mixed BD (density-hump) region classification in normalized ratios. -/
theorem twoComponent_fig1b_BD_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : 0 < g₁₂) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (∃ (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) + w ^ 2 = 0) ∧
      0 < k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2) ↔
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 2 < g₁₁ / g₁₂ + g₂₂ / g₁₂ ∧
        (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 2 < g₁₁ / g₁₂ + g₂₂ / g₁₂ ∧
        (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) := by
  have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hg₁₂.ne'])
  have hiff := twoComponent_mixed_signed_iff g₁₁ g₁₂ g₂₂ 1 hg
  simp_rw [one_mul] at hiff; rw [hiff]
  obtain ⟨e1, e2⟩ := twoComponent_fig1_ratio_rew g₁₁ g₁₂ g₂₂ hg₁₂.ne'
  rw [e1, e2, mul_pos_iff_of_pos_left hg₁₂]; exact (ratio_mixed_regions_iff hr₂).2

/-- Fig. 1(a) (`g₁₂ < 0`) BB region classification in normalized ratios `(r₁, r₂)`. -/
theorem twoComponent_fig1a_BB_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ < 0) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) ↔
      (1 < g₁₁ / g₁₂ ∧ 1 < g₂₂ / g₁₂) ∨
      (g₁₁ / g₁₂ < 1 ∧ g₂₂ / g₁₂ < 1 ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) := by
  obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hg₁₂.ne
  rw [e1, e2, mul_pos_neg_iff hg₁₂]; exact ratio_same_quad_iff hr₂

/-- Fig. 1(a) (`g₁₂ < 0`) DD region classification in normalized ratios `(r₁, r₂)`. -/
theorem twoComponent_fig1a_DD_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ < 0) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) < 0) ↔
      g₁₁ / g₁₂ < 0 ∧ g₂₂ / g₁₂ < 0 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂) := by
  obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hg₁₂.ne
  rw [e1, e2, mul_neg_neg_iff hg₁₂]; exact ratio_neg_quad_iff hr₂

/-- Fig. 1(a) (`g₁₂ < 0`) mixed BD (density-hump) region classification in normalized ratios. -/
theorem twoComponent_fig1a_BD_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ < 0) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (∃ (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) + w ^ 2 = 0) ∧
      0 < k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2) ↔
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ g₁₁ / g₁₂ + g₂₂ / g₁₂ < 2) ∨
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ g₁₁ / g₁₂ + g₂₂ / g₁₂ < 2) := by
  have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hg₁₂.ne])
  have hiff := twoComponent_mixed_signed_iff g₁₁ g₁₂ g₂₂ 1 hg
  simp_rw [one_mul] at hiff; rw [hiff]
  obtain ⟨e1, e2⟩ := twoComponent_fig1_ratio_rew g₁₁ g₁₂ g₂₂ hg₁₂.ne
  rw [e1, e2, mul_pos_neg_iff hg₁₂]; exact (ratio_mixed_regions_iff hr₂).1

/-- Fig. 1(a) (`g₁₂ < 0`) mixed DB (density-dip) region classification in normalized ratios. -/
theorem twoComponent_fig1a_DB_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg₁₂ : g₁₂ < 0) (hr₂ : g₂₂ / g₁₂ ≠ 1) :
    (∃ (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) + w ^ 2 = 0) ∧
      k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2 < 0) ↔
      (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 2 < g₁₁ / g₁₂ + g₂₂ / g₁₂ ∧
        (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) ∨
      (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 2 < g₁₁ / g₁₂ + g₂₂ / g₁₂ ∧
        (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) := by
  have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hg₁₂.ne])
  have hneg : ∀ x : ℝ, (0 < (-1) * x ↔ x < 0) :=
    fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff := twoComponent_mixed_signed_iff g₁₁ g₁₂ g₂₂ (-1) hg
  simp_rw [hneg] at hiff; rw [hiff]
  obtain ⟨e1, e2⟩ := twoComponent_fig1_ratio_rew g₁₁ g₁₂ g₂₂ hg₁₂.ne
  rw [e1, e2, mul_neg_neg_iff hg₁₂]; exact (ratio_mixed_regions_iff hr₂).2

/-- Exact component-polarity classification (`kind2 .bright .dark` vs. `kind2 .dark .bright`)
across the mixed-soliton wedges of Fig. 1 (`\label{zong}`) in normalized ratios
`(r₁, r₂) = (g₁₁ / g₁₂, g₂₂ / g₁₂)` for `r₂ ≠ 1` and `f₀ ≠ 0`. -/
theorem twoComponent_fig1_polarity_regions (g₁₁ g₁₂ g₂₂ f₀ : ℝ)
    (hr₂ : g₂₂ / g₁₂ ≠ 1) (hf₀ : f₀ ≠ 0) :
    (0 < g₁₂ →
      ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
        (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) ∨
        (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂))) ∧
      ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
        (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
        (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1))) ∧
    (g₁₂ < 0 →
      ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
        (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)) ∨
        (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1)) ∧
      ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
        (g₁₁ / g₁₂ < 1 ∧ 1 < g₂₂ / g₁₂ ∧ (g₁₁ / g₁₂) * (g₂₂ / g₁₂) < 1) ∨
        (1 < g₁₁ / g₁₂ ∧ g₂₂ / g₁₂ < 1 ∧ 1 < (g₁₁ / g₁₂) * (g₂₂ / g₁₂)))) := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hpos.ne'])
    obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hpos.ne'
    refine ⟨?_, ?_⟩
    · rw [twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀, e1, e2, mul_pos_iff_of_pos_left hpos]
      exact ratio_opp_pos_iff hr₂
    · rw [twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀, e1, e2, mul_neg_left_iff hpos]
      exact ratio_opp_neg_iff hr₂
  · have hg : g₂₂ ≠ g₁₂ := fun h ↦ hr₂ (by simp [h, hneg.ne])
    obtain ⟨e1, e2⟩ := twoComponent_ratio_eqs g₁₁ g₁₂ g₂₂ hneg.ne
    refine ⟨?_, ?_⟩
    · rw [twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀, e1, e2, mul_pos_neg_iff hneg]
      exact ratio_opp_neg_iff hr₂
    · rw [twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀, e1, e2, mul_neg_neg_iff hneg]
      exact ratio_opp_pos_iff hr₂

/-- Non-existence of non-trivial (`f₀ ≠ 0, f₁ ≠ 0, 0 < w`) two-component vector solitons on the
red dotted Fig. 1 (`\label{zong}`) boundary lines `g₁₁ = g₁₂`, `g₂₂ = g₁₂`, or
`g₁₁ * g₂₂ = g₁₂ ^ 2` away from the integrable Manakov point `(g₁₁ = g₁₂ ∧ g₂₂ = g₁₂)`. -/
theorem twoComponent_fig1_boundary_no_nontrivial_soliton (g₁₁ g₁₂ g₂₂ : ℝ)
    (hnonmanakov : ¬ (g₁₁ = g₁₂ ∧ g₂₂ = g₁₂))
    (hbdy : g₁₁ = g₁₂ ∨ g₂₂ = g₁₂ ∨ g₁₁ * g₂₂ = g₁₂ ^ 2)
    (k₁ k₂ : SolitonKind) (f₀ f₁ w : ℝ) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hw : 0 < w) :
    ¬ ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0 := by
  intro hpar
  by_cases hg : g₂₂ = g₁₂
  · have hg11 : g₁₁ ≠ g₁₂ := fun h ↦ hnonmanakov ⟨h, hg⟩
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, couplingMatrix2_zero_zero,
      couplingMatrix2_zero_one, couplingMatrix2_one_zero, couplingMatrix2_one_one,
      kind2_zero, kind2_one, Matrix.cons_val_zero] at hpar
    have hsub : (g₁₁ - g₁₂) * (k₁.sign * f₀ ^ 2) = 0 := by
      rw [hg] at hpar; linear_combination hpar.1 - hpar.2
    have hmul := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg11)
    exact hf₀ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left k₁.sign_ne_zero))
  · rcases hbdy with h11 | h22 | hhyp
    · have h1 := ((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg k₁ k₂ ![f₀, f₁] w).mp hpar).1
      rw [h11, sub_self, zero_div, zero_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_eq_zero] at h1
      exact hf₁ (sq_eq_zero_iff.mp (h1.resolve_left k₂.sign_ne_zero))
    · exact hg h22
    · have h2 := ((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg k₁ k₂ ![f₀, f₁] w).mp hpar).2
      rw [hhyp, sub_self, zero_div, zero_mul] at h2
      linarith [sq_pos_of_pos hw]

end Papers.arxiv_2208_05696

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
public import Papers.arxiv_2208_05696.ExactSoliton

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Component Vector Soliton Regimes, Non-Coexistence, and Explicit Solutions

Formalizes the two-component ($N = 2$) specialization of the $N$-component coupled nonlinear
Schrödinger equation (CNLSE): the symmetric `2 × 2` coupling matrix `couplingMatrix2`, polarity
pair `kind2`, decoupling into two independent scalar models at `g₁₂ = 0`, the explicit
amplitude–width relations Eq. (`\label{region}`), existence and non-coexistence regions for BB,
DD, DB, and BD vector solitons, coexistence and arbitrary DD background ratios in the integrable
Manakov limit vs. background-to-amplitude locking in nonintegrable systems, and all four explicit
square-root solution families (`Supplementalmeterial.tex` Sec. `\label{2}`).

## Main declarations

* `Papers.«arxiv-2208.05696».couplingMatrix2`, `Papers.«arxiv-2208.05696».kind2`,
  `Papers.«arxiv-2208.05696».twoComponent_param_eqs_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_decoupled_of_g12_zero`: Two-component coupling matrix,
  polarity assignment, Eq. (`\label{region}`) parameter relations, and decoupling at `g₁₂ = 0`.
* `Papers.«arxiv-2208.05696».twoComponent_BB_region_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_DD_region_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_DB_region_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_BD_region_iff`: Existence parameter regions for BB, DD,
  DB, and BD vector solitons.
* `Papers.«arxiv-2208.05696».twoComponent_BB_BD_noncoexistence`,
  `Papers.«arxiv-2208.05696».twoComponent_DD_DB_noncoexistence`,
  `Papers.«arxiv-2208.05696».twoComponent_manakov_coexistence`,
  `Papers.«arxiv-2208.05696».twoComponent_DD_nonintegrable_background_locked`,
  `Papers.«arxiv-2208.05696».twoComponent_DD_manakov_arbitrary_backgrounds`: Non-coexistence and
  DD background locking under nonintegrability vs. coexistence and arbitrary DD backgrounds in the
  Manakov limit.
* `Papers.«arxiv-2208.05696».twoComponent_BB_explicit_solution`,
  `Papers.«arxiv-2208.05696».twoComponent_DB_explicit_solution`,
  `Papers.«arxiv-2208.05696».twoComponent_BD_explicit_solution`,
  `Papers.«arxiv-2208.05696».twoComponent_DD_explicit_solution`: All four explicit square-root
  vector soliton solution families.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines
100–120, Eq. `\label{region}`) and `Supplementalmeterial.tex`
(Sec. `\label{2}`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Two-Component Coupling Matrix, Eq. (`\label{region}`), and Decoupling -/

/-- Symmetric `2 × 2` nonlinear interaction matrix `!![g₁₁, g₁₂; g₁₂, g₂₂]`. -/
@[expose] def couplingMatrix2 (g₁₁ g₁₂ g₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g₁₁, g₁₂; g₁₂, g₂₂]

/-- Polarity pair `![k₁, k₂]` for a two-component vector soliton. -/
@[expose] def kind2 (k₁ k₂ : SolitonKind) : Fin 2 → SolitonKind :=
  ![k₁, k₂]

@[simp] theorem couplingMatrix2_zero_zero (g₁₁ g₁₂ g₂₂ : ℝ) :
    couplingMatrix2 g₁₁ g₁₂ g₂₂ 0 0 = g₁₁ := rfl

@[simp] theorem couplingMatrix2_zero_one (g₁₁ g₁₂ g₂₂ : ℝ) :
    couplingMatrix2 g₁₁ g₁₂ g₂₂ 0 1 = g₁₂ := rfl

@[simp] theorem couplingMatrix2_one_zero (g₁₁ g₁₂ g₂₂ : ℝ) :
    couplingMatrix2 g₁₁ g₁₂ g₂₂ 1 0 = g₁₂ := rfl

@[simp] theorem couplingMatrix2_one_one (g₁₁ g₁₂ g₂₂ : ℝ) :
    couplingMatrix2 g₁₁ g₁₂ g₂₂ 1 1 = g₂₂ := rfl

@[simp] theorem kind2_zero (k₁ k₂ : SolitonKind) : kind2 k₁ k₂ 0 = k₁ := rfl

@[simp] theorem kind2_one (k₁ k₂ : SolitonKind) : kind2 k₁ k₂ 1 = k₂ := rfl

private theorem twoComponent_sum_iff (g₁₁ g₁₂ g₂₂ : ℝ) (k₁ k₂ : SolitonKind)
    (f : Fin 2 → ℝ) (w : ℝ) :
    (∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) +
        w ^ 2 = 0) ↔
      g₁₁ * (k₁.sign * f 0 ^ 2) + g₁₂ * (k₂.sign * f 1 ^ 2) + w ^ 2 = 0 ∧
      g₁₂ * (k₁.sign * f 0 ^ 2) + g₂₂ * (k₂.sign * f 1 ^ 2) + w ^ 2 = 0 := by
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, couplingMatrix2_zero_zero,
    couplingMatrix2_zero_one, couplingMatrix2_one_zero, couplingMatrix2_one_one,
    kind2_zero, kind2_one]

/-- Explicit two-component amplitude–width parameter equations Eq. (`\label{region}`): when
`g₂₂ ≠ g₁₂`, the `N = 2` linear existence system is equivalent to
`α₂ f₂² = ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) α₁ f₁²` and
`w² = ((g₁₂² - g₁₁ g₂₂) / (g₂₂ - g₁₂)) α₁ f₁²`. -/
theorem twoComponent_param_eqs_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ) :
    (∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) +
        w ^ 2 = 0) ↔
      k₂.sign * f 1 ^ 2 = ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * (k₁.sign * f 0 ^ 2) ∧
      w ^ 2 = ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * (k₁.sign * f 0 ^ 2) := by
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  rw [twoComponent_sum_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx₂, hw⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hden]; linear_combination h2 - h1
  · rw [div_mul_eq_mul_div, eq_div_iff hden]; linear_combination g₂₂ * h1 - g₁₂ * h2
  · rw [hx₂, hw]; field_simp [hden]; ring
  · rw [hx₂, hw]; field_simp [hden]; ring

/-- Decoupling of the two-component CNLSE and algebraic soliton parameter conditions when
`g₁₂ = 0` (`vectorletter.tex`, line 104): `IsCNLSESolution (couplingMatrix2 g₁₁ 0 g₂₂) ψ`
decouples into two independent scalar (`N = 1`) CNLSEs for `ψ 0` and `ψ 1`, and
`IsSolitonParamValid` decouples into independent scalar parameter conditions. -/
theorem twoComponent_decoupled_of_g12_zero (g₁₁ g₂₂ : ℝ)
    (ψ : Fin 2 → ℝ → ℝ → ℂ) (k₁ k₂ : SolitonKind) (f a : Fin 2 → ℝ) (w v : ℝ) :
    (IsCNLSESolution (couplingMatrix2 g₁₁ 0 g₂₂) ψ ↔
      IsCNLSESolution (Matrix.of ![![g₁₁]]) (fun _ ↦ ψ 0) ∧
      IsCNLSESolution (Matrix.of ![![g₂₂]]) (fun _ ↦ ψ 1)) ∧
    (IsSolitonParamValid (couplingMatrix2 g₁₁ 0 g₂₂) (kind2 k₁ k₂) f a w v ↔
      IsSolitonParamValid (Matrix.of ![![g₁₁]]) (fun _ ↦ k₁) ![f 0] ![a 0] w v ∧
      IsSolitonParamValid (Matrix.of ![![g₂₂]]) (fun _ ↦ k₂) ![f 1] ![a 1] w v) ∧
    (IsSolitonParamValid (couplingMatrix2 g₁₁ 0 g₂₂) (kind2 k₁ k₂) f a w v ↔
      (g₁₁ * k₁.sign * f 0 ^ 2 + w ^ 2 = 0 ∧
        (k₁ = .dark → f 0 ^ 2 ≤ a 0 ^ 2 ∧ v * f 0 = w * Real.sqrt (a 0 ^ 2 - f 0 ^ 2))) ∧
      (g₂₂ * k₂.sign * f 1 ^ 2 + w ^ 2 = 0 ∧
        (k₂ = .dark → f 1 ^ 2 ≤ a 1 ^ 2 ∧ v * f 1 = w * Real.sqrt (a 1 ^ 2 - f 1 ^ 2)))) := by
  have hpde : IsCNLSESolution (couplingMatrix2 g₁₁ 0 g₂₂) ψ ↔
      IsCNLSESolution (Matrix.of ![![g₁₁]]) (fun _ ↦ ψ 0) ∧
      IsCNLSESolution (Matrix.of ![![g₂₂]]) (fun _ ↦ ψ 1) := by
    simp only [isCNLSESolution_iff, Fin.forall_fin_two, Fin.forall_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_one, couplingMatrix2_zero_zero, couplingMatrix2_zero_one,
      couplingMatrix2_one_zero, couplingMatrix2_one_one, zero_mul, add_zero, zero_add,
      Matrix.of_apply, Matrix.cons_val_zero]
  have hval_eq : IsSolitonParamValid (couplingMatrix2 g₁₁ 0 g₂₂) (kind2 k₁ k₂) f a w v ↔
      (g₁₁ * k₁.sign * f 0 ^ 2 + w ^ 2 = 0 ∧
        (k₁ = .dark → f 0 ^ 2 ≤ a 0 ^ 2 ∧ v * f 0 = w * Real.sqrt (a 0 ^ 2 - f 0 ^ 2))) ∧
      (g₂₂ * k₂.sign * f 1 ^ 2 + w ^ 2 = 0 ∧
        (k₂ = .dark → f 1 ^ 2 ≤ a 1 ^ 2 ∧ v * f 1 = w * Real.sqrt (a 1 ^ 2 - f 1 ^ 2))) := by
    simp only [isSolitonParamValid_iff, Fin.forall_fin_two, Fin.sum_univ_two,
      couplingMatrix2_zero_zero, couplingMatrix2_zero_one, couplingMatrix2_one_zero,
      couplingMatrix2_one_one, kind2_zero, kind2_one, zero_mul, add_zero, zero_add, mul_assoc]
    tauto
  have hval1 : IsSolitonParamValid (Matrix.of ![![g₁₁]]) (fun _ ↦ k₁) ![f 0] ![a 0] w v ↔
      g₁₁ * k₁.sign * f 0 ^ 2 + w ^ 2 = 0 ∧
        (k₁ = .dark → f 0 ^ 2 ≤ a 0 ^ 2 ∧ v * f 0 = w * Real.sqrt (a 0 ^ 2 - f 0 ^ 2)) := by
    simp only [isSolitonParamValid_iff, Fin.forall_fin_one, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, mul_assoc]
  have hval2 : IsSolitonParamValid (Matrix.of ![![g₂₂]]) (fun _ ↦ k₂) ![f 1] ![a 1] w v ↔
      g₂₂ * k₂.sign * f 1 ^ 2 + w ^ 2 = 0 ∧
        (k₂ = .dark → f 1 ^ 2 ≤ a 1 ^ 2 ∧ v * f 1 = w * Real.sqrt (a 1 ^ 2 - f 1 ^ 2)) := by
    simp only [isSolitonParamValid_iff, Fin.forall_fin_one, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, mul_assoc]
  exact ⟨hpde, by rw [hval_eq, hval1, hval2], hval_eq⟩

private theorem twoComponent_g12_zero_sign_iff (g₁₁ g₂₂ f₀ : ℝ) (hf₀ : f₀ ≠ 0)
    (k₁ k₂ : SolitonKind) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ 0 g₂₂ i j *
        ((kind2 k₁ k₂ j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
      g₁₁ * k₁.sign < 0 ∧ g₂₂ * k₂.sign < 0 := by
  simp_rw [twoComponent_sum_iff, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero,
    zero_add]
  have hf₀_sq : 0 < f₀ ^ 2 := sq_pos_of_ne_zero hf₀
  refine ⟨fun ⟨f₁, w, hf₁, hw, h1, h2⟩ ↦ ?_, fun ⟨hg1, hg2⟩ ↦ ?_⟩
  · have hsq1 : 0 < f₁ ^ 2 := sq_pos_of_ne_zero hf₁
    have hsqw : 0 < w ^ 2 := sq_pos_of_pos hw
    exact ⟨by nlinarith, by nlinarith⟩
  · have hp1 : 0 < -(g₁₁ * k₁.sign) * f₀ ^ 2 := mul_pos (neg_pos.mpr hg1) hf₀_sq
    set w := Real.sqrt (-(g₁₁ * k₁.sign) * f₀ ^ 2)
    have hw : 0 < w := Real.sqrt_pos.mpr hp1
    have hp2 : 0 < w ^ 2 / -(g₂₂ * k₂.sign) := div_pos (sq_pos_of_pos hw) (neg_pos.mpr hg2)
    set f₁ := Real.sqrt (w ^ 2 / -(g₂₂ * k₂.sign))
    have hden2 : -(g₂₂ * k₂.sign) ≠ 0 := (neg_pos.mpr hg2).ne'
    refine ⟨f₁, w, (Real.sqrt_pos.mpr hp2).ne', hw, by linarith [Real.sq_sqrt hp1.le], ?_⟩
    rw [← mul_assoc, Real.sq_sqrt hp2.le]
    linear_combination -mul_div_cancel₀ (w ^ 2) hden2

/-- Characterization of all four polarity regimes (`BB`, `DD`, `DB`, `BD`) in the decoupled limit
`g₁₂ = 0` (`vectorletter.tex`, line 104), including the degenerate cases `g₁₁ = 0` or `g₂₂ = 0`
where no nontrivial (`f₀ ≠ 0`, `f₁ ≠ 0`, `0 < w`) soliton exists. -/
theorem twoComponent_g12_zero_regimes (g₁₁ g₂₂ f₀ : ℝ) (hf₀ : f₀ ≠ 0) :
    ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ 0 g₂₂ i j *
        ((kind2 .bright .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
      g₁₁ < 0 ∧ g₂₂ < 0) ∧
    ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ 0 g₂₂ i j *
        ((kind2 .dark .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
      0 < g₁₁ ∧ 0 < g₂₂) ∧
    ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ 0 g₂₂ i j *
        ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
      0 < g₁₁ ∧ g₂₂ < 0) ∧
    ((∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ 0 g₂₂ i j *
        ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ↔
      g₁₁ < 0 ∧ 0 < g₂₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [SolitonKind.sign_bright] using
      twoComponent_g12_zero_sign_iff g₁₁ g₂₂ f₀ hf₀ .bright .bright
  · simpa [SolitonKind.sign_dark] using
      twoComponent_g12_zero_sign_iff g₁₁ g₂₂ f₀ hf₀ .dark .dark
  · simpa [SolitonKind.sign_dark, SolitonKind.sign_bright] using
      twoComponent_g12_zero_sign_iff g₁₁ g₂₂ f₀ hf₀ .dark .bright
  · simpa [SolitonKind.sign_bright, SolitonKind.sign_dark] using
      twoComponent_g12_zero_sign_iff g₁₁ g₂₂ f₀ hf₀ .bright .dark

/-! ### 2. Existence Regions, Non-Coexistence, and Manakov Limit -/

private theorem exists_nz_sq_iff {c s : ℝ} (hs : 0 < s) :
    (∃ x : ℝ, x ≠ 0 ∧ x ^ 2 = c * s) ↔ 0 < c :=
  ⟨fun ⟨_, hx, h⟩ ↦ (mul_pos_iff_of_pos_right hs).mp (h ▸ sq_pos_of_ne_zero hx),
    fun hc ↦ ⟨Real.sqrt (c * s), (Real.sqrt_pos.mpr (mul_pos hc hs)).ne',
      Real.sq_sqrt (mul_pos hc hs).le⟩⟩

private theorem exists_pos_sq_iff {c s : ℝ} (hs : 0 < s) :
    (∃ w : ℝ, 0 < w ∧ w ^ 2 = c * s) ↔ 0 < c :=
  ⟨fun ⟨_, hw, h⟩ ↦ (mul_pos_iff_of_pos_right hs).mp (h ▸ sq_pos_of_pos hw),
    fun hc ↦ ⟨Real.sqrt (c * s), Real.sqrt_pos.mpr (mul_pos hc hs),
      Real.sq_sqrt (mul_pos hc hs).le⟩⟩

private theorem twoComponent_signed_region_iff {α₁ α₂ R₁ R₂ f₀ : ℝ}
    (hα₂ : α₂ = 1 ∨ α₂ = -1) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ α₂ * f₁ ^ 2 = R₁ * (α₁ * f₀ ^ 2) ∧
      w ^ 2 = R₂ * (α₁ * f₀ ^ 2)) ↔ 0 < α₁ * α₂ * R₁ ∧ 0 < α₁ * R₂ := by
  have hs : 0 < f₀ ^ 2 := sq_pos_of_ne_zero hf₀
  have h1 : ∀ f₁ : ℝ, (α₂ * f₁ ^ 2 = R₁ * (α₁ * f₀ ^ 2) ↔ f₁ ^ 2 = (α₁ * α₂ * R₁) * f₀ ^ 2) := by
    intro f₁; rcases hα₂ with rfl | rfl <;> constructor <;> intro h <;> linarith
  have h2 : ∀ w : ℝ, (w ^ 2 = R₂ * (α₁ * f₀ ^ 2) ↔ w ^ 2 = (α₁ * R₂) * f₀ ^ 2) := fun _ ↦ by ring_nf
  simp_rw [h1, h2]
  rw [← exists_nz_sq_iff hs, ← exists_pos_sq_iff hs]
  exact ⟨fun ⟨f₁, w, hf₁, hw, a, b⟩ ↦ ⟨⟨f₁, hf₁, a⟩, ⟨w, hw, b⟩⟩,
    fun ⟨⟨f₁, hf₁, a⟩, ⟨w, hw, b⟩⟩ ↦ ⟨f₁, w, hf₁, hw, a, b⟩⟩

/-- Bright-bright (BB) parameter region equivalence for `N = 2` when `g₂₂ ≠ g₁₂` and `f₀ ≠ 0`. -/
theorem twoComponent_BB_region_iff (g₁₁ g₁₂ g₂₂ f₀ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .bright j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0) ↔
      0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) := by
  simp_rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .bright .bright,
    SolitonKind.sign_bright, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [twoComponent_signed_region_iff (Or.inl rfl) hf₀]
  norm_num

/-- Dark-dark (DD) parameter region equivalence for `N = 2` when `g₂₂ ≠ g₁₂` and `f₀ ≠ 0`. -/
theorem twoComponent_DD_region_iff (g₁₁ g₁₂ g₂₂ f₀ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .dark .dark j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0) ↔
      0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧ (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) < 0 := by
  simp_rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .dark,
    SolitonKind.sign_dark, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [twoComponent_signed_region_iff (Or.inr rfl) hf₀]
  norm_num

/-- Dark-bright (`![.dark, .bright]`) parameter region equivalence for `N = 2` when `g₂₂ ≠ g₁₂`
and `f₀ ≠ 0`. -/
theorem twoComponent_DB_region_iff (g₁₁ g₁₂ g₂₂ f₀ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0) ↔
      (g₁₁ - g₁₂) / (g₂₂ - g₁₂) < 0 ∧ (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) < 0 := by
  simp_rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .bright,
    SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [twoComponent_signed_region_iff (Or.inl rfl) hf₀]
  norm_num

/-- Bright-dark (`![.bright, .dark]`) parameter region equivalence for `N = 2` when `g₂₂ ≠ g₁₂`
and `f₀ ≠ 0`. -/
theorem twoComponent_BD_region_iff (g₁₁ g₁₂ g₂₂ f₀ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ w : ℝ, f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0) ↔
      (g₁₁ - g₁₂) / (g₂₂ - g₁₂) < 0 ∧ 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) := by
  simp_rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .bright .dark,
    SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [twoComponent_signed_region_iff (Or.inr rfl) hf₀]
  norm_num

private theorem twoComponent_param_eq_zero_of_eq22 {g₁₁ g₁₂ : ℝ} (hg : g₁₁ ≠ g₁₂)
    (k₁ k₂ : SolitonKind) (f₀ f₁ w : ℝ)
    (hsol : ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₁₂ i j * ((kind2 k₁ k₂ j).sign * ![f₀, f₁] j ^ 2)) +
        w ^ 2 = 0) :
    f₀ = 0 := by
  rw [twoComponent_sum_iff, Matrix.cons_val_zero] at hsol
  have hsub : (g₁₁ - g₁₂) * (k₁.sign * f₀ ^ 2) = 0 := by linear_combination hsol.1 - hsol.2
  have hmul := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left k₁.sign_ne_zero)

/-- Non-coexistence of exact BB and mixed BD/DB solitons in nonintegrable two-component models
(`¬ (g₁₁ = g₁₂ ∧ g₁₂ = g₂₂)`, `vectorletter.tex`, line 116). -/
theorem twoComponent_BB_BD_noncoexistence (g₁₁ g₁₂ g₂₂ : ℝ)
    (hnonint : ¬ (g₁₁ = g₁₂ ∧ g₁₂ = g₂₂)) :
    ¬ ((∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .bright .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ∧
       ((∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ∨
        (∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0))) := by
  rintro ⟨⟨f₀, f₁, w, hf₀, hf₁, hw, hBB⟩, hBD⟩
  by_cases hg : g₂₂ = g₁₂
  · subst hg
    exact hf₀ (twoComponent_param_eq_zero_of_eq22
      (fun h ↦ hnonint ⟨h, rfl⟩) .bright .bright f₀ f₁ w hBB)
  · have h1 := ((twoComponent_BB_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀).mp ⟨f₁, w, hf₁, hw, hBB⟩).1
    rcases hBD with ⟨f₀', f₁', w', hf₀', hf₁', hw', h⟩ | ⟨f₀', f₁', w', hf₀', hf₁', hw', h⟩
    · linarith [((twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ f₀' hg hf₀').mp
        ⟨f₁', w', hf₁', hw', h⟩).1]
    · linarith [((twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ f₀' hg hf₀').mp
        ⟨f₁', w', hf₁', hw', h⟩).1]

/-- Non-coexistence of exact DD and mixed DB/BD solitons in nonintegrable two-component models
(`¬ (g₁₁ = g₁₂ ∧ g₁₂ = g₂₂)`, `vectorletter.tex`, line 116). -/
theorem twoComponent_DD_DB_noncoexistence (g₁₁ g₁₂ g₂₂ : ℝ)
    (hnonint : ¬ (g₁₁ = g₁₂ ∧ g₁₂ = g₂₂)) :
    ¬ ((∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .dark .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ∧
       ((∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .dark .bright j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0) ∨
        (∃ f₀ f₁ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 2,
          (∑ j : Fin 2,
            couplingMatrix2 g₁₁ g₁₂ g₂₂ i j *
              ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) + w ^ 2 = 0))) := by
  rintro ⟨⟨f₀, f₁, w, hf₀, hf₁, hw, hDD⟩, hDB⟩
  by_cases hg : g₂₂ = g₁₂
  · subst hg
    exact hf₀ (twoComponent_param_eq_zero_of_eq22
      (fun h ↦ hnonint ⟨h, rfl⟩) .dark .dark f₀ f₁ w hDD)
  · have h1 := ((twoComponent_DD_region_iff g₁₁ g₁₂ g₂₂ f₀ hg hf₀).mp ⟨f₁, w, hf₁, hw, hDD⟩).1
    rcases hDB with ⟨f₀', f₁', w', hf₀', hf₁', hw', h⟩ | ⟨f₀', f₁', w', hf₀', hf₁', hw', h⟩
    · linarith [((twoComponent_DB_region_iff g₁₁ g₁₂ g₂₂ f₀' hg hf₀').mp
        ⟨f₁', w', hf₁', hw', h⟩).1]
    · linarith [((twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ f₀' hg hf₀').mp
        ⟨f₁', w', hf₁', hw', h⟩).1]

private theorem manakov_twoComponent_soliton (g₀ : ℝ) (k₁ k₂ : SolitonKind)
    (f a : Fin 2 → ℝ) (w v : ℝ)
    (hsum : g₀ * (k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2) + w ^ 2 = 0)
    (hd0 : k₁ = .dark → f 0 ^ 2 ≤ a 0 ^ 2 ∧ v * f 0 = w * Real.sqrt (a 0 ^ 2 - f 0 ^ 2))
    (hd1 : k₂ = .dark → f 1 ^ 2 ≤ a 1 ^ 2 ∧ v * f 1 = w * Real.sqrt (a 1 ^ 2 - f 1 ^ 2)) :
    IsSolitonParamValid (couplingMatrix2 g₀ g₀ g₀) (kind2 k₁ k₂) f a w v ∧
    IsCNLSESolution (couplingMatrix2 g₀ g₀ g₀)
      (solitonComponent (couplingMatrix2 g₀ g₀ g₀) (kind2 k₁ k₂) f a w v) := by
  have hvalid : IsSolitonParamValid (couplingMatrix2 g₀ g₀ g₀) (kind2 k₁ k₂) f a w v := by
    rw [isSolitonParamValid_iff, twoComponent_sum_iff]
    refine ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
    · linear_combination hsum
    · linear_combination hsum
    · fin_cases i
      · exact hd0 hi
      · exact hd1 hi
  exact ⟨hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Coexistence of vector soliton families in the integrable Manakov model
(`g₁₁ = g₁₂ = g₂₂`, `g₁₂ ≠ 0`, `vectorletter.tex`, line 116): BB, BD, and DB coexist when
`g₁₂ < 0`, while DD, DB, and BD coexist when `0 < g₁₂`. -/
theorem twoComponent_manakov_coexistence (g₁₁ g₁₂ g₂₂ : ℝ)
    (hm1 : g₁₁ = g₁₂) (hm2 : g₁₂ = g₂₂) :
    let g := couplingMatrix2 g₁₁ g₁₂ g₂₂
    (g₁₂ < 0 →
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .bright .bright) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .bright .bright) f a w v)) ∧
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .bright .dark) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .bright .dark) f a w v)) ∧
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .dark .bright) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .dark .bright) f a w v))) ∧
    (0 < g₁₂ →
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .dark .dark) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .dark .dark) f a w v)) ∧
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .dark .bright) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .dark .bright) f a w v)) ∧
      (∃ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
        IsSolitonParamValid g (kind2 .bright .dark) f a w v ∧
        IsCNLSESolution g (solitonComponent g (kind2 .bright .dark) f a w v))) := by
  subst hm1 hm2
  refine ⟨fun hneg ↦ ⟨?_, ?_, ?_⟩, fun hpos ↦ ⟨?_, ?_, ?_⟩⟩
  · have hw2 : 0 < -2 * g₁₁ := by linarith
    obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .bright .bright ![1, 1] ![0, 0]
      (Real.sqrt (-2 * g₁₁)) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sq_sqrt hw2.le]
        simp only [SolitonKind.sign_bright]; ring)
      (fun h ↦ SolitonKind.noConfusion h) (fun h ↦ SolitonKind.noConfusion h)
    exact ⟨![1, 1], ![0, 0], Real.sqrt (-2 * g₁₁), 0, by simp, by simp,
      Real.sqrt_pos.mpr hw2, hv, hs⟩
  · have hw1 : 0 < -g₁₁ := neg_pos.mpr hneg
    obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .bright .dark ![Real.sqrt 2, 1] ![0, 1]
      (Real.sqrt (-g₁₁)) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hw1.le]
        simp only [SolitonKind.sign_bright, SolitonKind.sign_dark]; ring)
      (fun h ↦ SolitonKind.noConfusion h) (fun _ ↦ by simp)
    exact ⟨![Real.sqrt 2, 1], ![0, 1], Real.sqrt (-g₁₁), 0, by simp, by simp,
      Real.sqrt_pos.mpr hw1, hv, hs⟩
  · have hw1 : 0 < -g₁₁ := neg_pos.mpr hneg
    obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .dark .bright ![1, Real.sqrt 2] ![1, 0]
      (Real.sqrt (-g₁₁)) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hw1.le]
        simp only [SolitonKind.sign_dark, SolitonKind.sign_bright]; ring)
      (fun _ ↦ by simp) (fun h ↦ SolitonKind.noConfusion h)
    exact ⟨![1, Real.sqrt 2], ![1, 0], Real.sqrt (-g₁₁), 0, by simp, by simp,
      Real.sqrt_pos.mpr hw1, hv, hs⟩
  · have hw2 : 0 < 2 * g₁₁ := by linarith
    obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .dark .dark ![1, 1] ![1, 1]
      (Real.sqrt (2 * g₁₁)) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sq_sqrt hw2.le]
        simp only [SolitonKind.sign_dark]; ring)
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    exact ⟨![1, 1], ![1, 1], Real.sqrt (2 * g₁₁), 0, by simp, by simp,
      Real.sqrt_pos.mpr hw2, hv, hs⟩
  · obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .dark .bright
      ![Real.sqrt 2, 1] ![Real.sqrt 2, 0] (Real.sqrt g₁₁) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hpos.le]
        simp only [SolitonKind.sign_dark, SolitonKind.sign_bright]; ring)
      (fun _ ↦ by simp) (fun h ↦ SolitonKind.noConfusion h)
    exact ⟨![Real.sqrt 2, 1], ![Real.sqrt 2, 0], Real.sqrt g₁₁, 0, by simp, by simp,
      Real.sqrt_pos.mpr hpos, hv, hs⟩
  · obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₁₁ .bright .dark
      ![1, Real.sqrt 2] ![0, Real.sqrt 2] (Real.sqrt g₁₁) 0 (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hpos.le]
        simp only [SolitonKind.sign_bright, SolitonKind.sign_dark]; ring)
      (fun h ↦ SolitonKind.noConfusion h) (fun _ ↦ by simp)
    exact ⟨![1, Real.sqrt 2], ![0, Real.sqrt 2], Real.sqrt g₁₁, 0, by simp, by simp,
      Real.sqrt_pos.mpr hpos, hv, hs⟩

/-- Background-to-amplitude locking for nonintegrable (`g₂₂ ≠ g₁₂`) dark-dark (DD) solitons
(`vectorletter.tex`, line 106): any valid DD soliton with `w > 0`, `a 0 ≠ 0`, and `f 0 ≠ 0`
satisfies `(a 1 / a 0)^2 = (f 1 / f 0)^2 = (g₁₁ - g₁₂) / (g₂₂ - g₁₂)`, and `a 1 / a 0 = f 1 / f 0`
for nonnegative backgrounds and amplitudes. -/
theorem twoComponent_DD_nonintegrable_background_locked (g₁₁ g₁₂ g₂₂ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (f a : Fin 2 → ℝ) (w v : ℝ) (hw : 0 < w)
    (ha₀ : a 0 ≠ 0) (hf₀ : f 0 ≠ 0)
    (hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .dark) f a w v) :
    (a 1 / a 0) ^ 2 = (f 1 / f 0) ^ 2 ∧
    (a 1 / a 0) ^ 2 = (g₁₁ - g₁₂) / (g₂₂ - g₁₂) ∧
    (0 ≤ a 0 → 0 ≤ a 1 → 0 ≤ f 0 → 0 ≤ f 1 → a 1 / a 0 = f 1 / f 0) := by
  have hsq_bg : a 1 ^ 2 * f 0 ^ 2 = a 0 ^ 2 * f 1 ^ 2 :=
    dark_background_ratio_sq_eq hvalid (i := 1) (j := 0) rfl rfl hw.ne'
  have hratio1 : (a 1 / a 0) ^ 2 = (f 1 / f 0) ^ 2 := by
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 ha₀) (pow_ne_zero 2 hf₀)]
    linarith
  have hpar := ((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .dark f w).mp
    ((isSolitonParamValid_iff _ _ _ _ _ _).mp hvalid).1).1
  simp only [SolitonKind.sign_dark, neg_one_mul] at hpar
  have hf1_sq : f 1 ^ 2 = ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * f 0 ^ 2 := by linarith
  have hratio2 : (a 1 / a 0) ^ 2 = (g₁₁ - g₁₂) / (g₂₂ - g₁₂) := by
    rw [hratio1, div_pow, hf1_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hf₀)]
  refine ⟨hratio1, hratio2, fun ha₀_le ha₁_le hf₀_le hf₁_le ↦ ?_⟩
  exact dark_background_ratio_eq hvalid (i := 1) (j := 0) rfl rfl hw.ne'
    ha₁_le ha₀_le hf₁_le hf₀_le ha₀ hf₀

/-- Arbitrary background amplitudes for integrable Manakov (`g₁₁ = g₁₂ = g₂₂ = g₀ > 0`) dark-dark
(DD) solitons (`vectorletter.tex`, line 106): for any `a₁ > 0` and `a₂ > 0`, an exact DD vector
soliton exists with background `a = ![a₁, a₂]`, without any ratio restriction on `a₂ / a₁`. -/
theorem twoComponent_DD_manakov_arbitrary_backgrounds (g₀ a₁ a₂ : ℝ)
    (hg₀ : 0 < g₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let g := couplingMatrix2 g₀ g₀ g₀
    let a : Fin 2 → ℝ := ![a₁, a₂]
    ∃ (f : Fin 2 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧ 0 < v ∧
      IsSolitonParamValid g (kind2 .dark .dark) f a w v ∧
      IsCNLSESolution g (solitonComponent g (kind2 .dark .dark) f a w v) := by
  dsimp only
  let f : Fin 2 → ℝ := ![a₁ / 2, a₂ / 2]
  let w : ℝ := Real.sqrt (g₀ * ((a₁ / 2) ^ 2 + (a₂ / 2) ^ 2))
  let v : ℝ := Real.sqrt 3 * w
  have hw2_pos : 0 < g₀ * ((a₁ / 2) ^ 2 + (a₂ / 2) ^ 2) := by positivity
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
  have hv_pos : 0 < v := by positivity
  obtain ⟨hv, hs⟩ := manakov_twoComponent_soliton g₀ .dark .dark f ![a₁, a₂] w v
    (by
      simp only [f, w, SolitonKind.sign_dark, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.sq_sqrt hw2_pos.le]
      ring)
    (fun _ ↦ by
      simp only [f, Matrix.cons_val_zero]
      refine ⟨by nlinarith, ?_⟩
      rw [show a₁ ^ 2 - (a₁ / 2) ^ 2 = 3 * (a₁ / 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (half_pos ha₁).le]
      dsimp only [v]
      ring)
    (fun _ ↦ by
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨by nlinarith, ?_⟩
      rw [show a₂ ^ 2 - (a₂ / 2) ^ 2 = 3 * (a₂ / 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (half_pos ha₂).le]
      dsimp only [v]
      ring)
  exact ⟨f, w, v, (half_pos ha₁).ne', (half_pos ha₂).ne', hw_pos, hv_pos, hv, hs⟩

/-! ### 3. Explicit Square-Root Soliton Solutions (`Supplementalmeterial.tex`, Sec. `\label{2}`) -/

/-- Explicit bright-bright (BB) two-component vector soliton solution from
`Supplementalmeterial.tex` Sec. `\label{2}` (i). -/
theorem twoComponent_BB_explicit_solution (g₁₁ g₁₂ g₂₂ f₁ v : ℝ) (a : Fin 2 → ℝ)
    (hg : g₂₂ ≠ g₁₂)
    (hr1 : 0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂))
    (hr2 : 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂))
    (hf₁ : f₁ ≠ 0) :
    let f : Fin 2 → ℝ := ![f₁, Real.sqrt ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * f₁]
    let w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * |f₁|
    0 < w ∧
    IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .bright .bright) f a w v ∧
    IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .bright .bright) f a w v) := by
  dsimp only
  set f : Fin 2 → ℝ := ![f₁, Real.sqrt ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * f₁]
  set w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * |f₁|
  have hw : 0 < w := mul_pos (Real.sqrt_pos.mpr hr2) (abs_pos.mpr hf₁)
  have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (kind2 .bright .bright) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .bright .bright]
      simp only [f, w, SolitonKind.sign_bright, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        mul_pow, Real.sq_sqrt hr1.le, Real.sq_sqrt hr2.le, sq_abs]
      exact ⟨True.intro, True.intro⟩
    · fin_cases i <;> simp [kind2] at hi
  exact ⟨hw, hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Explicit dark-bright (DB) two-component vector soliton solution from
`Supplementalmeterial.tex` Sec. `\label{2}` (ii). -/
theorem twoComponent_DB_explicit_solution (g₁₁ g₁₂ g₂₂ f₁ a₁ a₂ : ℝ)
    (hg : g₂₂ ≠ g₁₂)
    (hr1 : 0 < (g₁₁ - g₁₂) / (g₁₂ - g₂₂))
    (hr2 : 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂))
    (hf₁ : 0 < f₁) (ha₁ : f₁ ≤ a₁) :
    let f : Fin 2 → ℝ := ![f₁, Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * f₁]
    let a : Fin 2 → ℝ := ![a₁, a₂]
    let w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f₁
    let v : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
    0 < w ∧
    IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v ∧
    IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v) := by
  dsimp only
  set f : Fin 2 → ℝ := ![f₁, Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * f₁]
  set a : Fin 2 → ℝ := ![a₁, a₂]
  set w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f₁
  set v : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
  have hw : 0 < w := mul_pos (Real.sqrt_pos.mpr hr2) hf₁
  have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (kind2 .dark .bright) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .bright]
      simp only [f, w, SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, neg_one_mul, mul_pow, Real.sq_sqrt hr1.le,
        Real.sq_sqrt hr2.le]
      have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
      have hden' : g₁₂ - g₂₂ ≠ 0 := sub_ne_zero.mpr hg.symm
      exact ⟨by field_simp [hden, hden']; ring, by field_simp [hden, hden']; ring⟩
    · fin_cases i
      · simp only [f, a, w, v, Fin.zero_eta, Matrix.cons_val_zero]
        exact ⟨(sq_le_sq₀ hf₁.le (hf₁.le.trans ha₁)).mpr ha₁, by ring⟩
      · simp [kind2] at hi
  exact ⟨hw, hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Explicit bright-dark (BD) two-component vector soliton solution from
`Supplementalmeterial.tex` Sec. `\label{2}` (ii) with components `(1, 2)` exchanged. -/
theorem twoComponent_BD_explicit_solution (g₁₁ g₁₂ g₂₂ f₁ a₁ a₂ : ℝ)
    (hg : g₂₂ ≠ g₁₂)
    (hr1 : 0 < (g₁₁ - g₁₂) / (g₁₂ - g₂₂))
    (hr2 : 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂))
    (hf₁ : 0 < f₁)
    (ha₂ : Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * f₁ ≤ a₂) :
    let f₂ : ℝ := Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * f₁
    let f : Fin 2 → ℝ := ![f₁, f₂]
    let a : Fin 2 → ℝ := ![a₁, a₂]
    let w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * f₁
    let v : ℝ := Real.sqrt ((g₁₁ * g₂₂ - g₁₂ ^ 2) / (g₁₁ - g₁₂)) * Real.sqrt (a₂ ^ 2 - f₂ ^ 2)
    0 < w ∧
    IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .bright .dark) f a w v ∧
    IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .bright .dark) f a w v) := by
  dsimp only
  set f₂ : ℝ := Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * f₁
  set f : Fin 2 → ℝ := ![f₁, f₂]
  set a : Fin 2 → ℝ := ![a₁, a₂]
  set w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) * f₁
  set v : ℝ := Real.sqrt ((g₁₁ * g₂₂ - g₁₂ ^ 2) / (g₁₁ - g₁₂)) * Real.sqrt (a₂ ^ 2 - f₂ ^ 2)
  have hw : 0 < w := mul_pos (Real.sqrt_pos.mpr hr2) hf₁
  have hr1_pos : 0 < Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) := Real.sqrt_pos.mpr hr1
  have hf₂_pos : 0 < f₂ := mul_pos hr1_pos hf₁
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  have hden' : g₁₂ - g₂₂ ≠ 0 := sub_ne_zero.mpr hg.symm
  have hg11_ne : g₁₁ - g₁₂ ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hr1; exact lt_irrefl 0 hr1
  have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (kind2 .bright .dark) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .bright .dark]
      have hf0 : f 0 = f₁ := rfl
      have hf1 : f 1 = f₂ := rfl
      rw [hf0, hf1]
      simp only [f₂, w, SolitonKind.sign_bright, SolitonKind.sign_dark, one_mul, neg_one_mul,
        mul_pow, Real.sq_sqrt hr1.le, Real.sq_sqrt hr2.le]
      refine ⟨?_, True.intro⟩
      field_simp [hden, hden']
      ring
    · fin_cases i
      · simp [kind2] at hi
      · dsimp
        change f₂ ^ 2 ≤ a₂ ^ 2 ∧ v * f₂ = w * Real.sqrt (a₂ ^ 2 - f₂ ^ 2)
        refine ⟨(sq_le_sq₀ hf₂_pos.le (hf₂_pos.le.trans ha₂)).mpr ha₂, ?_⟩
        have hquot : (g₁₁ * g₂₂ - g₁₂ ^ 2) / (g₁₁ - g₁₂) =
            ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂)) / ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) := by
          field_simp [hg11_ne, hden, hden']
          ring
        dsimp only [v, w]
        rw [hquot, Real.sqrt_div hr2.le]
        dsimp only [f₂]
        field_simp [hr1_pos.ne']
  exact ⟨hw, hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Explicit dark-dark (DD) two-component vector soliton solution with background-to-amplitude
ratio `a₂ / a₁ = f₂ / f₁` from `Supplementalmeterial.tex` Sec. `\label{2}` (iii). -/
theorem twoComponent_DD_explicit_solution (g₁₁ g₁₂ g₂₂ f₁ a₁ : ℝ)
    (hg : g₂₂ ≠ g₁₂)
    (hr1 : 0 < (g₁₁ - g₁₂) / (g₂₂ - g₁₂))
    (hr2 : 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂))
    (hf₁ : 0 < f₁) (ha₁ : f₁ ≤ a₁) :
    let f₂ : ℝ := Real.sqrt ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * f₁
    let f : Fin 2 → ℝ := ![f₁, f₂]
    let a : Fin 2 → ℝ := ![a₁, (f₂ / f₁) * a₁]
    let w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f₁
    let v : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
    0 < w ∧
    IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .dark) f a w v ∧
    IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .dark) f a w v) := by
  dsimp only
  set f₂ : ℝ := Real.sqrt ((g₁₁ - g₁₂) / (g₂₂ - g₁₂)) * f₁
  set f : Fin 2 → ℝ := ![f₁, f₂]
  set a : Fin 2 → ℝ := ![a₁, (f₂ / f₁) * a₁]
  set w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f₁
  set v : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
  have hw : 0 < w := mul_pos (Real.sqrt_pos.mpr hr2) hf₁
  have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
      (kind2 .dark .dark) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .dark]
      simp only [f, f₂, w, SolitonKind.sign_dark, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_one_mul, mul_pow, Real.sq_sqrt hr1.le, Real.sq_sqrt hr2.le]
      have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
      have hden' : g₁₂ - g₂₂ ≠ 0 := sub_ne_zero.mpr hg.symm
      exact ⟨by ring, by field_simp [hden, hden']; ring⟩
    · fin_cases i
      · simp only [f, a, w, v, Fin.zero_eta, Matrix.cons_val_zero]
        exact ⟨(sq_le_sq₀ hf₁.le (hf₁.le.trans ha₁)).mpr ha₁, by ring⟩
      · simp only [f, a, w, v, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hratio_nonneg : 0 ≤ f₂ / f₁ :=
          div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf₁.le) hf₁.le
        have hsq_le : f₁ ^ 2 ≤ a₁ ^ 2 := (sq_le_sq₀ hf₁.le (hf₁.le.trans ha₁)).mpr ha₁
        have hdiff : ((f₂ / f₁) * a₁) ^ 2 - f₂ ^ 2 = (f₂ / f₁) ^ 2 * (a₁ ^ 2 - f₁ ^ 2) := by
          field_simp [hf₁.ne']
        have hdiff_nonneg : 0 ≤ ((f₂ / f₁) * a₁) ^ 2 - f₂ ^ 2 :=
          hdiff ▸ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq_le)
        refine ⟨sub_nonneg.mp hdiff_nonneg, ?_⟩
        rw [hdiff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hratio_nonneg]
        have hcancel : f₁ * (f₂ / f₁) = f₂ := mul_div_cancel₀ f₂ hf₁.ne'
        calc
          Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2) * f₂
              = Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2) *
                  (f₁ * (f₂ / f₁)) := by rw [hcancel]
          _ = Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f₁ *
                ((f₂ / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)) := by ring
  exact ⟨hw, hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

end Papers.arxiv_2208_05696

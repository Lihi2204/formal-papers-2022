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
# Three-Component Vector Soliton Regimes, Explicit Formulas, and Spinor BEC Applications

Formalizes the three-component ($N = 3$) specialization of the $N$-component coupled nonlinear
Schrödinger equation (CNLSE) soliton existence system, including the cofactor ratios
$P_{123}/P_{213}$, $P_{132}/P_{213}$, and $Q/P_{213}$ of Eq. (`\label{three}`), the Table I
(`BBB`, `DBB`, `DDB`, `DDD`) parameter-region equivalences, the explicit square-root amplitude,
width, velocity, and background formulas of Supplemental Material Sec. 3, and the three-component
spinor $F = 1$ Bose–Einstein condensate (BEC) repulsive (`DDD`) and attractive (`BBB`) regimes.

## Main declarations

* `Papers.«arxiv-2208.05696».couplingMatrix3`, `Papers.«arxiv-2208.05696».kind3`: Symmetric
  `3 × 3` nonlinear interaction matrix and polarity triple.
* `Papers.«arxiv-2208.05696».detQ3`, `Papers.«arxiv-2208.05696».cofactorP3`,
  `Papers.«arxiv-2208.05696».P123`, `Papers.«arxiv-2208.05696».P132`,
  `Papers.«arxiv-2208.05696».P213`: Three-component determinant and cofactor polynomials.
* `Papers.«arxiv-2208.05696».threeComponent_param_eqs_iff`: Algebraic parameter equivalence
  Eq. (`\label{three}`).
* `Papers.«arxiv-2208.05696».threeComponent_BBB_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_DBB_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_DDB_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_DDD_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_BDB_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_BBD_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_BDD_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_DBD_region_iff`,
  `Papers.«arxiv-2208.05696».threeComponent_table1_pairwise_disjoint`: Table I (`\label{table}`)
  and all eight three-component polarity existence-region equivalences plus pairwise disjointness.
* `Papers.«arxiv-2208.05696».threeComponent_BBB_explicit_solution`,
  `Papers.«arxiv-2208.05696».threeComponent_DBB_explicit_solution`,
  `Papers.«arxiv-2208.05696».threeComponent_DDB_explicit_solution`,
  `Papers.«arxiv-2208.05696».threeComponent_DDD_explicit_solution`: Exact square-root soliton
  solutions of Supplemental Material Sec. 3 (i)–(iv).
* `Papers.«arxiv-2208.05696».threeComponent_BBB_example_123`,
  `Papers.«arxiv-2208.05696».threeComponent_DBB_DDB_DDD_examples_123`: Repulsive-interspecies
  (`g₁₂ = 1`, `g₁₃ = 2`, `g₂₃ = 3`) `BBB`, `DBB`, `DDB`, and `DDD` existence witnesses.
* `Papers.«arxiv-2208.05696».spinorF1_cofactor_ratios`,
  `Papers.«arxiv-2208.05696».spinorF1_first_third_identical`,
  `Papers.«arxiv-2208.05696».spinorF1_repulsive_DDD_regime`,
  `Papers.«arxiv-2208.05696».spinorF1_attractive_BBB_regime`: Three-component spinor $F = 1$ BEC
  cofactor identities, first/third component symmetry, polarity uniqueness, and exact solutions.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines
124–152): Eq. (`\label{three}`), Table I (`\label{table}`), and the spinor $F = 1$ BEC
discussions; and `Supplementalmeterial.tex` (Sec. 3, lines
165–216).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Algebraic Sign and Finite-Index Helpers -/

private theorem mul_neg_of_pos_left_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_neg_of_pos_of_neg ha hb⟩

private theorem exists_ne_zero_sq_eq_pos_iff {c s : ℝ} (hs : 0 < s) :
    (∃ x : ℝ, x ≠ 0 ∧ x ^ 2 = c * s) ↔ 0 < c :=
  ⟨fun ⟨_, hx, hsq⟩ ↦ (mul_pos_iff_of_pos_right hs).mp (hsq ▸ sq_pos_of_ne_zero hx), fun hc ↦
    ⟨Real.sqrt (c * s), (Real.sqrt_pos.mpr (mul_pos hc hs)).ne', Real.sq_sqrt (mul_pos hc hs).le⟩⟩

private theorem exists_pos_sq_eq_pos_iff {c s : ℝ} (hs : 0 < s) :
    (∃ w : ℝ, 0 < w ∧ w ^ 2 = c * s) ↔ 0 < c :=
  ⟨fun ⟨_, hw, hsq⟩ ↦ (mul_pos_iff_of_pos_right hs).mp (hsq ▸ sq_pos_of_pos hw), fun hc ↦
    ⟨Real.sqrt (c * s), Real.sqrt_pos.mpr (mul_pos hc hs), Real.sq_sqrt (mul_pos hc hs).le⟩⟩

private theorem forall_fin_three (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem scaled_dark_cond {c f₁ a₁ w : ℝ} (hf₁ : f₁ ≠ 0) (ha₁ : f₁ ^ 2 ≤ a₁ ^ 2) :
    (Real.sqrt c * f₁) ^ 2 ≤ ((Real.sqrt c * f₁ / f₁) * a₁) ^ 2 ∧
      ((w / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)) * (Real.sqrt c * f₁) =
        w * Real.sqrt (((Real.sqrt c * f₁ / f₁) * a₁) ^ 2 - (Real.sqrt c * f₁) ^ 2) := by
  rw [mul_div_cancel_right₀ _ hf₁]
  refine ⟨by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left ha₁ (sq_nonneg _), ?_⟩
  rw [show (Real.sqrt c * a₁) ^ 2 - (Real.sqrt c * f₁) ^ 2 = Real.sqrt c ^ 2 * (a₁ ^ 2 - f₁ ^ 2)
      by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [hf₁]

/-! ### 2. Three-Component Coupling Matrix, Polarities, and Cofactor Polynomials -/

/-- Symmetric `3 × 3` nonlinear interaction matrix
`!![g₁₁, g₁₂, g₁₃; g₁₂, g₂₂, g₂₃; g₁₃, g₂₃, g₃₃]`. -/
@[expose] def couplingMatrix3 (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![g₁₁, g₁₂, g₁₃; g₁₂, g₂₂, g₂₃; g₁₃, g₂₃, g₃₃]

/-- Polarity triple `![k₁, k₂, k₃]` for a three-component vector soliton. -/
@[expose] def kind3 (k₁ k₂ k₃ : SolitonKind) : Fin 3 → SolitonKind :=
  ![k₁, k₂, k₃]

@[simp] theorem couplingMatrix3_zero_zero (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 0 0 = g₁₁ := rfl
@[simp] theorem couplingMatrix3_zero_one (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 0 1 = g₁₂ := rfl
@[simp] theorem couplingMatrix3_zero_two (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 0 2 = g₁₃ := rfl
@[simp] theorem couplingMatrix3_one_zero (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 1 0 = g₁₂ := rfl
@[simp] theorem couplingMatrix3_one_one (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 1 1 = g₂₂ := rfl
@[simp] theorem couplingMatrix3_one_two (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 1 2 = g₂₃ := rfl
@[simp] theorem couplingMatrix3_two_zero (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 2 0 = g₁₃ := rfl
@[simp] theorem couplingMatrix3_two_one (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 2 1 = g₂₃ := rfl
@[simp] theorem couplingMatrix3_two_two (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ 2 2 = g₃₃ := rfl
@[simp] theorem kind3_zero (k₁ k₂ k₃ : SolitonKind) : kind3 k₁ k₂ k₃ 0 = k₁ := rfl
@[simp] theorem kind3_one (k₁ k₂ k₃ : SolitonKind) : kind3 k₁ k₂ k₃ 1 = k₂ := rfl
@[simp] theorem kind3_two (k₁ k₂ k₃ : SolitonKind) : kind3 k₁ k₂ k₃ 2 = k₃ := rfl

/-- Three-component determinant quantity
`Q = 2 g₁₂ g₁₃ g₂₃ - g₁₂² g₃₃ - g₁₃² g₂₂ - g₁₁ (g₂₃² - g₂₂ g₃₃)`. -/
def detQ3 (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) : ℝ :=
  2 * g₁₂ * g₁₃ * g₂₃ - g₁₂ ^ 2 * g₃₃ - g₁₃ ^ 2 * g₂₂ - g₁₁ * (g₂₃ ^ 2 - g₂₂ * g₃₃)

/-- Definitional unfolding of `detQ3`. -/
theorem detQ3_def (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ =
      2 * g₁₂ * g₁₃ * g₂₃ - g₁₂ ^ 2 * g₃₃ - g₁₃ ^ 2 * g₂₂ - g₁₁ * (g₂₃ ^ 2 - g₂₂ * g₃₃) := by
  unfold detQ3; rfl

/-- Three-component cofactor polynomial
`P_{lmn} = g_{ln}² - g_{ll} g_{nn} + g_{lm}(g_{nn} - g_{ln}) + g_{mn}(g_{ll} - g_{ln})`. -/
def cofactorP3 (g_ll g_lm g_ln g_mn g_nn : ℝ) : ℝ :=
  g_ln ^ 2 - g_ll * g_nn + g_lm * (g_nn - g_ln) + g_mn * (g_ll - g_ln)

/-- Definitional unfolding of `cofactorP3`. -/
theorem cofactorP3_def (g_ll g_lm g_ln g_mn g_nn : ℝ) :
    cofactorP3 g_ll g_lm g_ln g_mn g_nn =
      g_ln ^ 2 - g_ll * g_nn + g_lm * (g_nn - g_ln) + g_mn * (g_ll - g_ln) := by
  unfold cofactorP3; rfl

/-- Cofactor `P₁₂₃` in Eq. (`\label{three}`). -/
def P123 (g₁₁ g₁₂ g₁₃ _g₂₂ g₂₃ g₃₃ : ℝ) : ℝ :=
  cofactorP3 g₁₁ g₁₂ g₁₃ g₂₃ g₃₃

/-- Definitional unfolding of `P123`. -/
theorem P123_def (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ = cofactorP3 g₁₁ g₁₂ g₁₃ g₂₃ g₃₃ := by
  unfold P123; rfl

/-- Cofactor `P₁₃₂` in Eq. (`\label{three}`). -/
def P132 (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ _g₃₃ : ℝ) : ℝ :=
  cofactorP3 g₁₁ g₁₃ g₁₂ g₂₃ g₂₂

/-- Definitional unfolding of `P132`. -/
theorem P132_def (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ = cofactorP3 g₁₁ g₁₃ g₁₂ g₂₃ g₂₂ := by
  unfold P132; rfl

/-- Cofactor `P₂₁₃` in Eq. (`\label{three}`). -/
def P213 (_g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) : ℝ :=
  cofactorP3 g₂₂ g₁₂ g₂₃ g₁₃ g₃₃

/-- Definitional unfolding of `P213`. -/
theorem P213_def (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ) :
    P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ = cofactorP3 g₂₂ g₁₂ g₂₃ g₁₃ g₃₃ := by
  unfold P213; rfl

/-! ### 3. Three-Component Parameter Equations and Table I Existence Regions -/

private theorem threeComponent_sum_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (k₁ k₂ k₃ : SolitonKind) (f : Fin 3 → ℝ) (w : ℝ) :
    (∀ i : Fin 3,
      (∑ j : Fin 3,
        couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j * ((kind3 k₁ k₂ k₃ j).sign * f j ^ 2)) +
        w ^ 2 = 0) ↔
      g₁₁ * (k₁.sign * f 0 ^ 2) + g₁₂ * (k₂.sign * f 1 ^ 2) +
        g₁₃ * (k₃.sign * f 2 ^ 2) + w ^ 2 = 0 ∧
      g₁₂ * (k₁.sign * f 0 ^ 2) + g₂₂ * (k₂.sign * f 1 ^ 2) +
        g₂₃ * (k₃.sign * f 2 ^ 2) + w ^ 2 = 0 ∧
      g₁₃ * (k₁.sign * f 0 ^ 2) + g₂₃ * (k₂.sign * f 1 ^ 2) +
        g₃₃ * (k₃.sign * f 2 ^ 2) + w ^ 2 = 0 := by
  rw [forall_fin_three]
  simp only [Fin.sum_univ_three, couplingMatrix3_zero_zero,
    couplingMatrix3_zero_one, couplingMatrix3_zero_two, couplingMatrix3_one_zero,
    couplingMatrix3_one_one, couplingMatrix3_one_two, couplingMatrix3_two_zero,
    couplingMatrix3_two_one, couplingMatrix3_two_two, kind3_zero, kind3_one, kind3_two]

/-- Explicit three-component amplitude–width parameter equations Eq. (`\label{three}`). -/
theorem threeComponent_param_eqs_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0)
    (k₁ k₂ k₃ : SolitonKind) (f : Fin 3 → ℝ) (w : ℝ) :
    (∀ i : Fin 3,
      (∑ j : Fin 3,
        couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j * ((kind3 k₁ k₂ k₃ j).sign * f j ^ 2)) +
        w ^ 2 = 0) ↔
      k₂.sign * f 1 ^ 2 =
        (P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2) ∧
      k₃.sign * f 2 ^ 2 =
        (P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2) ∧
      w ^ 2 =
        (detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2) := by
  rw [threeComponent_sum_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx₂, hx₃, hw⟩ ↦ ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hP]; dsimp only [P123, P213, cofactorP3]
    linear_combination (g₁₃ - g₃₃) * (h2 - h3) - (g₂₃ - g₃₃) * (h1 - h3)
  · rw [div_mul_eq_mul_div, eq_div_iff hP]; dsimp only [P132, P213, cofactorP3]
    linear_combination (g₂₂ - g₂₃) * (h1 - h3) - (g₁₂ - g₂₃) * (h2 - h3)
  · rw [div_mul_eq_mul_div, eq_div_iff hP]; dsimp only [detQ3, P213, cofactorP3]
    linear_combination
      (g₂₃ ^ 2 - g₂₂ * g₃₃) * h1 + (g₁₂ * g₃₃ - g₁₃ * g₂₃) * h2 + (g₁₃ * g₂₂ - g₁₂ * g₂₃) * h3
  · refine ⟨?_, ?_, ?_⟩ <;>
      (rw [hx₂, hx₃, hw]; field_simp [hP]; dsimp only [P123, P132, P213, detQ3, cofactorP3]; ring)

private theorem sign_mul_sq_eq_iff (k₁ k₂ : SolitonKind) (x R s : ℝ) :
    k₂.sign * x ^ 2 = R * (k₁.sign * s) ↔ x ^ 2 = (k₁.sign * k₂.sign * R) * s := by
  cases k₁ <;> cases k₂ <;> simp only [SolitonKind.sign_bright, SolitonKind.sign_dark] <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem threeComponent_signed_region_iff {g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ}
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) (k₁ k₂ k₃ : SolitonKind) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 k₁ k₂ k₃ j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      0 < k₁.sign * k₂.sign * (P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) ∧
      0 < k₁.sign * k₃.sign * (P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) ∧
      0 < k₁.sign * (detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) := by
  have hf₀_pos : 0 < f₀ ^ 2 := sq_pos_of_ne_zero hf₀
  simp_rw [threeComponent_param_eqs_iff g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ hP k₁ k₂ k₃,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, sign_mul_sq_eq_iff k₁ k₂, sign_mul_sq_eq_iff k₁ k₃,
    show ∀ R : ℝ, R * (k₁.sign * f₀ ^ 2) = (k₁.sign * R) * f₀ ^ 2 from fun _ ↦ by ring]
  rw [← exists_ne_zero_sq_eq_pos_iff hf₀_pos, ← exists_ne_zero_sq_eq_pos_iff hf₀_pos,
    ← exists_pos_sq_eq_pos_iff hf₀_pos]
  exact ⟨fun ⟨f₁, f₂, w, hf₁, hf₂, hw, e1, e2, e3⟩ ↦ ⟨⟨f₁, hf₁, e1⟩, ⟨f₂, hf₂, e2⟩, ⟨w, hw, e3⟩⟩,
    fun ⟨⟨f₁, hf₁, e1⟩, ⟨f₂, hf₂, e2⟩, ⟨w, hw, e3⟩⟩ ↦ ⟨f₁, f₂, w, hf₁, hf₂, hw, e1, e2, e3⟩⟩

/-- Table I (`\label{table}`), Row 1 (BBB) existence-region equivalence. -/
theorem threeComponent_BBB_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .bright .bright .bright j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      0 < detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ := by
  simpa using threeComponent_signed_region_iff hP hf₀ .bright .bright .bright

/-- Table I (`\label{table}`), Row 2 (DBB) existence-region equivalence. -/
theorem threeComponent_DBB_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .dark .bright .bright j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 := by
  simpa using threeComponent_signed_region_iff hP hf₀ .dark .bright .bright

/-- Table I (`\label{table}`), Row 3 (DDB) existence-region equivalence. -/
theorem threeComponent_DDB_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .dark .dark .bright j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 := by
  simpa using threeComponent_signed_region_iff hP hf₀ .dark .dark .bright

/-- Table I (`\label{table}`), Row 4 (DDD) existence-region equivalence. -/
theorem threeComponent_DDD_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .dark .dark .dark j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 := by
  simpa using threeComponent_signed_region_iff hP hf₀ .dark .dark .dark

/-- Mixed-polarity (BDB) three-component existence-region equivalence. -/
theorem threeComponent_BDB_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .bright .dark .bright j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      0 < detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ := by
  simpa using threeComponent_signed_region_iff hP hf₀ .bright .dark .bright

/-- Mixed-polarity (BBD) three-component existence-region equivalence. -/
theorem threeComponent_BBD_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .bright .bright .dark j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      0 < detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ := by
  simpa using threeComponent_signed_region_iff hP hf₀ .bright .bright .dark

/-- Mixed-polarity (BDD) three-component existence-region equivalence. -/
theorem threeComponent_BDD_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .bright .dark .dark j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      0 < detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ := by
  simpa using threeComponent_signed_region_iff hP hf₀ .bright .dark .dark

/-- Mixed-polarity (DBD) three-component existence-region equivalence. -/
theorem threeComponent_DBD_region_iff (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ f₀ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (hf₀ : f₀ ≠ 0) :
    (∃ f₁ f₂ w : ℝ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
      (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
        ((kind3 .dark .bright .dark j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0) ↔
      P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 ∧
      0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ∧
      detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0 := by
  simpa using threeComponent_signed_region_iff hP hf₀ .dark .bright .dark

/-- Pairwise disjointness of the four Table I (`\label{table}`) vector soliton families
(`BBB`, `DBB`, `DDB`, `DDD`) when `P₂₁₃ ≠ 0`: no two distinct Table I polarity triples
simultaneously admit non-trivial (`f₀ ≠ 0, f₁ ≠ 0, f₂ ≠ 0, 0 < w`) soliton parameters. -/
theorem threeComponent_table1_pairwise_disjoint (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) :
    let hasSoliton (k₁ k₂ k₃ : SolitonKind) : Prop :=
      ∃ f₀ f₁ f₂ w : ℝ, f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < w ∧ ∀ i : Fin 3,
        (∑ j : Fin 3, couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ i j *
          ((kind3 k₁ k₂ k₃ j).sign * ![f₀, f₁, f₂] j ^ 2)) + w ^ 2 = 0
    ¬ (hasSoliton .bright .bright .bright ∧ hasSoliton .dark .bright .bright) ∧
    ¬ (hasSoliton .bright .bright .bright ∧ hasSoliton .dark .dark .bright) ∧
    ¬ (hasSoliton .bright .bright .bright ∧ hasSoliton .dark .dark .dark) ∧
    ¬ (hasSoliton .dark .bright .bright ∧ hasSoliton .dark .dark .bright) ∧
    ¬ (hasSoliton .dark .bright .bright ∧ hasSoliton .dark .dark .dark) ∧
    ¬ (hasSoliton .dark .dark .bright ∧ hasSoliton .dark .dark .dark) := by
  intro hasSoliton
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro ⟨⟨f₀, f₁, f₂, w, hf₀, hf₁, hf₂, hw, h1⟩, ⟨f₀', f₁', f₂', w', hf₀', hf₁', hf₂', hw',
      h2⟩⟩ <;>
    have g1 := (threeComponent_signed_region_iff hP hf₀ _ _ _).mp ⟨f₁, f₂, w, hf₁, hf₂, hw, h1⟩ <;>
    have g2 := (threeComponent_signed_region_iff hP hf₀' _ _ _).mp
      ⟨f₁', f₂', w', hf₁', hf₂', hw', h2⟩ <;>
    simp only [SolitonKind.sign_bright, SolitonKind.sign_dark] at g1 g2 <;> linarith

/-! ### 4. Explicit Square-Root Three-Component Soliton Solutions -/

private theorem threeComponent_explicit_valid {g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ}
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0) (k₁ k₂ k₃ : SolitonKind)
    (f a : Fin 3 → ℝ) (w v : ℝ)
    (hf1 : k₂.sign * f 1 ^ 2 =
      (P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2))
    (hf2 : k₃.sign * f 2 ^ 2 =
      (P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2))
    (hw : w ^ 2 =
      (detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃) * (k₁.sign * f 0 ^ 2))
    (hd : ∀ i : Fin 3, kind3 k₁ k₂ k₃ i = .dark →
      f i ^ 2 ≤ a i ^ 2 ∧ v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2)) :
    IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
      (kind3 k₁ k₂ k₃) f a w v :=
  (isSolitonParamValid_iff _ _ _ _ _ _).mpr
    ⟨(threeComponent_param_eqs_iff g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ hP k₁ k₂ k₃ f w).mpr
      ⟨hf1, hf2, hw⟩, hd⟩

/-- Explicit square-root BBB vector soliton solution of Supplemental Material Sec. 3 (i). -/
theorem threeComponent_BBB_explicit_solution (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0)
    (hA₁ : 0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (hA₂ : 0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (hA₃ : 0 < detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (f₁ : ℝ) (hf₁ : f₁ ≠ 0) (a : Fin 3 → ℝ) (v : ℝ) :
    let A₁ := P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₂ := P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₃ := detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let f : Fin 3 → ℝ := ![f₁, Real.sqrt A₁ * f₁, Real.sqrt A₂ * f₁]
    let w : ℝ := Real.sqrt A₃ * f₁
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ w ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (kind3 .bright .bright .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (solitonComponent (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
          (kind3 .bright .bright .bright) f a w v) := by
  intro A₁ A₂ A₃ f w
  have hvalid : IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
      (kind3 .bright .bright .bright) f a w v := by
    refine threeComponent_explicit_valid hP .bright .bright .bright f a w v ?_ ?_ ?_ fun i hi ↦ ?_
    · simp only [f, A₁, SolitonKind.sign_bright, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, Real.sq_sqrt hA₁.le]; ring
    · simp only [f, A₂, SolitonKind.sign_bright, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt hA₂.le]; ring
    · simp only [f, w, A₃, SolitonKind.sign_bright, Matrix.cons_val_zero, mul_pow,
        Real.sq_sqrt hA₃.le]; ring
    · fin_cases i <;> simp [kind3] at hi
  refine ⟨by simp [f, hf₁], by simpa [f] using mul_ne_zero (Real.sqrt_pos.mpr hA₁).ne' hf₁,
    by simpa [f] using mul_ne_zero (Real.sqrt_pos.mpr hA₂).ne' hf₁,
    mul_ne_zero (Real.sqrt_pos.mpr hA₃).ne' hf₁, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

private theorem dark_zero_cond {f₁ a₁ w : ℝ} (hf₁ : f₁ ≠ 0) (ha₁ : f₁ ^ 2 ≤ a₁ ^ 2) :
    f₁ ^ 2 ≤ a₁ ^ 2 ∧ ((w / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)) * f₁ =
      w * Real.sqrt (a₁ ^ 2 - f₁ ^ 2) :=
  ⟨ha₁, by field_simp [hf₁]⟩

/-- Explicit square-root DBB vector soliton solution of Supplemental Material Sec. 3 (ii). -/
theorem threeComponent_DBB_explicit_solution (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0)
    (hA₁ : P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (hA₂ : P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (hA₃ : detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (f₁ a₁ a₂ a₃ : ℝ) (hf₁ : f₁ ≠ 0) (ha₁ : f₁ ^ 2 ≤ a₁ ^ 2) :
    let A₁ := P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₂ := P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₃ := detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let f : Fin 3 → ℝ := ![f₁, Real.sqrt (-A₁) * f₁, Real.sqrt (-A₂) * f₁]
    let a : Fin 3 → ℝ := ![a₁, a₂, a₃]
    let w : ℝ := Real.sqrt (-A₃) * f₁
    let v : ℝ := (w / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ w ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (kind3 .dark .bright .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (solitonComponent (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
          (kind3 .dark .bright .bright) f a w v) := by
  intro A₁ A₂ A₃ f a w v
  have hvalid : IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
      (kind3 .dark .bright .bright) f a w v := by
    refine threeComponent_explicit_valid hP .dark .bright .bright f a w v ?_ ?_ ?_ fun i hi ↦ ?_
    · simp only [f, A₁, SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_pow, Real.sq_sqrt (neg_nonneg.mpr hA₁.le)]; ring
    · simp only [f, A₂, SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hA₂.le)]; ring
    · simp only [f, w, A₃, SolitonKind.sign_dark, Matrix.cons_val_zero, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hA₃.le)]; ring
    · fin_cases i <;> first | exact dark_zero_cond hf₁ ha₁ | simp [kind3] at hi
  refine ⟨by simp [f, hf₁],
    by simpa [f] using mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₁)).ne' hf₁,
    by simpa [f] using mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₂)).ne' hf₁,
    mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₃)).ne' hf₁, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Explicit square-root DDB vector soliton solution of Supplemental Material Sec. 3 (iii). -/
theorem threeComponent_DDB_explicit_solution (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0)
    (hA₁ : 0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (hA₂ : P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (hA₃ : detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (f₁ a₁ a₃ : ℝ) (hf₁ : f₁ ≠ 0) (ha₁ : f₁ ^ 2 ≤ a₁ ^ 2) :
    let A₁ := P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₂ := P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₃ := detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let f₂ : ℝ := Real.sqrt A₁ * f₁
    let f₃ : ℝ := Real.sqrt (-A₂) * f₁
    let f : Fin 3 → ℝ := ![f₁, f₂, f₃]
    let a : Fin 3 → ℝ := ![a₁, (f₂ / f₁) * a₁, a₃]
    let w : ℝ := Real.sqrt (-A₃) * f₁
    let v : ℝ := (w / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ w ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (kind3 .dark .dark .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (solitonComponent (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
          (kind3 .dark .dark .bright) f a w v) := by
  intro A₁ A₂ A₃ f₂ f₃ f a w v
  have hvalid : IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
      (kind3 .dark .dark .bright) f a w v := by
    refine threeComponent_explicit_valid hP .dark .dark .bright f a w v ?_ ?_ ?_ fun i hi ↦ ?_
    · simp only [f, f₂, A₁, SolitonKind.sign_dark, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, Real.sq_sqrt hA₁.le]; ring
    · simp only [f, f₃, A₂, SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hA₂.le)]; ring
    · simp only [f, w, A₃, SolitonKind.sign_dark, Matrix.cons_val_zero, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hA₃.le)]; ring
    · fin_cases i <;>
        first | exact dark_zero_cond hf₁ ha₁ | exact scaled_dark_cond hf₁ ha₁ | simp [kind3] at hi
  refine ⟨by simp [f, hf₁], by simpa [f, f₂] using mul_ne_zero (Real.sqrt_pos.mpr hA₁).ne' hf₁,
    by simpa [f, f₃] using mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₂)).ne' hf₁,
    mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₃)).ne' hf₁, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Explicit square-root DDD vector soliton solution of Supplemental Material Sec. 3 (iv). -/
theorem threeComponent_DDD_explicit_solution (g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ : ℝ)
    (hP : P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ ≠ 0)
    (hA₁ : 0 < P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (hA₂ : 0 < P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
    (hA₃ : detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ < 0)
    (f₁ a₁ : ℝ) (hf₁ : f₁ ≠ 0) (ha₁ : f₁ ^ 2 ≤ a₁ ^ 2) :
    let A₁ := P123 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₂ := P132 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let A₃ := detQ3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃ / P213 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃
    let f₂ : ℝ := Real.sqrt A₁ * f₁
    let f₃ : ℝ := Real.sqrt A₂ * f₁
    let f : Fin 3 → ℝ := ![f₁, f₂, f₃]
    let a : Fin 3 → ℝ := ![a₁, (f₂ / f₁) * a₁, (f₃ / f₁) * a₁]
    let w : ℝ := Real.sqrt (-A₃) * f₁
    let v : ℝ := (w / f₁) * Real.sqrt (a₁ ^ 2 - f₁ ^ 2)
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ w ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (kind3 .dark .dark .dark) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
        (solitonComponent (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
          (kind3 .dark .dark .dark) f a w v) := by
  intro A₁ A₂ A₃ f₂ f₃ f a w v
  have hvalid : IsSolitonParamValid (couplingMatrix3 g₁₁ g₁₂ g₁₃ g₂₂ g₂₃ g₃₃)
      (kind3 .dark .dark .dark) f a w v := by
    refine threeComponent_explicit_valid hP .dark .dark .dark f a w v ?_ ?_ ?_ fun i _ ↦ ?_
    · simp only [f, f₂, A₁, SolitonKind.sign_dark, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, Real.sq_sqrt hA₁.le]; ring
    · simp only [f, f₃, A₂, SolitonKind.sign_dark, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt hA₂.le]; ring
    · simp only [f, w, A₃, SolitonKind.sign_dark, Matrix.cons_val_zero, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hA₃.le)]; ring
    · fin_cases i <;> first | exact dark_zero_cond hf₁ ha₁ | exact scaled_dark_cond hf₁ ha₁
  refine ⟨by simp [f, hf₁], by simpa [f, f₂] using mul_ne_zero (Real.sqrt_pos.mpr hA₁).ne' hf₁,
    by simpa [f, f₃] using mul_ne_zero (Real.sqrt_pos.mpr hA₂).ne' hf₁,
    mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hA₃)).ne' hf₁, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-! ### 5. Repulsive-Interspecies Examples and Spinor $F = 1$ BEC Regimes -/

/-- Three-component repulsive-interspecies (`g₁₂ = 1, g₁₃ = 2, g₂₃ = 3`) BBB existence region:
when `g₁₁ < 0`, `g₂₂ < 1 / g₁₁`, and `g₃₃ < (-12 + 9 g₁₁ + 4 g₂₂) / (-1 + g₁₁ g₂₂)`, we have
`P₁₂₃ / P₂₁₃ > 0`, `P₁₃₂ / P₂₁₃ > 0`, and `Q / P₂₁₃ > 0`, yielding an exact BBB vector soliton
solution of the three-component CNLSE with `f 0 ≠ 0`, `f 1 ≠ 0`, `f 2 ≠ 0`, and `0 < w`. -/
theorem threeComponent_BBB_example_123 (g₁₁ g₂₂ g₃₃ : ℝ)
    (hg₁₁ : g₁₁ < 0) (hg₂₂ : g₂₂ < 1 / g₁₁)
    (hg₃₃ : g₃₃ < (-12 + 9 * g₁₁ + 4 * g₂₂) / (-1 + g₁₁ * g₂₂)) :
    P213 g₁₁ 1 2 g₂₂ 3 g₃₃ < 0 ∧
    0 < P123 g₁₁ 1 2 g₂₂ 3 g₃₃ / P213 g₁₁ 1 2 g₂₂ 3 g₃₃ ∧
    0 < P132 g₁₁ 1 2 g₂₂ 3 g₃₃ / P213 g₁₁ 1 2 g₂₂ 3 g₃₃ ∧
    0 < detQ3 g₁₁ 1 2 g₂₂ 3 g₃₃ / P213 g₁₁ 1 2 g₂₂ 3 g₃₃ ∧
    ∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid (couplingMatrix3 g₁₁ 1 2 g₂₂ 3 g₃₃)
        (kind3 .bright .bright .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁₁ 1 2 g₂₂ 3 g₃₃)
        (solitonComponent (couplingMatrix3 g₁₁ 1 2 g₂₂ 3 g₃₃)
          (kind3 .bright .bright .bright) f a w v) := by
  have hg₂₂_neg : g₂₂ < 0 := lt_trans hg₂₂ (one_div_neg.mpr hg₁₁)
  have hprod : 1 < g₁₁ * g₂₂ := by
    simpa [mul_inv_cancel₀ hg₁₁.ne] using mul_lt_mul_of_neg_left hg₂₂ hg₁₁
  have hD : 0 < -1 + g₁₁ * g₂₂ := by linarith
  have hg₃₃_mul : g₃₃ * (-1 + g₁₁ * g₂₂) < -12 + 9 * g₁₁ + 4 * g₂₂ := (lt_div_iff₀ hD).mp hg₃₃
  have hQ_neg : detQ3 g₁₁ 1 2 g₂₂ 3 g₃₃ < 0 := by dsimp only [detQ3]; linarith
  have hP132_neg : P132 g₁₁ 1 2 g₂₂ 3 g₃₃ < 0 := by dsimp only [P132, cofactorP3]; linarith
  have hP213_neg : P213 g₁₁ 1 2 g₂₂ 3 g₃₃ < 0 := by
    have hmul1 := mul_lt_mul_of_pos_left hg₃₃_mul (show 0 < 1 - g₂₂ by linarith)
    have hterm1 : g₁₁ * g₂₂ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg₁₁.le (sq_nonneg g₂₂)
    exact (mul_neg_of_pos_left_iff hD).mp (by dsimp only [P213, cofactorP3]; nlinarith)
  have hP123_neg : P123 g₁₁ 1 2 g₂₂ 3 g₃₃ < 0 := by
    have hmul1 := mul_lt_mul_of_pos_left hg₃₃_mul (show 0 < 1 - g₁₁ by linarith)
    have hterm1 : g₁₁ ^ 2 * g₂₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g₁₁) hg₂₂_neg.le
    exact (mul_neg_of_pos_left_iff hD).mp (by dsimp only [P123, cofactorP3]; nlinarith)
  have hr1 := div_pos_of_neg_of_neg hP123_neg hP213_neg
  have hr2 := div_pos_of_neg_of_neg hP132_neg hP213_neg
  have hr3 := div_pos_of_neg_of_neg hQ_neg hP213_neg
  obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ := threeComponent_BBB_explicit_solution
    g₁₁ 1 2 g₂₂ 3 g₃₃ hP213_neg.ne hr1 hr2 hr3 1 one_ne_zero ![0, 0, 0] 0
  exact ⟨hP213_neg, hr1, hr2, hr3, _, ![0, 0, 0], _, 0, hf0, hf1, hf2,
    by rw [mul_one]; exact Real.sqrt_pos.mpr hr3, hvalid, hsol⟩

/-- Constructive existence of non-trivial `DBB`, `DDB`, and `DDD` CNLSE vector soliton solutions
for repulsive interspecies couplings `g₁₂ = 1, g₁₃ = 2, g₂₃ = 3` (`vectorletter.tex`, line 144)
at concrete intra-interaction parameters `(1, 1/2, 3)`, `(2, 2, 5)`, and `(-1, -2, 0)`. -/
theorem threeComponent_DBB_DDB_DDD_examples_123 :
    let gDBB := couplingMatrix3 1 1 2 (1 / 2) 3 3
    let gDDB := couplingMatrix3 2 1 2 2 3 5
    let gDDD := couplingMatrix3 (-1) 1 2 (-2) 3 0
    (∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid gDBB (kind3 .dark .bright .bright) f a w v ∧
      IsCNLSESolution gDBB (solitonComponent gDBB (kind3 .dark .bright .bright) f a w v)) ∧
    (∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid gDDB (kind3 .dark .dark .bright) f a w v ∧
      IsCNLSESolution gDDB (solitonComponent gDDB (kind3 .dark .dark .bright) f a w v)) ∧
    (∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid gDDD (kind3 .dark .dark .dark) f a w v ∧
      IsCNLSESolution gDDD (solitonComponent gDDD (kind3 .dark .dark .dark) f a w v)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ :=
      threeComponent_DBB_explicit_solution 1 1 2 (1 / 2) 3 3 (by norm_num [P213, cofactorP3])
        (by norm_num [P123, P213, cofactorP3]) (by norm_num [P132, P213, cofactorP3])
        (by norm_num [detQ3, P213, cofactorP3]) 1 2 0 0 one_ne_zero (by norm_num)
    exact ⟨_, _, _, _, hf0, hf1, hf2,
      by rw [mul_one]; exact Real.sqrt_pos.mpr (by norm_num [detQ3, P213, cofactorP3]), hvalid,
        hsol⟩
  · obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ :=
      threeComponent_DDB_explicit_solution 2 1 2 2 3 5 (by norm_num [P213, cofactorP3])
        (by norm_num [P123, P213, cofactorP3]) (by norm_num [P132, P213, cofactorP3])
        (by norm_num [detQ3, P213, cofactorP3]) 1 2 0 one_ne_zero (by norm_num)
    exact ⟨_, _, _, _, hf0, hf1, hf2,
      by rw [mul_one]; exact Real.sqrt_pos.mpr (by norm_num [detQ3, P213, cofactorP3]), hvalid,
        hsol⟩
  · obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ :=
      threeComponent_DDD_explicit_solution (-1) 1 2 (-2) 3 0 (by norm_num [P213, cofactorP3])
        (by norm_num [P123, P213, cofactorP3]) (by norm_num [P132, P213, cofactorP3])
        (by norm_num [detQ3, P213, cofactorP3]) 1 2 one_ne_zero (by norm_num)
    exact ⟨_, _, _, _, hf0, hf1, hf2,
      by rw [mul_one]; exact Real.sqrt_pos.mpr (by norm_num [detQ3, P213, cofactorP3]), hvalid,
        hsol⟩

/-- Exact cofactor ratios in a three-component spinor `F = 1` BEC with
`g₁₁ = g₁₂ = g₂₃ = g₃₃ = g₁`, `g₂₂ = g₂`, and `g₁₃ = g₃` when `g₂ ≠ g₁` and `g₃ ≠ g₁`. -/
theorem spinorF1_cofactor_ratios (g₁ g₂ g₃ : ℝ) (hg₂ : g₂ ≠ g₁) (hg₃ : g₃ ≠ g₁) :
    P213 g₁ g₁ g₃ g₂ g₁ g₁ = (g₃ - g₁) * (g₂ - g₁) ∧
    P213 g₁ g₁ g₃ g₂ g₁ g₁ ≠ 0 ∧
    P123 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ = (g₃ - g₁) / (g₂ - g₁) ∧
    P132 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ = 1 ∧
    detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ =
      -(g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2) / (g₂ - g₁) := by
  have h2 : g₂ - g₁ ≠ 0 := sub_ne_zero.mpr hg₂
  have h3 : g₃ - g₁ ≠ 0 := sub_ne_zero.mpr hg₃
  have hP : P213 g₁ g₁ g₃ g₂ g₁ g₁ = (g₃ - g₁) * (g₂ - g₁) := by dsimp only [P213, cofactorP3]; ring
  refine ⟨hP, hP ▸ mul_ne_zero h3 h2, ?_, ?_, ?_⟩
  · rw [hP]; dsimp only [P123, cofactorP3]; field_simp [h2, h3]; ring
  · rw [hP]; dsimp only [P132, cofactorP3]; field_simp [h2, h3]; ring
  · rw [hP]; dsimp only [detQ3]; field_simp [h2, h3]; ring

/-- In a three-component spinor `F = 1` BEC with coupling matrix
`couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁`, whenever components `0` and `2` share the same polarity
(`k 2 = k 0`), amplitude (`f 2 = f 0`), and (for dark components) background (`k 0 = .dark →
a 2 = a 0`), their full wavefunctions `ψ₃(x, t)` and `ψ₁(x, t)` are identical for all
`(x, t)` (`vectorletter.tex`, line 151). -/
theorem spinorF1_first_third_identical (g₁ g₂ g₃ : ℝ)
    (k : Fin 3 → SolitonKind) (f a : Fin 3 → ℝ) (w v : ℝ)
    (hk : k 2 = k 0) (hf : f 2 = f 0) (ha : k 0 = .dark → a 2 = a 0) :
    ∀ x t : ℝ,
      solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) k f a w v 2 x t =
      solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) k f a w v 0 x t := by
  intro x t
  have hbg : bgPhase (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) k a 2 t =
      bgPhase (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) k a 0 t := by
    simp only [bgPhase_def, Fin.sum_univ_three, couplingMatrix3_two_zero,
      couplingMatrix3_two_one, couplingMatrix3_two_two, couplingMatrix3_zero_zero,
      couplingMatrix3_zero_one, couplingMatrix3_zero_two, hk]
    cases hk0 : k 0 with
    | bright => simp only [SolitonKind.darkIndicator_bright, mul_zero, zero_add, add_zero]
    | dark => rw [ha hk0]; ring
  cases hk0 : k 0 with
  | bright =>
      rw [solitonComponent_eq_bright _ k f a w v (hk.trans hk0),
        solitonComponent_eq_bright _ k f a w v hk0, hf, brightPhase_def, brightPhase_def, hbg]
  | dark =>
      rw [solitonComponent_eq_dark _ k f a w v (hk.trans hk0),
        solitonComponent_eq_dark _ k f a w v hk0, hf, ha hk0, hbg]

private theorem spinorF1_polarity_unique {g₁ g₂ g₃ : ℝ}
    (hP_ne : P213 g₁ g₁ g₃ g₂ g₁ g₁ ≠ 0)
    (hr1 : 0 < P123 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁)
    (hr2 : P132 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ = 1)
    {k₀ k₁ k₂ k₃ : SolitonKind}
    (hsign : (k₀ = .dark ∧ detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ < 0) ∨
      (k₀ = .bright ∧ 0 < detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁))
    {f : Fin 3 → ℝ} {w : ℝ} (hf0 : f 0 ≠ 0)
    (hlin : ∀ i : Fin 3, (∑ j : Fin 3, couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁ i j *
      ((kind3 k₁ k₂ k₃ j).sign * f j ^ 2)) + w ^ 2 = 0) : k₁ = k₀ ∧ k₂ = k₀ ∧ k₃ = k₀ := by
  obtain ⟨h1, h2, h3⟩ := (threeComponent_param_eqs_iff _ _ _ _ _ _ hP_ne k₁ k₂ k₃ f w).mp hlin
  rw [hr2, one_mul] at h2
  have hf0_pos : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf0
  have h1s := sq_nonneg (f 1); have h2s := sq_nonneg (f 2); have hws := sq_nonneg w
  rcases hsign with ⟨rfl, hr3⟩ | ⟨rfl, hr3⟩ <;> cases k₁ <;> cases k₂ <;> cases k₃ <;>
    simp only [SolitonKind.sign_bright, SolitonKind.sign_dark, one_mul, neg_one_mul] at h1 h2 h3 <;>
    first | exact ⟨rfl, rfl, rfl⟩ | nlinarith

/-- Three-component spinor `F = 1` BEC regime for `0 < g₁ < g₂ < g₃`:
characterizes all valid `DDD` parameter tuples, proves uniqueness of the `DDD` polarity triple
among all 8 polarity combinations, and constructs a non-degenerate moving (`v ≠ 0`) `DDD`
CNLSE solution with identical first and third component wavefunctions. -/
theorem spinorF1_repulsive_DDD_regime (g₁ g₂ g₃ : ℝ)
    (hg₁ : 0 < g₁) (hg12 : g₁ < g₂) (hg23 : g₂ < g₃) :
    P123 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ = (g₃ - g₁) / (g₂ - g₁) ∧
    0 < P123 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ ∧
    P132 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ = 1 ∧
    detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ =
      -(g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2) / (g₂ - g₁) ∧
    detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ < 0 ∧
    (∀ (f a : Fin 3 → ℝ) (w v : ℝ),
      IsSolitonParamValid (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
        (kind3 .dark .dark .dark) f a w v →
      f 1 ^ 2 = ((g₃ - g₁) / (g₂ - g₁)) * f 0 ^ 2 ∧
      f 2 ^ 2 = f 0 ^ 2 ∧
      w ^ 2 = ((g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2) / (g₂ - g₁)) * f 0 ^ 2 ∧
      (w ≠ 0 → a 1 ^ 2 = ((g₃ - g₁) / (g₂ - g₁)) * a 0 ^ 2 ∧ a 2 ^ 2 = a 0 ^ 2)) ∧
    (∀ (k₁ k₂ k₃ : SolitonKind) (f : Fin 3 → ℝ) (w : ℝ),
      f 0 ≠ 0 → f 1 ≠ 0 → f 2 ≠ 0 → 0 < w →
      (∀ i : Fin 3,
        (∑ j : Fin 3,
          couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁ i j * ((kind3 k₁ k₂ k₃ j).sign * f j ^ 2)) +
          w ^ 2 = 0) →
      k₁ = .dark ∧ k₂ = .dark ∧ k₃ = .dark) ∧
    ∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧ v ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) (kind3 .dark .dark .dark) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) (solitonComponent
        (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁) (kind3 .dark .dark .dark) f a w v) ∧
      (∀ x t : ℝ,
        solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
          (kind3 .dark .dark .dark) f a w v 2 x t =
        solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
          (kind3 .dark .dark .dark) f a w v 0 x t) := by
  have hg13 : g₁ < g₃ := lt_trans hg12 hg23
  obtain ⟨_, hP_ne, hr1, hr2, hr3⟩ := spinorF1_cofactor_ratios g₁ g₂ g₃ hg12.ne' hg13.ne'
  have hr1_pos := hr1 ▸ div_pos (sub_pos.mpr hg13) (sub_pos.mpr hg12)
  have hnum_pos : 0 < g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2 := by nlinarith
  have hr3_neg := hr3 ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (sub_pos.mpr hg12)
  refine ⟨hr1, hr1_pos, hr2, hr3, hr3_neg, ?_, ?_, ?_⟩
  · intro f a w v hvalid
    obtain ⟨h1, h2, h3⟩ := (threeComponent_param_eqs_iff g₁ g₁ g₃ g₂ g₁ g₁ hP_ne
      .dark .dark .dark f w).mp ((isSolitonParamValid_iff _ _ _ _ _ _).mp hvalid).1
    simp only [SolitonKind.sign_dark, neg_one_mul, hr1, hr2, hr3, one_mul] at h1 h2 h3
    have hf1_eq : f 1 ^ 2 = ((g₃ - g₁) / (g₂ - g₁)) * f 0 ^ 2 := by linarith
    have hf2_eq : f 2 ^ 2 = f 0 ^ 2 := by linarith
    have hw_eq : w ^ 2 = ((g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2) / (g₂ - g₁)) * f 0 ^ 2 := by
      rw [h3]; ring
    refine ⟨hf1_eq, hf2_eq, hw_eq, fun hw ↦ ?_⟩
    have hf0_sq_ne : f 0 ^ 2 ≠ 0 := fun h ↦ pow_ne_zero 2 hw (by rw [hw_eq, h, mul_zero])
    exact ⟨mul_right_cancel₀ hf0_sq_ne (by
        rw [dark_background_ratio_sq_eq hvalid (i := 1) (j := 0) rfl rfl hw, hf1_eq]; ring),
      mul_right_cancel₀ hf0_sq_ne (by
        rw [dark_background_ratio_sq_eq hvalid (i := 2) (j := 0) rfl rfl hw, hf2_eq])⟩
  · exact fun _ _ _ _ _ hf0 _ _ _ ↦ spinorF1_polarity_unique hP_ne hr1_pos hr2 (Or.inl ⟨rfl,
    hr3_neg⟩) hf0
  · obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ :=
      threeComponent_DDD_explicit_solution g₁ g₁ g₃ g₂ g₁ g₁ hP_ne hr1_pos (by linarith) hr3_neg
        1 2 one_ne_zero (by norm_num)
    rw [hr2] at hf0 hf1 hf2 hvalid hsol
    have hw : 0 < Real.sqrt (-(detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁)) * 1 := by
      simpa using Real.sqrt_pos.mpr (neg_pos.mpr hr3_neg)
    have hv : (Real.sqrt (-(detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁)) * 1 / 1) *
        Real.sqrt ((2 : ℝ) ^ 2 - 1 ^ 2) ≠ 0 := by
      rw [div_one, show (2 : ℝ) ^ 2 - 1 ^ 2 = 3 by norm_num]
      exact mul_ne_zero hw.ne' (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    exact ⟨_, _, _, _, hf0, hf1, hf2, hw, hv, hvalid, hsol,
      spinorF1_first_third_identical g₁ g₂ g₃ _ _ _ _ _ rfl (by simp) (fun _ ↦ by simp)⟩

/-- Three-component spinor `F = 1` BEC regime for `g₁ ≤ 0`, `g₂ < g₁`, and `g₃ < g₁`:
proves positivity of the cofactor ratios, uniqueness of the `BBB` polarity triple among all 8
polarity combinations, and existence of an exact `BBB` CNLSE solution with identical first and
third component wavefunctions. -/
theorem spinorF1_attractive_BBB_regime (g₁ g₂ g₃ : ℝ)
    (hg₁ : g₁ ≤ 0) (hg12 : g₂ < g₁) (hg13 : g₃ < g₁) :
    0 < P123 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ ∧
    0 < P132 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ ∧
    0 < detQ3 g₁ g₁ g₃ g₂ g₁ g₁ / P213 g₁ g₁ g₃ g₂ g₁ g₁ ∧
    (∀ (k₁ k₂ k₃ : SolitonKind) (f : Fin 3 → ℝ) (w : ℝ),
      f 0 ≠ 0 → f 1 ≠ 0 → f 2 ≠ 0 → 0 < w →
      (∀ i : Fin 3,
        (∑ j : Fin 3,
          couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁ i j * ((kind3 k₁ k₂ k₃ j).sign * f j ^ 2)) +
          w ^ 2 = 0) →
      k₁ = .bright ∧ k₂ = .bright ∧ k₃ = .bright) ∧
    ∃ (f a : Fin 3 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
        (kind3 .bright .bright .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
        (solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
          (kind3 .bright .bright .bright) f a w v) ∧
      (∀ x t : ℝ,
        solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
          (kind3 .bright .bright .bright) f a w v 2 x t =
        solitonComponent (couplingMatrix3 g₁ g₁ g₃ g₂ g₁ g₁)
          (kind3 .bright .bright .bright) f a w v 0 x t) := by
  obtain ⟨_, hP_ne, hr1, hr2, hr3⟩ := spinorF1_cofactor_ratios g₁ g₂ g₃ hg12.ne hg13.ne
  have hr1_pos := hr1 ▸ div_pos_of_neg_of_neg (sub_neg.mpr hg13) (sub_neg.mpr hg12)
  have hnum_pos : 0 < g₂ * g₃ + g₁ * g₂ - 2 * g₁ ^ 2 := by nlinarith
  have hr3_pos := hr3 ▸ div_pos_of_neg_of_neg (neg_lt_zero.mpr hnum_pos) (sub_neg.mpr hg12)
  refine ⟨hr1_pos, by linarith, hr3_pos,
    fun _ _ _ _ _ hf0 _ _ _ ↦ spinorF1_polarity_unique hP_ne hr1_pos hr2 (Or.inr ⟨rfl,
      hr3_pos⟩) hf0,
    ?_⟩
  obtain ⟨hf0, hf1, hf2, _, hvalid, hsol⟩ := threeComponent_BBB_explicit_solution
    g₁ g₁ g₃ g₂ g₁ g₁ hP_ne hr1_pos (by linarith) hr3_pos 1 one_ne_zero ![0, 0, 0] 0
  rw [hr2] at hf0 hf1 hf2 hvalid hsol
  exact ⟨_, ![0, 0, 0], _, 0, hf0, hf1, hf2, by simpa using Real.sqrt_pos.mpr hr3_pos, hvalid, hsol,
    spinorF1_first_third_identical g₁ g₂ g₃ _ _ ![0, 0, 0] _ 0 rfl (by simp)
      (fun h ↦ by simp [kind3] at h)⟩

end Papers.arxiv_2208_05696

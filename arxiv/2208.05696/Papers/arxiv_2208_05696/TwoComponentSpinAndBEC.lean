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
public import Papers.arxiv_2208_05696.TwoComponent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Component Density Modulation, Spin Solitons, and $^{87}\mathrm{Rb}$ Regimes

Formalizes the total-density modulation criteria for DB (density-dip) and BD (density-hump)
vector solitons, the uniform-density spin-soliton condition `2 g₁₂ = g₁₁ + g₂₂`, constructive
repulsive BD and attractive DB soliton witnesses, and the $^{87}\mathrm{Rb}$ BEC parameter regime.

## Main declarations

* `Papers.«arxiv-2208.05696».twoComponent_density_coeff_eq`,
  `Papers.«arxiv-2208.05696».twoComponent_DB_density_dip_iff`,
  `Papers.«arxiv-2208.05696».twoComponent_BD_density_hump_iff`: Total-density modulation
  coefficient and DB dip / BD hump characterizations.
* `Papers.«arxiv-2208.05696».twoComponent_spin_soliton_uniform`,
  `Papers.«arxiv-2208.05696».twoComponent_spin_soliton_existence`,
  `Papers.«arxiv-2208.05696».twoComponent_spin_soliton_iff`: Uniform total density and
  constructive spin-soliton characterization along `2 g₁₂ = g₁₁ + g₂₂`.
* `Papers.«arxiv-2208.05696».exists_repulsive_BD_soliton`,
  `Papers.«arxiv-2208.05696».exists_attractive_DB_soliton`: Repulsive BD (`a_dark < f_bright`,
  strict density hump) and attractive DB (strict density dip) vector soliton witnesses.
* `Papers.«arxiv-2208.05696».rb87_twoComponent_regimes`,
  `Papers.«arxiv-2208.05696».rb87_experimental_params_regimes`: Two-component $^{87}\mathrm{Rb}$
  BEC parameter regime, sound-speed upper bound `v^2 < g₁₁ a₀^2`, and experimental parameters.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines
104–120 and lines 147–148).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Total-Density Modulation and Spin Solitons -/

/-- Total-density modulation coefficient `α₁ f₁² + α₂ f₂²` for a two-component soliton when
`g₂₂ ≠ g₁₂`: equals `((g₁₁ + g₂₂ - 2 g₁₂) / (g₂₂ - g₁₂)) α₁ f₁²`. -/
theorem twoComponent_density_coeff_eq (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (k₁ k₂ : SolitonKind) (f : Fin 2 → ℝ) (w : ℝ)
    (hpar : ∀ i : Fin 2,
      (∑ j : Fin 2, couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 k₁ k₂ j).sign * f j ^ 2)) +
        w ^ 2 = 0) :
    k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2 =
      ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) * (k₁.sign * f 0 ^ 2) := by
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  rw [((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg k₁ k₂ f w).mp hpar).1]
  field_simp [hden]; ring

/-- DB total-density dip criterion: for a dark-bright (`![.dark, .bright]`) solution with `f 0 ≠ 0`,
`α₁ f₁² + α₂ f₂² < 0` iff `0 < (g₁₁ + g₂₂ - 2 g₁₂) / (g₂₂ - g₁₂)`. -/
theorem twoComponent_DB_density_dip_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (f : Fin 2 → ℝ) (w : ℝ) (hf₀ : f 0 ≠ 0)
    (hpar : ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .dark .bright j).sign * f j ^ 2)) +
        w ^ 2 = 0) :
    (kind2 .dark .bright 0).sign * f 0 ^ 2 + (kind2 .dark .bright 1).sign * f 1 ^ 2 < 0 ↔
      0 < (g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂) := by
  have hf₀_pos : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf₀
  have hcoeff := twoComponent_density_coeff_eq g₁₁ g₁₂ g₂₂ hg .dark .bright f w hpar
  simp only [kind2_zero, kind2_one, SolitonKind.sign_dark, SolitonKind.sign_bright,
    neg_one_mul] at hcoeff ⊢
  rw [hcoeff, show ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) * -f 0 ^ 2 < 0 ↔
    0 < ((g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂)) * f 0 ^ 2 from ⟨fun h ↦ by linarith,
      fun h ↦ by linarith⟩, mul_pos_iff_of_pos_right hf₀_pos]

/-- BD total-density hump criterion: for a bright-dark (`![.bright, .dark]`) solution with
`f 0 ≠ 0`, `0 < α₁ f₁² + α₂ f₂²` iff `0 < (g₁₁ + g₂₂ - 2 g₁₂) / (g₂₂ - g₁₂)`. -/
theorem twoComponent_BD_density_hump_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (f : Fin 2 → ℝ) (w : ℝ) (hf₀ : f 0 ≠ 0)
    (hpar : ∀ i : Fin 2,
      (∑ j : Fin 2,
        couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .dark j).sign * f j ^ 2)) +
        w ^ 2 = 0) :
    0 < (kind2 .bright .dark 0).sign * f 0 ^ 2 + (kind2 .bright .dark 1).sign * f 1 ^ 2 ↔
      0 < (g₁₁ + g₂₂ - 2 * g₁₂) / (g₂₂ - g₁₂) := by
  have hf₀_pos : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf₀
  have hcoeff := twoComponent_density_coeff_eq g₁₁ g₁₂ g₂₂ hg .bright .dark f w hpar
  simp only [kind2_zero, kind2_one, SolitonKind.sign_dark, SolitonKind.sign_bright,
    one_mul] at hcoeff ⊢
  rw [hcoeff, mul_pos_iff_of_pos_right hf₀_pos]

/-- Spin-soliton uniform total density on the green line `2 g₁₂ = g₁₁ + g₂₂` (`g₂₂ ≠ g₁₂`):
the total density `∑ i : Fin 2, |ψ_i(x, t)|²` equals the constant dark background sum. -/
theorem twoComponent_spin_soliton_uniform (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (hline : 2 * g₁₂ = g₁₁ + g₂₂) (k₁ k₂ : SolitonKind) (f a : Fin 2 → ℝ) (w v x t : ℝ)
    (hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v) :
    ∑ i : Fin 2, Complex.normSq
      (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v i x t) =
      ∑ i : Fin 2, a i ^ 2 * (kind2 k₁ k₂ i).darkIndicator := by
  have hvalid' := (isSolitonParamValid_iff _ _ _ _ _ _).mp hvalid
  have hcoeff := twoComponent_density_coeff_eq g₁₁ g₁₂ g₂₂ hg k₁ k₂ f w hvalid'.1
  have hbal : ∑ i : Fin 2, (kind2 k₁ k₂ i).sign * f i ^ 2 = 0 := by
    rw [Fin.sum_univ_two, kind2_zero, kind2_one, hcoeff]
    have hnum : g₁₁ + g₂₂ - 2 * g₁₂ = 0 := by linarith
    simp [hnum]
  exact spin_soliton_uniform_total_density _ _ _ _ _ _ _ _ (fun i hi ↦ (hvalid'.2 i hi).1) hbal

/-- Constructive existence of a uniform-total-density mixed spin soliton on the green line
`2 g₁₂ = g₁₁ + g₂₂` for any `g₂₂ ≠ g₁₂`. -/
theorem twoComponent_spin_soliton_existence (g₁₁ g₁₂ g₂₂ : ℝ)
    (hg : g₂₂ ≠ g₁₂) (hline : 2 * g₁₂ = g₁₁ + g₂₂) :
    ∃ (k₁ k₂ : SolitonKind) (f a : Fin 2 → ℝ) (w v : ℝ),
      k₁ ≠ k₂ ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v ∧
      IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
        (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v) ∧
      ∀ x t : ℝ,
        ∑ i : Fin 2, Complex.normSq
          (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v i x t) =
          ∑ i : Fin 2, a i ^ 2 * (kind2 k₁ k₂ i).darkIndicator := by
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  have hr1 : (g₁₁ - g₁₂) / (g₂₂ - g₁₂) = -1 := by
    rw [div_eq_iff hden, show g₁₁ = 2 * g₁₂ - g₂₂ by linarith]; ring
  have hr2 : (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) = g₂₂ - g₁₂ := by
    rw [div_eq_iff hden, show g₁₁ = 2 * g₁₂ - g₂₂ by linarith]; ring
  rcases lt_or_gt_of_ne hden with hlt | hgt
  · let w : ℝ := Real.sqrt (g₁₂ - g₂₂)
    have hw : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr (by linarith))
    have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
        (kind2 .dark .bright) ![1, 1] ![1, 0] w 0 := by
      rw [isSolitonParamValid_iff]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .dark .bright, hr1, hr2]
        simp only [SolitonKind.sign_dark, SolitonKind.sign_bright, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, mul_one, mul_neg_one, neg_neg, w,
          Real.sq_sqrt (sub_pos.mpr (by linarith) : 0 < g₁₂ - g₂₂).le]
        exact ⟨True.intro, by ring⟩
      · fin_cases i
        · simp
        · simp at hi
    exact ⟨.dark, .bright, ![1, 1], ![1, 0], w, 0, by decide, by simp, by simp, hw, hvalid,
      solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid,
      fun x t ↦ twoComponent_spin_soliton_uniform g₁₁ g₁₂ g₂₂ hg hline .dark .bright
        ![1, 1] ![1, 0] w 0 x t hvalid⟩
  · let w : ℝ := Real.sqrt (g₂₂ - g₁₂)
    have hw : 0 < w := Real.sqrt_pos.mpr hgt
    have hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂)
        (kind2 .bright .dark) ![1, 1] ![0, 1] w 0 := by
      rw [isSolitonParamValid_iff]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hg .bright .dark, hr1, hr2]
        simp only [SolitonKind.sign_bright, SolitonKind.sign_dark, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, mul_one, w, Real.sq_sqrt hgt.le]
        exact ⟨True.intro, True.intro⟩
      · fin_cases i
        · simp at hi
        · simp
    exact ⟨.bright, .dark, ![1, 1], ![0, 1], w, 0, by decide, by simp, by simp, hw, hvalid,
      solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid,
      fun x t ↦ twoComponent_spin_soliton_uniform g₁₁ g₁₂ g₂₂ hg hline .bright .dark
        ![1, 1] ![0, 1] w 0 x t hvalid⟩

/-- Spin-soliton green line equivalence `2 g₁₂ = g₁₁ + g₂₂` (`g₂₂ ≠ g₁₂`, `f 0 ≠ 0`):
localized total-density modulation vanishes iff `2 * g₁₂ = g₁₁ + g₂₂`. -/
theorem twoComponent_spin_soliton_iff (g₁₁ g₁₂ g₂₂ : ℝ) (hg : g₂₂ ≠ g₁₂)
    (k₁ k₂ : SolitonKind) (f a : Fin 2 → ℝ) (w v : ℝ) (hf₀ : f 0 ≠ 0)
    (hvalid : IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 k₁ k₂) f a w v) :
    (k₁.sign * f 0 ^ 2 + k₂.sign * f 1 ^ 2 = 0) ↔ 2 * g₁₂ = g₁₁ + g₂₂ := by
  have hvalid' := (isSolitonParamValid_iff _ _ _ _ _ _).mp hvalid
  have hcoeff := twoComponent_density_coeff_eq g₁₁ g₁₂ g₂₂ hg k₁ k₂ f w hvalid'.1
  have hnz : k₁.sign * f 0 ^ 2 ≠ 0 := mul_ne_zero k₁.sign_ne_zero (pow_ne_zero 2 hf₀)
  have hden : g₂₂ - g₁₂ ≠ 0 := sub_ne_zero.mpr hg
  rw [hcoeff, mul_eq_zero, or_iff_left hnz, div_eq_zero_iff, or_iff_left hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Repulsive BD, Attractive DB, and Experimental $^{87}\mathrm{Rb}$ Regimes -/

/-- Constructive existence of a bright-dark (`![.bright, .dark]`) vector soliton with all
nonlinear interactions strictly repulsive (`g₁₁ = 1/3 > 0, g₁₂ = 1 > 0, g₂₂ = 7/3 > 0`),
bright amplitude strictly exceeding the dark background (`a 1 < f 0`), and a strict total-density
hump (`0 < (kind 0).sign * f 0 ^ 2 + (kind 1).sign * f 1 ^ 2`). -/
theorem exists_repulsive_BD_soliton :
    let g := couplingMatrix2 (1 / 3) 1 (7 / 3)
    let kind := kind2 .bright .dark
    (0 : ℝ) < 1 / 3 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 7 / 3 ∧
    ∃ (f a : Fin 2 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧ a 1 < f 0 ∧
      0 < (kind 0).sign * f 0 ^ 2 + (kind 1).sign * f 1 ^ 2 ∧
      IsSolitonParamValid g kind f a w v ∧
      IsCNLSESolution g (solitonComponent g kind f a w v) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  let f : Fin 2 → ℝ := ![Real.sqrt 6, Real.sqrt 3]
  let a : Fin 2 → ℝ := ![0, 2]
  let w : ℝ := 1
  let v : ℝ := 1 / Real.sqrt 3
  have haf : a 1 < f 0 := by
    simp only [f, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhump : 0 < (kind2 .bright .dark 0).sign * f 0 ^ 2 +
      (kind2 .bright .dark 1).sign * f 1 ^ 2 := by
    simp only [f, kind2_zero, kind2_one, SolitonKind.sign_bright, SolitonKind.sign_dark,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hvalid : IsSolitonParamValid (couplingMatrix2 (1 / 3) 1 (7 / 3))
      (kind2 .bright .dark) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff (1 / 3) 1 (7 / 3) (by norm_num)]
      simp only [f, w, SolitonKind.sign_bright, SolitonKind.sign_dark, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    · fin_cases i
      · simp at hi
      · dsimp [f, a, w, v]
        refine ⟨by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num, ?_⟩
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          show (2 : ℝ) ^ 2 - 3 = 1 by norm_num, Real.sqrt_one, mul_one]
        exact div_mul_cancel₀ 1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  exact ⟨f, a, w, v, (Real.sqrt_pos.mpr (by norm_num)).ne',
    (Real.sqrt_pos.mpr (by norm_num)).ne', zero_lt_one, haf, hhump, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Constructive existence of a dark-bright (`![.dark, .bright]`) vector soliton with all
nonlinear interactions strictly attractive (`g₁₁ = -1/3 < 0, g₁₂ = -1 < 0, g₂₂ = -7/3 < 0`)
and a strict total-density dip (`(kind 0).sign * f 0 ^ 2 + (kind 1).sign * f 1 ^ 2 < 0`). -/
theorem exists_attractive_DB_soliton :
    let g := couplingMatrix2 (-1 / 3) (-1) (-7 / 3)
    let kind := kind2 .dark .bright
    (-1 / 3 : ℝ) < 0 ∧ (-1 : ℝ) < 0 ∧ (-7 / 3 : ℝ) < 0 ∧
    ∃ (f a : Fin 2 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧
      (kind 0).sign * f 0 ^ 2 + (kind 1).sign * f 1 ^ 2 < 0 ∧
      IsSolitonParamValid g kind f a w v ∧
      IsCNLSESolution g (solitonComponent g kind f a w v) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  let f : Fin 2 → ℝ := ![Real.sqrt 6, Real.sqrt 3]
  let a : Fin 2 → ℝ := ![2 * Real.sqrt 2, 0]
  let w : ℝ := 1
  let v : ℝ := 1 / Real.sqrt 3
  have hdip : (kind2 .dark .bright 0).sign * f 0 ^ 2 +
      (kind2 .dark .bright 1).sign * f 1 ^ 2 < 0 := by
    simp only [f, kind2_zero, kind2_one, SolitonKind.sign_dark, SolitonKind.sign_bright,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hvalid : IsSolitonParamValid (couplingMatrix2 (-1 / 3) (-1) (-7 / 3))
      (kind2 .dark .bright) f a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [twoComponent_param_eqs_iff (-1 / 3) (-1) (-7 / 3) (by norm_num)]
      simp only [f, w, SolitonKind.sign_bright, SolitonKind.sign_dark, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    · fin_cases i
      · dsimp [f, a, w, v]
        refine ⟨by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), show (2 : ℝ) ^ 2 * 2 - 6 = 2 by norm_num,
          one_mul, div_mul_eq_mul_div, one_mul,
          div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 3 = 6 by norm_num]
      · simp at hi
  exact ⟨f, a, w, v, (Real.sqrt_pos.mpr (by norm_num)).ne',
    (Real.sqrt_pos.mpr (by norm_num)).ne', zero_lt_one, hdip, hvalid,
    solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Two-component $^{87}\mathrm{Rb}$ BEC parameter regime (`vectorletter.tex`, lines 147–148):
whenever `g₁₁ > g₁₂ > g₂₂ > 0` and `g₁₂² > g₁₁ g₂₂`, the reduced effective coefficient lies in
`(0, g₁₁)`, every DB soliton obeys `v^2 < g₁₁ a₀^2`, dark solitons appear uniquely in `ψ 0`
(no BB, DD, or BD solitons exist), and non-trivial DB solitons exist. -/
theorem rb87_twoComponent_regimes (g₁₁ g₁₂ g₂₂ : ℝ)
    (hg1 : g₁₂ < g₁₁) (hg2 : g₂₂ < g₁₂) (hg3 : 0 < g₂₂) (hg4 : g₁₁ * g₂₂ < g₁₂ ^ 2) :
    (0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) ∧
      (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) < g₁₁) ∧
    (∀ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 → 0 < w →
      IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v →
      v ^ 2 < g₁₁ * a 0 ^ 2) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .bright j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .dark .dark j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    ∃ (f a : Fin 2 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧ v ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
        (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v) := by
  have hg₁₂_pos : 0 < g₁₂ := lt_trans hg3 hg2
  have hne : g₂₂ ≠ g₁₂ := hg2.ne
  have hden : g₂₂ - g₁₂ < 0 := sub_neg.mpr hg2
  have hden_pos : 0 < g₁₂ - g₂₂ := sub_pos.mpr hg2
  have hr1' : 0 < (g₁₁ - g₁₂) / (g₁₂ - g₂₂) := div_pos (sub_pos.mpr hg1) hden_pos
  have hr2' : 0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) := div_pos (sub_pos.mpr hg4) hden_pos
  have hlt_g₁₁ : (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) < g₁₁ := by
    have hgap : g₁₁ - (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) =
        g₁₂ * (g₁₁ - g₁₂) / (g₁₂ - g₂₂) := by field_simp [hden_pos.ne']; ring
    have hgap_pos : 0 < g₁₁ - (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) :=
      hgap ▸ div_pos (mul_pos hg₁₂_pos (sub_pos.mpr hg1)) hden_pos
    linarith
  refine ⟨⟨hr2', hlt_g₁₁⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro f a w v hf₀ hw hvalid
    have hvalid' := (isSolitonParamValid_iff _ _ _ _ _ _).mp hvalid
    have hw_eq := ((twoComponent_param_eqs_iff g₁₁ g₁₂ g₂₂ hne .dark .bright f w).mp hvalid'.1).2
    simp only [SolitonKind.sign_dark, neg_one_mul] at hw_eq
    have hw_eff : w ^ 2 = ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * f 0 ^ 2 := by
      have hsub : (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) =
          -((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) := by field_simp [hden.ne, hden_pos.ne']; ring
      rw [hw_eq, hsub]; ring
    rcases hvalid'.2 0 rfl with ⟨hle, hv⟩
    have hv_sq : v ^ 2 * f 0 ^ 2 = w ^ 2 * (a 0 ^ 2 - f 0 ^ 2) := by
      calc v ^ 2 * f 0 ^ 2 = (v * f 0) ^ 2 := by ring
        _ = (w * Real.sqrt (a 0 ^ 2 - f 0 ^ 2)) ^ 2 := by rw [hv]
        _ = w ^ 2 * (a 0 ^ 2 - f 0 ^ 2) := by rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]
    have hf₀_sq : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf₀
    have hv_eq : v ^ 2 = ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * (a 0 ^ 2 - f 0 ^ 2) := by
      apply mul_right_cancel₀ hf₀_sq.ne'; rw [hv_sq, hw_eff]; ring
    have ha0_pos : 0 < a 0 ^ 2 := lt_of_lt_of_le hf₀_sq hle
    have h1 : ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * (a 0 ^ 2 - f 0 ^ 2) <
        ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * a 0 ^ 2 := by nlinarith
    have h2 : ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * a 0 ^ 2 < g₁₁ * a 0 ^ 2 :=
      mul_lt_mul_of_pos_right hlt_g₁₁ ha0_pos
    linarith
  · intro f₀ f₁ w hf₀ hf₁ hw hsol
    have hneg : (g₁₁ - g₁₂) / (g₂₂ - g₁₂) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hg1) hden
    linarith [((twoComponent_BB_region_iff g₁₁ g₁₂ g₂₂ f₀ hne hf₀).mp ⟨f₁, w, hf₁, hw, hsol⟩).1]
  · intro f₀ f₁ w hf₀ hf₁ hw hsol
    have hneg : (g₁₁ - g₁₂) / (g₂₂ - g₁₂) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hg1) hden
    linarith [((twoComponent_DD_region_iff g₁₁ g₁₂ g₂₂ f₀ hne hf₀).mp ⟨f₁, w, hf₁, hw, hsol⟩).1]
  · intro f₀ f₁ w hf₀ hf₁ hw hsol
    have hneg : (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₂₂ - g₁₂) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hg4) hden
    linarith [((twoComponent_BD_region_iff g₁₁ g₁₂ g₂₂ f₀ hne hf₀).mp ⟨f₁, w, hf₁, hw, hsol⟩).2]
  · obtain ⟨hw, hvalid, hsol⟩ :=
      twoComponent_DB_explicit_solution g₁₁ g₁₂ g₂₂ 1 2 0 hne hr1' hr2'
        zero_lt_one (by norm_num)
    let f : Fin 2 → ℝ := ![1, Real.sqrt ((g₁₁ - g₁₂) / (g₁₂ - g₂₂)) * 1]
    let a : Fin 2 → ℝ := ![2, 0]
    let w : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * 1
    let v : ℝ := Real.sqrt ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂)) * Real.sqrt (2 ^ 2 - 1 ^ 2)
    have hf1 : f 1 ≠ 0 := by
      simp only [f, Matrix.cons_val_one, mul_one]; exact (Real.sqrt_pos.mpr hr1').ne'
    have hv : v ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr hr2') (Real.sqrt_pos.mpr (by norm_num))).ne'
    exact ⟨f, a, w, v, by simp [f], hf1, hw, hv, hvalid, hsol⟩

/-- Instantiation of `rb87_twoComponent_regimes` at both the rescaled $^{87}\mathrm{Rb}$
parameters (`g₁₁ = 0.0114, g₁₂ = 0.0114 * 0.981, g₂₂ = 0.0114 * 0.938`, with sound-speed ratio
`24361 / 43000 < (766 / 1000)^2`) and the unrounded scattering lengths (`100.86, 98.98, 94.57`). -/
theorem rb87_experimental_params_regimes :
    let g₁₁ : ℝ := 0.0114
    let g₁₂ : ℝ := 0.0114 * 0.981
    let g₂₂ : ℝ := 0.0114 * 0.938
    ((g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₁ * (g₁₂ - g₂₂)) = 24361 / 43000 ∧
      (24361 / 43000 : ℝ) < (766 / 1000) ^ 2) ∧
    (0 < (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) ∧
      (g₁₂ ^ 2 - g₁₁ * g₂₂) / (g₁₂ - g₂₂) < g₁₁) ∧
    (∀ (f a : Fin 2 → ℝ) (w v : ℝ), f 0 ≠ 0 → 0 < w →
      IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v →
      v ^ 2 < g₁₁ * a 0 ^ 2) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .bright j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .dark .dark j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    (∀ f₀ f₁ w : ℝ, f₀ ≠ 0 → f₁ ≠ 0 → 0 < w →
      ¬ ∀ i : Fin 2,
        (∑ j : Fin 2,
          couplingMatrix2 g₁₁ g₁₂ g₂₂ i j * ((kind2 .bright .dark j).sign * ![f₀, f₁] j ^ 2)) +
          w ^ 2 = 0) ∧
    (∃ (f a : Fin 2 → ℝ) (w v : ℝ),
      f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧ v ≠ 0 ∧
      IsSolitonParamValid (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v ∧
      IsCNLSESolution (couplingMatrix2 g₁₁ g₁₂ g₂₂)
        (solitonComponent (couplingMatrix2 g₁₁ g₁₂ g₂₂) (kind2 .dark .bright) f a w v)) ∧
    (((98.98 : ℝ) ^ 2 - 100.86 * 94.57) / (100.86 * (98.98 - 94.57)) < (766 / 1000) ^ 2 ∧
      (0 < ((98.98 : ℝ) ^ 2 - 100.86 * 94.57) / (98.98 - 94.57) ∧
        ((98.98 : ℝ) ^ 2 - 100.86 * 94.57) / (98.98 - 94.57) < 100.86) ∧
      ∃ (f a : Fin 2 → ℝ) (w v : ℝ),
        f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 0 < w ∧ v ≠ 0 ∧
        IsSolitonParamValid (couplingMatrix2 100.86 98.98 94.57) (kind2 .dark .bright) f a w v ∧
        IsCNLSESolution (couplingMatrix2 100.86 98.98 94.57)
          (solitonComponent (couplingMatrix2 100.86 98.98 94.57)
            (kind2 .dark .bright) f a w v)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hreg := rb87_twoComponent_regimes 0.0114 (0.0114 * 0.981) (0.0114 * 0.938)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hscatt := rb87_twoComponent_regimes 100.86 98.98 94.57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2,
    by norm_num, hscatt.1, hscatt.2.2.2.2.2⟩

end Papers.arxiv_2208_05696

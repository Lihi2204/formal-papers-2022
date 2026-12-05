module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09900.Bivariate

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Trivariate Correlation Matrix, Positivity, Symmetries, and Stein Identities (`arXiv:2202.09900`)

Defines the standardized `3 × 3` symmetric correlation matrix `triMatrix` and its determinant
`triDet`, establishes the Sylvester positive-semidefinite and positive-definite characterizations,
proves coordinate-permutation symmetries (`swap23`, `swap12`, `swap13`), derives the trivariate
Stein mixed equations, and proves exact reductions on the `m₁ = 0` boundary, decoupled first
coordinate (`c₁₂ = c₁₃ = 0`), collinear `(2, 3)` boundary (`c₂₃ = ±1`), and conditional
independence (`c₁₃ = c₁₂ * c₂₃`).

## Main declarations

- `Papers.arxiv_2202_09900.triMatrix` and `Papers.arxiv_2202_09900.triDet`: standardized
  `3 × 3` correlation matrix and its determinant.
- `Papers.arxiv_2202_09900.triMatrix_posSemidef_iff` and
  `Papers.arxiv_2202_09900.triMatrix_posDef_iff`: exact PSD and PD criteria over `ℝ`.
- `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_swap23`,
  `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_swap12`,
  `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_swap13`: coordinate permutation symmetries.
- `Papers.arxiv_2202_09900.symMixedMoment_tri_stein0`,
  `Papers.arxiv_2202_09900.symMixedMoment_tri_stein1`,
  `Papers.arxiv_2202_09900.symMixedMoment_tri_stein2`: trivariate Stein mixed recurrences.
- `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_zero_left`,
  `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_decoupled_first`,
  `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_collinear23`,
  `Papers.arxiv_2202_09900.symMixedMoment_triMatrix_condIndep_elim`: boundary reductions and
  conditional-independence elimination identity.

## Source correspondence

- `main.tex`: lines 71–80, 119–135 (trivariate covariance
  matrix, Stein mixed equations, coordinate symmetries, and special-case reductions).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

/-! ### 1. Trivariate Unit-Variance Covariance Matrix and Positivity -/

/-- Standardized `3 × 3` symmetric covariance matrix with unit variances and pairwise
correlations `c₁₂, c₁₃, c₂₃`. -/
def triMatrix {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c₁₂
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then c₁₃
    else c₂₃

theorem triMatrix_def {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) :
    triMatrix c₁₂ c₁₃ c₂₃ =
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c₁₂
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then c₁₃
        else c₂₃ := rfl

@[simp]
theorem triMatrix_apply_diag {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (i : Fin 3) :
    triMatrix c₁₂ c₁₃ c₂₃ i i = 1 := by
  simp [triMatrix_def]

@[simp] theorem triMatrix_01 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 0 1 = a := by
  simp [triMatrix_def]
@[simp] theorem triMatrix_10 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 1 0 = a := by
  simp [triMatrix_def]
@[simp] theorem triMatrix_02 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 0 2 = b := by
  simp [triMatrix_def]
@[simp] theorem triMatrix_20 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 2 0 = b := by
  simp [triMatrix_def]
@[simp] theorem triMatrix_12 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 1 2 = c := by
  simp [triMatrix_def]
@[simp] theorem triMatrix_21 {R : Type*} [CommRing R] (a b c : R) : triMatrix a b c 2 1 = c := by
  simp [triMatrix_def]

theorem triMatrix_isSymm {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) :
    (triMatrix c₁₂ c₁₃ c₂₃).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit determinant `1 + 2 c₁₂ c₁₃ c₂₃ - c₁₂² - c₁₃² - c₂₃²` of `triMatrix c₁₂ c₁₃ c₂₃`. -/
def triDet {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) : R :=
  1 + 2 * c₁₂ * c₁₃ * c₂₃ - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2

theorem triDet_def {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) :
    triDet c₁₂ c₁₃ c₂₃ = 1 + 2 * c₁₂ * c₁₃ * c₂₃ - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 := rfl

theorem triMatrix_det {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) :
    (triMatrix c₁₂ c₁₃ c₂₃).det = triDet c₁₂ c₁₃ c₂₃ := by
  rw [Matrix.det_fin_three, triDet_def]
  simp only [triMatrix_apply_diag, triMatrix_01, triMatrix_10, triMatrix_02, triMatrix_20,
    triMatrix_12, triMatrix_21]
  ring

theorem map_triMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
    (triMatrix a b c).map f = triMatrix (f a) (f b) (f c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Quadratic form identity `(1 - c₁₂²) xᵀ C x = ...`. -/
private lemma triMatrix_quadForm_mul {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (x : Fin 3 → R) :
    (1 - c₁₂ ^ 2) * (x ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x) =
      (1 - c₁₂ ^ 2) * (x 0 + c₁₂ * x 1 + c₁₃ * x 2) ^ 2 +
        ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2) ^ 2 +
        triDet c₁₂ c₁₃ c₂₃ * x 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, triMatrix_apply_diag, triMatrix_01,
    triMatrix_10, triMatrix_02, triMatrix_20, triMatrix_12, triMatrix_21, triDet_def]
  ring

/-- `triMatrix c₁₂ c₁₃ c₂₃` over `ℝ` is positive semidefinite iff
`|c₁₂| ≤ 1 ∧ |c₁₃| ≤ 1 ∧ |c₂₃| ≤ 1 ∧ 0 ≤ triDet c₁₂ c₁₃ c₂₃`. -/
theorem triMatrix_posSemidef_iff (c₁₂ c₁₃ c₂₃ : ℝ) :
    (triMatrix c₁₂ c₁₃ c₂₃).PosSemidef ↔
      |c₁₂| ≤ 1 ∧ |c₁₃| ≤ 1 ∧ |c₂₃| ≤ 1 ∧ 0 ≤ triDet c₁₂ c₁₃ c₂₃ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    have hpair (i j : Fin 3) (hij : i ≠ j) : |triMatrix c₁₂ c₁₃ c₂₃ i j| ≤ 1 := by
      let v : Fin 3 → ℝ := fun k ↦ if k = i then 1 else if k = j then -1 else 0
      let w : Fin 3 → ℝ := fun k ↦ if k = i then 1 else if k = j then 1 else 0
      have hv := hnonneg v
      have hw := hnonneg w
      fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals
        simp only [v, w, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
          Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
          triMatrix_apply_diag, triMatrix_01, triMatrix_10, triMatrix_02, triMatrix_20,
          triMatrix_12, triMatrix_21] at hv hw ⊢
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h12 : |c₁₂| ≤ 1 := by simpa using hpair 0 1 (by decide)
    have h13 : |c₁₃| ≤ 1 := by simpa using hpair 0 2 (by decide)
    have h23 : |c₂₃| ≤ 1 := by simpa using hpair 1 2 (by decide)
    refine ⟨h12, h13, h23, ?_⟩
    by_cases h12sq : 1 - c₁₂ ^ 2 = 0
    · have hline (t : ℝ) :
          0 ≤ 2 * t * (c₁₃ - c₁₂ * c₂₃) + 1 := by
        let u : Fin 3 → ℝ := fun i ↦ match i with | 0 => t | 1 => -c₁₂ * t | 2 => 1
        have hu0 : u 0 = t := rfl
        have hu1 : u 1 = -c₁₂ * t := rfl
        have hu2 : u 2 = 1 := rfl
        have hu := hnonneg u
        have hcalc : star u ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec u =
            (1 - c₁₂ ^ 2) * t ^ 2 + 2 * t * (c₁₃ - c₁₂ * c₂₃) + 1 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
            triMatrix_apply_diag, triMatrix_01, triMatrix_10, triMatrix_02, triMatrix_20,
            triMatrix_12, triMatrix_21, hu0, hu1, hu2]
          ring
        rw [hcalc, h12sq, zero_mul, zero_add] at hu
        exact hu
      have hdiff : c₁₃ - c₁₂ * c₂₃ = 0 := by
        by_contra hne
        have hbad := hline (-(1 : ℝ) / (c₁₃ - c₁₂ * c₂₃))
        have hsim : 2 * (-(1 : ℝ) / (c₁₃ - c₁₂ * c₂₃)) * (c₁₃ - c₁₂ * c₂₃) + 1 = -1 := by
          field_simp [hne]; ring
        linarith
      have hdet0 : triDet c₁₂ c₁₃ c₂₃ = 0 := by
        have hc13 : c₁₃ = c₁₂ * c₂₃ := sub_eq_zero.mp hdiff
        rw [triDet_def, hc13]
        calc 1 + 2 * c₁₂ * (c₁₂ * c₂₃) * c₂₃ - c₁₂ ^ 2 - (c₁₂ * c₂₃) ^ 2 - c₂₃ ^ 2
            = (1 - c₁₂ ^ 2) * (1 - c₂₃ ^ 2) := by ring
          _ = 0 := by rw [h12sq, zero_mul]
      rw [hdet0]
    · have h12pos : 0 < 1 - c₁₂ ^ 2 := by
        have : c₁₂ ^ 2 ≤ 1 := by nlinarith [sq_abs c₁₂, abs_nonneg c₁₂]
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (Ne.symm h12sq)
      let x₀ : Fin 3 → ℝ := fun i ↦ match i with
        | 0 => c₁₂ * c₂₃ - c₁₃
        | 1 => c₁₂ * c₁₃ - c₂₃
        | 2 => 1 - c₁₂ ^ 2
      have hx₀0 : x₀ 0 = c₁₂ * c₂₃ - c₁₃ := rfl
      have hx₀1 : x₀ 1 = c₁₂ * c₁₃ - c₂₃ := rfl
      have hx₀2 : x₀ 2 = 1 - c₁₂ ^ 2 := rfl
      have hx0 : 0 ≤ x₀ ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x₀ := by simpa using hnonneg x₀
      have hs1 : (1 - c₁₂ ^ 2) * (x₀ ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x₀) =
          (1 - c₁₂ ^ 2) * ((1 - c₁₂ ^ 2) * triDet c₁₂ c₁₃ c₂₃) := by
        rw [triMatrix_quadForm_mul]
        rw [hx₀0, hx₀1, hx₀2]
        ring
      have hquad : x₀ ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x₀ =
          (1 - c₁₂ ^ 2) * triDet c₁₂ c₁₃ c₂₃ := mul_left_cancel₀ h12pos.ne' hs1
      rw [hquad] at hx0
      exact nonneg_of_mul_nonneg_right hx0 h12pos
  · rintro ⟨h12, h13, h23, hdet⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (triMatrix_isSymm c₁₂ c₁₃ c₂₃), fun x ↦ ?_⟩
    by_cases h12sq : 1 - c₁₂ ^ 2 = 0
    · have hc13_eq : c₁₃ = c₁₂ * c₂₃ := by
        have hdet' : triDet c₁₂ c₁₃ c₂₃ = -(c₁₃ - c₁₂ * c₂₃) ^ 2 +
            (1 - c₁₂ ^ 2) * (1 - c₂₃ ^ 2) := by
          rw [triDet_def]; ring
        rw [h12sq, zero_mul, add_zero] at hdet'
        have hsq0 : (c₁₃ - c₁₂ * c₂₃) ^ 2 ≤ 0 := by linarith
        have heq0 : c₁₃ - c₁₂ * c₂₃ = 0 := by nlinarith [sq_nonneg (c₁₃ - c₁₂ * c₂₃)]
        exact sub_eq_zero.mp heq0
      have h13sq : 0 ≤ 1 - c₂₃ ^ 2 := by
        have : c₂₃ ^ 2 ≤ 1 := by nlinarith [sq_abs c₂₃, abs_nonneg c₂₃]
        linarith
      have hquad : star x ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x =
          (x 0 + c₁₂ * x 1 + c₁₂ * c₂₃ * x 2) ^ 2 + (1 - c₂₃ ^ 2) * x 2 ^ 2 := by
        have hc12_2 : c₁₂ ^ 2 = 1 := by linarith
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
          triMatrix_apply_diag, triMatrix_01, triMatrix_10, triMatrix_02, triMatrix_20,
          triMatrix_12, triMatrix_21, hc13_eq]
        linear_combination (-(x 1 + c₂₃ * x 2) ^ 2) * hc12_2
      rw [hquad]
      nlinarith [sq_nonneg (x 0 + c₁₂ * x 1 + c₁₂ * c₂₃ * x 2), sq_nonneg (x 2)]
    · have h12pos : 0 < 1 - c₁₂ ^ 2 := by
        have : c₁₂ ^ 2 ≤ 1 := by nlinarith [sq_abs c₁₂, abs_nonneg c₁₂]
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (Ne.symm h12sq)
      have hmul := triMatrix_quadForm_mul c₁₂ c₁₃ c₂₃ x
      have hrhs : 0 ≤ (1 - c₁₂ ^ 2) * (star x ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec x) := by
        simp only [star_trivial] at hmul ⊢
        rw [hmul]
        nlinarith [sq_nonneg (x 0 + c₁₂ * x 1 + c₁₃ * x 2),
          sq_nonneg ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2), sq_nonneg (x 2)]
      exact nonneg_of_mul_nonneg_right hrhs h12pos

/-- `triMatrix c₁₂ c₁₃ c₂₃` over `ℝ` is positive definite iff
`|c₁₂| < 1 ∧ 0 < triDet c₁₂ c₁₃ c₂₃`. -/
theorem triMatrix_posDef_iff (c₁₂ c₁₃ c₂₃ : ℝ) :
    (triMatrix c₁₂ c₁₃ c₂₃).PosDef ↔ |c₁₂| < 1 ∧ 0 < triDet c₁₂ c₁₃ c₂₃ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hpsd : (triMatrix c₁₂ c₁₃ c₂₃).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (triMatrix_isSymm c₁₂ c₁₃ c₂₃), fun x ↦ ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · exact (hpos hx).le
    obtain ⟨h12, _, _, hdet⟩ := (triMatrix_posSemidef_iff c₁₂ c₁₃ c₂₃).mp hpsd
    have hc12 : |c₁₂| < 1 := lt_of_le_of_ne h12 fun heq ↦ by
      have hsq : c₁₂ ^ 2 = 1 := by nlinarith [sq_abs c₁₂]
      let w : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => -c₁₂ | 2 => 0
      have hw0 : w 0 = 1 := rfl
      have hw1 : w 1 = -c₁₂ := rfl
      have hw2 : w 2 = 0 := rfl
      have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [hw0] at h0
      have hw_pos := hpos hw_ne
      have hw_zero : star w ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec w = 1 - c₁₂ ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
          triMatrix_apply_diag, triMatrix_01, triMatrix_10, triMatrix_02, triMatrix_20,
          triMatrix_12, triMatrix_21, hw0, hw1, hw2]
        ring
      rw [hw_zero, hsq, sub_self] at hw_pos
      exact lt_irrefl 0 hw_pos
    refine ⟨hc12, ?_⟩
    by_contra hnot
    have hdet0 : triDet c₁₂ c₁₃ c₂₃ = 0 := le_antisymm (not_lt.mp hnot) hdet
    let v : Fin 3 → ℝ := fun i ↦ match i with
      | 0 => c₁₂ * c₂₃ - c₁₃
      | 1 => c₁₂ * c₁₃ - c₂₃
      | 2 => 1 - c₁₂ ^ 2
    have hv0 : v 0 = c₁₂ * c₂₃ - c₁₃ := rfl
    have hv1 : v 1 = c₁₂ * c₁₃ - c₂₃ := rfl
    have hv2 : v 2 = 1 - c₁₂ ^ 2 := rfl
    have h12pos : 0 < 1 - c₁₂ ^ 2 := by nlinarith [sq_abs c₁₂, abs_nonneg c₁₂]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have h2 := congrFun h 2
      rw [hv2] at h2
      exact h12pos.ne' (by simpa using h2)
    have hv_pos := hpos hv_ne
    have hmul : (1 - c₁₂ ^ 2) * (star v ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec v) =
        (1 - c₁₂ ^ 2) ^ 2 * triDet c₁₂ c₁₃ c₂₃ := by
      simp only [star_trivial]
      rw [triMatrix_quadForm_mul, hv0, hv1, hv2]
      ring
    rw [hdet0, mul_zero] at hmul
    have hzero : star v ⬝ᵥ (triMatrix c₁₂ c₁₃ c₂₃).mulVec v = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h12pos.ne'
    linarith
  · rintro ⟨h12, hdet⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (triMatrix_isSymm c₁₂ c₁₃ c₂₃), fun x hx ↦ ?_⟩
    have h12pos : 0 < 1 - c₁₂ ^ 2 := by nlinarith [sq_abs c₁₂, abs_nonneg c₁₂]
    have hmul := triMatrix_quadForm_mul c₁₂ c₁₃ c₂₃ x
    simp only [star_trivial] at hmul ⊢
    have hsum_pos : 0 < (1 - c₁₂ ^ 2) * (x 0 + c₁₂ * x 1 + c₁₃ * x 2) ^ 2 +
        ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2) ^ 2 +
        triDet c₁₂ c₁₃ c₂₃ * x 2 ^ 2 := by
      by_cases hx2 : x 2 ≠ 0
      · have h3 : 0 < triDet c₁₂ c₁₃ c₂₃ * x 2 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx2)
        nlinarith [sq_nonneg (x 0 + c₁₂ * x 1 + c₁₃ * x 2),
          sq_nonneg ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2)]
      · push Not at hx2
        by_cases hx1 : x 1 ≠ 0
        · have h2 : 0 < ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2) ^ 2 := by
            rw [hx2, mul_zero, add_zero]
            exact sq_pos_of_ne_zero (mul_ne_zero h12pos.ne' hx1)
          nlinarith [sq_nonneg (x 0 + c₁₂ * x 1 + c₁₃ * x 2), sq_nonneg (x 2)]
        · push Not at hx1
          have hx0 : x 0 ≠ 0 := by
            intro h0
            apply hx
            ext i
            fin_cases i <;> simp [h0, hx1, hx2]
          have h1 : 0 < (1 - c₁₂ ^ 2) * (x 0 + c₁₂ * x 1 + c₁₃ * x 2) ^ 2 := by
            rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero]
            exact mul_pos h12pos (sq_pos_of_ne_zero hx0)
          nlinarith [sq_nonneg ((1 - c₁₂ ^ 2) * x 1 + (c₂₃ - c₁₂ * c₁₃) * x 2), sq_nonneg (x 2)]
    rw [← hmul] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos h12pos.le

/-! ### 2. Permutation Symmetries -/

/-- Reindexing `symMixedMoment` under any permutation `e : Fin k ≃ Fin k` of coordinates. -/
private lemma symMixedMoment_reindex {R : Type*} [CommRing R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (hCsym : C.IsSymm) (e : Fin k ≃ Fin k) (m : Fin k → ℕ) :
    symMixedMoment (Matrix.of fun i j ↦ C (e i) (e j)) m =
      symMixedMoment C (fun i ↦ m (e.symm i)) := by
  classical
  let C' : Matrix (Fin k) (Fin k) R := Matrix.of fun i j ↦ C (e i) (e j)
  have hC'sym : C'.IsSymm := by
    ext i j
    exact hCsym.apply (e i) (e j)
  let σ : MomIdx m ≃ MomIdx (fun i ↦ m (e.symm i)) :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨e i, ⟨j.1, by simp⟩⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨e.symm i, ⟨j.1, j.2⟩⟩
      left_inv := fun ⟨i, j⟩ ↦
        Sigma.ext (e.symm_apply_apply i) ((Fin.heq_ext_iff (by simp)).mpr rfl)
      right_inv := fun ⟨i, j⟩ ↦
        Sigma.ext (e.apply_symm_apply i) ((Fin.heq_ext_iff (by simp)).mpr rfl) }
  let mapPart (P : Finpartition (Finset.univ : Finset (MomIdx m))) :
      Finpartition (Finset.univ : Finset (MomIdx (fun i ↦ m (e.symm i)))) :=
    { parts := P.parts.image (Finset.map σ.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_image] at hA hB
        obtain ⟨A₀, hA₀, rfl⟩ := hA
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg (Finset.map σ.toEmbedding) h)
        exact (Finset.disjoint_map σ.toEmbedding).mpr (P.disjoint hA₀ hB₀ hne)
      sup_parts := by
        rw [Finset.sup_image, Finset.sup_eq_biUnion]
        ext y
        simp only [Finset.mem_biUnion, Function.comp_apply, id_eq, Finset.mem_map,
          Equiv.toEmbedding_apply, Finset.mem_univ, iff_true]
        have hy := P.sup_parts ▸ Finset.mem_univ (σ.symm y)
        rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hy
        obtain ⟨B₀, hB₀, hmem⟩ := hy
        exact ⟨B₀, hB₀, σ.symm y, hmem, σ.apply_symm_apply y⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.map_eq_empty, not_exists,
          not_and]
        intro B hB h0
        rw [h0] at hB
        exact P.bot_notMem hB }
  let mapPartInv (Q : Finpartition (Finset.univ : Finset (MomIdx (fun i ↦ m (e.symm i))))) :
      Finpartition (Finset.univ : Finset (MomIdx m)) :=
    { parts := Q.parts.image (Finset.map σ.symm.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_image] at hA hB
        obtain ⟨A₀, hA₀, rfl⟩ := hA
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg (Finset.map σ.symm.toEmbedding) h)
        exact (Finset.disjoint_map σ.symm.toEmbedding).mpr (Q.disjoint hA₀ hB₀ hne)
      sup_parts := by
        rw [Finset.sup_image, Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Function.comp_apply, id_eq, Finset.mem_map,
          Equiv.toEmbedding_apply, Finset.mem_univ, iff_true]
        have hx := Q.sup_parts ▸ Finset.mem_univ (σ x)
        rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hx
        obtain ⟨B₀, hB₀, hmem⟩ := hx
        exact ⟨B₀, hB₀, σ x, hmem, σ.symm_apply_apply x⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.map_eq_empty, not_exists,
          not_and]
        intro B hB h0
        rw [h0] at hB
        exact Q.bot_notMem hB }
  have hcomp_emb1 : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ :=
    Function.Embedding.ext fun x ↦ σ.apply_symm_apply x
  have hcomp_emb2 : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl _ :=
    Function.Embedding.ext fun x ↦ σ.symm_apply_apply x
  rw [symMixedMoment_def, symMixedMoment_def]
  refine Finset.sum_bij (fun P _ ↦ mapPart P) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter, Finpartition.isPairing_iff] at hP ⊢
    refine ⟨Finset.mem_univ _, fun B hB ↦ ?_⟩
    rw [Finset.mem_image] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    rw [Finset.card_map]
    exact hP.2 B₀ hB₀
  · intro P₁ _ P₂ _ hEq
    ext B
    have h1 := congrArg (fun P : Finpartition _ ↦ B.map σ.toEmbedding ∈ P.parts) hEq
    dsimp [mapPart] at h1
    simp only [Finset.mem_image] at h1
    have himg : ∀ B' : Finset (MomIdx m),
        B'.map σ.toEmbedding = B.map σ.toEmbedding ↔ B' = B := fun B' ↦
      Finset.map_injective σ.toEmbedding |>.eq_iff
    simpa [himg] using h1
  · intro Q hQ
    rw [Finset.mem_filter, Finpartition.isPairing_iff] at hQ
    refine ⟨mapPartInv Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Finpartition.isPairing_iff]
      intro B hB
      rw [Finset.mem_image] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      rw [Finset.card_map]
      exact hQ.2 B₀ hB₀
    · ext B
      dsimp [mapPart, mapPartInv]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩
        rw [Finset.map_map, hcomp_emb1, Finset.map_refl]
        exact hB₀
      · intro hB
        refine ⟨B.map σ.symm.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
        rw [Finset.map_map, hcomp_emb1, Finset.map_refl]
  · intro P hP
    rw [Finset.mem_filter, Finpartition.isPairing_iff] at hP
    dsimp [mapPart]
    rw [Finset.prod_image fun A _ B _ h ↦ Finset.map_injective σ.toEmbedding h]
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hP.2 B hB)
    have hσne : σ u ≠ σ v := fun h ↦ huv (σ.injective h)
    rw [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply,
      blockCovWeight_pair hC'sym huv, blockCovWeight_pair hCsym hσne]
    rfl

private def swap23Equiv : Fin 3 ≃ Fin 3 where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def swap12Equiv : Fin 3 ≃ Fin 3 where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def swap13Equiv : Fin 3 ≃ Fin 3 where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Swapping coordinates `2 ↔ 3` preserves `symMixedMoment`. -/
theorem symMixedMoment_triMatrix_swap23 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₃ c₁₂ c₂₃) ![m₁, m₃, m₂] =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := by
  have hmat : triMatrix c₁₃ c₁₂ c₂₃ =
      Matrix.of fun i j ↦ triMatrix c₁₂ c₁₃ c₂₃ (swap23Equiv i) (swap23Equiv j) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap23Equiv]
  have hvec : (fun i : Fin 3 ↦ ![m₁, m₃, m₂] (swap23Equiv.symm i)) = ![m₁, m₂, m₃] := by
    ext i; fin_cases i <;> rfl
  rw [hmat, symMixedMoment_reindex _ (triMatrix_isSymm c₁₂ c₁₃ c₂₃) swap23Equiv, hvec]

/-- Swapping coordinates `1 ↔ 2` preserves `symMixedMoment`. -/
theorem symMixedMoment_triMatrix_swap12 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₂₃ c₁₃) ![m₂, m₁, m₃] =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := by
  have hmat : triMatrix c₁₂ c₂₃ c₁₃ =
      Matrix.of fun i j ↦ triMatrix c₁₂ c₁₃ c₂₃ (swap12Equiv i) (swap12Equiv j) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap12Equiv]
  have hvec : (fun i : Fin 3 ↦ ![m₂, m₁, m₃] (swap12Equiv.symm i)) = ![m₁, m₂, m₃] := by
    ext i; fin_cases i <;> rfl
  rw [hmat, symMixedMoment_reindex _ (triMatrix_isSymm c₁₂ c₁₃ c₂₃) swap12Equiv, hvec]

/-- Swapping coordinates `1 ↔ 3` preserves `symMixedMoment`. -/
theorem symMixedMoment_triMatrix_swap13 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₂₃ c₁₃ c₁₂) ![m₃, m₂, m₁] =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := by
  have hmat : triMatrix c₂₃ c₁₃ c₁₂ =
      Matrix.of fun i j ↦ triMatrix c₁₂ c₁₃ c₂₃ (swap13Equiv i) (swap13Equiv j) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap13Equiv]
  have hvec : (fun i : Fin 3 ↦ ![m₃, m₂, m₁] (swap13Equiv.symm i)) = ![m₁, m₂, m₃] := by
    ext i; fin_cases i <;> rfl
  rw [hmat, symMixedMoment_reindex _ (triMatrix_isSymm c₁₂ c₁₃ c₂₃) swap13Equiv, hvec]

/-! ### 3. Trivariate Stein Equations and Special Reductions -/

private lemma update_cons3_0 (a b c k : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 0 k = ![k, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_cons3_1 (a b c k : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 1 k = ![a, k, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_cons3_2 (a b c k : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 2 k = ![a, b, k] := by
  ext i; fin_cases i <;> rfl

private lemma cons3_val (m₁ m₂ m₃ : ℕ) :
    (![m₁, m₂, m₃] : Fin 3 → ℕ) 0 = m₁ ∧
      (![m₁, m₂, m₃] : Fin 3 → ℕ) 1 = m₂ ∧ (![m₁, m₂, m₃] : Fin 3 → ℕ) 2 = m₃ :=
  ⟨rfl, rfl, rfl⟩

/-- Trivariate Stein mixed recurrence along coordinate `0`. -/
theorem symMixedMoment_tri_stein0 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 1, m₂, m₃] =
      (m₁ : R) * (if m₁ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ - 1, m₂, m₃]) +
        c₁₂ * (m₂ : R) * (if m₂ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂ - 1, m₃]) +
        c₁₃ * (m₃ : R) * (if m₃ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃ - 1]) := by
  have h := symMixedMoment_mixed_recurrence (triMatrix_isSymm c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] 0
  rw [Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2⟩ := cons3_val m₁ m₂ m₃
  rw [h0, h1, h2, update_cons3_0, update_cons3_0, update_cons3_1, update_cons3_2,
    triMatrix_apply_diag, triMatrix_01, triMatrix_02, one_mul] at h
  exact h

/-- Trivariate Stein mixed recurrence along coordinate `1`. -/
theorem symMixedMoment_tri_stein1 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂ + 1, m₃] =
      c₁₂ * (m₁ : R) * (if m₁ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ - 1, m₂, m₃]) +
        (m₂ : R) * (if m₂ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂ - 1, m₃]) +
        c₂₃ * (m₃ : R) * (if m₃ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃ - 1]) := by
  have h := symMixedMoment_mixed_recurrence (triMatrix_isSymm c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] 1
  rw [Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2⟩ := cons3_val m₁ m₂ m₃
  rw [h0, h1, h2, update_cons3_1, update_cons3_0, update_cons3_1, update_cons3_2,
    triMatrix_10, triMatrix_apply_diag, triMatrix_12, one_mul] at h
  exact h

/-- Trivariate Stein mixed recurrence along coordinate `2`. -/
theorem symMixedMoment_tri_stein2 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃ + 1] =
      c₁₃ * (m₁ : R) * (if m₁ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ - 1, m₂, m₃]) +
        c₂₃ * (m₂ : R) * (if m₂ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂ - 1, m₃]) +
        (m₃ : R) * (if m₃ = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃ - 1]) := by
  have h := symMixedMoment_mixed_recurrence (triMatrix_isSymm c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] 2
  rw [Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2⟩ := cons3_val m₁ m₂ m₃
  rw [h0, h1, h2, update_cons3_2, update_cons3_0, update_cons3_1, update_cons3_2,
    triMatrix_20, triMatrix_21, triMatrix_apply_diag, one_mul] at h
  exact h

private lemma cons2_val (a b : ℕ) :
    (![a, b] : Fin 2 → ℕ) 0 = a ∧ (![a, b] : Fin 2 → ℕ) 1 = b := ⟨rfl, rfl⟩

private lemma update_cons2_0 (a b k : ℕ) :
    Function.update (![a, b] : Fin 2 → ℕ) 0 k = ![k, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_cons2_1 (a b k : ℕ) :
    Function.update (![a, b] : Fin 2 → ℕ) 1 k = ![a, k] := by
  ext i; fin_cases i <;> rfl

private lemma symMixedMoment_bivar_stein0' {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    symMixedMoment (bivarMatrix c) ![a + 1, b] =
      (a : R) * (if a = 0 then 0 else symMixedMoment (bivarMatrix c) ![a - 1, b]) +
        c * (b : R) * (if b = 0 then 0 else symMixedMoment (bivarMatrix c) ![a, b - 1]) := by
  have h := symMixedMoment_mixed_recurrence (bivarMatrix_isSymm c) ![a, b] 0
  rw [Fin.sum_univ_two] at h
  obtain ⟨h0, h1⟩ := cons2_val a b
  rw [h0, h1, update_cons2_0, update_cons2_0, update_cons2_1] at h
  simpa only [bivarMatrix_apply, ↓reduceIte, one_mul, show (0 : Fin 2) ≠ 1 by decide] using h

private lemma symMixedMoment_bivar_stein1' {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    symMixedMoment (bivarMatrix c) ![a, b + 1] =
      c * (a : R) * (if a = 0 then 0 else symMixedMoment (bivarMatrix c) ![a - 1, b]) +
        (b : R) * (if b = 0 then 0 else symMixedMoment (bivarMatrix c) ![a, b - 1]) := by
  have h := symMixedMoment_mixed_recurrence (bivarMatrix_isSymm c) ![a, b] 1
  rw [Fin.sum_univ_two] at h
  obtain ⟨h0, h1⟩ := cons2_val a b
  rw [h0, h1, update_cons2_1, update_cons2_0, update_cons2_1] at h
  simpa only [bivarMatrix_apply, ↓reduceIte, one_mul, show (1 : Fin 2) ≠ 0 by decide] using h

/-- Base slice `m₁ = 0`: `M(0, m₂, m₃) = symMixedMoment (bivarMatrix c₂₃) ![m₂, m₃]`. -/
theorem symMixedMoment_triMatrix_zero_left {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂, m₃] =
      symMixedMoment (bivarMatrix c₂₃) ![m₂, m₃] := by
  induction hn : m₂ + m₃ using Nat.strong_induction_on generalizing m₂ m₃ with
  | ind s ih =>
    rcases m₂ with _ | m₂'
    · rcases m₃ with _ | m₃'
      · have h03 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
        have h02 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
        rw [h03, h02, symMixedMoment_zero, symMixedMoment_zero]
      · have hs2 := symMixedMoment_tri_stein2 c₁₂ c₁₃ c₂₃ 0 0 m₃'
        have hb := symMixedMoment_bivar_stein1' c₂₃ 0 m₃'
        rw [hs2, hb]
        simp only [Nat.cast_zero, mul_zero, ↓reduceIte, zero_add]
        rcases m₃' with _ | k
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
            ih k (by omega) 0 k (Nat.zero_add k)]
    · have hs1 := symMixedMoment_tri_stein1 c₁₂ c₁₃ c₂₃ 0 m₂' m₃
      have hb := symMixedMoment_bivar_stein0' c₂₃ m₂' m₃
      rw [hs1, hb]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
      have ht1 : (m₂' : R) * (if m₂' = 0 then 0 else
            symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂' - 1, m₃]) =
          (m₂' : R) * (if m₂' = 0 then 0 else
            symMixedMoment (bivarMatrix c₂₃) ![m₂' - 1, m₃]) := by
        rcases m₂' with _ | k
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
            ih (k + m₃) (by omega) k m₃ rfl]
      have ht2 : c₂₃ * (m₃ : R) * (if m₃ = 0 then 0 else
            symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂', m₃ - 1]) =
          c₂₃ * (m₃ : R) * (if m₃ = 0 then 0 else
            symMixedMoment (bivarMatrix c₂₃) ![m₂', m₃ - 1]) := by
        rcases m₃ with _ | k
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
            ih (m₂' + k) (by omega) m₂' k rfl]
      rw [ht1, ht2]

/-- Decoupled first coordinate (`c₁₂ = 0`, `c₁₃ = 0`):
`M(m₁, m₂, m₃) = symMixedMoment (bivarMatrix 0) ![m₁, 0] *`
`symMixedMoment (bivarMatrix c₂₃) ![m₂, m₃]`. -/
theorem symMixedMoment_triMatrix_decoupled_first {R : Type*} [CommRing R] (c₂₃ : R)
    (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix (0 : R) 0 c₂₃) ![m₁, m₂, m₃] =
      symMixedMoment (bivarMatrix (0 : R)) ![m₁, 0] *
        symMixedMoment (bivarMatrix c₂₃) ![m₂, m₃] := by
  induction m₁ using Nat.strong_induction_on with
  | ind m₁ ih =>
    rcases m₁ with _ | k
    · have h0 : symMixedMoment (bivarMatrix (0 : R)) ![0, 0] = 1 := by
        rw [show (![0, 0] : Fin 2 → ℕ) = 0 from by ext i; fin_cases i <;> rfl,
          symMixedMoment_zero]
      rw [h0, one_mul, symMixedMoment_triMatrix_zero_left]
    · have hs := symMixedMoment_tri_stein0 (0 : R) 0 c₂₃ k m₂ m₃
      have hb := symMixedMoment_bivar_stein0' (0 : R) k 0
      rw [hs, hb]
      simp only [zero_mul, Nat.cast_zero, mul_zero, add_zero]
      rcases k with _ | k'
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k' h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k' h).elim), Nat.add_one_sub_one,
          ih k' (by omega)]
        ring

private lemma symMixedMoment_bivar_swap_zero_one {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    symMixedMoment (bivarMatrix c) ![0, n] = symMixedMoment (bivarMatrix c) ![n, 0] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · rfl
    · have h1 := symMixedMoment_bivar_stein1' c 0 k
      have h0 := symMixedMoment_bivar_stein0' c k 0
      rw [h1, h0]
      simp only [Nat.cast_zero, mul_zero, ↓reduceIte, zero_add, add_zero]
      rcases k with _ | k'
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k' h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k' h).elim), Nat.add_one_sub_one,
          ih k' (by omega)]

private lemma symMixedMoment_bivar_zero_right_indep {R : Type*} [CommRing R] (c₁ c₂ : R) (n : ℕ) :
    symMixedMoment (bivarMatrix c₁) ![n, 0] = symMixedMoment (bivarMatrix c₂) ![n, 0] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rfl
    · have hb1 := symMixedMoment_bivar_stein0' c₁ m 0
      have hb2 := symMixedMoment_bivar_stein0' c₂ m 0
      rw [hb1, hb2]
      simp only [Nat.cast_zero, mul_zero, ↓reduceIte, add_zero]
      rcases m with _ | k
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
          ih k (by omega)]

/-- Rank-1 / collinear `2 ↔ 3` boundary (`c₂₃ = s`, `s² = 1`, `c₁₃ = s * c₁₂`):
`M(m₁, m₂, m₃) = s^{m₃} * symMixedMoment (bivarMatrix c₁₂) ![m₁, m₂ + m₃]`. -/
theorem symMixedMoment_triMatrix_collinear23 {R : Type*} [CommRing R] (c₁₂ s : R)
    (hs2 : s ^ 2 = 1) (m₁ m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂, m₃] =
      s ^ m₃ * symMixedMoment (bivarMatrix c₁₂) ![m₁, m₂ + m₃] := by
  induction m₃ generalizing m₁ m₂ with
  | zero =>
    rw [pow_zero, one_mul, add_zero]
    induction htot : m₁ + m₂ using Nat.strong_induction_on generalizing m₁ m₂ with
    | ind t ih =>
      rcases m₁ with _ | m₁'
      · rw [symMixedMoment_triMatrix_zero_left, symMixedMoment_bivar_swap_zero_one]
        exact symMixedMoment_bivar_zero_right_indep s c₁₂ m₂
      · have hs0 := symMixedMoment_tri_stein0 c₁₂ (s * c₁₂) s m₁' m₂ 0
        have hb0 := symMixedMoment_bivar_stein0' c₁₂ m₁' m₂
        rw [hs0, hb0]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have ht1 : (m₁' : R) * (if m₁' = 0 then 0 else
              symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁' - 1, m₂, 0]) =
            (m₁' : R) * (if m₁' = 0 then 0 else
              symMixedMoment (bivarMatrix c₁₂) ![m₁' - 1, m₂]) := by
          rcases m₁' with _ | k
          · simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
              ih (k + m₂) (by omega) k m₂ rfl]
        have ht2 : c₁₂ * (m₂ : R) * (if m₂ = 0 then 0 else
              symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁', m₂ - 1, 0]) =
            c₁₂ * (m₂ : R) * (if m₂ = 0 then 0 else
              symMixedMoment (bivarMatrix c₁₂) ![m₁', m₂ - 1]) := by
          rcases m₂ with _ | k
          · simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one,
              ih (m₁' + k) (by omega) m₁' k rfl]
        rw [ht1, ht2]
  | succ m₃' ih =>
    have hs1 := symMixedMoment_tri_stein1 c₁₂ (s * c₁₂) s m₁ m₂ m₃'
    have hs2_eq := symMixedMoment_tri_stein2 c₁₂ (s * c₁₂) s m₁ m₂ m₃'
    have hshift :
        symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂, m₃' + 1] =
          s * symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂ + 1, m₃'] := by
      have hs1' := congrArg (s * ·) hs1
      have hmul : s * symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂ + 1, m₃'] =
          symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂, m₃' + 1] := by
        rw [hs1', hs2_eq]
        linear_combination
          (m₃' : R) * (if m₃' = 0 then 0 else
            symMixedMoment (triMatrix c₁₂ (s * c₁₂) s) ![m₁, m₂, m₃' - 1]) * hs2
      exact hmul.symm
    rw [hshift, ih m₁ (m₂ + 1), pow_succ', show m₂ + (m₃' + 1) = (m₂ + 1) + m₃' by omega]
    ring

/-- Conditional independence (`c₁₃ = c₁₂ * c₂₃`) elimination identity:
`M(n + 1, m₂, m₃) - c₁₂ M(n, m₂ + 1, m₃) = (1 - c₁₂²) n M(n - 1, m₂, m₃)`. -/
theorem symMixedMoment_triMatrix_condIndep_elim {R : Type*} [CommRing R] (c₁₂ c₂₃ : R)
    (n m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ (c₁₂ * c₂₃) c₂₃) ![n + 1, m₂, m₃] -
        c₁₂ * symMixedMoment (triMatrix c₁₂ (c₁₂ * c₂₃) c₂₃) ![n, m₂ + 1, m₃] =
      (1 - c₁₂ ^ 2) * (n : R) * (if n = 0 then 0 else
        symMixedMoment (triMatrix c₁₂ (c₁₂ * c₂₃) c₂₃) ![n - 1, m₂, m₃]) := by
  rw [symMixedMoment_tri_stein0, symMixedMoment_tri_stein1]
  ring

end Papers.arxiv_2202_09900

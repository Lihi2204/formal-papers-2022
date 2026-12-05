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

public import Papers.arxiv_2202_09900.TrivariateMatrix

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Trivariate Explicit Pure Recurrence via Adjugate Elimination (`arXiv:2202.09900`)

Constructs the explicit polynomial-coefficient pure order-8 recurrence (step-2 order 4) in the
trivariate case `k = 3` over any commutative ring `R` using adjugate elimination on Stein's
mixed equations and `4 × 4` cofactor determinants, and establishes nontriviality and symmetric
sixth-order reductions used by the linear-time, constant-space trivariate algorithm `mom3`.

## Main declarations

- `Papers.arxiv_2202_09900.triPoly`: explicit polynomial recurrence coefficients via `4 × 4`
  cofactor determinants of the `(E1, V)` elimination system.
- `Papers.arxiv_2202_09900.trivariate_pure_recurrence`: universal pure order-8 recurrence
  `∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ *`
  `symMixedMoment (triMatrix ...) ![m₁ + 2*s, m₂, m₃] = 0` valid over any commutative ring `R`.
- `Papers.arxiv_2202_09900.trivariate_pure_recurrence_mixedMoment`: analytic counterpart for any
  positive-semidefinite `triMatrix c₁₂ c₁₃ c₂₃`.
- `Papers.arxiv_2202_09900.trivariate_pure_recurrence_nontrivial`: `triPoly 4` is universally
  nonzero in `MvPolynomial (Fin 3) ℚ` for all `(m₁, m₂, m₃)`.
- `Papers.arxiv_2202_09900.trivariate_pure_recurrence_paper_example_nonzero`: `triPoly 4 < 0`
  (hence nonzero) for `(c₁₂, c₁₃, c₂₃) = (1/2, 1/3, 1/4)`, `(m₂, m₃) = (560, 750)`, all `m₁ : ℕ`.
- `Papers.arxiv_2202_09900.trivariate_sym_pure_recurrence`: sixth-order constant-leading
  recurrence along `m₁` when `c₁₂ = c₁₃` and `m₂ = m₃`.

## Source correspondence

- `main.tex`: lines 130–166 (explicit trivariate pure recurrence
  and benchmark `(c₁₂, c₁₃, c₂₃) = (1/2, 1/3, 1/4)` at `(570, 560, 750)`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

/-! ### 1. Adjugate-Stein Relations and the Explicit 5×4 Cofactor Pure Recurrence `triPoly` -/

private def adj11 {R : Type*} [CommRing R] (c₂₃ : R) : R := 1 - c₂₃ ^ 2
private def adj12 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) : R := c₁₃ * c₂₃ - c₁₂
private def adj13 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) : R := c₁₂ * c₂₃ - c₁₃
private def adj22 {R : Type*} [CommRing R] (c₁₃ : R) : R := 1 - c₁₃ ^ 2
private def adj23 {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) : R := c₁₂ * c₁₃ - c₂₃
private def adj33 {R : Type*} [CommRing R] (c₁₂ : R) : R := 1 - c₁₂ ^ 2

private lemma tri_e0_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) :
    adj11 c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂, m₃] +
      adj12 c₁₂ c₁₃ c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂ + 1, m₃] +
      adj13 c₁₂ c₁₃ c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃ + 1] =
      triDet c₁₂ c₁₃ c₂₃ * (n : R) *
        (if n = 0 then 0 else symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂, m₃]) := by
  rw [symMixedMoment_tri_stein0, symMixedMoment_tri_stein1, symMixedMoment_tri_stein2]
  simp only [adj11, adj12, adj13, triDet_def]
  ring

private lemma tri_y_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) :
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂ + 1, m₃] -
      c₁₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂ + 1, m₃ + 1] =
      adj22 c₁₃ * (n : R) * (if n = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂ + 1, m₃]) -
        adj12 c₁₂ c₁₃ c₂₃ * ((m₂ + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃] := by
  have hs0 := symMixedMoment_tri_stein0 c₁₂ c₁₃ c₂₃ n (m₂ + 1) m₃
  have hs2 := symMixedMoment_tri_stein2 c₁₂ c₁₃ c₂₃ n (m₂ + 1) m₃
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m₂ h).elim), Nat.add_one_sub_one] at hs0 hs2
  rw [hs0, hs2]
  simp only [adj22, adj12]
  push_cast
  ring

private lemma tri_x_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) :
    c₁₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂ + 2, m₃] -
      c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂ + 1, m₃] =
      adj23 c₁₂ c₁₃ c₂₃ * (n : R) * (if n = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂ + 1, m₃]) -
        adj13 c₁₂ c₁₃ c₂₃ * ((m₂ + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃] := by
  have hs0 := symMixedMoment_tri_stein0 c₁₂ c₁₃ c₂₃ n (m₂ + 1) m₃
  have hs1 := symMixedMoment_tri_stein1 c₁₂ c₁₃ c₂₃ n (m₂ + 1) m₃
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m₂ h).elim), Nat.add_one_sub_one] at hs0 hs1
  rw [hs0, hs1]
  simp only [adj23, adj13]
  push_cast
  ring

private lemma tri_e1_raw_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) :
    c₁₂ * (symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂ + 1, m₃] -
        adj22 c₁₃ * (n : R) * (if n = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂ + 1, m₃]) +
        adj12 c₁₂ c₁₃ c₂₃ * ((m₂ + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃]) =
      c₁₃ * (symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂, m₃ + 1] -
        adj33 c₁₂ * (n : R) * (if n = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂, m₃ + 1]) +
        adj13 c₁₂ c₁₃ c₂₃ * ((m₃ + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃]) := by
  have hy1 := tri_y_identity c₁₂ c₁₃ c₂₃ n m₂ m₃
  have hs0 := symMixedMoment_tri_stein0 c₁₂ c₁₃ c₂₃ n m₂ (m₃ + 1)
  have hs1 := symMixedMoment_tri_stein1 c₁₂ c₁₃ c₂₃ n m₂ (m₃ + 1)
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m₃ h).elim), Nat.add_one_sub_one] at hs0 hs1
  have hy2 : symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂, m₃ + 1] -
      c₁₂ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂ + 1, m₃ + 1] =
      adj33 c₁₂ * (n : R) * (if n = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂, m₃ + 1]) -
        adj13 c₁₂ c₁₃ c₂₃ * ((m₃ + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃] := by
    rw [hs0, hs1]
    simp only [adj33, adj13]
    push_cast
    ring
  linear_combination c₁₂ * hy1 - c₁₃ * hy2

/-- First elimination row coefficients acting on `[x(n - 1), x(n + 1)]`. -/
def e1RowA {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n : ℕ) : R × R :=
  let a13 := c₁₂ * c₂₃ - c₁₃
  let a12 := c₁₃ * c₂₃ - c₁₂
  let a22 := 1 - c₁₃ ^ 2
  let a33 := 1 - c₁₂ ^ 2
  (-(c₁₂ * a13 * a22 + c₁₃ * a12 * a33) * (n : R), c₁₂ * a13 + c₁₃ * a12)

/-- First elimination row coefficients acting on `[M(n - 2), M(n), M(n + 2)]`. -/
def e1RowB {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) : R × R × R :=
  let a11 := 1 - c₂₃ ^ 2
  let a12 := c₁₃ * c₂₃ - c₁₂
  let a13 := c₁₂ * c₂₃ - c₁₃
  let a33 := 1 - c₁₂ ^ 2
  let d := triDet c₁₂ c₁₃ c₂₃
  (c₁₃ * a33 * d * (n : R) * ((n - 1 : ℕ) : R),
    c₁₂ * a13 * a12 * ((m₂ + 1 : ℕ) : R) -
      c₁₃ * a13 ^ 2 * ((m₃ + 1 : ℕ) : R) -
      c₁₃ * ((n + 1 : ℕ) : R) * d -
      c₁₃ * a11 * a33 * (n : R),
    c₁₃ * a11)

/-- Second elimination row coefficients acting on `[x(n - 2), x(n), x(n + 2)]`. -/
def vRowA {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ) : R × R × R :=
  let a12 := c₁₃ * c₂₃ - c₁₂
  let a13 := c₁₂ * c₂₃ - c₁₃
  let a22 := 1 - c₁₃ ^ 2
  let a23 := c₁₂ * c₁₃ - c₂₃
  let a33 := 1 - c₁₂ ^ 2
  (-(c₁₂ * a22 * a23 + c₁₃ * a33 * a22) * (n : R) * ((n - 1 : ℕ) : R),
    c₁₂ * (a23 * ((n + 1 : ℕ) : R) - a22 * (n : R) * c₂₃ +
        c₁₃ * a12 * ((m₂ + 2 : ℕ) : R)) -
      c₁₃ * (-a22 * ((n + 1 : ℕ) : R) - a33 * (n : R) +
        c₁₃ * a13 * ((m₃ + 1 : ℕ) : R)),
    a13)

/-- Second elimination row coefficients acting on `[M(n - 1), M(n + 1)]`. -/
def vRowB {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ : ℕ) : R × R :=
  let a12 := c₁₃ * c₂₃ - c₁₂
  let a13 := c₁₂ * c₂₃ - c₁₃
  let a22 := 1 - c₁₃ ^ 2
  let a33 := 1 - c₁₂ ^ 2
  ((c₁₂ * a13 * a22 + c₁₃ * a12 * a33) * (n : R) * ((m₂ + 1 : ℕ) : R),
    -(c₁₂ * a13 + c₁₃ * a12) * ((m₂ + 1 : ℕ) : R))

private lemma e1Row_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ)
    (hn : 1 ≤ n) :
    let (axm, axp) := e1RowA c₁₂ c₁₃ c₂₃ n
    let (bm2, b0, bp2) := e1RowB c₁₂ c₁₃ c₂₃ n m₂ m₃
    axm * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂ + 1, m₃] +
      axp * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂ + 1, m₃] +
      bm2 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 2, m₂, m₃] +
      b0 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃] +
      bp2 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 2, m₂, m₃] = 0 := by
  have he1 := tri_e1_raw_identity c₁₂ c₁₃ c₂₃ n m₂ m₃
  have he0_p := tri_e0_identity c₁₂ c₁₃ c₂₃ (n + 1) m₂ m₃
  have he0_m := tri_e0_identity c₁₂ c₁₃ c₂₃ (n - 1) m₂ m₃
  have hn_ne : n ≠ 0 := by omega
  have hnp_ne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [ite_eq_right_iff.mpr (fun h ↦ (hn_ne h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hn_ne h).elim)] at he1
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnp_ne h).elim), Nat.add_one_sub_one,
    show n + 1 + 1 = n + 2 by rfl] at he0_p
  have he0_m' :
      adj11 c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂, m₃] +
        adj12 c₁₂ c₁₃ c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂ + 1, m₃] +
        adj13 c₁₂ c₁₃ c₂₃ * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂, m₃ + 1] =
      triDet c₁₂ c₁₃ c₂₃ * ((n - 1 : ℕ) : R) *
        (if n - 1 = 0 then 0 else symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 2, m₂, m₃]) := by
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at he0_m
    exact he0_m
  have hm_cast : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hzero_case : ((n - 1 : ℕ) : R) * (if n - 1 = 0 then 0 else
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 2, m₂, m₃]) =
      ((n : R) - 1) * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 2, m₂, m₃] := by
    by_cases h1 : n - 1 = 0
    · have : (n : R) - 1 = 0 := by rw [← hm_cast, h1, Nat.cast_zero]
      simp [h1, this]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), hm_cast]
  rw [mul_assoc, hzero_case] at he0_m'
  simp only [e1RowA, e1RowB, adj11, adj12, adj13, adj22, adj33] at he1 he0_p he0_m' ⊢
  rw [hm_cast]
  push_cast at he1 he0_p he0_m' ⊢
  linear_combination (c₁₂ * c₂₃ - c₁₃) * he1 + c₁₃ * he0_p -
    c₁₃ * (1 - c₁₂ ^ 2) * (n : R) * he0_m'

private lemma vRow_identity {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (n m₂ m₃ : ℕ)
    (hn : 2 ≤ n) :
    let (axm2, ax0, axp2) := vRowA c₁₂ c₁₃ c₂₃ n m₂ m₃
    let (bm1, bp1) := vRowB c₁₂ c₁₃ c₂₃ n m₂
    axm2 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 2, m₂ + 1, m₃] +
      ax0 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n, m₂ + 1, m₃] +
      axp2 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 2, m₂ + 1, m₃] +
      bm1 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n - 1, m₂, m₃] +
      bp1 * symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![n + 1, m₂, m₃] = 0 := by
  have he1 := tri_e1_raw_identity c₁₂ c₁₃ c₂₃ n (m₂ + 1) m₃
  have hxp := tri_x_identity c₁₂ c₁₃ c₂₃ (n + 1) m₂ m₃
  have hxm := tri_x_identity c₁₂ c₁₃ c₂₃ (n - 1) m₂ m₃
  have hyp := tri_y_identity c₁₂ c₁₃ c₂₃ (n + 1) m₂ m₃
  have hym := tri_y_identity c₁₂ c₁₃ c₂₃ (n - 1) m₂ m₃
  have hn_ne : n ≠ 0 := by omega
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hnp_ne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [ite_eq_right_iff.mpr (fun h ↦ (hn_ne h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hn_ne h).elim), show m₂ + 1 + 1 = m₂ + 2 by rfl] at he1
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnp_ne h).elim), Nat.add_one_sub_one,
    show n + 1 + 1 = n + 2 by rfl] at hxp hyp
  rw [ite_eq_right_iff.mpr (fun h ↦ (hn1_ne h).elim),
    show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hxm hym
  have hm_cast : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm_cast] at hxm hym
  simp only [vRowA, vRowB, adj12, adj13, adj22, adj23, adj33] at he1 hxp hxm hyp hym ⊢
  rw [hm_cast]
  push_cast at he1 hxp hxm hyp hym ⊢
  linear_combination c₁₃ * he1 - c₁₂ * hxp + c₁₂ * (1 - c₁₃ ^ 2) * (n : R) * hxm -
    c₁₃ * hyp + c₁₃ * (1 - c₁₂ ^ 2) * (n : R) * hym

/-- `4 × 4` minor of matrix `A : Fin 5 → Fin 4 → R` obtained by deleting row `i : Fin 5`. -/
def minor4 {R : Type*} [CommRing R] (A : Fin 5 → Fin 4 → R) (i : Fin 5) : R :=
  (Matrix.of fun r c : Fin 4 ↦ A (i.succAbove r) c).det

/-- Explicit `5 × 4` unknown-eliminating linear system `A_rows` acting on
`[x(m₁+1), x(m₁+3), x(m₁+5), x(m₁+7)]`. -/
def triElimMatrixA {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    Fin 5 → Fin 4 → R :=
  let e0 := e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)
  let v1 := vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃
  let e2 := e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)
  let v3 := vRowA c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂ m₃
  let e4 := e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 6)
  fun r c ↦ match r, c with
  | 0, 0 => e0.1 | 0, 1 => e0.2 | 0, _ => 0
  | 1, 0 => v1.1 | 1, 1 => v1.2.1 | 1, 2 => v1.2.2 | 1, 3 => 0
  | 2, 1 => e2.1 | 2, 2 => e2.2 | 2, _ => 0
  | 3, 1 => v3.1 | 3, 2 => v3.2.1 | 3, 3 => v3.2.2 | 3, 0 => 0
  | 4, 2 => e4.1 | 4, 3 => e4.2 | 4, _ => 0

/-- Explicit `5 × 5` target-moment coefficient matrix `B_rows` acting on
`[M(m₁), M(m₁+2), M(m₁+4), M(m₁+6), M(m₁+8)]`. -/
def triElimMatrixB {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    Fin 5 → Fin 5 → R :=
  let e0 := e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 2) m₂ m₃
  let v1 := vRowB c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂
  let e2 := e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 4) m₂ m₃
  let v3 := vRowB c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂
  let e4 := e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 6) m₂ m₃
  fun r s ↦ match r, s with
  | 0, 0 => e0.1 | 0, 1 => e0.2.1 | 0, 2 => e0.2.2 | 0, _ => 0
  | 1, 1 => v1.1 | 1, 2 => v1.2 | 1, _ => 0
  | 2, 1 => e2.1 | 2, 2 => e2.2.1 | 2, 3 => e2.2.2 | 2, _ => 0
  | 3, 2 => v3.1 | 3, 3 => v3.2 | 3, _ => 0
  | 4, 2 => e4.1 | 4, 3 => e4.2.1 | 4, 4 => e4.2.2 | 4, _ => 0

/-- Cofactor-combined polynomial coefficients `triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃` (`s : Fin 5`)
of the explicit order-8 trivariate pure recurrence. -/
def triPoly {R : Type*} [CommRing R] (s : Fin 5) (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) : R :=
  let A := triElimMatrixA c₁₂ c₁₃ c₂₃ m₁ m₂ m₃
  let B := triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃
  ∑ i : Fin 5, (if Even (i : ℕ) then (1 : R) else -1) * minor4 A i * B i s

/-- Cofactor cancellation identity: `∑ i : Fin 5, (-1)^i * minor4 A i * A i c = 0`. -/
private lemma sum_signed_minor4_mul_eq_zero {R : Type*} [CommRing R]
    (A : Fin 5 → Fin 4 → R) (c : Fin 4) :
    (∑ i : Fin 5, (if Even (i : ℕ) then (1 : R) else -1) * minor4 A i * A i c) = 0 := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of fun r j ↦ if j = 0 then A r c else A r ⟨j.1 - 1, by omega⟩
  have hdet0 : M.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 0) (j := ⟨c.1 + 1, by omega⟩) (by simp) fun r ↦ ?_
    simp [M]
  rw [Matrix.det_succ_column_zero] at hdet0
  have heq : (∑ i : Fin 5, (-1 : R) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det) =
      ∑ i : Fin 5, (if Even (i : ℕ) then (1 : R) else -1) * minor4 A i * A i c := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsign : (-1 : R) ^ (i : ℕ) = if Even (i : ℕ) then 1 else -1 := by
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he]
      · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
    have hM0 : M i 0 = A i c := by simp [M]
    have hsub : (M.submatrix i.succAbove Fin.succ).det = minor4 A i := by
      dsimp [minor4]
      congr 1
    rw [hsign, hM0, hsub]
    ring
  rw [← heq]
  exact hdet0

theorem map_triPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Fin 5) (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    f (triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃) =
      triPoly s (f c₁₂) (f c₁₃) (f c₂₃) m₁ m₂ m₃ := by
  have heA (n : ℕ) : f (e1RowA c₁₂ c₁₃ c₂₃ n).1 = (e1RowA (f c₁₂) (f c₁₃) (f c₂₃) n).1 ∧
      f (e1RowA c₁₂ c₁₃ c₂₃ n).2 = (e1RowA (f c₁₂) (f c₁₃) (f c₂₃) n).2 := by
    simp [e1RowA]
  have heB (n : ℕ) : f (e1RowB c₁₂ c₁₃ c₂₃ n m₂ m₃).1 =
        (e1RowB (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).1 ∧
      f (e1RowB c₁₂ c₁₃ c₂₃ n m₂ m₃).2.1 = (e1RowB (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).2.1 ∧
      f (e1RowB c₁₂ c₁₃ c₂₃ n m₂ m₃).2.2 = (e1RowB (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).2.2 := by
    simp [e1RowB, triDet_def, map_ofNat]
  have hvA (n : ℕ) : f (vRowA c₁₂ c₁₃ c₂₃ n m₂ m₃).1 =
        (vRowA (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).1 ∧
      f (vRowA c₁₂ c₁₃ c₂₃ n m₂ m₃).2.1 = (vRowA (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).2.1 ∧
      f (vRowA c₁₂ c₁₃ c₂₃ n m₂ m₃).2.2 = (vRowA (f c₁₂) (f c₁₃) (f c₂₃) n m₂ m₃).2.2 := by
    simp [vRowA, map_ofNat]
  have hvB (n : ℕ) : f (vRowB c₁₂ c₁₃ c₂₃ n m₂).1 = (vRowB (f c₁₂) (f c₁₃) (f c₂₃) n m₂).1 ∧
      f (vRowB c₁₂ c₁₃ c₂₃ n m₂).2 = (vRowB (f c₁₂) (f c₁₃) (f c₂₃) n m₂).2 := by
    simp [vRowB]
  have hA (r : Fin 5) (c : Fin 4) :
      f (triElimMatrixA c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ r c) =
        triElimMatrixA (f c₁₂) (f c₁₃) (f c₂₃) m₁ m₂ m₃ r c := by
    fin_cases r <;> fin_cases c
    · exact (heA (m₁ + 2)).1
    · exact (heA (m₁ + 2)).2
    · exact map_zero f
    · exact map_zero f
    · exact (hvA (m₁ + 3)).1
    · exact (hvA (m₁ + 3)).2.1
    · exact (hvA (m₁ + 3)).2.2
    · exact map_zero f
    · exact map_zero f
    · exact (heA (m₁ + 4)).1
    · exact (heA (m₁ + 4)).2
    · exact map_zero f
    · exact map_zero f
    · exact (hvA (m₁ + 5)).1
    · exact (hvA (m₁ + 5)).2.1
    · exact (hvA (m₁ + 5)).2.2
    · exact map_zero f
    · exact map_zero f
    · exact (heA (m₁ + 6)).1
    · exact (heA (m₁ + 6)).2
  have hB (r : Fin 5) (c : Fin 5) :
      f (triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ r c) =
        triElimMatrixB (f c₁₂) (f c₁₃) (f c₂₃) m₁ m₂ m₃ r c := by
    fin_cases r <;> fin_cases c
    · exact (heB (m₁ + 2)).1
    · exact (heB (m₁ + 2)).2.1
    · exact (heB (m₁ + 2)).2.2
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact (hvB (m₁ + 3)).1
    · exact (hvB (m₁ + 3)).2
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact (heB (m₁ + 4)).1
    · exact (heB (m₁ + 4)).2.1
    · exact (heB (m₁ + 4)).2.2
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact (hvB (m₁ + 5)).1
    · exact (hvB (m₁ + 5)).2
    · exact map_zero f
    · exact map_zero f
    · exact map_zero f
    · exact (heB (m₁ + 6)).1
    · exact (heB (m₁ + 6)).2.1
    · exact (heB (m₁ + 6)).2.2
  have hmin (i : Fin 5) :
      f (minor4 (triElimMatrixA c₁₂ c₁₃ c₂₃ m₁ m₂ m₃) i) =
        minor4 (triElimMatrixA (f c₁₂) (f c₁₃) (f c₂₃) m₁ m₂ m₃) i := by
    dsimp [minor4]
    rw [RingHom.map_det]
    congr 1
    ext r c
    exact hA (i.succAbove r) c
  simp only [triPoly, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsgn : f (if Even (i : ℕ) then (1 : R) else -1) = if Even (i : ℕ) then 1 else -1 := by
    split_ifs <;> simp
  rw [hsgn, hmin i, hB i s]

/-- **Explicit Trivariate Pure Recurrence (Symbolic / General Ring Case)**:
for any commutative ring `R`, correlation parameters `c₁₂, c₁₃, c₂₃ : R`, and all `m₁, m₂, m₃ : ℕ`,
`∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ *`
`symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2 * s.1, m₂, m₃] = 0`. -/
theorem trivariate_pure_recurrence {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R)
    (m₁ m₂ m₃ : ℕ) :
    (∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ *
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2 * s.1, m₂, m₃]) = 0 := by
  let A := triElimMatrixA c₁₂ c₁₃ c₂₃ m₁ m₂ m₃
  let B := triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃
  let xVec : Fin 4 → R := fun c ↦
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2 * c.1 + 1, m₂ + 1, m₃]
  let mVec : Fin 5 → R := fun s ↦
    symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2 * s.1, m₂, m₃]
  have hx0 : xVec 0 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 1, m₂ + 1, m₃] := rfl
  have hx1 : xVec 1 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 3, m₂ + 1, m₃] := rfl
  have hx2 : xVec 2 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 5, m₂ + 1, m₃] := rfl
  have hx3 : xVec 3 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 7, m₂ + 1, m₃] := rfl
  have hm0 : mVec 0 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := rfl
  have hm1 : mVec 1 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2, m₂, m₃] := rfl
  have hm2 : mVec 2 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 4, m₂, m₃] := rfl
  have hm3 : mVec 3 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 6, m₂, m₃] := rfl
  have hm4 : mVec 4 = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 8, m₂, m₃] := rfl
  have hrow0 : (∑ c : Fin 4, A 0 c * xVec c) + (∑ s : Fin 5, B 0 s * mVec s) = 0 := by
    have h0 := e1Row_identity c₁₂ c₁₃ c₂₃ (m₁ + 2) m₂ m₃ (by omega)
    dsimp only at h0
    have ha0 : A 0 0 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).1 := rfl
    have ha1 : A 0 1 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).2 := rfl
    have ha2 : A 0 2 = 0 := rfl
    have ha3 : A 0 3 = 0 := rfl
    have hb0 : B 0 0 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 2) m₂ m₃).1 := rfl
    have hb1 : B 0 1 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 2) m₂ m₃).2.1 := rfl
    have hb2 : B 0 2 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 2) m₂ m₃).2.2 := rfl
    have hb3 : B 0 3 = 0 := rfl
    have hb4 : B 0 4 = 0 := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_five, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hb4,
      hx0, hx1, hm0, hm1, hm2]
    simp only [zero_mul, add_zero]
    rw [show m₁ + 2 - 1 = m₁ + 1 by rfl, show m₁ + 2 + 1 = m₁ + 3 by rfl,
      show m₁ + 2 - 2 = m₁ by rfl, show m₁ + 2 + 2 = m₁ + 4 by rfl] at h0
    linear_combination h0
  have hrow1 : (∑ c : Fin 4, A 1 c * xVec c) + (∑ s : Fin 5, B 1 s * mVec s) = 0 := by
    have h1 := vRow_identity c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃ (by omega)
    dsimp only at h1
    have ha0 : A 1 0 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).1 := rfl
    have ha1 : A 1 1 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.1 := rfl
    have ha2 : A 1 2 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.2 := rfl
    have ha3 : A 1 3 = 0 := rfl
    have hb0 : B 1 0 = 0 := rfl
    have hb1 : B 1 1 = (vRowB c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂).1 := rfl
    have hb2 : B 1 2 = (vRowB c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂).2 := rfl
    have hb3 : B 1 3 = 0 := rfl
    have hb4 : B 1 4 = 0 := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_five, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hb4,
      hx0, hx1, hx2, hm1, hm2]
    simp only [zero_mul, add_zero, zero_add]
    rw [show m₁ + 3 - 2 = m₁ + 1 by rfl, show m₁ + 3 + 2 = m₁ + 5 by rfl,
      show m₁ + 3 - 1 = m₁ + 2 by rfl, show m₁ + 3 + 1 = m₁ + 4 by rfl] at h1
    linear_combination h1
  have hrow2 : (∑ c : Fin 4, A 2 c * xVec c) + (∑ s : Fin 5, B 2 s * mVec s) = 0 := by
    have h2 := e1Row_identity c₁₂ c₁₃ c₂₃ (m₁ + 4) m₂ m₃ (by omega)
    dsimp only at h2
    have ha0 : A 2 0 = 0 := rfl
    have ha1 : A 2 1 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).1 := rfl
    have ha2 : A 2 2 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).2 := rfl
    have ha3 : A 2 3 = 0 := rfl
    have hb0 : B 2 0 = 0 := rfl
    have hb1 : B 2 1 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 4) m₂ m₃).1 := rfl
    have hb2 : B 2 2 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 4) m₂ m₃).2.1 := rfl
    have hb3 : B 2 3 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 4) m₂ m₃).2.2 := rfl
    have hb4 : B 2 4 = 0 := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_five, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hb4,
      hx1, hx2, hm1, hm2, hm3]
    simp only [zero_mul, add_zero, zero_add]
    rw [show m₁ + 4 - 1 = m₁ + 3 by rfl, show m₁ + 4 + 1 = m₁ + 5 by rfl,
      show m₁ + 4 - 2 = m₁ + 2 by rfl, show m₁ + 4 + 2 = m₁ + 6 by rfl] at h2
    linear_combination h2
  have hrow3 : (∑ c : Fin 4, A 3 c * xVec c) + (∑ s : Fin 5, B 3 s * mVec s) = 0 := by
    have h3 := vRow_identity c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂ m₃ (by omega)
    dsimp only at h3
    have ha0 : A 3 0 = 0 := rfl
    have ha1 : A 3 1 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂ m₃).1 := rfl
    have ha2 : A 3 2 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂ m₃).2.1 := rfl
    have ha3 : A 3 3 = (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂ m₃).2.2 := rfl
    have hb0 : B 3 0 = 0 := rfl
    have hb1 : B 3 1 = 0 := rfl
    have hb2 : B 3 2 = (vRowB c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂).1 := rfl
    have hb3 : B 3 3 = (vRowB c₁₂ c₁₃ c₂₃ (m₁ + 5) m₂).2 := rfl
    have hb4 : B 3 4 = 0 := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_five, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hb4,
      hx1, hx2, hx3, hm2, hm3]
    simp only [zero_mul, add_zero, zero_add]
    rw [show m₁ + 5 - 2 = m₁ + 3 by rfl, show m₁ + 5 + 2 = m₁ + 7 by rfl,
      show m₁ + 5 - 1 = m₁ + 4 by rfl, show m₁ + 5 + 1 = m₁ + 6 by rfl] at h3
    linear_combination h3
  have hrow4 : (∑ c : Fin 4, A 4 c * xVec c) + (∑ s : Fin 5, B 4 s * mVec s) = 0 := by
    have h4 := e1Row_identity c₁₂ c₁₃ c₂₃ (m₁ + 6) m₂ m₃ (by omega)
    dsimp only at h4
    have ha0 : A 4 0 = 0 := rfl
    have ha1 : A 4 1 = 0 := rfl
    have ha2 : A 4 2 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 6)).1 := rfl
    have ha3 : A 4 3 = (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 6)).2 := rfl
    have hb0 : B 4 0 = 0 := rfl
    have hb1 : B 4 1 = 0 := rfl
    have hb2 : B 4 2 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 6) m₂ m₃).1 := rfl
    have hb3 : B 4 3 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 6) m₂ m₃).2.1 := rfl
    have hb4 : B 4 4 = (e1RowB c₁₂ c₁₃ c₂₃ (m₁ + 6) m₂ m₃).2.2 := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_five, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hb4,
      hx2, hx3, hm2, hm3, hm4]
    simp only [zero_mul, zero_add]
    rw [show m₁ + 6 - 1 = m₁ + 5 by rfl, show m₁ + 6 + 1 = m₁ + 7 by rfl,
      show m₁ + 6 - 2 = m₁ + 4 by rfl, show m₁ + 6 + 2 = m₁ + 8 by rfl] at h4
    linear_combination h4
  have hrow (i : Fin 5) :
      (∑ c : Fin 4, A i c * xVec c) + (∑ s : Fin 5, B i s * mVec s) = 0 := by
    fin_cases i
    · exact hrow0
    · exact hrow1
    · exact hrow2
    · exact hrow3
    · exact hrow4
  let w : Fin 5 → R := fun i ↦ (if Even (i : ℕ) then (1 : R) else -1) * minor4 A i
  have hsum : (∑ i : Fin 5, w i * ((∑ c : Fin 4, A i c * xVec c) +
      ∑ s : Fin 5, B i s * mVec s)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hrow i, mul_zero]
  have hsplit : (∑ i : Fin 5, w i * (∑ c : Fin 4, A i c * xVec c)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hc : (∑ i : Fin 5, w i * A i c) = 0 := sum_signed_minor4_mul_eq_zero A c
    calc ∑ i : Fin 5, w i * (A i c * xVec c)
        = (∑ i : Fin 5, w i * A i c) * xVec c := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hc, zero_mul]
  have hB : (∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ * mVec s) =
      ∑ i : Fin 5, w i * (∑ s : Fin 5, B i s * mVec s) := by
    simp_rw [triPoly, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      dsimp [w, A, B]
      ring
  have hgoal : (∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ * mVec s) = 0 := by
    rw [hB]
    have hsplit_sum : (∑ i : Fin 5, w i * (∑ c : Fin 4, A i c * xVec c) +
        ∑ i : Fin 5, w i * (∑ s : Fin 5, B i s * mVec s)) = 0 := by
      rw [← Finset.sum_add_distrib]
      simpa [mul_add] using hsum
    rw [hsplit, zero_add] at hsplit_sum
    exact hsplit_sum
  exact hgoal

/-- **Explicit Trivariate Pure Recurrence (Analytic Multivariate Normal Case)**:
whenever `triMatrix c₁₂ c₁₃ c₂₃` is positive semidefinite, its analytic mixed moments satisfy the
explicit order-8 pure recurrence in `m₁`. -/
theorem trivariate_pure_recurrence_mixedMoment {c₁₂ c₁₃ c₂₃ : ℝ}
    (hpsd : (triMatrix c₁₂ c₁₃ c₂₃).PosSemidef) (m₁ m₂ m₃ : ℕ) :
    (∑ s : Fin 5, triPoly s c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ *
      mixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁ + 2 * s.1, m₂, m₃]) = 0 := by
  simp_rw [mixedMoment_eq_symMixedMoment hpsd]
  exact trivariate_pure_recurrence c₁₂ c₁₃ c₂₃ m₁ m₂ m₃

/-! ### 5. Nontriviality of `triPoly 4` and Sixth-Order Symmetric Recurrence -/

private lemma triPoly_four_eq {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₁ m₂ m₃ : ℕ) :
    triPoly 4 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ =
      c₁₃ * (1 - c₂₃ ^ 2) * (c₁₂ * c₂₃ - c₁₃) *
        (let e0 := e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)
         let v1 := vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃
         let e2 := e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)
         e0.1 * (v1.2.1 * e2.2 - v1.2.2 * e2.1) - e0.2 * (v1.1 * e2.2)) := by
  dsimp only [triPoly]
  rw [Fin.sum_univ_five]
  have hb0 : triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ 0 4 = 0 := rfl
  have hb1 : triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ 1 4 = 0 := rfl
  have hb2 : triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ 2 4 = 0 := rfl
  have hb3 : triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ 3 4 = 0 := rfl
  have hb4 : triElimMatrixB c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ 4 4 = c₁₃ * (1 - c₂₃ ^ 2) := rfl
  rw [hb0, hb1, hb2, hb3, hb4]
  simp only [mul_zero, zero_add]
  have h4 : (4 : Fin 5).1 = 4 := rfl
  have hsgn : (if Even ((4 : Fin 5) : ℕ) then (1 : R) else -1) = 1 := by
    rw [h4, ite_eq_left_iff.mpr (fun h ↦ (h (by decide : Even 4)).elim)]
  rw [hsgn, one_mul]
  let A := triElimMatrixA c₁₂ c₁₃ c₂₃ m₁ m₂ m₃
  let M : Matrix (Fin 4) (Fin 4) R := Matrix.of fun r c : Fin 4 ↦ A ((4 : Fin 5).succAbove r) c
  change M.det * (c₁₃ * (1 - c₂₃ ^ 2)) = _
  have hcol3 : M.det = -M 0 3 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 3)).det +
      M 1 3 * (M.submatrix (Fin.succAbove 1) (Fin.succAbove 3)).det -
      M 2 3 * (M.submatrix (Fin.succAbove 2) (Fin.succAbove 3)).det +
      M 3 3 * (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det := by
    rw [Matrix.det_succ_column M 3, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 by rfl]
    norm_num
    ring
  have hm03 : M 0 3 = 0 := rfl
  have hm13 : M 1 3 = 0 := rfl
  have hm23 : M 2 3 = 0 := rfl
  have hm33 : M 3 3 = c₁₂ * c₂₃ - c₁₃ := rfl
  rw [hcol3, hm03, hm13, hm23, hm33]
  simp only [neg_zero, zero_mul, sub_zero, zero_add, add_zero]
  have hs3 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det =
      (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).1 *
          ((vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.1 * (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).2 -
            (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.2 * (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).1) -
        (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).2 *
          ((vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).1 * (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).2) := by
    rw [Matrix.det_fin_three]
    have e00 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 0 0 =
        (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).1 := rfl
    have e01 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 0 1 =
        (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 2)).2 := rfl
    have e02 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 0 2 = 0 := rfl
    have e10 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 1 0 =
        (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).1 := rfl
    have e11 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 1 1 =
        (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.1 := rfl
    have e12 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 1 2 =
        (vRowA c₁₂ c₁₃ c₂₃ (m₁ + 3) m₂ m₃).2.2 := rfl
    have e20 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 2 0 = 0 := rfl
    have e21 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 2 1 =
        (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).1 := rfl
    have e22 : (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)) 2 2 =
        (e1RowA c₁₂ c₁₃ c₂₃ (m₁ + 4)).2 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    ring
  rw [hs3]
  ring

/-- Closed-form polynomial evaluation at `(1, 3, 2)` proving `triPoly 4` never vanishes there. -/
private lemma triPoly4_at_1_3_2 (m₁ m₂ m₃ : ℕ) :
    triPoly 4 (1 : ℚ) 3 2 m₁ m₂ m₃ =
      -((m₁ : ℚ) + 2) * (6480 * (m₁ : ℚ) + 15120 * (m₂ : ℚ) + 9072 * (m₃ : ℚ) + 34992) := by
  rw [triPoly_four_eq]
  simp only [e1RowA, vRowA]
  push_cast
  ring

/-- **Generic Non-Degeneracy**: for symbolic correlations `X 0, X 1, X 2 : MvPolynomial (Fin 3) ℚ`,
the leading coefficient `triPoly 4 (X 0) (X 1) (X 2) m₁ m₂ m₃` is nonzero for every
`(m₁, m₂, m₃)`. -/
theorem trivariate_pure_recurrence_nontrivial (m₁ m₂ m₃ : ℕ) :
    triPoly 4 (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1) (MvPolynomial.X 2)
      m₁ m₂ m₃ ≠ 0 := by
  intro h0
  let ev : MvPolynomial (Fin 3) ℚ →+* ℚ := MvPolynomial.eval ![1, 3, 2]
  have hzero : ev (triPoly 4 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) m₁ m₂ m₃) =
      0 := by rw [h0, map_zero]
  have hx0 : ev (MvPolynomial.X 0) = 1 := by simp [ev]
  have hx1 : ev (MvPolynomial.X 1) = 3 := by simp [ev]
  have hx2 : ev (MvPolynomial.X 2) = 2 := by simp [ev]
  rw [map_triPoly, hx0, hx1, hx2, triPoly4_at_1_3_2] at hzero
  have hpos1 : (0 : ℚ) < (m₁ : ℚ) + 2 := by positivity
  have hpos2 : (0 : ℚ) < 6480 * (m₁ : ℚ) + 15120 * (m₂ : ℚ) + 9072 * (m₃ : ℚ) + 34992 := by
    positivity
  nlinarith

/-- **Paper Benchmark Non-Vanishing**: for `(c₁₂, c₁₃, c₂₃) = (1/2, 1/3, 1/4)` and
`(m₂, m₃) = (560, 750)`, the leading recurrence coefficient `triPoly 4` is strictly negative (and
hence nonzero) for every `m₁ : ℕ`, ensuring linear-time execution for `(570, 560, 750)`. -/
theorem trivariate_pure_recurrence_paper_example_nonzero (m₁ : ℕ) :
    triPoly 4 (1 / 2 : ℚ) (1 / 3) (1 / 4) m₁ 560 750 < 0 := by
  have hform : triPoly 4 (1 / 2 : ℚ) (1 / 3) (1 / 4) m₁ 560 750 =
      -((m₁ : ℚ) + 2) * (15625 / 1289945088 * (m₁ : ℚ) + 115503125 / 1719926784) := by
    rw [triPoly_four_eq]
    simp only [e1RowA, vRowA]
    push_cast
    ring
  rw [hform]
  have h1 : (0 : ℚ) < (m₁ : ℚ) + 2 := by positivity
  have h2 : (0 : ℚ) < 15625 / 1289945088 * (m₁ : ℚ) + 115503125 / 1719926784 := by positivity
  nlinarith

/-- Helper expressing `2 c X(k)` in terms of `M(k+1)` and `M(k-1)`. -/
private lemma tri_sym_twoCx {R : Type*} [CommRing R] (c c₂₃ : R) (k m : ℕ) :
    (1 + c₂₃) * symMixedMoment (triMatrix c c c₂₃) ![k + 1, m, m] -
        (1 + c₂₃ - 2 * c ^ 2) * (k : R) * (if k = 0 then 0 else
          symMixedMoment (triMatrix c c c₂₃) ![k - 1, m, m]) =
      2 * c * symMixedMoment (triMatrix c c c₂₃) ![k, m + 1, m] := by
  have hs0 := symMixedMoment_tri_stein0 c c c₂₃ k m m
  have hs1 := symMixedMoment_tri_stein1 c c c₂₃ k m m
  have hswap := symMixedMoment_triMatrix_swap23 c c c₂₃ k (m - 1) m
  rw [← hswap] at hs0 hs1
  linear_combination (1 + c₂₃) * hs0 - 2 * c * hs1

/-- Helper expressing `c Y(k)` in terms of `X(k+1)`, `X(k-1)`, `M(k)`. -/
private lemma tri_sym_cY {R : Type*} [CommRing R] (c c₂₃ : R) (k m : ℕ) :
    symMixedMoment (triMatrix c c c₂₃) ![k + 1, m + 1, m] -
        (1 - c ^ 2) * (k : R) * (if k = 0 then 0 else
          symMixedMoment (triMatrix c c c₂₃) ![k - 1, m + 1, m]) +
        c * (c₂₃ - 1) * ((m + 1 : ℕ) : R) *
          symMixedMoment (triMatrix c c c₂₃) ![k, m, m] =
      c * symMixedMoment (triMatrix c c c₂₃) ![k, m + 1, m + 1] := by
  have hy := tri_y_identity c c c₂₃ k m m
  simp only [adj22, adj12] at hy
  push_cast at hy ⊢
  linear_combination hy

/-- Symmetric `c₁₂ = c₁₃ = c`, `m₂ = m₃ = m` recurrence along `m₁` with constant leading
coefficient `1 + c₂₃`, used for symmetric equicorrelated tuples such as `(c, c, c)` at
`(m, m, m)`. -/
theorem trivariate_sym_pure_recurrence {R : Type*} [CommRing R] (c c₂₃ : R)
    (m₁ m : ℕ) :
    let n : ℕ := m₁ + 3
    let sval : R := 1 + c₂₃ - 2 * c ^ 2
    let M : ℕ → R := fun k ↦ symMixedMoment (triMatrix c c c₂₃) ![k, m, m]
    let twoCx : ℕ → R := fun k ↦ (1 + c₂₃) * M (k + 1) - sval * (k : R) *
      (if k = 0 then 0 else M (k - 1))
    let twoC2Y : ℕ → R := fun k ↦ twoCx (k + 1) - (1 - c ^ 2) * (k : R) *
      (if k = 0 then 0 else twoCx (k - 1)) + 2 * c ^ 2 * (c₂₃ - 1) * ((m + 1 : ℕ) : R) * M k
    twoC2Y (n + 1) - (n : R) * twoC2Y (n - 1) - 2 * c ^ 2 * ((m + 1 : ℕ) : R) * twoCx n = 0 := by
  dsimp only
  let M : ℕ → R := fun k ↦ symMixedMoment (triMatrix c c c₂₃) ![k, m, m]
  let X : ℕ → R := fun k ↦ symMixedMoment (triMatrix c c c₂₃) ![k, m + 1, m]
  let Y : ℕ → R := fun k ↦ symMixedMoment (triMatrix c c c₂₃) ![k, m + 1, m + 1]
  have h2cx (k : ℕ) :
      (1 + c₂₃) * M (k + 1) - (1 + c₂₃ - 2 * c ^ 2) * (k : R) * (if k = 0 then 0 else M (k - 1)) =
        2 * c * X k :=
    tri_sym_twoCx c c₂₃ k m
  have hY (k : ℕ) :
      X (k + 1) - (1 - c ^ 2) * (k : R) * (if k = 0 then 0 else X (k - 1)) +
        c * (c₂₃ - 1) * ((m + 1 : ℕ) : R) * M k = c * Y k :=
    tri_sym_cY c c₂₃ k m
  have hY_step : Y (m₁ + 4) - ((m₁ + 3 : ℕ) : R) * Y (m₁ + 2) =
      2 * c * ((m + 1 : ℕ) : R) * X (m₁ + 3) := by
    have hs0 := symMixedMoment_tri_stein0 c c c₂₃ (m₁ + 3) (m + 1) (m + 1)
    rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 2) h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim),
      Nat.add_one_sub_one, Nat.add_one_sub_one] at hs0
    have hswap := symMixedMoment_triMatrix_swap23 c c c₂₃ (m₁ + 3) (m + 1) m
    rw [hswap] at hs0
    change symMixedMoment (triMatrix c c c₂₃) ![m₁ + 4, m + 1, m + 1] -
        ((m₁ + 3 : ℕ) : R) * symMixedMoment (triMatrix c c c₂₃) ![m₁ + 2, m + 1, m + 1] =
      2 * c * ((m + 1 : ℕ) : R) * symMixedMoment (triMatrix c c c₂₃) ![m₁ + 3, m + 1, m]
    linear_combination hs0
  have h2c2Y (k : ℕ) (hk : k ≠ 0) :
      ((1 + c₂₃) * M (k + 2) - (1 + c₂₃ - 2 * c ^ 2) * ((k + 1 : ℕ) : R) * M k -
        (1 - c ^ 2) * (k : R) * ((1 + c₂₃) * M k - (1 + c₂₃ - 2 * c ^ 2) * ((k - 1 : ℕ) : R) *
          (if k - 1 = 0 then 0 else M (k - 2)))) +
        2 * c ^ 2 * (c₂₃ - 1) * ((m + 1 : ℕ) : R) * M k = 2 * c ^ 2 * Y k := by
    have hk1 := h2cx (k + 1)
    have hk0 := h2cx (k - 1)
    rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_one_sub_one] at hk1
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] at hk0
    have hyk := hY k
    rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)] at hyk
    push_cast at hk1 hk0 hyk ⊢
    linear_combination hk1 - (1 - c ^ 2) * (k : R) * hk0 + 2 * c * hyk
  have hc4 := h2c2Y (m₁ + 4) (Nat.succ_ne_zero _)
  have hc2 := h2c2Y (m₁ + 2) (Nat.succ_ne_zero _)
  have hc3 := h2cx (m₁ + 3)
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 2) h).elim),
    show m₁ + 3 + 1 = m₁ + 4 by rfl, show m₁ + 3 - 1 = m₁ + 2 by rfl] at hc3
  rw [show m₁ + 4 - 1 = m₁ + 3 by rfl, show m₁ + 4 - 2 = m₁ + 2 by rfl,
    show m₁ + 4 + 1 = m₁ + 5 by rfl, show m₁ + 4 + 2 = m₁ + 6 by rfl,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 2) h).elim)] at hc4
  rw [show m₁ + 2 - 1 = m₁ + 1 by rfl, show m₁ + 2 - 2 = m₁ by rfl,
    show m₁ + 2 + 1 = m₁ + 3 by rfl, show m₁ + 2 + 2 = m₁ + 4 by rfl,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m₁ h).elim)] at hc2
  rw [show m₁ + 3 + 1 = m₁ + 4 by rfl, show m₁ + 3 - 1 = m₁ + 2 by rfl,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 3) h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 2) h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 1) h).elim),
    show m₁ + 4 + 1 = m₁ + 5 by rfl, show m₁ + 4 - 1 = m₁ + 3 by rfl,
    show m₁ + 2 + 1 = m₁ + 3 by rfl, show m₁ + 2 - 1 = m₁ + 1 by rfl,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero (m₁ + 2) h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m₁ h).elim)]
  push_cast at hc4 hc2 hc3 hY_step ⊢
  linear_combination hc4 - ((m₁ : R) + 3) * hc2 - 2 * c ^ 2 * ((m : R) + 1) * hc3 +
    2 * c ^ 2 * hY_step

end Papers.arxiv_2202_09900

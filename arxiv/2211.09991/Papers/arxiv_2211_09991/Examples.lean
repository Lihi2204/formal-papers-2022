module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2211_09991.ModifiedLeibniz
import Mathlib.Tactic.LinearCombination

/-!
# Three-Dimensional Classification Example and Non-Degenerate Witnesses

This module formalizes Example 2.2 of Li and Wang (`arXiv:2211.09991`), classifying all `3 × 3`
modified Rota–Baxter operators on the three-dimensional left Leibniz algebra with `[e₁, e₁] = e₃`,
and constructs explicit non-Lie modified Rota–Baxter Leibniz algebra witnesses on `CyclicLeibniz R`
for non-vacuity verification.

## Main declarations

- `Ex22Leibniz`, `Ex22Leibniz.matrixOp`, `Ex22Leibniz.isModifiedRotaBaxterOp_matrixOp_iff`,
  `Ex22Leibniz.isModifiedRotaBaxterOp_case1`, `Ex22Leibniz.isModifiedRotaBaxterOp_case2`:
  three-dimensional Leibniz algebra of Example 2.2 and its full matrix classification.
- `cyclicFstProj`, `isModifiedRotaBaxterOp_cyclicFstProj`: non-Lie two-dimensional cyclic
  Leibniz algebra equipped with the weight-`1` modified Rota–Baxter projection `(a, b) ↦ (a, 0)`.

## Source correspondence

- Section 2, Example 2.2: `Ex22Leibniz`,
  `Ex22Leibniz.isModifiedRotaBaxterOp_matrixOp_iff`, `Ex22Leibniz.isModifiedRotaBaxterOp_case1`,
  `Ex22Leibniz.isModifiedRotaBaxterOp_case2`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u

/-! ### Example 2.2: Three-dimensional Leibniz algebra with `[e₁, e₁] = e₃` -/

/-- The three-dimensional left Leibniz `R`-algebra on `Fin 3 → R` whose only nonzero basis
bracket is `⁅e₀, e₀⁆ = e₂` (in 0-based indexing). -/
def Ex22Leibniz (R : Type u) : Type u := Fin 3 → R

namespace Ex22Leibniz

section Algebra

variable {R : Type u} [CommRing R]

instance instAddCommGroup : AddCommGroup (Ex22Leibniz R) :=
  inferInstanceAs (AddCommGroup (Fin 3 → R))

instance instModule : Module R (Ex22Leibniz R) := inferInstanceAs (Module R (Fin 3 → R))

/-- Left Leibniz bracket on `Ex22Leibniz R`: `⁅x, y⁆ = (0, 0, x 0 * y 0)`. -/
instance instBracket : Bracket (Ex22Leibniz R) (Ex22Leibniz R) where
  bracket x y i := if i = 2 then x 0 * y 0 else 0

@[simp] theorem add_apply (x y : Ex22Leibniz R) (i : Fin 3) :
    ((x + y : Ex22Leibniz R) i) = x i + y i := rfl

@[simp] theorem smul_apply (r : R) (x : Ex22Leibniz R) (i : Fin 3) :
    ((r • x : Ex22Leibniz R) i) = r * x i := rfl

/-- Coordinate evaluation of the bracket on `Ex22Leibniz R`. -/
@[simp] theorem bracket_apply (x y : Ex22Leibniz R) (i : Fin 3) :
    (⁅x, y⁆ : Ex22Leibniz R) i = if i = 2 then x 0 * y 0 else 0 := rfl

instance instLeftLeibnizRing : LeftLeibnizRing (Ex22Leibniz R) where
  add_lie x y z := by
    funext i; fin_cases i <;> simp [add_mul]
  lie_add x y z := by
    funext i; fin_cases i <;> simp [mul_add]
  leibniz_lie x y z := by
    funext i; fin_cases i <;> simp

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (Ex22Leibniz R) where
  smul_lie r x y := by
    funext i; fin_cases i <;> simp [mul_assoc]
  lie_smul r x y := by
    funext i; fin_cases i <;> simp [mul_left_comm]

/-- Linear operator on `Ex22Leibniz R` induced by a `3 × 3` matrix `A`. -/
def matrixOp (A : Matrix (Fin 3) (Fin 3) R) : Ex22Leibniz R →ₗ[R] Ex22Leibniz R :=
  Matrix.mulVecLin A

/-- Coordinate evaluation of `matrixOp A x`. -/
@[simp] theorem matrixOp_apply (A : Matrix (Fin 3) (Fin 3) R) (x : Ex22Leibniz R) (i : Fin 3) :
    matrixOp A x i = ∑ j : Fin 3, A i j * x j := rfl

/-- Exact polynomial characterization for a `3 × 3` matrix `A` to define a modified Rota–Baxter
operator of weight `wt` on `Ex22Leibniz R` over a commutative domain of characteristic zero. -/
theorem isModifiedRotaBaxterOp_matrixOp_iff [IsDomain R] [CharZero R]
    (wt : R) (A : Matrix (Fin 3) (Fin 3) R) :
    IsModifiedRotaBaxterOp wt (matrixOp A) ↔
      A 0 0 * A 0 2 = 0 ∧
      A 0 0 * A 1 2 = 0 ∧
      A 0 0 * A 0 0 = 2 * A 0 0 * A 2 2 + wt ∧
      A 0 0 * A 0 1 = A 0 1 * A 2 2 ∧
      A 0 1 * A 0 2 = 0 ∧
      A 0 1 * A 1 2 = 0 ∧
      A 0 2 * A 0 2 = 0 ∧
      A 0 2 * A 1 2 = 0 ∧
      A 0 1 * A 0 1 = 0 ∧
      A 0 2 * A 2 2 = 0 := by
  constructor
  · intro hK
    have eval (u v : Ex22Leibniz R) (k : Fin 3) :
        (⁅matrixOp A u, matrixOp A v⁆ : Ex22Leibniz R) k =
          (matrixOp A (⁅matrixOp A u, v⁆ + ⁅u, matrixOp A v⁆) + wt • ⁅u, v⁆ : Ex22Leibniz R) k :=
      congrFun (hK u v) k
    simp only [add_apply, smul_apply, bracket_apply, matrixOp_apply, Fin.sum_univ_three] at eval
    have e00_0 := eval (Pi.single 0 1) (Pi.single 0 1) 0
    have e00_1 := eval (Pi.single 0 1) (Pi.single 0 1) 1
    have e00_2 := eval (Pi.single 0 1) (Pi.single 0 1) 2
    have e01_0 := eval (Pi.single 0 1) (Pi.single 1 1) 0
    have e01_1 := eval (Pi.single 0 1) (Pi.single 1 1) 1
    have e01_2 := eval (Pi.single 0 1) (Pi.single 1 1) 2
    have e02_0 := eval (Pi.single 0 1) (Pi.single 2 1) 0
    have e02_1 := eval (Pi.single 0 1) (Pi.single 2 1) 1
    have e02_2 := eval (Pi.single 0 1) (Pi.single 2 1) 2
    have e11_2 := eval (Pi.single 1 1) (Pi.single 1 1) 2
    have e12_2 := eval (Pi.single 1 1) (Pi.single 2 1) 2
    have e22_2 := eval (Pi.single 2 1) (Pi.single 2 1) 2
    simp only [Pi.single_apply, zero_mul, one_mul, mul_ite, mul_zero, mul_one,
      Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at *
    have h2ne : (2 : R) ≠ 0 := two_ne_zero
    have h1 : A 0 0 * A 0 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -e00_0 : 2 * (A 0 0 * A 0 2) = 0)).resolve_left h2ne
    have h2 : A 0 0 * A 1 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -e00_1 : 2 * (A 0 0 * A 1 2) = 0)).resolve_left h2ne
    exact ⟨h1, h2, by linear_combination e00_2, by linear_combination e01_2,
      by linear_combination -e01_0, by linear_combination -e01_1,
      by linear_combination -e02_0, by linear_combination -e02_1,
      by linear_combination e11_2, by linear_combination h1 - e02_2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ x y
    funext i
    fin_cases i
    · simp only [add_apply, smul_apply, bracket_apply, matrixOp_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_zero]
      linear_combination -(2 * x 0 * y 0) * h1 - (x 0 * y 1 + x 1 * y 0) * h5 -
        (x 0 * y 2 + x 2 * y 0) * h7
    · simp only [add_apply, smul_apply, bracket_apply, matrixOp_apply, Fin.sum_univ_three,
        Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_zero]
      linear_combination -(2 * x 0 * y 0) * h2 - (x 0 * y 1 + x 1 * y 0) * h6 -
        (x 0 * y 2 + x 2 * y 0) * h8
    · simp only [add_apply, smul_apply, bracket_apply, matrixOp_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination (x 0 * y 0) * h3 + (x 0 * y 1 + x 1 * y 0) * h4 +
        (x 0 * y 2 + x 2 * y 0) * (h1 - h10) +
        (x 1 * y 1) * h9 + (x 1 * y 2 + x 2 * y 1) * h5 + (x 2 * y 2) * h7

/-- Example 2.2, Case (1): if the top row of `A` vanishes (`A 0 0 = A 0 1 = A 0 2 = 0`), then
`matrixOp A` is a modified Rota–Baxter operator of weight `0`. -/
theorem isModifiedRotaBaxterOp_case1 [IsDomain R] [CharZero R] (A : Matrix (Fin 3) (Fin 3) R)
    (h00 : A 0 0 = 0) (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) :
    IsModifiedRotaBaxterOp (0 : R) (matrixOp A) := by
  rw [isModifiedRotaBaxterOp_matrixOp_iff]
  simp [h00, h01, h02]

/-- Example 2.2, Case (2): if `A 0 1 = A 0 2 = A 1 2 = 0`, then `matrixOp A` is a modified
Rota–Baxter operator of weight `A 0 0 ^ 2 - 2 * A 0 0 * A 2 2`. -/
theorem isModifiedRotaBaxterOp_case2 [IsDomain R] [CharZero R] (A : Matrix (Fin 3) (Fin 3) R)
    (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) (h12 : A 1 2 = 0) :
    IsModifiedRotaBaxterOp (A 0 0 ^ 2 - 2 * A 0 0 * A 2 2) (matrixOp A) := by
  rw [isModifiedRotaBaxterOp_matrixOp_iff]
  refine ⟨by simp [h02], by simp [h12], by ring, by simp [h01], by simp [h01], by simp [h01],
    by simp [h02], by simp [h02], by simp [h01], by simp [h02]⟩

end Algebra

end Ex22Leibniz

/-! ### Non-Lie two-dimensional witness on `CyclicLeibniz R` -/

section CyclicWitness

variable {R : Type u} [CommRing R]

/-- Projection `(a, b) ↦ (a, 0)` on the non-Lie cyclic Leibniz algebra `CyclicLeibniz R`. -/
def cyclicFstProj : CyclicLeibniz R →ₗ[R] CyclicLeibniz R where
  toFun x := CyclicLeibniz.mk x.1 0
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' r _ := Prod.ext rfl (smul_zero r).symm

/-- Evaluation of `cyclicFstProj`. -/
@[simp] theorem cyclicFstProj_apply (x : CyclicLeibniz R) :
    cyclicFstProj x = CyclicLeibniz.mk x.1 0 := rfl

/-- `cyclicFstProj` is a modified Rota–Baxter operator of weight `1` on `CyclicLeibniz R`. -/
theorem isModifiedRotaBaxterOp_cyclicFstProj :
    IsModifiedRotaBaxterOp (1 : R) (cyclicFstProj : CyclicLeibniz R →ₗ[R] CyclicLeibniz R) := by
  intro x y
  have hfst (u v : CyclicLeibniz R) : (u + v).1 = u.1 + v.1 := rfl
  have hsnd (u v : CyclicLeibniz R) : (u + v).2 = u.2 + v.2 := rfl
  apply Prod.ext <;> simp [cyclicFstProj_apply, CyclicLeibniz.bracket_def, hfst, hsnd]

end CyclicWitness

end Papers.arxiv_2211_09991

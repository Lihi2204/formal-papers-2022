module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Factored Polynomials and Formal Derivatives over Commutative Rings and C⋆-Algebras

This module defines the factored monic polynomial
$$P(z) = \prod_{i=1}^n (z - a_i)$$
and its formal derivative
$$P'(z) = \sum_{j=1}^n \prod_{i \neq j} (z - a_i),$$
higher formal derivatives $P^{(k)}(z)$, and iterates $P^m(z)$ over any commutative ring (in
particular, any commutative unital C⋆-algebra $\mathcal{A}$), together with explicit algebraic
identities for degree $n = 2$.

## Main declarations

* `Papers.arxiv_2206_08154.factoredPoly`, `Papers.arxiv_2206_08154.factoredPolyDeriv`,
  `Papers.arxiv_2206_08154.factoredAsPoly`, `Papers.arxiv_2206_08154.factoredPolyIterDeriv`:
  factored polynomial, formal derivative, polynomial ring representative, and $k$-th formal
  derivative.
* `Papers.arxiv_2206_08154.eval_factoredAsPoly`,
  `Papers.arxiv_2206_08154.eval_derivative_factoredAsPoly`,
  `Papers.arxiv_2206_08154.factoredPolyIterDeriv_zero`,
  `Papers.arxiv_2206_08154.factoredPolyIterDeriv_one`: identification with polynomial evaluation
  and differentiation.
* `Papers.arxiv_2206_08154.factoredPoly_two`, `Papers.arxiv_2206_08154.factoredPolyDeriv_two`,
  `Papers.arxiv_2206_08154.factoredPolyIterDeriv_two_two`: explicit degree-$2$ formulas.

## Source correspondence

Corresponds to Section 2 of `SMALE.tex` (lines 224–228 and
proofs of Theorems `\label{CH}` (2.4) and 2.6, lines 263–310).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_08154

section FactoredPolynomials

variable {A : Type*} [CommRing A]

/-- The factored monic polynomial $P(z) = \prod_{i=1}^n (z - a_i)$ over a commutative ring `A`. -/
def factoredPoly {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ∏ i : Fin n, (z - a i)

/-- Definitional formula for `Papers.arxiv_2206_08154.factoredPoly`. -/
theorem factoredPoly_def {n : ℕ} (a : Fin n → A) (z : A) :
    factoredPoly a z = ∏ i : Fin n, (z - a i) := by
  rw [factoredPoly]

/-- The formal derivative $P'(z) = \sum_{j=1}^n \prod_{i \neq j} (z - a_i)$ of a factored
polynomial over a commutative ring `A`. -/
def factoredPolyDeriv {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (z - a i)

/-- Definitional formula for `Papers.arxiv_2206_08154.factoredPolyDeriv`. -/
theorem factoredPolyDeriv_def {n : ℕ} (a : Fin n → A) (z : A) :
    factoredPolyDeriv a z = ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (z - a i) := by
  rw [factoredPolyDeriv]

/-- The polynomial-ring representative $\prod_{i=1}^n (X - a_i) \in A[X]$ of a factored
polynomial over `A`. -/
noncomputable def factoredAsPoly {n : ℕ} (a : Fin n → A) : Polynomial A :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))

/-- Definitional formula for `Papers.arxiv_2206_08154.factoredAsPoly`. -/
theorem factoredAsPoly_def {n : ℕ} (a : Fin n → A) :
    factoredAsPoly a = ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i)) := by
  rw [factoredAsPoly]

/-- The $k$-th formal derivative $P^{(k)}(z)$ of a factored polynomial over `A`. -/
noncomputable def factoredPolyIterDeriv (k : ℕ) {n : ℕ} (a : Fin n → A) (z : A) : A :=
  (Polynomial.derivative^[k] (factoredAsPoly a)).eval z

/-- Definitional formula for `Papers.arxiv_2206_08154.factoredPolyIterDeriv`. -/
theorem factoredPolyIterDeriv_def (k : ℕ) {n : ℕ} (a : Fin n → A) (z : A) :
    factoredPolyIterDeriv k a z = (Polynomial.derivative^[k] (factoredAsPoly a)).eval z := by
  rw [factoredPolyIterDeriv]

/-- Evaluating `factoredAsPoly a` at `z` agrees with `factoredPoly a z`. -/
@[simp, grind =]
theorem eval_factoredAsPoly {n : ℕ} (a : Fin n → A) (z : A) :
    (factoredAsPoly a).eval z = factoredPoly a z := by
  simp [factoredAsPoly_def, factoredPoly_def, Polynomial.eval_prod]

/-- Evaluating the derivative of `factoredAsPoly a` at `z` agrees with `factoredPolyDeriv a z`. -/
@[simp, grind =]
theorem eval_derivative_factoredAsPoly {n : ℕ} (a : Fin n → A) (z : A) :
    (factoredAsPoly a).derivative.eval z = factoredPolyDeriv a z := by
  classical
  rw [factoredAsPoly_def, Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom,
    map_sum, factoredPolyDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The $0$-th formal derivative of `factoredPoly a` is `factoredPoly a`. -/
@[simp]
theorem factoredPolyIterDeriv_zero {n : ℕ} (a : Fin n → A) (z : A) :
    factoredPolyIterDeriv 0 a z = factoredPoly a z := by
  simp [factoredPolyIterDeriv_def]

/-- The $1$-st formal derivative of `factoredPoly a` is `factoredPolyDeriv a`. -/
@[simp]
theorem factoredPolyIterDeriv_one {n : ℕ} (a : Fin n → A) (z : A) :
    factoredPolyIterDeriv 1 a z = factoredPolyDeriv a z := by
  simp [factoredPolyIterDeriv_def]

/-- Explicit evaluation of `factoredPoly` in degree $2$: $P(z) = (z - a)(z - b)$. -/
@[simp]
theorem factoredPoly_two (a b z : A) :
    factoredPoly ![a, b] z = (z - a) * (z - b) := by
  simp [factoredPoly_def, Fin.prod_univ_two]

/-- Explicit evaluation of `factoredPolyDeriv` in degree $2$: $P'(z) = 2z - (a + b)$. -/
@[simp]
theorem factoredPolyDeriv_two (a b z : A) :
    factoredPolyDeriv ![a, b] z = 2 * z - (a + b) := by
  rw [← eval_derivative_factoredAsPoly, factoredAsPoly_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul, mul_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- Explicit evaluation of the second derivative in degree $2$: $P''(z) = 2$. -/
@[simp]
theorem factoredPolyIterDeriv_two_two (a b z : A) :
    factoredPolyIterDeriv 2 ![a, b] z = 2 := by
  rw [factoredPolyIterDeriv_def, factoredAsPoly_def, Fin.prod_univ_two]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  simp only [sub_zero, Polynomial.eval_add, Polynomial.eval_one]
  ring

/-- At `z = 0`, `factoredPoly a 0 = (-1) ^ n * ∏ i, a i`. -/
theorem factoredPoly_zero {n : ℕ} (a : Fin n → A) :
    factoredPoly a 0 = (-1 : A) ^ n * ∏ i : Fin n, a i := by
  simp [factoredPoly_def, Finset.prod_neg]

/-- Explicit evaluation of `factoredPoly` in degree $3$:
$P(z) = (z - a)(z - b)(z - c)$. -/
@[simp]
theorem factoredPoly_three (a b c z : A) :
    factoredPoly ![a, b, c] z = (z - a) * (z - b) * (z - c) := by
  simp [factoredPoly_def, Fin.prod_univ_three]

/-- Explicit evaluation of `factoredPolyDeriv` in degree $3$:
$P'(z) = (z - b)(z - c) + (z - a)(z - c) + (z - a)(z - b)$. -/
@[simp]
theorem factoredPolyDeriv_three (a b c z : A) :
    factoredPolyDeriv ![a, b, c] z =
      (z - b) * (z - c) + (z - a) * (z - c) + (z - a) * (z - b) := by
  rw [← eval_derivative_factoredAsPoly, factoredAsPoly_def, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

end FactoredPolynomials

end Papers.arxiv_2206_08154

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Kalika Prasad, "Balancing
   polynomials, Fibonacci numbers and some new series for $\pi$", arXiv:2207.09451,
   https://arxiv.org/abs/2207.09451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.Algebra.LinearRecurrence.Lucas

import Mathlib.Tactic.LinearCombination

/-!
# Balancing and Lucas-Balancing Polynomials, Binet Formulas, and Fibonacci/Lucas Relations

This module formalizes the foundational theory of balancing polynomials `B_n(x)` and
Lucas-balancing polynomials `C_n(x)` over an arbitrary commutative ring `R`, their evaluations
`B_n` and `C_n` at `x = 1` (the balancing and Lucas-balancing numbers), their Chebyshev and
`LinearRecurrence` representations, their characteristic roots `lambda1 x` and `lambda2 x` and
Binet formulas for `x > 1 / 3` (and `x ≥ 1 / 3`), and their exact specializations to Fibonacci and
Lucas numbers together with the accompanying Catalan identities and golden-ratio bounds.

## Main declarations

* `Papers.arxiv_2207_09451.balancingPoly`, `balancingPoly_def`, `balancingPoly_zero`,
  `balancingPoly_one`, `balancingPoly_add_two`, `balancingPoly_two`, `balancingPoly_three`,
  `balancingPoly_four`, `balancingPoly_five`, `map_balancingPoly`, `aeval_balancingPoly`,
  `algebraMap_eval_balancingPoly`: balancing polynomials `B_n(x)` over a commutative ring `R` and
  their basic API.
* `Papers.arxiv_2207_09451.lucasBalancingPoly`, `lucasBalancingPoly_def`,
  `lucasBalancingPoly_zero`, `lucasBalancingPoly_one`, `lucasBalancingPoly_add_two`,
  `lucasBalancingPoly_two`, `lucasBalancingPoly_three`, `lucasBalancingPoly_four`,
  `lucasBalancingPoly_five`, `map_lucasBalancingPoly`, `aeval_lucasBalancingPoly`,
  `algebraMap_eval_lucasBalancingPoly`: Lucas-balancing polynomials `C_n(x)` over a commutative
  ring `R` and their basic API.
* `Papers.arxiv_2207_09451.balancingNum`, `balancingNum_def`, `balancingNum_zero`,
  `balancingNum_one`, `balancingNum_add_two`, `eval_one_balancingPoly`,
  `Papers.arxiv_2207_09451.lucasBalancingNum`, `lucasBalancingNum_def`,
  `lucasBalancingNum_zero`, `lucasBalancingNum_one`, `lucasBalancingNum_add_two`,
  `eval_one_lucasBalancingPoly`: balancing and Lucas-balancing numbers in `ℤ`.
* `balancingPoly_eq_chebyshev_U`, `lucasBalancingPoly_eq_chebyshev_T`,
  `eval_balancingPoly_eq_lucasU`, `two_mul_eval_lucasBalancingPoly_eq_lucasV`: connections to
  Chebyshev polynomials and second-order Lucas sequences.
* `Papers.arxiv_2207_09451.lambda1`, `lambda1_def`,
  `Papers.arxiv_2207_09451.lambda2`, `lambda2_def`, `lambda1_add_lambda2`,
  `lambda1_sub_lambda2`, `lambda1_mul_lambda2`, `lambda1_sq_add_lambda2_sq`, `lambda1_pos`,
  `one_le_lambda1`, `lambda2_pos`, `lambda1_inv`, `one_lt_lambda1`, `lambda2_lt_one`,
  `lambda2_le_one`, `lambda2_lt_lambda1`, `lambda2_le_lambda1`, `eval_balancingPoly_one_third`,
  `eval_lucasBalancingPoly_one_third`, `lambda1_sub_lambda2_mul_eval_balancingPoly`,
  `eval_balancingPoly_eq_binet`, `eval_lucasBalancingPoly_eq_binet`,
  `abs_eval_balancingPoly_le`, `abs_eval_lucasBalancingPoly_le`: characteristic roots, Binet
  formulas, and upper bounds.
* `coe_lucas_eq_goldenRatio_add_goldenConj`, `coe_lucas_eq_goldenRatio_even`,
  `coe_lucas_eq_goldenRatio_odd`, `lambda1_lucas_even_div_six`,
  `lambda1_sqrt_five_mul_fib_odd_div_six`, `one_third_le_lucas_even_div_six`,
  `one_third_lt_lucas_even_div_six`, `one_third_lt_sqrt_five_mul_fib_odd_div_six`,
  `fib_two_mul_mul_eval_balancingPoly`, `eval_lucas_div_six_balancingPoly`,
  `eval_lucas_div_six_lucasBalancingPoly`, `eval_sqrt_five_div_six_fib_odd_balancingPoly`,
  `eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly`, `fib_two_mul_add_two_sq_add_one`,
  `fib_two_mul_add_two_sq_sub_one`, `goldenRatio_pow_even_lt_fib_two_mul_add_two`,
  `goldenRatio_pow_odd_lt_fib_odd_add_two`, `goldenRatio_pow_lt_lucas_even`,
  `goldenRatio_pow_odd_lt_lucas_succ`, `lucas_odd_lt_goldenRatio_pow_odd`: Fibonacci/Lucas
  Binet formulas, balancing-polynomial specializations, Catalan identities, and growth bounds.

## Source correspondence

* `main.tex` (Section 1 and Subsections 2.1--2.2):
  * `\label{Bal_def}` and initial polynomials — `balancingPoly`, `lucasBalancingPoly`,
    `balancingNum`, `lucasBalancingNum`, and Chebyshev connections `balancingPoly_eq_chebyshev_U`
    and `lucasBalancingPoly_eq_chebyshev_T`.
  * `\label{Binet}` — `lambda1`, `lambda2`, `eval_balancingPoly_eq_binet`, and
    `eval_lucasBalancingPoly_eq_binet`.
  * `\label{bf1}` — `fib_two_mul_mul_eval_balancingPoly`, `eval_lucas_div_six_balancingPoly`, and
    `eval_lucas_div_six_lucasBalancingPoly`.
  * `\label{bf2}` — `eval_sqrt_five_div_six_fib_odd_balancingPoly` and
    `eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly`.
  * Subsections 2.1--2.2 — `lambda1_lucas_even_div_six`, `lambda1_sqrt_five_mul_fib_odd_div_six`,
    Catalan identities `fib_two_mul_add_two_sq_add_one` and `fib_two_mul_add_two_sq_sub_one`, and
    golden-ratio bounds `goldenRatio_pow_even_lt_fib_two_mul_add_two` through
    `lucas_odd_lt_goldenRatio_pow_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open Polynomial

/-! ### Balancing and Lucas-balancing polynomials -/

section BalancingPoly

variable (R : Type*) [CommRing R]

/-- The `n`-th balancing polynomial `B_n(x)` over a commutative ring `R`, defined recursively by
`B_0(x) = 0`, `B_1(x) = 1`, and `B_{n + 2}(x) = 6 x B_{n + 1}(x) - B_n(x)`. -/
noncomputable def balancingPoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * Polynomial.X * balancingPoly (n + 1) - balancingPoly n

/-- Explicit recursive unfolding equation for `balancingPoly`. -/
theorem balancingPoly_def (n : ℕ) :
    balancingPoly R n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 6 * Polynomial.X * balancingPoly R (n + 1) - balancingPoly R n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value `balancingPoly R 0 = 0`. -/
@[simp, grind =]
theorem balancingPoly_zero : balancingPoly R 0 = 0 :=
  rfl

/-- Base value `balancingPoly R 1 = 1`. -/
@[simp, grind =]
theorem balancingPoly_one : balancingPoly R 1 = 1 :=
  rfl

/-- Recurrence relation for `balancingPoly` at index `n + 2`. -/
@[simp, grind =]
theorem balancingPoly_add_two (n : ℕ) :
    balancingPoly R (n + 2) =
      6 * Polynomial.X * balancingPoly R (n + 1) - balancingPoly R n :=
  rfl

/-- Explicit expression `balancingPoly R 2 = 6 * X`. -/
theorem balancingPoly_two : balancingPoly R 2 = 6 * Polynomial.X := by
  simp [balancingPoly_add_two]

/-- Explicit expression `balancingPoly R 3 = 36 * X ^ 2 - 1`. -/
theorem balancingPoly_three : balancingPoly R 3 = 36 * Polynomial.X ^ 2 - 1 := by
  rw [balancingPoly_add_two, balancingPoly_two, balancingPoly_one]
  ring

/-- Explicit expression `balancingPoly R 4 = 216 * X ^ 3 - 12 * X`. -/
theorem balancingPoly_four : balancingPoly R 4 = 216 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
  rw [balancingPoly_add_two, balancingPoly_three, balancingPoly_two]
  ring

/-- Explicit expression `balancingPoly R 5 = 1296 * X ^ 4 - 108 * X ^ 2 + 1`. -/
theorem balancingPoly_five :
    balancingPoly R 5 = 1296 * Polynomial.X ^ 4 - 108 * Polynomial.X ^ 2 + 1 := by
  rw [balancingPoly_add_two, balancingPoly_four, balancingPoly_three]
  ring

end BalancingPoly

/-- Ring homomorphisms commute with `balancingPoly`. -/
@[simp]
theorem map_balancingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (balancingPoly R n).map f = balancingPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [balancingPoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

/-- Algebraic evaluation of `balancingPoly R n` equals evaluation of `balancingPoly S n`. -/
@[simp]
theorem aeval_balancingPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (n : ℕ) :
    Polynomial.aeval x (balancingPoly R n) = (balancingPoly S n).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_balancingPoly]

/-- `algebraMap` commutes with evaluating `balancingPoly`. -/
@[simp]
theorem algebraMap_eval_balancingPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : R) (n : ℕ) :
    algebraMap R S ((balancingPoly R n).eval x) =
      (balancingPoly S n).eval (algebraMap R S x) := by
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, aeval_balancingPoly]

section LucasBalancingPoly

variable (R : Type*) [CommRing R]

/-- The `n`-th Lucas-balancing polynomial `C_n(x)` over a commutative ring `R`, defined
recursively by `C_0(x) = 1`, `C_1(x) = 3 x`, and `C_{n + 2}(x) = 6 x C_{n + 1}(x) - C_n(x)`. -/
noncomputable def lucasBalancingPoly : ℕ → R[X]
  | 0 => 1
  | 1 => 3 * Polynomial.X
  | n + 2 => 6 * Polynomial.X * lucasBalancingPoly (n + 1) - lucasBalancingPoly n

/-- Explicit recursive unfolding equation for `lucasBalancingPoly`. -/
theorem lucasBalancingPoly_def (n : ℕ) :
    lucasBalancingPoly R n = match n with
      | 0 => 1
      | 1 => 3 * Polynomial.X
      | n + 2 =>
        6 * Polynomial.X * lucasBalancingPoly R (n + 1) - lucasBalancingPoly R n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value `lucasBalancingPoly R 0 = 1`. -/
@[simp, grind =]
theorem lucasBalancingPoly_zero : lucasBalancingPoly R 0 = 1 :=
  rfl

/-- Base value `lucasBalancingPoly R 1 = 3 * X`. -/
@[simp, grind =]
theorem lucasBalancingPoly_one : lucasBalancingPoly R 1 = 3 * Polynomial.X :=
  rfl

/-- Recurrence relation for `lucasBalancingPoly` at index `n + 2`. -/
@[simp, grind =]
theorem lucasBalancingPoly_add_two (n : ℕ) :
    lucasBalancingPoly R (n + 2) =
      6 * Polynomial.X * lucasBalancingPoly R (n + 1) - lucasBalancingPoly R n :=
  rfl

/-- Explicit expression `lucasBalancingPoly R 2 = 18 * X ^ 2 - 1`. -/
theorem lucasBalancingPoly_two : lucasBalancingPoly R 2 = 18 * Polynomial.X ^ 2 - 1 := by
  rw [lucasBalancingPoly_add_two, lucasBalancingPoly_one, lucasBalancingPoly_zero]
  ring

/-- Explicit expression `lucasBalancingPoly R 3 = 108 * X ^ 3 - 9 * X`. -/
theorem lucasBalancingPoly_three :
    lucasBalancingPoly R 3 = 108 * Polynomial.X ^ 3 - 9 * Polynomial.X := by
  rw [lucasBalancingPoly_add_two, lucasBalancingPoly_two, lucasBalancingPoly_one]
  ring

/-- Explicit expression `lucasBalancingPoly R 4 = 648 * X ^ 4 - 72 * X ^ 2 + 1`. -/
theorem lucasBalancingPoly_four :
    lucasBalancingPoly R 4 = 648 * Polynomial.X ^ 4 - 72 * Polynomial.X ^ 2 + 1 := by
  rw [lucasBalancingPoly_add_two, lucasBalancingPoly_three, lucasBalancingPoly_two]
  ring

/-- Explicit expression `lucasBalancingPoly R 5 = 3888 * X ^ 5 - 540 * X ^ 3 + 15 * X`. -/
theorem lucasBalancingPoly_five :
    lucasBalancingPoly R 5 =
      3888 * Polynomial.X ^ 5 - 540 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
  rw [lucasBalancingPoly_add_two, lucasBalancingPoly_four, lucasBalancingPoly_three]
  ring

end LucasBalancingPoly

/-- Ring homomorphisms commute with `lucasBalancingPoly`. -/
@[simp]
theorem map_lucasBalancingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (lucasBalancingPoly R n).map f = lucasBalancingPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [lucasBalancingPoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

/-- Algebraic evaluation of `lucasBalancingPoly R n` equals evaluation of
`lucasBalancingPoly S n`. -/
@[simp]
theorem aeval_lucasBalancingPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (n : ℕ) :
    Polynomial.aeval x (lucasBalancingPoly R n) = (lucasBalancingPoly S n).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_lucasBalancingPoly]

/-- `algebraMap` commutes with evaluating `lucasBalancingPoly`. -/
@[simp]
theorem algebraMap_eval_lucasBalancingPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : R) (n : ℕ) :
    algebraMap R S ((lucasBalancingPoly R n).eval x) =
      (lucasBalancingPoly S n).eval (algebraMap R S x) := by
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, aeval_lucasBalancingPoly]

/-! ### Balancing and Lucas-balancing numbers -/

section Numbers

/-- The `n`-th balancing number `B_n = B_n(1)`. -/
noncomputable def balancingNum (n : ℕ) : ℤ :=
  (balancingPoly ℤ n).eval 1

/-- Explicit definition of `balancingNum`. -/
theorem balancingNum_def (n : ℕ) : balancingNum n = (balancingPoly ℤ n).eval 1 :=
  rfl

/-- Base value `balancingNum 0 = 0`. -/
@[simp]
theorem balancingNum_zero : balancingNum 0 = 0 := by
  simp [balancingNum_def]

/-- Base value `balancingNum 1 = 1`. -/
@[simp]
theorem balancingNum_one : balancingNum 1 = 1 := by
  simp [balancingNum_def]

/-- Recurrence relation `balancingNum (n + 2) = 6 * balancingNum (n + 1) - balancingNum n`. -/
@[simp]
theorem balancingNum_add_two (n : ℕ) :
    balancingNum (n + 2) = 6 * balancingNum (n + 1) - balancingNum n := by
  simp [balancingNum_def, balancingPoly_add_two]

/-- Evaluating `balancingPoly R n` at `1` yields `(balancingNum n : R)`. -/
@[simp]
theorem eval_one_balancingPoly (R : Type*) [CommRing R] (n : ℕ) :
    (balancingPoly R n).eval 1 = (balancingNum n : R) := by
  have h := algebraMap_eval_balancingPoly (R := ℤ) (S := R) 1 n
  simpa [balancingNum_def] using h.symm

/-- The `n`-th Lucas-balancing number `C_n = C_n(1)`. -/
noncomputable def lucasBalancingNum (n : ℕ) : ℤ :=
  (lucasBalancingPoly ℤ n).eval 1

/-- Explicit definition of `lucasBalancingNum`. -/
theorem lucasBalancingNum_def (n : ℕ) :
    lucasBalancingNum n = (lucasBalancingPoly ℤ n).eval 1 :=
  rfl

/-- Base value `lucasBalancingNum 0 = 1`. -/
@[simp]
theorem lucasBalancingNum_zero : lucasBalancingNum 0 = 1 := by
  simp [lucasBalancingNum_def]

/-- Base value `lucasBalancingNum 1 = 3`. -/
@[simp]
theorem lucasBalancingNum_one : lucasBalancingNum 1 = 3 := by
  simp [lucasBalancingNum_def]

/-- Recurrence relation
`lucasBalancingNum (n + 2) = 6 * lucasBalancingNum (n + 1) - lucasBalancingNum n`. -/
@[simp]
theorem lucasBalancingNum_add_two (n : ℕ) :
    lucasBalancingNum (n + 2) = 6 * lucasBalancingNum (n + 1) - lucasBalancingNum n := by
  simp [lucasBalancingNum_def, lucasBalancingPoly_add_two]

/-- Evaluating `lucasBalancingPoly R n` at `1` yields `(lucasBalancingNum n : R)`. -/
@[simp]
theorem eval_one_lucasBalancingPoly (R : Type*) [CommRing R] (n : ℕ) :
    (lucasBalancingPoly R n).eval 1 = (lucasBalancingNum n : R) := by
  have h := algebraMap_eval_lucasBalancingPoly (R := ℤ) (S := R) 1 n
  simpa [lucasBalancingNum_def] using h.symm

end Numbers

/-! ### Chebyshev and Lucas-sequence connections -/

section ChebyshevAndLucas

/-- Balancing polynomials express as Chebyshev polynomials of the second kind via
`B_n(x) = U_{n - 1}(3 x)`. -/
theorem balancingPoly_eq_chebyshev_U (R : Type*) [CommRing R] (n : ℕ) :
    balancingPoly R n = (Polynomial.Chebyshev.U R ((n : ℤ) - 1)).comp (3 * Polynomial.X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hU := Polynomial.Chebyshev.U_add_two R ((n : ℤ) - 1)
    have hidx1 : ((n : ℤ) - 1) + 2 = ((n + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hidx2 : ((n : ℤ) - 1) + 1 = ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hidx1, hidx2] at hU
    rw [balancingPoly_add_two, ih0, ih1, hU]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
    ring

/-- Lucas-balancing polynomials express as Chebyshev polynomials of the first kind via
`C_n(x) = T_n(3 x)`. -/
theorem lucasBalancingPoly_eq_chebyshev_T (R : Type*) [CommRing R] (n : ℕ) :
    lucasBalancingPoly R n = (Polynomial.Chebyshev.T R n).comp (3 * Polynomial.X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hT := Polynomial.Chebyshev.T_add_two R (n : ℤ)
    have hidx1 : (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have hidx2 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx1, hidx2] at hT
    rw [lucasBalancingPoly_add_two, ih0, ih1, hT]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
    ring

/-- Evaluation of `balancingPoly R n` at `x` coincides with the Lucas sequence of the first kind
`U_n(6 x, 1)`. -/
theorem eval_balancingPoly_eq_lucasU {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (balancingPoly R n).eval x = LinearRecurrence.lucasU (6 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LinearRecurrence.lucasU_zero]
  | one => simp [LinearRecurrence.lucasU_one]
  | more n ih0 ih1 =>
    rw [balancingPoly_add_two, LinearRecurrence.lucasU_add_two]
    simp [ih0, ih1]

/-- Twice the evaluation of `lucasBalancingPoly R n` at `x` coincides with the Lucas sequence of
the second kind `V_n(6 x, 1)`. -/
theorem two_mul_eval_lucasBalancingPoly_eq_lucasV {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    2 * (lucasBalancingPoly R n).eval x = LinearRecurrence.lucasV (6 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LinearRecurrence.lucasV_zero]
  | one =>
    simp [LinearRecurrence.lucasV_one]
    ring
  | more n ih0 ih1 =>
    rw [lucasBalancingPoly_add_two, LinearRecurrence.lucasV_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      one_mul, ← ih0, ← ih1]
    ring

end ChebyshevAndLucas

/-! ### Characteristic roots and Binet formulas -/

section Binet

/-- The larger characteristic root `λ₁(x) = 3 x + √(9 x ^ 2 - 1)` of `t ^ 2 - 6 x t + 1 = 0`. -/
noncomputable def lambda1 (x : ℝ) : ℝ :=
  3 * x + √(9 * x ^ 2 - 1)

/-- Explicit definition of `lambda1`. -/
theorem lambda1_def (x : ℝ) : lambda1 x = 3 * x + √(9 * x ^ 2 - 1) :=
  rfl

/-- The smaller characteristic root `λ₂(x) = 3 x - √(9 x ^ 2 - 1)` of `t ^ 2 - 6 x t + 1 = 0`. -/
noncomputable def lambda2 (x : ℝ) : ℝ :=
  3 * x - √(9 * x ^ 2 - 1)

/-- Explicit definition of `lambda2`. -/
theorem lambda2_def (x : ℝ) : lambda2 x = 3 * x - √(9 * x ^ 2 - 1) :=
  rfl

/-- Sum of characteristic roots: `lambda1 x + lambda2 x = 6 * x`. -/
theorem lambda1_add_lambda2 (x : ℝ) : lambda1 x + lambda2 x = 6 * x := by
  rw [lambda1_def, lambda2_def]
  ring

/-- Difference of characteristic roots: `lambda1 x - lambda2 x = 2 * √(9 * x ^ 2 - 1)`. -/
theorem lambda1_sub_lambda2 (x : ℝ) : lambda1 x - lambda2 x = 2 * √(9 * x ^ 2 - 1) := by
  rw [lambda1_def, lambda2_def]
  ring

/-- Product of characteristic roots: `lambda1 x * lambda2 x = 1` for `1 / 3 ≤ x`. -/
theorem lambda1_mul_lambda2 {x : ℝ} (hx : 1 / 3 ≤ x) : lambda1 x * lambda2 x = 1 := by
  have hsq : √(9 * x ^ 2 - 1) ^ 2 = 9 * x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [lambda1_def, lambda2_def]
  linear_combination -hsq

/-- Sum of squares of characteristic roots:
`lambda1 x ^ 2 + lambda2 x ^ 2 = 36 * x ^ 2 - 2` for `1 / 3 ≤ x`. -/
theorem lambda1_sq_add_lambda2_sq {x : ℝ} (hx : 1 / 3 ≤ x) :
    lambda1 x ^ 2 + lambda2 x ^ 2 = 36 * x ^ 2 - 2 := by
  have hadd := lambda1_add_lambda2 x
  have hmul := lambda1_mul_lambda2 hx
  linear_combination (lambda1 x + lambda2 x + 6 * x) * hadd - 2 * hmul

/-- Lower bound `1 ≤ lambda1 x` for `1 / 3 ≤ x`. -/
theorem one_le_lambda1 {x : ℝ} (hx : 1 / 3 ≤ x) : 1 ≤ lambda1 x := by
  have hsqrt : 0 ≤ √(9 * x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith [lambda1_def x]

/-- Positivity `0 < lambda1 x` for `1 / 3 ≤ x`. -/
theorem lambda1_pos {x : ℝ} (hx : 1 / 3 ≤ x) : 0 < lambda1 x :=
  lt_of_lt_of_le zero_lt_one (one_le_lambda1 hx)

/-- Positivity `0 < lambda2 x` for `1 / 3 ≤ x`. -/
theorem lambda2_pos {x : ℝ} (hx : 1 / 3 ≤ x) : 0 < lambda2 x := by
  have hmul := lambda1_mul_lambda2 hx
  have h1 := lambda1_pos hx
  nlinarith

/-- Reciprocal relation `(lambda1 x)⁻¹ = lambda2 x` for `1 / 3 ≤ x`. -/
theorem lambda1_inv {x : ℝ} (hx : 1 / 3 ≤ x) : (lambda1 x)⁻¹ = lambda2 x :=
  inv_eq_of_mul_eq_one_right (lambda1_mul_lambda2 hx)

/-- Strict lower bound `1 < lambda1 x` for `1 / 3 < x`. -/
theorem one_lt_lambda1 {x : ℝ} (hx : 1 / 3 < x) : 1 < lambda1 x := by
  have hsqrt : 0 ≤ √(9 * x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith [lambda1_def x]

/-- Strict upper bound `lambda2 x < 1` for `1 / 3 < x`. -/
theorem lambda2_lt_one {x : ℝ} (hx : 1 / 3 < x) : lambda2 x < 1 := by
  rw [← lambda1_inv hx.le]
  exact inv_lt_one_of_one_lt₀ (one_lt_lambda1 hx)

/-- Non-strict upper bound `lambda2 x ≤ 1` for `1 / 3 ≤ x`. -/
theorem lambda2_le_one {x : ℝ} (hx : 1 / 3 ≤ x) : lambda2 x ≤ 1 := by
  rw [← lambda1_inv hx]
  exact inv_le_one_of_one_le₀ (one_le_lambda1 hx)

/-- Strict separation `lambda2 x < lambda1 x` for `1 / 3 < x`. -/
theorem lambda2_lt_lambda1 {x : ℝ} (hx : 1 / 3 < x) : lambda2 x < lambda1 x :=
  (lambda2_lt_one hx).trans (one_lt_lambda1 hx)

/-- Non-strict ordering `lambda2 x ≤ lambda1 x` for `1 / 3 ≤ x`. -/
theorem lambda2_le_lambda1 {x : ℝ} (hx : 1 / 3 ≤ x) : lambda2 x ≤ lambda1 x :=
  (lambda2_le_one hx).trans (one_le_lambda1 hx)

/-- Degenerate evaluation of balancing polynomials at `x = 1 / 3`: `B_n(1 / 3) = n`. -/
theorem eval_balancingPoly_one_third (n : ℕ) : (balancingPoly ℝ n).eval (1 / 3 : ℝ) = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [balancingPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ih0, ih1, Nat.cast_add, Nat.cast_ofNat]
    ring

/-- Degenerate evaluation of Lucas-balancing polynomials at `x = 1 / 3`: `C_n(1 / 3) = 1`. -/
theorem eval_lucasBalancingPoly_one_third (n : ℕ) :
    (lucasBalancingPoly ℝ n).eval (1 / 3 : ℝ) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [lucasBalancingPoly_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    norm_num
  | more n ih0 ih1 =>
    simp only [lucasBalancingPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ih0, ih1]
    norm_num

/-- Division-free Binet formula for balancing polynomials for `1 / 3 ≤ x`. -/
theorem lambda1_sub_lambda2_mul_eval_balancingPoly {x : ℝ} (hx : 1 / 3 ≤ x) (n : ℕ) :
    (lambda1 x - lambda2 x) * (balancingPoly ℝ n).eval x = lambda1 x ^ n - lambda2 x ^ n := by
  rw [eval_balancingPoly_eq_lucasU, ← lambda1_add_lambda2 x, ← lambda1_mul_lambda2 hx]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow (lambda1 x) (lambda2 x) n

/-- Binet formula for balancing polynomials:
`B_n(x) = (λ₁(x) ^ n - λ₂(x) ^ n) / (λ₁(x) - λ₂(x))` for `1 / 3 < x`. -/
theorem eval_balancingPoly_eq_binet {x : ℝ} (hx : 1 / 3 < x) (n : ℕ) :
    (balancingPoly ℝ n).eval x = (lambda1 x ^ n - lambda2 x ^ n) / (lambda1 x - lambda2 x) := by
  have hne : lambda1 x - lambda2 x ≠ 0 := sub_ne_zero.mpr (lambda2_lt_lambda1 hx).ne'
  rw [eq_div_iff hne, mul_comm, lambda1_sub_lambda2_mul_eval_balancingPoly hx.le n]

/-- Binet formula for Lucas-balancing polynomials:
`C_n(x) = (λ₁(x) ^ n + λ₂(x) ^ n) / 2` for `1 / 3 ≤ x`. -/
theorem eval_lucasBalancingPoly_eq_binet {x : ℝ} (hx : 1 / 3 ≤ x) (n : ℕ) :
    (lucasBalancingPoly ℝ n).eval x = (lambda1 x ^ n + lambda2 x ^ n) / 2 := by
  have hV := two_mul_eval_lucasBalancingPoly_eq_lucasV x n
  rw [← lambda1_add_lambda2 x, ← lambda1_mul_lambda2 hx,
    LinearRecurrence.lucasV_eq_add_pow] at hV
  linarith

/-- Magnitude bound `|(balancingPoly ℝ n).eval x| ≤ lambda1 x ^ n / (lambda1 x - lambda2 x)`
for `1 / 3 < x`. -/
theorem abs_eval_balancingPoly_le {x : ℝ} (hx : 1 / 3 < x) (n : ℕ) :
    |(balancingPoly ℝ n).eval x| ≤ lambda1 x ^ n / (lambda1 x - lambda2 x) := by
  rw [eval_balancingPoly_eq_binet hx n]
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have hdiff : 0 < lambda1 x - lambda2 x := sub_pos.mpr (lambda2_lt_lambda1 hx)
  have hpow : lambda2 x ^ n ≤ lambda1 x ^ n :=
    pow_le_pow_left₀ h2pos.le (lambda2_lt_lambda1 hx).le n
  have hnonneg : 0 ≤ (lambda1 x ^ n - lambda2 x ^ n) / (lambda1 x - lambda2 x) :=
    div_nonneg (sub_nonneg.mpr hpow) hdiff.le
  rw [abs_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg h2pos.le n)) hdiff.le

/-- Magnitude bound `|(lucasBalancingPoly ℝ n).eval x| ≤ lambda1 x ^ n` for `1 / 3 ≤ x`. -/
theorem abs_eval_lucasBalancingPoly_le {x : ℝ} (hx : 1 / 3 ≤ x) (n : ℕ) :
    |(lucasBalancingPoly ℝ n).eval x| ≤ lambda1 x ^ n := by
  rw [eval_lucasBalancingPoly_eq_binet hx n]
  have h1pos : 0 < lambda1 x := lambda1_pos hx
  have h2pos : 0 < lambda2 x := lambda2_pos hx
  have hpow : lambda2 x ^ n ≤ lambda1 x ^ n :=
    pow_le_pow_left₀ h2pos.le (lambda2_le_lambda1 hx) n
  have hnonneg : 0 ≤ (lambda1 x ^ n + lambda2 x ^ n) / 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  linarith

end Binet

/-! ### Fibonacci/Lucas Binet formulas, balancing specializations, Catalan identities, and bounds -/

section FibonacciAndLucas

/-- Binet formula for companion Lucas numbers in `ℝ`:
`L_n = φ ^ n + ψ ^ n`. -/
theorem coe_lucas_eq_goldenRatio_add_goldenConj (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hlin : (Nat.lucas n : ℝ) = 2 * (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_fib_succ n)
    push_cast at h
    linarith
  have hsqrt : √5 ≠ 0 := by positivity
  have hphi : 2 * Real.goldenRatio - 1 = √5 := by
    rw [Real.goldenRatio]
    ring
  have hpsi : 2 * Real.goldenConj - 1 = -√5 := by
    rw [Real.goldenConj]
    ring
  rw [hlin, Real.coe_fib_eq (n + 1), Real.coe_fib_eq n, pow_succ, pow_succ, eq_comm, ← sub_eq_zero]
  calc
    Real.goldenRatio ^ n + Real.goldenConj ^ n -
        (2 * ((Real.goldenRatio ^ n * Real.goldenRatio -
          Real.goldenConj ^ n * Real.goldenConj) / √5) -
          (Real.goldenRatio ^ n - Real.goldenConj ^ n) / √5)
      = (Real.goldenRatio ^ n * (√5 - (2 * Real.goldenRatio - 1)) +
          Real.goldenConj ^ n * (√5 + (2 * Real.goldenConj - 1))) / √5 := by
        field_simp
        ring
    _ = 0 := by rw [hphi, hpsi]; simp

/-- Even-index Binet formula for Lucas numbers:
`L_{2m} = φ ^ (2m) + φ⁻¹ ^ (2m)`. -/
theorem coe_lucas_eq_goldenRatio_even (m : ℕ) :
    (Nat.lucas (2 * m) : ℝ) = Real.goldenRatio ^ (2 * m) + Real.goldenRatio⁻¹ ^ (2 * m) := by
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have heven : (-Real.goldenRatio⁻¹) ^ (2 * m) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [coe_lucas_eq_goldenRatio_add_goldenConj, hpsi, heven]

/-- Odd-index Binet formula for Lucas numbers:
`L_{2m + 1} = φ ^ (2m + 1) - φ⁻¹ ^ (2m + 1)`. -/
theorem coe_lucas_eq_goldenRatio_odd (m : ℕ) :
    (Nat.lucas (2 * m + 1) : ℝ) =
      Real.goldenRatio ^ (2 * m + 1) - Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have hodd : (-Real.goldenRatio⁻¹) ^ (2 * m + 1) = -(Real.goldenRatio⁻¹ ^ (2 * m + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
  rw [coe_lucas_eq_goldenRatio_add_goldenConj, hpsi, hodd, ← sub_eq_add_neg]

private theorem coe_fib_even (m : ℕ) :
    (Nat.fib (2 * m) : ℝ) =
      (Real.goldenRatio ^ (2 * m) - Real.goldenRatio⁻¹ ^ (2 * m)) / √5 := by
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have heven : (-Real.goldenRatio⁻¹) ^ (2 * m) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [Real.coe_fib_eq, hpsi, heven]

private theorem coe_fib_odd (m : ℕ) :
    (Nat.fib (2 * m + 1) : ℝ) =
      (Real.goldenRatio ^ (2 * m + 1) + Real.goldenRatio⁻¹ ^ (2 * m + 1)) / √5 := by
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have hodd : (-Real.goldenRatio⁻¹) ^ (2 * m + 1) = -(Real.goldenRatio⁻¹ ^ (2 * m + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
  rw [Real.coe_fib_eq, hpsi, hodd, sub_neg_eq_add]

private theorem lambda1_add_inv_div_six {a : ℝ} (ha : 1 ≤ a) :
    lambda1 ((a + a⁻¹) / 6) = a := by
  have ha0 : a ≠ 0 := by linarith
  have hainv : a⁻¹ ≤ a := (inv_le_one_of_one_le₀ ha).trans ha
  have hsq : 9 * ((a + a⁻¹) / 6) ^ 2 - 1 = ((a - a⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  rw [lambda1_def, hsq, Real.sqrt_sq (by linarith)]
  ring

/-- Characteristic root evaluation at `L_{2m} / 6`: `λ₁(L_{2m} / 6) = φ ^ (2m)`. -/
theorem lambda1_lucas_even_div_six (m : ℕ) :
    lambda1 ((Nat.lucas (2 * m) : ℝ) / 6) = Real.goldenRatio ^ (2 * m) := by
  rw [coe_lucas_eq_goldenRatio_even, inv_pow]
  exact lambda1_add_inv_div_six (one_le_pow₀ Real.one_lt_goldenRatio.le)

/-- Characteristic root evaluation at `√5 / 6 * F_{2m + 1}`:
`λ₁(√5 / 6 * F_{2m + 1}) = φ ^ (2m + 1)`. -/
theorem lambda1_sqrt_five_mul_fib_odd_div_six (m : ℕ) :
    lambda1 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) = Real.goldenRatio ^ (2 * m + 1) := by
  have hsqrt : √5 ≠ 0 := by positivity
  have harg :
      √5 / 6 * (Nat.fib (2 * m + 1) : ℝ) =
        (Real.goldenRatio ^ (2 * m + 1) + (Real.goldenRatio ^ (2 * m + 1))⁻¹) / 6 := by
    rw [coe_fib_odd, inv_pow]
    field_simp
  rw [harg]
  exact lambda1_add_inv_div_six (one_le_pow₀ Real.one_lt_goldenRatio.le)

/-- Lower bound `1 / 3 < L_{2m} / 6` for `1 ≤ m`. -/
theorem one_third_lt_lucas_even_div_six {m : ℕ} (hm : 1 ≤ m) :
    (1 / 3 : ℝ) < (Nat.lucas (2 * m) : ℝ) / 6 := by
  have hL : 3 ≤ Nat.lucas (2 * m) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · rw [Nat.lucas_two]
    · have hlt : Nat.lucas 2 < Nat.lucas (2 * m) :=
        Nat.lucas_strictMonoOn (by simp) (by simp; omega) (by omega)
      rw [Nat.lucas_two] at hlt
      exact hlt.le
  have hLr : (3 : ℝ) ≤ (Nat.lucas (2 * m) : ℝ) := by exact_mod_cast hL
  linarith

/-- Non-strict lower bound `1 / 3 ≤ L_{2m} / 6` for all `m : ℕ`. -/
theorem one_third_le_lucas_even_div_six (m : ℕ) :
    (1 / 3 : ℝ) ≤ (Nat.lucas (2 * m) : ℝ) / 6 := by
  cases m with
  | zero => norm_num [Nat.lucas_zero]
  | succ k => exact (one_third_lt_lucas_even_div_six (Nat.succ_pos k)).le

/-- Strict lower bound `1 / 3 < √5 / 6 * F_{2m + 1}` for all `m : ℕ`. -/
theorem one_third_lt_sqrt_five_mul_fib_odd_div_six (m : ℕ) :
    (1 / 3 : ℝ) < √5 / 6 * (Nat.fib (2 * m + 1) : ℝ) := by
  have hfib : (1 : ℝ) ≤ Nat.fib (2 * m + 1) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have h2 : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith

/-- Division-free form of the even Fibonacci specialization:
`F_{2m} * B_n(L_{2m} / 6) = F_{2mn}`. -/
theorem fib_two_mul_mul_eval_balancingPoly (m n : ℕ) :
    (Nat.fib (2 * m) : ℝ) * (balancingPoly ℝ n).eval ((Nat.lucas (2 * m) : ℝ) / 6) =
      Nat.fib (2 * m * n) := by
  have hx := one_third_le_lucas_even_div_six m
  have h1 := lambda1_lucas_even_div_six m
  have h2 : lambda2 ((Nat.lucas (2 * m) : ℝ) / 6) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [← lambda1_inv hx, h1, inv_pow]
  have hbin := lambda1_sub_lambda2_mul_eval_balancingPoly hx n
  rw [h1, h2, ← pow_mul, ← pow_mul, mul_assoc 2 m n] at hbin
  rw [coe_fib_even m, div_mul_eq_mul_div, hbin, mul_assoc 2 m n, coe_fib_even (m * n)]

/-- Even Fibonacci specialization of balancing polynomials for `1 ≤ m`:
`B_n(L_{2m} / 6) = F_{2mn} / F_{2m}`. -/
theorem eval_lucas_div_six_balancingPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (balancingPoly ℝ n).eval ((Nat.lucas (2 * m) : ℝ) / 6) =
      (Nat.fib (2 * m * n) : ℝ) / Nat.fib (2 * m) := by
  have hfib_ne : (Nat.fib (2 * m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  rw [eq_div_iff hfib_ne, mul_comm, fib_two_mul_mul_eval_balancingPoly]

/-- Even Lucas specialization of Lucas-balancing polynomials:
`C_n(L_{2m} / 6) = L_{2mn} / 2`. -/
theorem eval_lucas_div_six_lucasBalancingPoly (m n : ℕ) :
    (lucasBalancingPoly ℝ n).eval ((Nat.lucas (2 * m) : ℝ) / 6) =
      (Nat.lucas (2 * m * n) : ℝ) / 2 := by
  have hx := one_third_le_lucas_even_div_six m
  have h1 := lambda1_lucas_even_div_six m
  have h2 : lambda2 ((Nat.lucas (2 * m) : ℝ) / 6) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [← lambda1_inv hx, h1, inv_pow]
  rw [eval_lucasBalancingPoly_eq_binet hx n, h1, h2, ← pow_mul, ← pow_mul, mul_assoc 2 m n,
    coe_lucas_eq_goldenRatio_even (m * n)]

/-- Odd-index specialization of balancing polynomials:
`B_{2n + 1}(√5 / 6 * F_{2m + 1}) = L_{(2m + 1)(2n + 1)} / L_{2m + 1}`. -/
theorem eval_sqrt_five_div_six_fib_odd_balancingPoly (m n : ℕ) :
    (balancingPoly ℝ (2 * n + 1)).eval (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
      (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) / Nat.lucas (2 * m + 1) := by
  have hx := one_third_lt_sqrt_five_mul_fib_odd_div_six m
  have h1 := lambda1_sqrt_five_mul_fib_odd_div_six m
  have h2 : lambda2 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
      Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
    rw [← lambda1_inv hx.le, h1, inv_pow]
  have hprod : (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 := by ring
  rw [eval_balancingPoly_eq_binet hx, h1, h2, ← pow_mul, ← pow_mul, hprod,
    ← coe_lucas_eq_goldenRatio_odd (2 * m * n + m + n), ← coe_lucas_eq_goldenRatio_odd m]

/-- Odd-index specialization of Lucas-balancing polynomials:
`C_{2n + 1}(√5 / 6 * F_{2m + 1}) = √5 / 2 * F_{(2m + 1)(2n + 1)}`. -/
theorem eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly (m n : ℕ) :
    (lucasBalancingPoly ℝ (2 * n + 1)).eval (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
      √5 / 2 * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) := by
  have hx := one_third_lt_sqrt_five_mul_fib_odd_div_six m
  have h1 := lambda1_sqrt_five_mul_fib_odd_div_six m
  have h2 : lambda2 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
      Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
    rw [← lambda1_inv hx.le, h1, inv_pow]
  have hprod : (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 := by ring
  rw [eval_lucasBalancingPoly_eq_binet hx.le, h1, h2, ← pow_mul, ← pow_mul, hprod,
    coe_fib_odd (2 * m * n + m + n), ← hprod]
  have hsqrt : √5 ≠ 0 := by positivity
  field_simp

/-- Catalan identity `F_{2m + 2} ^ 2 + 1 = F_{2m + 3} * F_{2m + 1}` in `ℕ`. -/
theorem fib_two_mul_add_two_sq_add_one (m : ℕ) :
    Nat.fib (2 * m + 2) ^ 2 + 1 = Nat.fib (2 * m + 3) * Nat.fib (2 * m + 1) := by
  have h := Nat.fib_sq_sub_fib_add_mul_fib_sub (n := 2 * m + 2) (r := 1) (by omega)
  rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega,
    show 2 * m + 2 - 1 = 2 * m + 1 by omega] at h
  have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hpow, Nat.fib_one] at h
  norm_num at h
  zify
  linarith

/-- Catalan identity `F_{2m + 2} ^ 2 - 1 = F_{2m + 4} * F_{2m}` in `ℤ`. -/
theorem fib_two_mul_add_two_sq_sub_one (m : ℕ) :
    (Nat.fib (2 * m + 2) : ℤ) ^ 2 - 1 = Nat.fib (2 * m + 4) * Nat.fib (2 * m) := by
  have h := Nat.fib_sq_sub_fib_add_mul_fib_sub (n := 2 * m + 2) (r := 2) (by omega)
  rw [show 2 * m + 2 + 2 = 2 * m + 4 by omega,
    show 2 * m + 2 - 2 = 2 * m by omega] at h
  have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hpow, Nat.fib_two] at h
  norm_num at h
  linarith

/-- Growth bound `φ ^ (2m) < F_{2m + 2}` for `1 ≤ m`. -/
theorem goldenRatio_pow_even_lt_fib_two_mul_add_two {m : ℕ} (hm : 1 ≤ m) :
    Real.goldenRatio ^ (2 * m) < (Nat.fib (2 * m + 2) : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  have hpow : Real.goldenRatio ^ (2 * m) =
      Real.goldenRatio * Nat.fib (2 * k + 2) + Nat.fib (2 * k + 1) := by
    rw [show 2 * m = (2 * k + 1) + 1 by omega]
    exact (Real.goldenRatio_mul_fib_succ_add_fib (2 * k + 1)).symm
  rw [hpow]
  have hfib_pos : (0 : ℝ) < Nat.fib (2 * k + 2) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hlt := mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hfib_pos
  have hfib1 : (Nat.fib (2 * k + 3) : ℝ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * k + 1)
  have hfib2 : (Nat.fib (2 * m + 2) : ℝ) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
    rw [show 2 * m + 2 = (2 * k + 2) + 2 by omega]
    exact_mod_cast Nat.fib_add_two (n := 2 * k + 2)
  linarith

/-- Growth bound `φ ^ (2m + 1) < F_{2m + 3}` for all `m : ℕ`. -/
theorem goldenRatio_pow_odd_lt_fib_odd_add_two (m : ℕ) :
    Real.goldenRatio ^ (2 * m + 1) < (Nat.fib (2 * m + 3) : ℝ) := by
  rw [← Real.goldenRatio_mul_fib_succ_add_fib (2 * m)]
  have hfib_pos : (0 : ℝ) < Nat.fib (2 * m + 1) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hlt := mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hfib_pos
  have hfib1 : (Nat.fib (2 * m + 2) : ℝ) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * m)
  have hfib2 : (Nat.fib (2 * m + 3) : ℝ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * m + 1)
  linarith

/-- Even Lucas lower bound `φ ^ (2m) < L_{2m}` for all `m : ℕ`. -/
theorem goldenRatio_pow_lt_lucas_even (m : ℕ) :
    Real.goldenRatio ^ (2 * m) < (Nat.lucas (2 * m) : ℝ) := by
  rw [coe_lucas_eq_goldenRatio_even]
  have hinv : 0 < Real.goldenRatio⁻¹ ^ (2 * m) :=
    pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  linarith

/-- Odd-power Lucas upper comparison `φ ^ (2m + 1) < L_{2m + 2}` for all `m : ℕ`. -/
theorem goldenRatio_pow_odd_lt_lucas_succ (m : ℕ) :
    Real.goldenRatio ^ (2 * m + 1) < (Nat.lucas (2 * m + 2) : ℝ) := by
  have hlt1 : Real.goldenRatio ^ (2 * m + 1) < Real.goldenRatio ^ (2 * m + 2) := by
    have hpos : 0 < Real.goldenRatio ^ (2 * m + 1) := pow_pos Real.goldenRatio_pos _
    simpa [pow_succ] using lt_mul_of_one_lt_right hpos Real.one_lt_goldenRatio
  exact hlt1.trans (goldenRatio_pow_lt_lucas_even (m + 1))

/-- Odd Lucas upper bound `L_{2m + 1} < φ ^ (2m + 1)` for all `m : ℕ`. -/
theorem lucas_odd_lt_goldenRatio_pow_odd (m : ℕ) :
    (Nat.lucas (2 * m + 1) : ℝ) < Real.goldenRatio ^ (2 * m + 1) := by
  rw [coe_lucas_eq_goldenRatio_odd]
  have hinv : 0 < Real.goldenRatio⁻¹ ^ (2 * m + 1) :=
    pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  linarith

end FibonacciAndLucas

end Papers.arxiv_2207_09451

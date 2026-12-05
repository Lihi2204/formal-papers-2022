module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.DoubleFactorial
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rising Factorials, Extended Odd Double Factorials, and Golden-Ratio Identities

This module develops the algebraic and special-function foundations for the polynomial,
double-factorial, rising-factorial, and Fibonacci–Lucas identities of Paweł J. Szabłowski
(`arXiv:2206.02201`). Building on `ascPochhammer`, `Ring.choose`, `Complex.Gamma`,
`Int.doubleFactorial`, `Nat.fib`, `Nat.lucas`, and `LinearRecurrence.lucasU`/`lucasV`, we
establish:

1. Evaluations of `ascPochhammer` at `1` and `1 / 2`, the rising-factorial Chu–Vandermonde
   identity, additive index splitting, and iterated forward finite-difference formulas.
2. The integer-order rising factorial `zPochhammer` over division rings and fields, its
   `Complex.Gamma` quotient representation away from nonpositive-integer poles (together with a
   counterexample at `x = -2`, `n = 1` illustrating the full pole set), the pole-exclusion
   predicate `ZNonpole`, ratio laws, and iterated forward finite differences in terms of
   `Ring.choose`.
3. The rational-valued extended odd double factorial `oddDoubleFactorial` representing
   `(2k - 1)!!` for all `k : ℤ`, its bridge to `Int.doubleFactorial` on `ℕ`, its linear recurrence,
   and its connection to `zPochhammer (1 / 2) k` over characteristic-zero fields.
4. Compatibility between `Nat.lucas` and `LinearRecurrence.lucasV 1 (-1)`, golden-ratio power
   expansions in `ℝ`, and rational linear independence of `{1, √5}`.

## Main declarations

* `ascPochhammer_eval_one_eq_factorial`, `ascPochhammer_eval_one_half`,
  `ascPochhammer_eval_add`, `ascPochhammer_eval_add_right`,
  `sum_neg_one_pow_choose_mul_ascPochhammer_shift`,
  `ascPochhammer_mul_sum_neg_one_pow_choose_mul_ascPochhammer_shift`: evaluations,
  Chu–Vandermonde identity, index splitting, and iterated finite differences for `ascPochhammer`.
* `zPochhammer`, `ZNonpole`, `zPochhammer_ne_zero_iff`, `zPochhammer_ne_zero`,
  `zPochhammer_eq_Gamma_div`, `zPochhammer_natCast_eq_Gamma_div`,
  `ascPochhammer_eval_eq_Gamma_div`, `ascPochhammer_ne_Gamma_div_at_neg_two`,
  `tendsto_norm_Gamma_nhdsNE_neg_two`,
  `zPochhammer_add_div_zPochhammer_natCast`, `zPochhammer_div_zPochhammer_natCast`,
  `zPochhammer_add_one_sub`, `sum_neg_one_pow_choose_mul_zPochhammer_shift`:
  integer-order rising factorial, `Complex.Gamma` quotient representation and pole counterexample,
  ratio identities, and single-step and iterated forward differences.
* `oddDoubleFactorial`, `oddDoubleFactorial_natCast`, `oddDoubleFactorial_neg_one`,
  `oddDoubleFactorial_add_one`, `oddDoubleFactorial_ne_zero`, `zNonpole_one_half`,
  `zNonpole_one_half_add_natCast`, `zPochhammer_one_half_ne_zero`,
  `zPochhammer_one_half`: extended odd double factorial `(2k - 1)!!` on `ℤ` and half-integer
  evaluations of `zPochhammer`.
* `cast_lucas_eq_lucasV`, `one_add_sqrt_five_div_two_pow`, `one_add_sqrt_five_pow`,
  `sqrt_five_sub_one_div_two_pow`, `eq_and_eq_of_add_mul_sqrt_five_eq` (together with
  re-exported `Nat.lucas` and `Nat.lucas_sq_sub_five_mul_fib_sq`): Lucas-sequence bridge,
  golden-ratio power identities, and `ℚ`-linear independence of `1` and `√5`.

## Source correspondence

* `main.tex`:
  * Section 2, p. 2 (lines 95, 101–112): `zPochhammer`, `zPochhammer_eq_Gamma_div`,
    `ascPochhammer_eval_eq_Gamma_div`, `ascPochhammer_ne_Gamma_div_at_neg_two`,
    `tendsto_norm_Gamma_nhdsNE_neg_two`,
    `ascPochhammer_eval_one_eq_factorial`, `ascPochhammer_eval_one_half`,
    `oddDoubleFactorial`.
  * Section 2, `\label{Ex1}` (lines 130–136, 248–253): `ZNonpole`,
    `zPochhammer_add_div_zPochhammer_natCast`, `zPochhammer_add_one_sub`,
    `sum_neg_one_pow_choose_mul_zPochhammer_shift`,
    `sum_neg_one_pow_choose_mul_ascPochhammer_shift`,
    `ascPochhammer_mul_sum_neg_one_pow_choose_mul_ascPochhammer_shift`,
    `zPochhammer_one_half`.
  * Section 2, Remark 2 & Corollary 1 (lines 186–190, 384–417): `cast_lucas_eq_lucasV`,
    `Nat.lucas_sq_sub_five_mul_fib_sq`, `one_add_sqrt_five_div_two_pow`,
    `one_add_sqrt_five_pow`, `sqrt_five_sub_one_div_two_pow`,
    `eq_and_eq_of_add_mul_sqrt_five_eq`.
  * Section 2, Remark 8(i) (lines 340–342) & Section 3.2 (lines 901–902):
    `ascPochhammer_eval_add`, `ascPochhammer_eval_add_right`.

## Formalization notes

* Formalization note on Section 2, p. 2 (line 105–106): the display `(x)^{(n)} = Γ(x + n) / Γ(x)`
  is stated informally for `x ≠ 0`; since Euler's Gamma function has simple poles at all
  nonpositive integers `-(k : ℂ)` (`k : ℕ`), `ascPochhammer_eval_eq_Gamma_div` and
  `zPochhammer_eq_Gamma_div` guard away from `{-k | k : ℕ}`,
  `ascPochhammer_ne_Gamma_div_at_neg_two` records that at `x = -2 ≠ 0` and `n = 1` the
  unrestricted quotient differs from `(ascPochhammer ℂ 1).eval (-2)`, and
  `tendsto_norm_Gamma_nhdsNE_neg_two` witnesses the pole blow-up `‖Complex.Gamma z‖ → ∞` as
  `z → -2` (`z ≠ -2`).
-/

@[expose] public section

namespace Papers.arxiv_2206_02201

open Polynomial

open scoped Nat

/-! ### General Pascal recurrence for higher-order forward differences -/

private lemma sum_neg_one_pow_choose_succ {R : Type*} [Ring R] (f : ℕ → R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - j) * ((n + 1).choose j : R) * f j =
      ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * (f (j + 1) - f j) := by
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (n - k) * ((n.choose k : R) + (n.choose (k + 1) : R)) * f (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * f (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose (k + 1) : R) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, add_mul]
  rw [hsplit, add_assoc]
  have hshift :
      (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose (k + 1) : R) * f (k + 1)) +
          (-1 : R) ^ (n + 1) * f 0 =
        -∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * f j := by
    rw [Finset.sum_range_succ _ n, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, Finset.sum_range_succ' _ n, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul, neg_mul]
    · rw [pow_succ, mul_neg_one, neg_mul]
  rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub]


/-! ### 1. Rising factorial evaluations, Chu–Vandermonde, and finite differences -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Evaluating the rising factorial `ascPochhammer R n` at `1` yields `(n.factorial : R)`. -/
theorem ascPochhammer_eval_one_eq_factorial (n : ℕ) :
    (ascPochhammer R n).eval 1 = (n.factorial : R) :=
  ascPochhammer_eval_one R n

/-- Additive index-splitting identity `(x)^{(m + n)} = (x)^{(m)} (x + m)^{(n)}` over any semiring
`R`. -/
theorem ascPochhammer_eval_add_right (x : R) (m n : ℕ) :
    (ascPochhammer R (m + n)).eval x =
      (ascPochhammer R m).eval x * (ascPochhammer R n).eval (x + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, mul_assoc,
      Nat.cast_add, add_assoc]

end Semiring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluating the rising factorial `ascPochhammer K n` at `1 / 2` over a characteristic-zero
field `K` gives `((2 * n - 1)!! : K) / 2 ^ n`. -/
theorem ascPochhammer_eval_one_half (n : ℕ) :
    (ascPochhammer K n).eval (1 / 2) = ((2 * (n : ℤ) - 1).doubleFactorial : K) / (2 : K) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : 2 * ((n + 1 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 1) + 2 := by push_cast; ring
    have hrec :
        ((2 * ((n + 1 : ℕ) : ℤ) - 1).doubleFactorial : K) =
          (2 * (n : K) + 1) * ((2 * (n : ℤ) - 1).doubleFactorial : K) := by
      rw [hidx, Int.cast_doubleFactorial_add_two (by omega)]; push_cast; ring
    rw [ascPochhammer_succ_eval, ih, hrec, pow_succ]
    field_simp; ring

end Field

section CommRing

variable {R : Type*} [CommRing R]

private lemma ascPochhammer_eval_succ_left (x : R) (n : ℕ) :
    (ascPochhammer R (n + 1)).eval x = x * (ascPochhammer R n).eval (x + 1) := by
  simpa [Nat.add_comm] using ascPochhammer_eval_add_right x 1 n

private lemma ascPochhammer_eval_add_one_sub (x : R) (k : ℕ) :
    (ascPochhammer R (k + 1)).eval (x + 1) - (ascPochhammer R (k + 1)).eval x =
      ((k + 1 : ℕ) : R) * (ascPochhammer R k).eval (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; push_cast; ring

/-- **Chu–Vandermonde identity for rising factorials.** Over any commutative ring `R`,
`∑ m ∈ Finset.range (n + 1), (n.choose m : R) * (β)^{(n - m)} * (α)^{(m)} = (α + β)^{(n)}`. -/
theorem ascPochhammer_eval_add (α β : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * (ascPochhammer R (n - m)).eval β * (ascPochhammer R m).eval α =
      (ascPochhammer R n).eval (α + β) := by
  induction n generalizing α β with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, mul_one]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            ((n.choose k : R) + (n.choose (k + 1) : R)) *
              (ascPochhammer R (n - k)).eval β * (ascPochhammer R (k + 1)).eval α) =
          (∑ k ∈ Finset.range (n + 1),
              (n.choose k : R) * (ascPochhammer R (n - k)).eval β *
                (ascPochhammer R (k + 1)).eval α) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : R) * (ascPochhammer R (n - k)).eval β *
                (ascPochhammer R (k + 1)).eval α := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, add_assoc]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (ascPochhammer R (n - k)).eval β *
              (ascPochhammer R (k + 1)).eval α =
          α * (ascPochhammer R n).eval (α + 1 + β) := by
      rw [← ih (α + 1) β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ascPochhammer_eval_succ_left α k]; ring
    have h2 :
        (∑ k ∈ Finset.range (n + 1),
            (n.choose (k + 1) : R) * (ascPochhammer R (n - k)).eval β *
              (ascPochhammer R (k + 1)).eval α) +
          (ascPochhammer R (n + 1)).eval β =
        β * (ascPochhammer R n).eval (α + (β + 1)) := by
      rw [Finset.sum_range_succ _ n, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
        add_zero, ← ih α (β + 1), Finset.sum_range_succ' _ n, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, mul_one,
        mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [show n - k = n - (k + 1) + 1 by omega, ascPochhammer_eval_succ_left β (n - (k + 1))]
        ring
      · rw [ascPochhammer_eval_succ_left β n]
    rw [h1, h2, ascPochhammer_eval_succ_left (α + β) n,
      show α + 1 + β = α + β + 1 by ring, show α + (β + 1) = α + β + 1 by ring]; ring

/-- **Iterated forward finite difference of `ascPochhammer`.** Over any commutative ring `R`, the
`n`-th forward difference of `j ↦ (x + j)^{(m)}` vanishes when `m < n` and equals
`n! * m.choose n * (x + n)^{(m - n)}` when `n ≤ m`. -/
theorem sum_neg_one_pow_choose_mul_ascPochhammer_shift (x : R) (m n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - j) * (n.choose j : R) * (ascPochhammer R m).eval (x + j) =
      if n ≤ m then (n.factorial : R) * (m.choose n : R) * (ascPochhammer R (m - n)).eval (x + n)
      else 0 := by
  induction n generalizing x m with
  | zero => simp
  | succ n ih =>
    rw [sum_neg_one_pow_choose_succ (fun j ↦ (ascPochhammer R m).eval (x + j)) n]
    cases m with
    | zero => simp
    | succ k =>
      have hstep :
          (∑ j ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - j) * (n.choose j : R) *
                ((ascPochhammer R (k + 1)).eval (x + ((j + 1 : ℕ) : R)) -
                  (ascPochhammer R (k + 1)).eval (x + (j : R)))) =
            ((k + 1 : ℕ) : R) *
              ∑ j ∈ Finset.range (n + 1),
                (-1 : R) ^ (n - j) * (n.choose j : R) *
                  (ascPochhammer R k).eval (x + 1 + j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hx1 : x + ((j + 1 : ℕ) : R) = x + (j : R) + 1 := by push_cast; ring
        have hx2 : x + (j : R) + 1 = x + 1 + (j : R) := by ring
        rw [hx1, ascPochhammer_eval_add_one_sub (x + (j : R)) k, hx2]
        ring
      rw [hstep, ih (x + 1) k]
      by_cases hnk : n ≤ k
      · have hnk' : n + 1 ≤ k + 1 := Nat.succ_le_succ hnk
        rw [ite_eq_left hnk, ite_eq_left hnk', Nat.succ_sub_succ_eq_sub,
          show x + 1 + (n : R) = x + ((n + 1 : ℕ) : R) by push_cast; ring]
        have hnat : (k + 1) * (n ! * k.choose n) = (n + 1)! * (k + 1).choose (n + 1) := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - n))
          have h1 := Nat.choose_mul_factorial_mul_factorial hnk
          have h2 := Nat.choose_mul_factorial_mul_factorial hnk'
          rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ k] at h2
          calc
            (k + 1) * (n ! * k.choose n) * (k - n)!
              = (k + 1) * (k.choose n * n ! * (k - n)!) := by ring
            _ = (k + 1) * k ! := by rw [h1]
            _ = (k + 1).choose (n + 1) * (n + 1)! * (k - n)! := h2.symm
            _ = (n + 1)! * (k + 1).choose (n + 1) * (k - n)! := by ring
        have hcast :
            ((k + 1 : ℕ) : R) * ((n ! : R) * (k.choose n : R)) =
              ((n + 1)! : R) * ((k + 1).choose (n + 1) : R) := by
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hnat
        calc
          ((k + 1 : ℕ) : R) *
              ((n ! : R) * (k.choose n : R) * (ascPochhammer R (k - n)).eval (x + ↑(n + 1)))
            = (((k + 1 : ℕ) : R) * ((n ! : R) * (k.choose n : R))) *
                (ascPochhammer R (k - n)).eval (x + ↑(n + 1)) := by ring
          _ = ((n + 1)! : R) * ((k + 1).choose (n + 1) : R) *
                (ascPochhammer R (k - n)).eval (x + ↑(n + 1)) := by rw [hcast, mul_assoc]
      · have hnk' : ¬ (n + 1 ≤ k + 1) := by omega
        rw [ite_eq_right hnk, ite_eq_right hnk', mul_zero]

/-- **Cleared-denominator alternating rising-factorial sum.** Over any commutative ring `R`,
multiplying the alternating binomial sum of `(x + j)^{(m)}` by `(x)^{(n)}` yields
`(-1) ^ n * n! * m.choose n * (x)^{(m)}` unconditionally for all `m, n : ℕ`. -/
theorem ascPochhammer_mul_sum_neg_one_pow_choose_mul_ascPochhammer_shift (x : R) (m n : ℕ) :
    (ascPochhammer R n).eval x *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : R) ^ j * (n.choose j : R) * (ascPochhammer R m).eval (x + j) =
      (-1 : R) ^ n * (n.factorial : R) * (m.choose n : R) * (ascPochhammer R m).eval x := by
  have hsign :
      ∑ j ∈ Finset.range (n + 1),
          (-1 : R) ^ j * (n.choose j : R) * (ascPochhammer R m).eval (x + j) =
        (-1 : R) ^ n *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - j) * (n.choose j : R) * (ascPochhammer R m).eval (x + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow : (-1 : R) ^ n * (-1 : R) ^ (n - j) = (-1 : R) ^ j := by
      have h1 : (-1 : R) ^ j * ((-1 : R) ^ (n - j) * (-1 : R) ^ (n - j)) = (-1 : R) ^ j := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      have hn_eq : (-1 : R) ^ n = (-1 : R) ^ j * (-1 : R) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hn_eq, mul_assoc, h1]
    calc
      (-1 : R) ^ j * (n.choose j : R) * (ascPochhammer R m).eval (x + j)
        = ((-1 : R) ^ n * (-1 : R) ^ (n - j)) * (n.choose j : R) *
            (ascPochhammer R m).eval (x + j) := by rw [hpow]
      _ = (-1 : R) ^ n *
            ((-1 : R) ^ (n - j) * (n.choose j : R) * (ascPochhammer R m).eval (x + j)) := by ring
  rw [hsign, sum_neg_one_pow_choose_mul_ascPochhammer_shift]
  split_ifs with hnm
  · have hmul :
        (ascPochhammer R n).eval x * (ascPochhammer R (m - n)).eval (x + n) =
          (ascPochhammer R m).eval x := by
      rw [← ascPochhammer_eval_add_right, Nat.add_sub_of_le hnm]
    calc
      (ascPochhammer R n).eval x *
          ((-1 : R) ^ n * ((n ! : R) * (m.choose n : R) * (ascPochhammer R (m - n)).eval (x + n)))
        = (-1 : R) ^ n * (n ! : R) * (m.choose n : R) *
            ((ascPochhammer R n).eval x * (ascPochhammer R (m - n)).eval (x + n)) := by ring
      _ = (-1 : R) ^ n * (n ! : R) * (m.choose n : R) * (ascPochhammer R m).eval x := by rw [hmul]
  · have hlt : m < n := not_le.mp hnm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    ring

end CommRing




/-- **Gamma-quotient representation of `ascPochhammer` over `ℂ`.** For every `x : ℂ` avoiding all
nonpositive integers (`∀ k : ℕ, x ≠ -k`) and every `n : ℕ`,
`(ascPochhammer ℂ n).eval x = Complex.Gamma (x + n) / Complex.Gamma x`. -/
theorem ascPochhammer_eval_eq_Gamma_div (x : ℂ) (n : ℕ) (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) :
    (ascPochhammer ℂ n).eval x = Complex.Gamma (x + n) / Complex.Gamma x := by
  have hGx : Complex.Gamma x ≠ 0 := Complex.Gamma_ne_zero hx
  induction n with
  | zero =>
    simp [div_self hGx]
  | succ n ih =>
    have hxn : x + (n : ℂ) ≠ 0 := by
      intro h0
      exact hx n (eq_neg_of_add_eq_zero_left h0)
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hxn]
    ring

/-- **Pole-set counterexample at `x = -2`, `n = 1`.** Although `(-2 : ℂ) ≠ 0`, Euler's Gamma
function has poles at `-1` and `-2` (where `Complex.Gamma` takes the totalized value `0`), so
`(ascPochhammer ℂ 1).eval (-2) = -2` differs from `Complex.Gamma (-2 + 1) / Complex.Gamma (-2)`. -/
theorem ascPochhammer_ne_Gamma_div_at_neg_two :
    (ascPochhammer ℂ 1).eval (-2) ≠ Complex.Gamma (-2 + 1) / Complex.Gamma (-2) := by
  have h1 : Complex.Gamma (-2 + 1) = 0 := by
    rw [show (-2 : ℂ) + 1 = -((1 : ℕ) : ℂ) by norm_num]
    exact Complex.Gamma_neg_nat_eq_zero 1
  have h2 : Complex.Gamma (-2) = 0 := by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num]
    exact Complex.Gamma_neg_nat_eq_zero 2
  rw [ascPochhammer_one, eval_X, h1, h2, zero_div]
  norm_num

open scoped Topology in
private lemma tendsto_add_two_mul_Gamma_nhdsNE_neg_two :
    Filter.Tendsto (fun z : ℂ ↦ (z + 2) * Complex.Gamma z)
      (nhdsWithin (-2) {-2}ᶜ) (nhds (1 / 2)) := by
  have hshift :
      Filter.Tendsto (fun z : ℂ ↦ z + 2) (nhdsWithin (-2) {-2}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : (-2 : ℂ) + 2 = 0 := by norm_num
      rw [← h0]
      exact Continuous.continuousWithinAt (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h
      exact hz (by linear_combination h)
  have hnum :
      Filter.Tendsto (fun z : ℂ ↦ (z + 2) * Complex.Gamma (z + 2))
        (nhdsWithin (-2) {-2}ᶜ) (nhds 1) :=
    Complex.tendsto_self_mul_Gamma_nhds_zero.comp hshift
  have hden : Filter.Tendsto (fun z : ℂ ↦ z * (z + 1)) (nhdsWithin (-2) {-2}ᶜ) (nhds 2) := by
    have hcont : ContinuousWithinAt (fun z : ℂ ↦ z * (z + 1)) {-2}ᶜ (-2) :=
      Continuous.continuousWithinAt (by fun_prop)
    have hval : (-2 : ℂ) * (-2 + 1) = 2 := by norm_num
    rwa [ContinuousWithinAt, hval] at hcont
  have hquot :
      Filter.Tendsto (fun z : ℂ ↦ ((z + 2) * Complex.Gamma (z + 2)) / (z * (z + 1)))
        (nhdsWithin (-2) {-2}ᶜ) (nhds (1 / 2)) :=
    hnum.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (-2 : ℂ) zero_lt_one)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hneg1 : z = -1 := eq_neg_of_add_eq_zero_left h
    rw [hneg1] at hz
    norm_num at hz
  have hG2 : Complex.Gamma (z + 2) = (z + 1) * (z * Complex.Gamma z) := by
    rw [show z + 2 = (z + 1) + 1 by ring, Complex.Gamma_add_one (z + 1) hz1,
      Complex.Gamma_add_one z hz0]
  rw [hG2]
  field_simp [hz0, hz1]

open scoped Topology in
/-- **Simple-pole blow-up witness for `Complex.Gamma` at `-2`.** As `z → -2` with `z ≠ -2`,
`‖Complex.Gamma z‖` diverges to `+∞` with residue `1 / 2` (since `(z + 2) * Γ(z) → 1 / 2`). -/
theorem tendsto_norm_Gamma_nhdsNE_neg_two :
    Filter.Tendsto (fun z : ℂ ↦ ‖Complex.Gamma z‖) (nhdsWithin (-2) {-2}ᶜ) Filter.atTop := by
  have hnorm_prod :
      Filter.Tendsto (fun z : ℂ ↦ ‖(z + 2) * Complex.Gamma z‖)
        (nhdsWithin (-2) {-2}ᶜ) (nhds (1 / 2 : ℝ)) := by
    have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [← h12]
    exact tendsto_add_two_mul_Gamma_nhdsNE_neg_two.norm
  have hnorm_shift :
      Filter.Tendsto (fun z : ℂ ↦ ‖z + 2‖)
        (nhdsWithin (-2) {-2}ᶜ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ‖(-2 : ℂ) + 2‖ = 0 := by norm_num
      rw [← h0]
      exact Continuous.continuousWithinAt (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      simp only [Set.mem_Ioi, norm_pos_iff, ne_eq]
      intro h
      exact hz (by linear_combination h)
  have hmul :
      Filter.Tendsto (fun z : ℂ ↦ ‖(z + 2) * Complex.Gamma z‖ * ‖z + 2‖⁻¹)
        (nhdsWithin (-2) {-2}ᶜ) Filter.atTop :=
    hnorm_prod.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      hnorm_shift.inv_tendsto_nhdsGT_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  have hne : ‖z + 2‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact hz (by linear_combination h)
  rw [norm_mul, mul_comm ‖z + 2‖ ‖Complex.Gamma z‖, mul_inv_cancel_right₀ hne]


/-! ### 2. Integer-order rising factorial `zPochhammer` and `ZNonpole` -/

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- **Integer-order rising factorial.** For `x : K` in a division ring and `m : ℤ`,
`zPochhammer x m` evaluates `(ascPochhammer K m.toNat).eval x` for `0 ≤ m` and
`((ascPochhammer K (-m).toNat).eval (x + m))⁻¹` for `m < 0`. -/
noncomputable def zPochhammer (x : K) (m : ℤ) : K :=
  if 0 ≤ m then (ascPochhammer K m.toNat).eval x
  else ((ascPochhammer K (-m).toNat).eval (x + m))⁻¹

/-- Definitional unfolding of `zPochhammer`. -/
theorem zPochhammer_def (x : K) (m : ℤ) :
    zPochhammer x m =
      if 0 ≤ m then (ascPochhammer K m.toNat).eval x
      else ((ascPochhammer K (-m).toNat).eval (x + m))⁻¹ :=
  rfl

/-- On nonnegative integer orders `(n : ℤ)`, `zPochhammer` agrees with `ascPochhammer`. -/
@[simp, grind =]
theorem zPochhammer_natCast (x : K) (n : ℕ) :
    zPochhammer x (n : ℤ) = (ascPochhammer K n).eval x := by
  rw [zPochhammer_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

@[simp]
theorem zPochhammer_zero (x : K) : zPochhammer x 0 = 1 := by simpa using zPochhammer_natCast x 0

@[simp]
theorem zPochhammer_one (x : K) : zPochhammer x 1 = x := by simpa using zPochhammer_natCast x 1

/-- Nonnegative-order evaluation of `zPochhammer`. -/
theorem zPochhammer_of_nonneg {x : K} {m : ℤ} (hm : 0 ≤ m) :
    zPochhammer x m = (ascPochhammer K m.toNat).eval x := by rw [zPochhammer_def, ite_eq_left hm]

/-- Negative-order evaluation of `zPochhammer`. -/
theorem zPochhammer_of_neg {x : K} {m : ℤ} (hm : m < 0) :
    zPochhammer x m = ((ascPochhammer K (-m).toNat).eval (x + m))⁻¹ := by
  rw [zPochhammer_def, ite_eq_right (not_le.mpr hm)]

/-- Evaluation of `zPochhammer` at negated natural numbers `-(n : ℤ)`. -/
theorem zPochhammer_neg_natCast (x : K) (n : ℕ) :
    zPochhammer x (-(n : ℤ)) = ((ascPochhammer K n).eval (x - n))⁻¹ := by
  rcases n with _ | n
  · simp
  · have hneg : -((n + 1 : ℕ) : ℤ) < 0 := by omega
    rw [zPochhammer_of_neg hneg, neg_neg, Int.toNat_natCast, Int.cast_neg, Int.cast_natCast,
      ← sub_eq_add_neg]

/-- **Non-pole condition for `zPochhammer`.** Asserts that when `m < 0`, the denominator
polynomial `(ascPochhammer K (-m).toNat).eval (x + m)` is nonzero. -/
def ZNonpole (x : K) (m : ℤ) : Prop :=
  m < 0 → (ascPochhammer K (-m).toNat).eval (x + m) ≠ 0

/-- Definitional unfolding of `ZNonpole`. -/
theorem zNonpole_def (x : K) (m : ℤ) :
    ZNonpole x m = (m < 0 → (ascPochhammer K (-m).toNat).eval (x + m) ≠ 0) :=
  rfl

@[simp, grind =]
theorem zNonpole_iff (x : K) (m : ℤ) :
    ZNonpole x m ↔ (m < 0 → (ascPochhammer K (-m).toNat).eval (x + m) ≠ 0) :=
  Iff.rfl

/-- Every nonnegative order `0 ≤ m` trivially satisfies `ZNonpole x m`. -/
theorem zNonpole_of_nonneg {x : K} {m : ℤ} (hm : 0 ≤ m) : ZNonpole x m :=
  fun hlt ↦ absurd hm (not_le.mpr hlt)

/-- Exact characterization of nonvanishing of `zPochhammer x m`. -/
theorem zPochhammer_ne_zero_iff (x : K) (m : ℤ) :
    zPochhammer x m ≠ 0 ↔ (0 ≤ m → (ascPochhammer K m.toNat).eval x ≠ 0) ∧ ZNonpole x m := by
  rcases le_or_gt 0 m with hm | hm
  · rw [zPochhammer_of_nonneg hm]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, zNonpole_of_nonneg hm⟩, fun h ↦ h.1 hm⟩
  · rw [zPochhammer_of_neg hm, ne_eq, inv_eq_zero, ← ne_eq, zNonpole_iff]
    exact ⟨fun h ↦ ⟨fun hge ↦ absurd hm (not_lt.mpr hge), fun _ ↦ h⟩, fun h ↦ h.2 hm⟩

/-- Sufficient conditions for `zPochhammer x m ≠ 0`. -/
theorem zPochhammer_ne_zero {x : K} {m : ℤ}
    (hnonneg : 0 ≤ m → (ascPochhammer K m.toNat).eval x ≠ 0) (hpole : ZNonpole x m) :
    zPochhammer x m ≠ 0 :=
  (zPochhammer_ne_zero_iff x m).mpr ⟨hnonneg, hpole⟩

end DivisionRing

/-! ### Gamma-quotient representation of `zPochhammer` over `ℂ` -/

/-- **Gamma-quotient representation of `zPochhammer` over `ℂ`.** When neither `x` nor `x + m`
is a nonpositive integer, `zPochhammer x m = Complex.Gamma (x + m) / Complex.Gamma x`. -/
theorem zPochhammer_eq_Gamma_div (x : ℂ) (m : ℤ)
    (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) (hxm : ∀ k : ℕ, x + m ≠ -(k : ℂ)) :
    zPochhammer x m = Complex.Gamma (x + m) / Complex.Gamma x := by
  rcases le_or_gt 0 m with hm | hm
  · rw [zPochhammer_of_nonneg hm, ascPochhammer_eval_eq_Gamma_div x m.toNat hx]
    have hcast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hm
    rw [hcast]
  · rw [zPochhammer_of_neg hm,
      ascPochhammer_eval_eq_Gamma_div (x + m) (-m).toNat hxm, inv_div]
    have hcast : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by
      have hnn : 0 ≤ -m := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast, add_neg_cancel_right]

/-- Specialization of `zPochhammer_eq_Gamma_div` to natural-number orders `m = (n : ℕ)` under
`∀ k : ℕ, x ≠ -(k : ℂ)`. -/
theorem zPochhammer_natCast_eq_Gamma_div (x : ℂ) (n : ℕ) (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) :
    zPochhammer x (n : ℤ) = Complex.Gamma (x + n) / Complex.Gamma x := by
  rw [zPochhammer_natCast]
  exact ascPochhammer_eval_eq_Gamma_div x n hx

/-! ### Ratio and forward-difference identities for `zPochhammer` -/

section Field

variable {K : Type*} [Field K]

/-- **Ratio law for `zPochhammer`.** Over any field `K`, for `j : ℕ` and `m : ℤ`, if
`(ascPochhammer K j).eval x ≠ 0` and `ZNonpole (x + j) m`, then
`zPochhammer x (j + m) / zPochhammer x j = zPochhammer (x + j) m`. -/
theorem zPochhammer_add_div_zPochhammer_natCast (x : K) (j : ℕ) (m : ℤ)
    (hj : (ascPochhammer K j).eval x ≠ 0) (hm : ZNonpole (x + j) m) :
    zPochhammer x ((j : ℤ) + m) / zPochhammer x (j : ℤ) = zPochhammer (x + j) m := by
  rw [zPochhammer_natCast]
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · have hjm : 0 ≤ (j : ℤ) + m := by omega
    have htoNat : ((j : ℤ) + m).toNat = j + m.toNat := by omega
    rw [zPochhammer_of_nonneg hjm, zPochhammer_of_nonneg hm_nn, htoNat,
      ascPochhammer_eval_add_right, mul_div_cancel_left₀ _ hj]
  · rcases le_or_gt 0 ((j : ℤ) + m) with hjm | hjm
    · set k := (-m).toNat
      have hk_le : k ≤ j := by omega
      have hjm_toNat : ((j : ℤ) + m).toNat = j - k := by omega
      have hsplit :
          (ascPochhammer K j).eval x =
            (ascPochhammer K (j - k)).eval x * (ascPochhammer K k).eval (x + (j - k : ℕ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_le, ascPochhammer_eval_add_right]
      have hleft_ne : (ascPochhammer K (j - k)).eval x ≠ 0 := left_ne_zero_of_mul (hsplit ▸ hj)
      have hshift : x + (j : K) + (m : K) = x + ((j - k : ℕ) : K) := by
        have hm_eq : (m : K) = -(k : K) := by
          have h1 : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          have h2 : m = -(k : ℤ) := by omega
          rw [h2, Int.cast_neg, Int.cast_natCast]
        rw [hm_eq, Nat.cast_sub hk_le]
        ring
      rw [zPochhammer_of_nonneg hjm, zPochhammer_of_neg hm_neg, hjm_toNat, hsplit, hshift,
        div_mul_eq_div_div, div_self hleft_ne, one_div]
    · set d := (-((j : ℤ) + m)).toNat
      have hd_add : (-m).toNat = d + j := by omega
      have harg_eq : x + (j : K) + (m : K) = x + (((j : ℤ) + m : ℤ) : K) := by push_cast; ring
      have hback : x + (((j : ℤ) + m : ℤ) : K) + (d : K) = x := by
        have hd_eq : (d : ℤ) = -((j : ℤ) + m) := Int.toNat_of_nonneg (by omega)
        have hsum : ((j : ℤ) + m) + (d : ℤ) = 0 := by omega
        calc
          x + (((j : ℤ) + m : ℤ) : K) + (d : K)
            = x + ((((j : ℤ) + m) + (d : ℤ) : ℤ) : K) := by push_cast; ring
          _ = x := by rw [hsum, Int.cast_zero, add_zero]
      have hprod :
          (ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)) =
            (ascPochhammer K d).eval (x + (((j : ℤ) + m : ℤ) : K)) *
              (ascPochhammer K j).eval x := by
        rw [hd_add, harg_eq, ascPochhammer_eval_add_right, hback]
      have hP_ne : (ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)) ≠ 0 := hm hm_neg
      have hA_ne : (ascPochhammer K d).eval (x + (((j : ℤ) + m : ℤ) : K)) ≠ 0 :=
        left_ne_zero_of_mul (hprod ▸ hP_ne)
      rw [zPochhammer_of_neg hjm, zPochhammer_of_neg hm_neg, div_eq_iff hj]
      apply mul_left_cancel₀ hP_ne
      calc
        (ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)) *
            ((ascPochhammer K d).eval (x + (((j : ℤ) + m : ℤ) : K)))⁻¹
          = (ascPochhammer K j).eval x *
              ((ascPochhammer K d).eval (x + (((j : ℤ) + m : ℤ) : K)) *
                ((ascPochhammer K d).eval (x + (((j : ℤ) + m : ℤ) : K)))⁻¹) := by
              rw [hprod]; ring
        _ = (ascPochhammer K j).eval x := by rw [mul_inv_cancel₀ hA_ne, mul_one]
        _ = ((ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)) *
              ((ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)))⁻¹) *
              (ascPochhammer K j).eval x := by
              rw [mul_inv_cancel₀ hP_ne, one_mul]
        _ = (ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)) *
              (((ascPochhammer K (-m).toNat).eval (x + (j : K) + (m : K)))⁻¹ *
                (ascPochhammer K j).eval x) := by ring

/-- Shifted-difference ratio form `zPochhammer x m / zPochhammer x n = zPochhammer (x + n) (m - n)`
for `n : ℕ` and `m : ℤ`. -/
theorem zPochhammer_div_zPochhammer_natCast (x : K) (n : ℕ) (m : ℤ)
    (hn : (ascPochhammer K n).eval x ≠ 0) (hm : ZNonpole (x + n) (m - n)) :
    zPochhammer x m / zPochhammer x (n : ℤ) = zPochhammer (x + n) (m - n) := by
  have h := zPochhammer_add_div_zPochhammer_natCast x n (m - n) hn hm
  rwa [add_sub_cancel] at h

/-- When `m < 0`, non-pole conditions at `x` and `x + 1` for order `m` propagate to order `m - 1`
at `x + 1`. -/
theorem zNonpole_add_one_sub_one {x : K} {m : ℤ} (hm : m < 0)
    (hx : ZNonpole x m) (hx1 : ZNonpole (x + 1) m) :
    ZNonpole (x + 1) (m - 1) := by
  intro _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) :=
    ⟨(-m - 1).toNat, by omega⟩
  have hto1 : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
  have hto2 : (-(-((k + 1 : ℕ) : ℤ) - 1)).toNat = k + 2 := by omega
  set y : K := x - ((k + 1 : ℕ) : K)
  have hy0 : x + ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) = y := by dsimp only [y]; push_cast; ring
  have hy1 : x + 1 + ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) = y + 1 := by dsimp only [y]; push_cast; ring
  have hy_arg : x + 1 + ((-((k + 1 : ℕ) : ℤ) - 1 : ℤ) : K) = y := by
    dsimp only [y]; push_cast; ring
  have hA : (ascPochhammer K (k + 1)).eval y ≠ 0 := by have h := hx hm; rwa [hto1, hy0] at h
  have hB : (ascPochhammer K (k + 1)).eval (y + 1) ≠ 0 := by have h := hx1 hm; rwa [hto1, hy1] at h
  rw [hto2, hy_arg, ascPochhammer_succ_eval]
  refine mul_ne_zero hA ?_
  have hB' : (ascPochhammer K k).eval (y + 1) * (y + 1 + k) ≠ 0 := by
    rwa [ascPochhammer_succ_eval] at hB
  rw [show y + ((k + 1 : ℕ) : K) = y + 1 + (k : K) by push_cast; ring]
  exact right_ne_zero_of_mul hB'

/-- **Single-step forward difference of `zPochhammer`.** Over any field `K`, if `ZNonpole x m`
and `ZNonpole (x + 1) m`, then
`zPochhammer (x + 1) m - zPochhammer x m = (m : K) * zPochhammer (x + 1) (m - 1)`. -/
theorem zPochhammer_add_one_sub (x : K) (m : ℤ)
    (hx : ZNonpole x m) (hx1 : ZNonpole (x + 1) m) :
    zPochhammer (x + 1) m - zPochhammer x m = (m : K) * zPochhammer (x + 1) (m - 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    have hm1_neg : -((k + 1 : ℕ) : ℤ) - 1 < 0 := by omega
    have hto1 : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
    have hto2 : (-(-((k + 1 : ℕ) : ℤ) - 1)).toNat = k + 2 := by omega
    set y : K := x - ((k + 1 : ℕ) : K)
    have hy0 : x + ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) = y := by dsimp only [y]; push_cast; ring
    have hy1 : x + 1 + ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) = y + 1 := by
      dsimp only [y]; push_cast; ring
    have hy_arg : x + 1 + ((-((k + 1 : ℕ) : ℤ) - 1 : ℤ) : K) = y := by
      dsimp only [y]; push_cast; ring
    have hA_ne : (ascPochhammer K (k + 1)).eval y ≠ 0 := by have h := hx hm; rwa [hto1, hy0] at h
    have hB_ne : (ascPochhammer K (k + 1)).eval (y + 1) ≠ 0 := by
      have h := hx1 hm; rwa [hto1, hy1] at h
    rw [zPochhammer_of_neg hm, zPochhammer_of_neg hm, zPochhammer_of_neg hm1_neg, hto1, hto2,
      hy0, hy1, hy_arg]
    set M : K := (ascPochhammer K k).eval (y + 1)
    have hA_eq : (ascPochhammer K (k + 1)).eval y = y * M := by
      simpa [M, Nat.add_comm] using ascPochhammer_eval_add_right y 1 k
    have hB_eq : (ascPochhammer K (k + 1)).eval (y + 1) = M * (y + 1 + k) :=
      ascPochhammer_succ_eval k (y + 1)
    have hC_eq :
        (ascPochhammer K (k + 2)).eval y = (ascPochhammer K (k + 1)).eval y * (y + 1 + k) := by
      rw [ascPochhammer_succ_eval, show y + ((k + 1 : ℕ) : K) = y + 1 + (k : K) by push_cast; ring]
    have hCB_eq :
        (ascPochhammer K (k + 2)).eval y = (ascPochhammer K (k + 1)).eval (y + 1) * y := by
      rw [hC_eq, hA_eq, hB_eq]; ring
    have hC_ne : (ascPochhammer K (k + 2)).eval y ≠ 0 := by
      rw [hCB_eq]; exact mul_ne_zero hB_ne (left_ne_zero_of_mul (hA_eq ▸ hA_ne))
    apply mul_left_cancel₀ hC_ne
    calc
      (ascPochhammer K (k + 2)).eval y *
          (((ascPochhammer K (k + 1)).eval (y + 1))⁻¹ - ((ascPochhammer K (k + 1)).eval y)⁻¹)
        = (ascPochhammer K (k + 1)).eval (y + 1) * y *
            ((ascPochhammer K (k + 1)).eval (y + 1))⁻¹ -
          (ascPochhammer K (k + 1)).eval y * (y + 1 + k) *
            ((ascPochhammer K (k + 1)).eval y)⁻¹ := by
            rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]
            congr 1
            · rw [hCB_eq]
            · rw [hC_eq]
      _ = y * ((ascPochhammer K (k + 1)).eval (y + 1) *
            ((ascPochhammer K (k + 1)).eval (y + 1))⁻¹) -
          (y + 1 + k) * ((ascPochhammer K (k + 1)).eval y *
            ((ascPochhammer K (k + 1)).eval y)⁻¹) := by ring
      _ = y - (y + 1 + k) := by rw [mul_inv_cancel₀ hB_ne, mul_inv_cancel₀ hA_ne, mul_one, mul_one]
      _ = ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) := by dsimp only [y]; push_cast; ring
      _ = ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) *
            ((ascPochhammer K (k + 2)).eval y * ((ascPochhammer K (k + 2)).eval y)⁻¹) := by
            rw [mul_inv_cancel₀ hC_ne, mul_one]
      _ = (ascPochhammer K (k + 2)).eval y *
            (((-((k + 1 : ℕ) : ℤ) : ℤ) : K) * ((ascPochhammer K (k + 2)).eval y)⁻¹) := by ring
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) :=
      ⟨(m - 1).toNat, by omega⟩
    have hm_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [zPochhammer_natCast, zPochhammer_natCast, hm_sub, zPochhammer_natCast,
      ascPochhammer_succ_eval, show (ascPochhammer K (k + 1)).eval x =
        x * (ascPochhammer K k).eval (x + 1) by
          simpa [Nat.add_comm] using ascPochhammer_eval_add_right x 1 k]
    push_cast
    ring

end Field

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_mul_choose_eq_descPochhammer (a : K) (n : ℕ) :
    (n.factorial : K) * Ring.choose a n = (descPochhammer K n).eval a := by
  have hsmeval : (descPochhammer ℤ n).smeval a = (descPochhammer K n).eval a := by
    rw [eval_eq_smeval, ← descPochhammer_map (Int.castRingHom K)]
    induction (descPochhammer ℤ n) using Polynomial.induction_on' with
    | add p q hp hq => simp [smeval_add, hp, hq]
    | monomial k c =>
      simp [Polynomial.map_monomial, smeval_monomial, zsmul_eq_mul]
  rw [← hsmeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

private lemma factorial_succ_mul_choose_succ (a : K) (n : ℕ) :
    ((n + 1).factorial : K) * Ring.choose a (n + 1) =
      a * ((n.factorial : K) * Ring.choose (a - 1) n) := by
  rw [factorial_mul_choose_eq_descPochhammer, factorial_mul_choose_eq_descPochhammer,
    descPochhammer_succ_left, eval_mul, eval_X]
  have hmap : (X - 1 : K[X]) = (X - 1 : ℤ[X]).map (Int.castRingHom K) := by simp
  rw [hmap, ← descPochhammer_map (Int.castRingHom K), ← Polynomial.map_comp,
    eval_map, eval₂_comp, eval₂_sub, eval₂_X, eval₂_one, ← eval_map, descPochhammer_map]

/-- **Iterated forward finite difference of `zPochhammer`.** Over any characteristic-zero
field `K`, for `x : K`, `m : ℤ`, and `n : ℕ`, if `∀ j ≤ n, ZNonpole (x + j) m`, then
`∑ j ∈ Finset.range (n + 1), (-1) ^ (n - j) * n.choose j * zPochhammer (x + j) m =
n! * Ring.choose m n * zPochhammer (x + n) (m - n)`. -/
theorem sum_neg_one_pow_choose_mul_zPochhammer_shift (x : K) (m : ℤ) (n : ℕ)
    (hpole : ∀ j ≤ n, ZNonpole (x + j) m) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - j) * (n.choose j : K) * zPochhammer (x + j) m =
      (n.factorial : K) * Ring.choose (m : K) n * zPochhammer (x + n) (m - n) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
            (-1 : K) ^ (n - j) * (n.choose j : K) * zPochhammer (x + j) (k : ℤ)) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : K) ^ (n - j) * (n.choose j : K) * (ascPochhammer K k).eval (x + j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zPochhammer_natCast]
    rw [hsum, sum_neg_one_pow_choose_mul_ascPochhammer_shift, Int.cast_natCast,
      Ring.choose_natCast]
    split_ifs with hnk
    · have hsub : (k : ℤ) - (n : ℤ) = ((k - n : ℕ) : ℤ) := by omega
      rw [hsub, zPochhammer_natCast]
    · have hlt : k < n := not_le.mp hnk
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  · induction n generalizing x m with
    | zero =>
      simp
    | succ n ih =>
      rw [sum_neg_one_pow_choose_succ (fun j ↦ zPochhammer (x + j) m) n]
      have hstep :
          (∑ j ∈ Finset.range (n + 1),
              (-1 : K) ^ (n - j) * (n.choose j : K) *
                (zPochhammer (x + ((j + 1 : ℕ) : K)) m - zPochhammer (x + (j : K)) m)) =
            (m : K) *
              ∑ j ∈ Finset.range (n + 1),
                (-1 : K) ^ (n - j) * (n.choose j : K) *
                  zPochhammer (x + 1 + j) (m - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have h1 : ZNonpole (x + (j : K)) m := hpole j (by omega)
        have h2 : ZNonpole (x + (j : K) + 1) m := by
          simpa [Nat.cast_succ, add_assoc] using hpole (j + 1) (by omega)
        have hx1 : x + ((j + 1 : ℕ) : K) = x + (j : K) + 1 := by push_cast; ring
        have hx2 : x + (j : K) + 1 = x + 1 + (j : K) := by ring
        rw [hx1, zPochhammer_add_one_sub (x + (j : K)) m h1 h2, hx2]
        ring
      have hpole' : ∀ j ≤ n, ZNonpole (x + 1 + j) (m - 1) := by
        intro j hj
        have h1 : ZNonpole (x + (j : K)) m := hpole j (by omega)
        have h2 : ZNonpole (x + (j : K) + 1) m := by
          simpa [Nat.cast_succ, add_assoc] using hpole (j + 1) (by omega)
        simpa [add_assoc, add_comm (1 : K)] using zNonpole_add_one_sub_one hm h1 h2
      rw [hstep, ih (x + 1) (m - 1) hpole' (by omega)]
      have hchoose :
          (m : K) * ((n.factorial : K) * Ring.choose ((m - 1 : ℤ) : K) n) =
            ((n + 1).factorial : K) * Ring.choose (m : K) (n + 1) := by
        rw [Int.cast_sub, Int.cast_one, ← factorial_succ_mul_choose_succ]
      have harg1 : x + 1 + (n : K) = x + ((n + 1 : ℕ) : K) := by push_cast; ring
      have harg2 : m - 1 - (n : ℤ) = m - ((n + 1 : ℕ) : ℤ) := by omega
      rw [harg1, harg2]
      calc
        (m : K) *
            ((n ! : K) * Ring.choose ((m - 1 : ℤ) : K) n *
              zPochhammer (x + ↑(n + 1)) (m - ↑(n + 1)))
          = ((m : K) * ((n ! : K) * Ring.choose ((m - 1 : ℤ) : K) n)) *
              zPochhammer (x + ↑(n + 1)) (m - ↑(n + 1)) := by ring
        _ = ((n + 1)! : K) * Ring.choose (m : K) (n + 1) *
              zPochhammer (x + ↑(n + 1)) (m - ↑(n + 1)) := by rw [hchoose]

end CharZeroField


/-! ### 3. Extended odd double factorial `oddDoubleFactorial` and `1 / 2` evaluations -/



section HalfPochhammer

variable {K : Type*} [Field K] [CharZero K]

private lemma ascPochhammer_eval_one_half_add_intCast_ne_zero (r : ℤ) (n : ℕ) :
    (ascPochhammer K n).eval ((1 / 2 : K) + r) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  have htwo : (2 : K) * (i : K) = (2 : K) * -((1 / 2 : K) + (r : K)) := congrArg (2 * ·) hi
  have hcast : ((2 * (i : ℤ) + 2 * r + 1 : ℤ) : K) = 0 := by
    push_cast
    linear_combination htwo
  have hz : 2 * (i : ℤ) + 2 * r + 1 = 0 := Int.cast_eq_zero.mp hcast
  omega

/-- Over any characteristic-zero field `K`, `1 / 2` is never a pole of `zPochhammer`. -/
theorem zNonpole_one_half (k : ℤ) : ZNonpole (1 / 2 : K) k :=
  fun _ ↦ ascPochhammer_eval_one_half_add_intCast_ne_zero k (-k).toNat

/-- Over any characteristic-zero field `K`, `1 / 2 + j` (`j : ℕ`) is never a pole of
`zPochhammer`. -/
theorem zNonpole_one_half_add_natCast (j : ℕ) (k : ℤ) :
    ZNonpole ((1 / 2 : K) + j) k := by
  intro _
  have h := ascPochhammer_eval_one_half_add_intCast_ne_zero (K := K) ((j : ℤ) + k) (-k).toNat
  simpa [Int.cast_add, Int.cast_natCast, add_assoc] using h

/-- Over any characteristic-zero field `K`, `zPochhammer (1 / 2 : K) k` is nonzero for every
`k : ℤ`. -/
theorem zPochhammer_one_half_ne_zero (k : ℤ) : zPochhammer (1 / 2 : K) k ≠ 0 := by
  refine zPochhammer_ne_zero (fun _ ↦ ?_) (zNonpole_one_half k)
  simpa using ascPochhammer_eval_one_half_add_intCast_ne_zero (K := K) 0 k.toNat

end HalfPochhammer




/-- **Extended odd double factorial `(2k - 1)!!` for all `k : ℤ`.** Defined over `ℚ` by
`oddDoubleFactorial k = 2 ^ k * zPochhammer (1 / 2) k`, extending `((2k - 1)!! : ℚ)` on
`k ≥ 0` (with `k = 0 ↦ (-1)!! = 1`) to negative integers (`k = -1 ↦ (-3)!! = -1`, etc.) while
preserving the linear recurrence `oddDoubleFactorial (k + 1) = (2k + 1) * oddDoubleFactorial k`. -/
noncomputable def oddDoubleFactorial (k : ℤ) : ℚ :=
  (2 : ℚ) ^ k * zPochhammer (1 / 2 : ℚ) k

/-- Definitional unfolding of `oddDoubleFactorial`. -/
theorem oddDoubleFactorial_def (k : ℤ) :
    oddDoubleFactorial k = (2 : ℚ) ^ k * zPochhammer (1 / 2 : ℚ) k :=
  rfl

@[simp]
theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := by
  simp [oddDoubleFactorial_def]

@[simp]
theorem oddDoubleFactorial_one : oddDoubleFactorial 1 = 1 := by
  rw [oddDoubleFactorial_def, zpow_one, zPochhammer_one]
  norm_num

/-- Negative-index value `oddDoubleFactorial (-1) = -1` (representing `(-3)!! = -1`). -/
theorem oddDoubleFactorial_neg_one : oddDoubleFactorial (-1) = -1 := by
  have hneg : (-1 : ℤ) = -((1 : ℕ) : ℤ) := rfl
  rw [oddDoubleFactorial_def, hneg, zPochhammer_neg_natCast]
  simp only [Nat.cast_one, ascPochhammer_one, eval_X]
  norm_num

/-- On nonnegative integers `(k : ℕ)`, `oddDoubleFactorial (k : ℤ)` agrees with
`((2 * k - 1).doubleFactorial : ℚ)`. -/
@[simp, grind =]
theorem oddDoubleFactorial_natCast (k : ℕ) :
    oddDoubleFactorial (k : ℤ) = ((2 * (k : ℤ) - 1).doubleFactorial : ℚ) := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [oddDoubleFactorial_def, zpow_natCast, zPochhammer_natCast, ascPochhammer_eval_one_half,
    mul_div_cancel₀ _ h2]

/-- Every extended odd double factorial `oddDoubleFactorial k` is nonzero. -/
theorem oddDoubleFactorial_ne_zero (k : ℤ) : oddDoubleFactorial k ≠ 0 := by
  rw [oddDoubleFactorial_def]
  exact mul_ne_zero (zpow_ne_zero k two_ne_zero) (zPochhammer_one_half_ne_zero k)

/-- **Two-sided recurrence for `oddDoubleFactorial`.** For every `k : ℤ`,
`oddDoubleFactorial (k + 1) = (2 * k + 1) * oddDoubleFactorial k`. -/
theorem oddDoubleFactorial_add_one (k : ℤ) :
    oddDoubleFactorial (k + 1) = (2 * (k : ℚ) + 1) * oddDoubleFactorial k := by
  by_cases hk_neg_one : k = -1
  · subst hk_neg_one
    rw [show (-1 : ℤ) + 1 = 0 from rfl, oddDoubleFactorial_zero, oddDoubleFactorial_neg_one]
    norm_num
  rw [oddDoubleFactorial_def, oddDoubleFactorial_def, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0),
    zpow_one]
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zPochhammer_natCast,
      zPochhammer_natCast, ascPochhammer_succ_eval]
    push_cast; ring
  · have hk1_neg : k + 1 < 0 := by omega
    set m := (-(k + 1)).toNat
    have hm_succ : (-k).toNat = m + 1 := by omega
    set P : ℚ := (ascPochhammer ℚ m).eval ((1 / 2 : ℚ) + ((k + 1 : ℤ) : ℚ))
    have harg : (1 / 2 : ℚ) + ((k + 1 : ℤ) : ℚ) = (1 / 2 : ℚ) + (k : ℚ) + 1 := by push_cast; ring
    have hprod :
        (ascPochhammer ℚ (-k).toNat).eval ((1 / 2 : ℚ) + k) = ((1 / 2 : ℚ) + k) * P := by
      dsimp only [P]; rw [hm_succ, harg]
      simpa [Nat.add_comm] using ascPochhammer_eval_add_right ((1 / 2 : ℚ) + k) 1 m
    have h2k_ne : (2 * (k : ℚ) + 1 : ℚ) ≠ 0 := by
      intro h0; have hz : 2 * k + 1 = 0 := by exact_mod_cast h0
      omega
    have htail_ne : P ≠ 0 := zNonpole_one_half (K := ℚ) (k + 1) hk1_neg
    rw [zPochhammer_of_neg hk1_neg, zPochhammer_of_neg hk]
    change (2 : ℚ) ^ k * 2 * P⁻¹ =
      (2 * (k : ℚ) + 1) * ((2 : ℚ) ^ k * ((ascPochhammer ℚ (-k).toNat).eval ((1 / 2 : ℚ) + k))⁻¹)
    rw [hprod, show ((1 / 2 : ℚ) + (k : ℚ)) * P = (2 * (k : ℚ) + 1) / 2 * P by ring]
    field_simp [h2k_ne, htail_ne]




/-- **Half-integer `zPochhammer` formula over any characteristic-zero field.** For every `k : ℤ`,
`zPochhammer (1 / 2 : K) k = (oddDoubleFactorial k : K) / 2 ^ k`. -/
theorem zPochhammer_one_half {K : Type*} [Field K] [CharZero K] (k : ℤ) :
    zPochhammer (1 / 2 : K) k = (oddDoubleFactorial k : K) / (2 : K) ^ k := by
  have hcast_poch (q : ℚ) (n : ℕ) :
      (((ascPochhammer ℚ n).eval q : ℚ) : K) = (ascPochhammer K n).eval (q : K) := by
    have h := Polynomial.hom_eval₂ (ascPochhammer ℚ n) (RingHom.id ℚ) (Rat.castHom K) q
    simpa [ascPochhammer_eval₂ (Rat.castHom K)] using h
  have hz : ((zPochhammer (1 / 2 : ℚ) k : ℚ) : K) = zPochhammer (1 / 2 : K) k := by
    rcases le_or_gt 0 k with hk | hk
    · rw [zPochhammer_of_nonneg hk, zPochhammer_of_nonneg hk, hcast_poch]
      norm_num
    · rw [zPochhammer_of_neg hk, zPochhammer_of_neg hk, Rat.cast_inv, hcast_poch]
      push_cast
      rfl
  have hrat : zPochhammer (1 / 2 : ℚ) k = oddDoubleFactorial k / (2 : ℚ) ^ k := by
    rw [oddDoubleFactorial_def, mul_div_cancel_left₀ _ (zpow_ne_zero k two_ne_zero)]
  rw [← hz, hrat, Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat]


/-! ### 4. Canonical Lucas numbers and Golden-Ratio `ℚ(√5)` identities -/


/-- Cast into any commutative ring `R`, the canonical Lucas sequence `Nat.lucas` coincides with
`LinearRecurrence.lucasV 1 (-1)`. -/
theorem cast_lucas_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.lucas n : R) = LinearRecurrence.lucasV (1 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1, LinearRecurrence.lucasV_add_two]
    ring



private lemma golden_sum_and_sub (n : ℕ) :
    (((1 + Real.sqrt 5) / 2) ^ n + ((1 - Real.sqrt 5) / 2) ^ n = (Nat.lucas n : ℝ)) ∧
      (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n =
        (Nat.fib n : ℝ) * Real.sqrt 5) := by
  set α : ℝ := (1 + Real.sqrt 5) / 2
  set β : ℝ := (1 - Real.sqrt 5) / 2
  have hsum : α + β = 1 := by dsimp only [α, β]; ring
  have hprod : α * β = -1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      α * β = (1 - Real.sqrt 5 ^ 2) / 4 := by dsimp only [α, β]; ring
      _ = -1 := by rw [hsq]; norm_num
  have hdiff : α - β = Real.sqrt 5 := by dsimp only [α, β]; ring
  have hV := LinearRecurrence.lucasV_eq_add_pow α β n
  rw [hsum, hprod, ← cast_lucas_eq_lucasV] at hV
  have hU := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n
  rw [hsum, hprod, hdiff, LinearRecurrence.lucasU_one_neg_one_eq_fib, mul_comm] at hU
  exact ⟨hV.symm, hU.symm⟩

/-- **Golden-ratio Binet expansion.** For every `n : ℕ`,
`((1 + Real.sqrt 5) / 2) ^ n = (Nat.lucas n + Nat.fib n * Real.sqrt 5) / 2`. -/
theorem one_add_sqrt_five_div_two_pow (n : ℕ) :
    ((1 + Real.sqrt 5) / 2) ^ n = ((Nat.lucas n : ℝ) + (Nat.fib n : ℝ) * Real.sqrt 5) / 2 := by
  obtain ⟨h1, h2⟩ := golden_sum_and_sub n; linarith

/-- **Scaled `(1 + √5) ^ n` Fibonacci–Lucas expansion.** For every `n : ℕ`,
`(1 + Real.sqrt 5) ^ n = 2 ^ n * ((Nat.lucas n + Nat.fib n * Real.sqrt 5) / 2)`. -/
theorem one_add_sqrt_five_pow (n : ℕ) :
    (1 + Real.sqrt 5) ^ n =
      (2 : ℝ) ^ n * (((Nat.lucas n : ℝ) + (Nat.fib n : ℝ) * Real.sqrt 5) / 2) := by
  rw [← one_add_sqrt_five_div_two_pow, ← mul_pow]; congr 1; ring

/-- **Conjugate golden-ratio power expansion.** For every `n : ℕ`,
`((Real.sqrt 5 - 1) / 2) ^ n = (-1) ^ n * ((Nat.lucas n - Nat.fib n * Real.sqrt 5) / 2)`. -/
theorem sqrt_five_sub_one_div_two_pow (n : ℕ) :
    ((Real.sqrt 5 - 1) / 2) ^ n =
      (-1 : ℝ) ^ n * (((Nat.lucas n : ℝ) - (Nat.fib n : ℝ) * Real.sqrt 5) / 2) := by
  obtain ⟨h1, h2⟩ := golden_sum_and_sub n
  have hconj : ((1 - Real.sqrt 5) / 2) ^ n =
      ((Nat.lucas n : ℝ) - (Nat.fib n : ℝ) * Real.sqrt 5) / 2 := by linarith
  rw [show (Real.sqrt 5 - 1) / 2 = (-1 : ℝ) * ((1 - Real.sqrt 5) / 2) by ring, mul_pow, hconj]



/-- **Rational linear independence of `1` and `Real.sqrt 5`.** If
`a₁ + b₁ * √5 = a₂ + b₂ * √5` in `ℝ` for `a₁, b₁, a₂, b₂ : ℚ`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem eq_and_eq_of_add_mul_sqrt_five_eq {a₁ b₁ a₂ b₂ : ℚ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 5 = (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 5) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub_ne : ((b₁ - b₂ : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hmul : ((b₁ - b₂ : ℚ) : ℝ) * Real.sqrt 5 = ((a₂ - a₁ : ℚ) : ℝ) := by push_cast; linarith
    have hdiv : Real.sqrt 5 = (((a₂ - a₁) / (b₁ - b₂) : ℚ) : ℝ) := by
      rw [Rat.cast_div, eq_div_iff hsub_ne, mul_comm]; exact hmul
    exact hirr ⟨(a₂ - a₁) / (b₁ - b₂), hdiv.symm⟩
  subst hb
  exact ⟨Rat.cast_injective (by linarith : (a₁ : ℝ) = (a₂ : ℝ)), rfl⟩


end Papers.arxiv_2206_02201

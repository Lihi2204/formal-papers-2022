module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Uniform Fibonacci, Square-Fibonacci, and Lucas Recurrences and Summations

This module formalizes the Fibonacci and Lucas recurrence and summation identities from
Robert Dougherty-Bliss, *"The Meta-C-Finite Ansatz"* (`arXiv:2206.14852v1`), proved under standard
Lean axioms. We extend the companion Lucas sequence to all integer indices (`intLucas`), establish
its Binet-type power formula in terms of `Real.goldenRatio` and `Real.goldenConj`, prove the
uniform arithmetic-progression recurrences for `F_{m n}` and `F_{m n}^2`, and derive the
closed-form and raw uniform summation identities for `∑_{k < n} F_k`, `∑_{k < n} F_{m k}`, and
`∑_{k < n} F_{m k}^2` together with an even-stride counterexample witnessing sharpness of the
odd-stride hypothesis.

## Main declarations

* `intLucas`, `intLucas_def`, `intLucas_natCast_eq_lucasV`, `intLucas_zero`, `intLucas_one`,
  `intLucas_two`, `intLucas_neg_natCast`, `intLucas_add_two`, `intLucas_pos_of_nonneg`,
  `intLucas_ne_zero`, `coe_intLucas_eq`: integer-indexed Lucas numbers and their recurrence,
  sign-symmetry, positivity, nonvanishing, and golden-ratio power representation.
* `fib_mul_recurrence`, `coe_fib_mul_recurrence`, `fib_natCast_mul_recurrence`,
  `fib_mul_nat_recurrence`, `fib_mul_recurrence_one_to_five`: uniform second-order recurrences for
  `F_{m n}` along arithmetic progressions and the explicit specializations at `m = 1, 2, 3, 4, 5`.
* `fib_sq_mul_recurrence`, `coe_fib_sq_mul_recurrence`, `fib_sq_natCast_mul_recurrence`,
  `fib_sq_mul_nat_recurrence`: uniform third-order recurrences for squared Fibonacci numbers
  `F_{m n}^2`.
* `sum_range_fib`, `sum_range_succ_fib`, `intLucas_sub_one_sub_neg_one_pow_ne_zero`,
  `sum_range_fib_mul`: standard and uniform Fibonacci partial-sum identities.
* `fib_sq_vanish_identity`, `intLucas_eq_fib_two_mul_div_fib`,
  `four_sub_five_mul_fib_sq_add_intLucas_sq_of_odd`, `ten_mul_fib_sq_sub_eight_ne_zero_of_odd`,
  `sum_range_fib_mul_sq_raw`, `sum_range_fib_mul_sq_of_odd`, `sum_range_intFib_mul_sq_of_odd`,
  `fib_mul_sq_raw_eq_simplified_of_odd`, `not_sum_range_fib_mul_sq_even`: the vanishing and
  Lucas-duplication auxiliary identities, raw and simplified squared-Fibonacci partial sums for odd
  strides, and the even-stride sharpness witness at `m = 2, n = 3`.

## Source correspondence

Anchored to `main.tex`:

* Introduction `\eqref{fib-rec}` and `\eqref{fib-full-rec}`: `intLucas`, `fib_mul_recurrence`,
  `coe_fib_mul_recurrence`, `fib_natCast_mul_recurrence`, `fib_mul_nat_recurrence`,
  `fib_mul_recurrence_one_to_five`.
* Section 2 (`sec:uniform_recurrences`) second-order Lucas example and `\eqref{square-rec}`:
  `coe_intLucas_eq`, `fib_sq_mul_recurrence`, `coe_fib_sq_mul_recurrence`,
  `fib_sq_natCast_mul_recurrence`, `fib_sq_mul_nat_recurrence`.
* Section 3 (`sec:uniform_sums`) `\eqref{fib-sum}`, `fib-square-sum`, and `\eqref{vanish}`:
  `sum_range_succ_fib`, `sum_range_fib`, `fib_sq_vanish_identity`,
  `intLucas_eq_fib_two_mul_div_fib`, `four_sub_five_mul_fib_sq_add_intLucas_sq_of_odd`,
  `ten_mul_fib_sq_sub_eight_ne_zero_of_odd`, `sum_range_fib_mul_sq_raw`,
  `sum_range_fib_mul_sq_of_odd`, `sum_range_intFib_mul_sq_of_odd`,
  `not_sum_range_fib_mul_sq_even`.
* Section 5 (`polysum` uniform Fibonacci sum) and Section 6 (Conclusion raw-to-simplified
  identity): `intLucas_sub_one_sub_neg_one_pow_ne_zero`, `sum_range_fib_mul`,
  `fib_mul_sq_raw_eq_simplified_of_odd`.
-/

public section

namespace Papers.arxiv_2206_14852

/-! ### Integer-indexed Lucas numbers and golden-ratio representation -/

/-- The Lucas sequence extended to all integers, satisfying `intLucas 0 = 2`, `intLucas 1 = 1`,
and `intLucas (n + 2) = intLucas (n + 1) + intLucas n` for all `n : ℤ`. -/
def intLucas : ℤ → ℤ
  | .ofNat n => LinearRecurrence.lucasV 1 (-1) n
  | .negSucc n => (-1) ^ (n + 1) * LinearRecurrence.lucasV 1 (-1) (n + 1)

/-- Explicit pattern-matching representation of `intLucas` in terms of
`LinearRecurrence.lucasV 1 (-1)`. -/
theorem intLucas_def (n : ℤ) :
    intLucas n = match n with
      | .ofNat m => LinearRecurrence.lucasV 1 (-1) m
      | .negSucc m => (-1) ^ (m + 1) * LinearRecurrence.lucasV 1 (-1) (m + 1) := by
  cases n <;> rfl

/-- On natural-number indices, `intLucas` agrees with `LinearRecurrence.lucasV 1 (-1)`. -/
theorem intLucas_natCast_eq_lucasV (n : ℕ) :
    intLucas n = LinearRecurrence.lucasV 1 (-1) n := by
  rfl

/-- Evaluation of `intLucas` at `0`: `L_0 = 2`. -/
@[simp, grind =]
theorem intLucas_zero : intLucas 0 = 2 := by
  rfl

/-- Evaluation of `intLucas` at `1`: `L_1 = 1`. -/
@[simp, grind =]
theorem intLucas_one : intLucas 1 = 1 := by
  rfl

/-- Evaluation of `intLucas` at `2`: `L_2 = 3`. -/
@[simp, grind =]
theorem intLucas_two : intLucas 2 = 3 := by
  rfl

/-- Sign-reflection law for `intLucas` at negated natural numbers:
`intLucas (-n) = (-1) ^ n * intLucas n`. -/
@[simp, grind =]
theorem intLucas_neg_natCast (n : ℕ) : intLucas (-n) = (-1) ^ n * intLucas n := by
  cases n with
  | zero => simp
  | succ m => rfl

private lemma cast_lucasV_one_neg_one_real (m : ℕ) :
    ((LinearRecurrence.lucasV (1 : ℤ) (-1) m : ℤ) : ℝ) =
      LinearRecurrence.lucasV (1 : ℝ) (-1) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two]
    push_cast [ih0, ih1]
    ring

private lemma coe_intLucas_natCast_real (m : ℕ) :
    (intLucas m : ℝ) = Real.goldenRatio ^ m + Real.goldenConj ^ m := by
  rw [intLucas_natCast_eq_lucasV, cast_lucasV_one_neg_one_real]
  have h := LinearRecurrence.lucasV_eq_add_pow Real.goldenRatio Real.goldenConj m
  rwa [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj] at h

/-- Closed-form power representation of the integer Lucas numbers in terms of the golden ratio
and its conjugate: `(intLucas n : ℝ) = φ ^ n + ψ ^ n` for all `n : ℤ`. -/
theorem coe_intLucas_eq (n : ℤ) :
    (intLucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using coe_intLucas_natCast_real m
  · rw [intLucas_neg_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      coe_intLucas_natCast_real, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, ← inv_pow, Real.inv_goldenRatio, Real.inv_goldenConj,
      ← neg_one_mul Real.goldenConj, ← neg_one_mul Real.goldenRatio, mul_pow, mul_pow]
    ring

/-- The integer Lucas sequence satisfies the Fibonacci recurrence
`intLucas (n + 2) = intLucas (n + 1) + intLucas n` for every `n : ℤ`. -/
@[simp, grind =]
theorem intLucas_add_two (n : ℤ) : intLucas (n + 2) = intLucas (n + 1) + intLucas n := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [coe_intLucas_eq]
  have hφ2 : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_ofNat]
  have hψ2 : Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n * Real.goldenConj ^ 2 := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_ofNat]
  have hφ1 : Real.goldenRatio ^ (n + 1) = Real.goldenRatio ^ n * Real.goldenRatio :=
    zpow_add_one₀ Real.goldenRatio_ne_zero n
  have hψ1 : Real.goldenConj ^ (n + 1) = Real.goldenConj ^ n * Real.goldenConj :=
    zpow_add_one₀ Real.goldenConj_ne_zero n
  rw [hφ2, hψ2, hφ1, hψ1, Real.goldenRatio_sq, Real.goldenConj_sq]
  ring

/-- Every nonnegative-index Lucas number is at least `1`. -/
theorem intLucas_pos_of_nonneg (m : ℕ) : 1 ≤ intLucas m := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
    have hrec : intLucas ((k + 2 : ℕ) : ℤ) = intLucas ((k + 1 : ℕ) : ℤ) + intLucas k := by simp
    omega

/-- No integer Lucas number vanishes: `intLucas n ≠ 0` for all `n : ℤ`. -/
theorem intLucas_ne_zero (n : ℤ) : intLucas n ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hpos := intLucas_pos_of_nonneg m
    omega
  · rw [intLucas_neg_natCast]
    refine mul_ne_zero (pow_ne_zero m (by decide)) ?_
    have hpos := intLucas_pos_of_nonneg m
    omega

/-! ### Uniform Fibonacci and square-Fibonacci recurrences along arithmetic progressions -/

private lemma cast_units_neg_one_zpow_real (m : ℤ) :
    ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · simp [Units.val_pow_eq_pow_val]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    have hu : (-1 : ℤˣ)⁻¹ = -1 := by decide
    rw [hu, Units.val_pow_eq_pow_val]
    norm_num

private lemma cast_units_neg_one_zpow_rat (m : ℤ) :
    ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : ℚ) = (-1 : ℚ) ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · simp [Units.val_pow_eq_pow_val]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    have hu : (-1 : ℤˣ)⁻¹ = -1 := by decide
    rw [hu, Units.val_pow_eq_pow_val]
    norm_num

private lemma goldenRatio_zpow_mul_sub (m n : ℤ) (k : ℕ) :
    Real.goldenRatio ^ (m * (n - k)) =
      Real.goldenRatio ^ (m * n) * ((-1 : ℝ) ^ m * Real.goldenConj ^ m) ^ k := by
  have hexp : m * (n - k) = m * n + (-m) * k := by ring
  have hneg : Real.goldenRatio ^ (-m) = (-1 : ℝ) ^ m * Real.goldenConj ^ m := by
    rw [zpow_neg, ← inv_zpow, Real.inv_goldenRatio, ← neg_one_mul Real.goldenConj, mul_zpow]
  rw [hexp, zpow_add₀ Real.goldenRatio_ne_zero, zpow_mul _ (-m) k, zpow_natCast, hneg]

private lemma goldenConj_zpow_mul_sub (m n : ℤ) (k : ℕ) :
    Real.goldenConj ^ (m * (n - k)) =
      Real.goldenConj ^ (m * n) * ((-1 : ℝ) ^ m * Real.goldenRatio ^ m) ^ k := by
  have hexp : m * (n - k) = m * n + (-m) * k := by ring
  have hneg : Real.goldenConj ^ (-m) = (-1 : ℝ) ^ m * Real.goldenRatio ^ m := by
    rw [zpow_neg, ← inv_zpow, Real.inv_goldenConj, ← neg_one_mul Real.goldenRatio, mul_zpow]
  rw [hexp, zpow_add₀ Real.goldenConj_ne_zero, zpow_mul _ (-m) k, zpow_natCast, hneg]

/-- Uniform second-order recurrence for Fibonacci numbers along arithmetic progressions over `ℤ`:
for all `m, n : ℤ`,
`Int.fib (m * n) = intLucas m * Int.fib (m * (n - 1)) + (-1) ^ (m + 1) * Int.fib (m * (n - 2))`. -/
theorem fib_mul_recurrence (m n : ℤ) :
    Int.fib (m * n) =
      intLucas m * Int.fib (m * (n - 1)) + ↑((-1 : ℤˣ) ^ (m + 1)) * Int.fib (m * (n - 2)) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [coe_intLucas_eq, cast_units_neg_one_zpow_real]
  simp only [Real.coe_intFib_eq]
  rw [show (n - 1 : ℤ) = n - (1 : ℕ) by norm_num,
    show (n - 2 : ℤ) = n - (2 : ℕ) by norm_num,
    goldenRatio_zpow_mul_sub m n 1, goldenConj_zpow_mul_sub m n 1,
    goldenRatio_zpow_mul_sub m n 2, goldenConj_zpow_mul_sub m n 2,
    zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0) m]
  have hAB : Real.goldenRatio ^ m * Real.goldenConj ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]
  have hε2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  field_simp [h5]
  grind

/-- Rational-cast form of `fib_mul_recurrence` using `zpow` on `ℚ` for `(-1) ^ (m + 1)`. -/
theorem coe_fib_mul_recurrence (m n : ℤ) :
    (Int.fib (m * n) : ℚ) =
      intLucas m * Int.fib (m * (n - 1)) + (-1 : ℚ) ^ (m + 1) * Int.fib (m * (n - 2)) := by
  have h := congrArg (Int.cast (R := ℚ)) (fib_mul_recurrence m n)
  push_cast at h
  rwa [cast_units_neg_one_zpow_rat] at h

/-- Specialization of `fib_mul_recurrence` to nonnegative stride `m : ℕ` and arbitrary integer
index `n : ℤ`. -/
theorem fib_natCast_mul_recurrence (m : ℕ) (n : ℤ) :
    Int.fib (m * n) =
      intLucas m * Int.fib (m * (n - 1)) + (-1 : ℤ) ^ (m + 1) * Int.fib (m * (n - 2)) := by
  have h := fib_mul_recurrence m n
  rwa [← Nat.cast_add_one, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    at h

/-- Natural-number version of the uniform Fibonacci recurrence: for `m, n : ℕ` with `2 ≤ n`,
`Nat.fib (m * n) = intLucas m * Nat.fib (m * (n - 1)) + (-1) ^ (m + 1) * Nat.fib (m * (n - 2))`. -/
theorem fib_mul_nat_recurrence {m n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib (m * n) : ℤ) =
      intLucas m * Nat.fib (m * (n - 1)) + (-1 : ℤ) ^ (m + 1) * Nat.fib (m * (n - 2)) := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have h := fib_natCast_mul_recurrence m n
  have hsub1 : (m : ℤ) * ((n : ℤ) - 1) = ((m * (n - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hsub2 : (m : ℤ) * ((n : ℤ) - 2) = ((m * (n - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat]
  have hmul : (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) := (Nat.cast_mul m n).symm
  rw [hmul, hsub1, hsub2, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
  exact h

/-- Explicit second-order recurrences for `Int.fib (m * n)` at strides `m = 1, 2, 3, 4, 5` for all
`n : ℤ`. -/
theorem fib_mul_recurrence_one_to_five (n : ℤ) :
    Int.fib n = Int.fib (n - 1) + Int.fib (n - 2) ∧
      Int.fib (2 * n) = 3 * Int.fib (2 * (n - 1)) - Int.fib (2 * (n - 2)) ∧
      Int.fib (3 * n) = 4 * Int.fib (3 * (n - 1)) + Int.fib (3 * (n - 2)) ∧
      Int.fib (4 * n) = 7 * Int.fib (4 * (n - 1)) - Int.fib (4 * (n - 2)) ∧
      Int.fib (5 * n) = 11 * Int.fib (5 * (n - 1)) + Int.fib (5 * (n - 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using fib_natCast_mul_recurrence 1 n
  · have h := fib_natCast_mul_recurrence 2 n
    have hL : intLucas 2 = 3 := rfl
    norm_num [hL] at h
    linarith
  · have h := fib_natCast_mul_recurrence 3 n
    have hL : intLucas 3 = 4 := rfl
    norm_num [hL] at h
    linarith
  · have h := fib_natCast_mul_recurrence 4 n
    have hL : intLucas 4 = 7 := rfl
    norm_num [hL] at h
    linarith
  · have h := fib_natCast_mul_recurrence 5 n
    have hL : intLucas 5 = 11 := rfl
    norm_num [hL] at h
    linarith

/-- Uniform third-order recurrence for squared Fibonacci numbers `Int.fib (m * n) ^ 2` over `ℤ`:
for all `m, n : ℤ`,
`Int.fib (m * n) ^ 2 = (5 * Int.fib m ^ 2 + 3 * (-1) ^ m) * (Int.fib (m * (n - 1)) ^ 2 -
(-1) ^ m * Int.fib (m * (n - 2)) ^ 2) + (-1) ^ m * Int.fib (m * (n - 3)) ^ 2`. -/
theorem fib_sq_mul_recurrence (m n : ℤ) :
    Int.fib (m * n) ^ 2 =
      (5 * Int.fib m ^ 2 + 3 * ↑((-1 : ℤˣ) ^ m)) *
          (Int.fib (m * (n - 1)) ^ 2 - ↑((-1 : ℤˣ) ^ m) * Int.fib (m * (n - 2)) ^ 2) +
        ↑((-1 : ℤˣ) ^ m) * Int.fib (m * (n - 3)) ^ 2 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [cast_units_neg_one_zpow_real]
  simp only [Real.coe_intFib_eq]
  rw [show (n - 1 : ℤ) = n - (1 : ℕ) by norm_num,
    show (n - 2 : ℤ) = n - (2 : ℕ) by norm_num,
    show (n - 3 : ℤ) = n - (3 : ℕ) by norm_num,
    goldenRatio_zpow_mul_sub m n 1, goldenConj_zpow_mul_sub m n 1,
    goldenRatio_zpow_mul_sub m n 2, goldenConj_zpow_mul_sub m n 2,
    goldenRatio_zpow_mul_sub m n 3, goldenConj_zpow_mul_sub m n 3]
  have hAB : Real.goldenRatio ^ m * Real.goldenConj ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]
  have hε2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [div_pow, h5sq]
  grind

/-- Rational-cast form of `fib_sq_mul_recurrence` using `zpow` on `ℚ` for `(-1) ^ m`. -/
theorem coe_fib_sq_mul_recurrence (m n : ℤ) :
    (Int.fib (m * n) : ℚ) ^ 2 =
      (5 * (Int.fib m : ℚ) ^ 2 + 3 * (-1 : ℚ) ^ m) *
          ((Int.fib (m * (n - 1)) : ℚ) ^ 2 - (-1 : ℚ) ^ m * (Int.fib (m * (n - 2)) : ℚ) ^ 2) +
        (-1 : ℚ) ^ m * (Int.fib (m * (n - 3)) : ℚ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℚ)) (fib_sq_mul_recurrence m n)
  push_cast at h
  rwa [cast_units_neg_one_zpow_rat] at h

/-- Specialization of `fib_sq_mul_recurrence` to nonnegative stride `m : ℕ` and arbitrary
integer index `n : ℤ`. -/
theorem fib_sq_natCast_mul_recurrence (m : ℕ) (n : ℤ) :
    Int.fib (m * n) ^ 2 =
      (5 * Int.fib m ^ 2 + 3 * (-1 : ℤ) ^ m) *
          (Int.fib (m * (n - 1)) ^ 2 - (-1 : ℤ) ^ m * Int.fib (m * (n - 2)) ^ 2) +
        (-1 : ℤ) ^ m * Int.fib (m * (n - 3)) ^ 2 := by
  simpa [Units.val_pow_eq_pow_val] using fib_sq_mul_recurrence m n

/-- Natural-number version of the uniform squared-Fibonacci recurrence: for `m, n : ℕ` with
`3 ≤ n`,
`Nat.fib (m * n) ^ 2 = (5 * Nat.fib m ^ 2 + 3 * (-1) ^ m) *
(Nat.fib (m * (n - 1)) ^ 2 - (-1) ^ m * Nat.fib (m * (n - 2)) ^ 2) +
(-1) ^ m * Nat.fib (m * (n - 3)) ^ 2`. -/
theorem fib_sq_mul_nat_recurrence {m n : ℕ} (hn : 3 ≤ n) :
    (Nat.fib (m * n) : ℤ) ^ 2 =
      (5 * (Nat.fib m : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ m) *
          ((Nat.fib (m * (n - 1)) : ℤ) ^ 2 - (-1 : ℤ) ^ m * (Nat.fib (m * (n - 2)) : ℤ) ^ 2) +
        (-1 : ℤ) ^ m * (Nat.fib (m * (n - 3)) : ℤ) ^ 2 := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 3) hn
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn
  have h := fib_sq_natCast_mul_recurrence m n
  have hsub1 : (m : ℤ) * ((n : ℤ) - 1) = ((m * (n - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hsub2 : (m : ℤ) * ((n : ℤ) - 2) = ((m * (n - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn2, Nat.cast_ofNat]
  have hsub3 : (m : ℤ) * ((n : ℤ) - 3) = ((m * (n - 3) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat]
  have hmul : (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) := (Nat.cast_mul m n).symm
  rw [hmul, hsub1, hsub2, hsub3, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast,
    Int.fib_natCast] at h
  exact h

/-! ### Uniform Fibonacci and squared-Fibonacci summation identities -/

/-- Partial sum of the first `n` Fibonacci numbers:
`∑ k ∈ Finset.range n, Nat.fib k = Nat.fib (n + 1) - 1`. -/
theorem sum_range_fib (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.fib k = Nat.fib (n + 1) - 1 := by
  have h := Nat.fib_succ_eq_succ_sum n
  omega

/-- Inclusive partial sum of Fibonacci numbers up to `n`:
`∑ k ∈ Finset.range (n + 1), Nat.fib k = Nat.fib (n + 2) - 1`. -/
theorem sum_range_succ_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.fib k = Nat.fib (n + 2) - 1 :=
  sum_range_fib (n + 1)

private lemma three_le_intLucas_of_two_le : ∀ {m : ℕ}, 2 ≤ m → 3 ≤ intLucas m
  | 2, _ => by decide
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := three_le_intLucas_of_two_le (m := m + 3) (by omega)
    have hpos := intLucas_pos_of_nonneg (m + 2)
    have hrec : intLucas ((m + 4 : ℕ) : ℤ) =
        intLucas ((m + 3 : ℕ) : ℤ) + intLucas ((m + 2 : ℕ) : ℤ) := by
      rw [show ((m + 4 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) + 2 by omega,
        show ((m + 3 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) + 1 by omega]
      exact intLucas_add_two (m + 2)
    omega

/-- For every positive stride `1 ≤ m`, the characteristic-polynomial denominator
`intLucas m - 1 - (-1) ^ m` is nonzero in `ℚ`. -/
theorem intLucas_sub_one_sub_neg_one_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (intLucas m : ℚ) - 1 - (-1) ^ m ≠ 0 := by
  suffices hpos : (1 : ℤ) ≤ intLucas m - 1 - (-1) ^ m by
    have hq : (1 : ℚ) ≤ (intLucas m : ℚ) - 1 - (-1) ^ m := by exact_mod_cast hpos
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · decide
  · have hL : 3 ≤ intLucas m := three_le_intLucas_of_two_le hm2
    have hpow : (-1 : ℤ) ^ m ≤ 1 := by
      rcases m.even_or_odd with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    omega

/-- Uniform closed-form summation identity for Fibonacci numbers along an arithmetic progression
of stride `m ≥ 1`:
`∑ k ∈ Finset.range n, F_{m k} = (F_{m n} (1 - L_m) + F_{m (n + 1)} - F_m) / (L_m - 1 - (-1)^m)`. -/
theorem sum_range_fib_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.fib (m * k) : ℚ) =
      ((Nat.fib (m * n) : ℚ) * (1 - intLucas m) + Nat.fib (m * (n + 1)) - Nat.fib m) /
        (intLucas m - 1 - (-1) ^ m) := by
  rw [eq_div_iff (intLucas_sub_one_sub_neg_one_pow_ne_zero hm)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hrec_int := fib_mul_nat_recurrence (m := m) (n := k + 2) (by omega)
    have hrec : (Nat.fib (m * (k + 2)) : ℚ) =
        intLucas m * Nat.fib (m * (k + 1)) - (-1 : ℚ) ^ m * Nat.fib (m * k) := by
      have hq := congrArg (Int.cast (R := ℚ)) hrec_int
      push_cast [pow_succ] at hq
      linarith
    have hidx1 : k + 1 + 1 = k + 2 := by omega
    rw [hidx1, hrec]
    ring

/-- Auxiliary vanishing identity for squared Fibonacci numbers:
`(5 F_m^2 - 4) F_m^2 - F_{2 m}^2 = -8 F_m^2 (((-1)^m + 1) / 2)` for all `m : ℕ`. -/
theorem fib_sq_vanish_identity (m : ℕ) :
    (5 * (Nat.fib m : ℚ) ^ 2 - 4) * (Nat.fib m : ℚ) ^ 2 - (Nat.fib (2 * m) : ℚ) ^ 2 =
      -8 * (Nat.fib m : ℚ) ^ 2 * (((-1 : ℚ) ^ m + 1) / 2) := by
  have hdup := LinearRecurrence.lucasU_two_mul (1 : ℚ) (-1) m
  have hdisc := LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq (1 : ℚ) (-1) m
  rw [LinearRecurrence.lucasU_one_neg_one_eq_fib,
    LinearRecurrence.lucasU_one_neg_one_eq_fib] at hdup
  rw [LinearRecurrence.lucasU_one_neg_one_eq_fib] at hdisc
  rw [hdup]
  linear_combination -(Nat.fib m : ℚ) ^ 2 * hdisc

private lemma cast_lucasV_one_neg_one_rat (m : ℕ) :
    (intLucas m : ℚ) = LinearRecurrence.lucasV (1 : ℚ) (-1) m := by
  rw [intLucas_natCast_eq_lucasV]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two]
    push_cast [ih0, ih1]
    ring

/-- For every positive `1 ≤ m`, the `m`-th Lucas number satisfies `L_m = F_{2 m} / F_m` in `ℚ`. -/
theorem intLucas_eq_fib_two_mul_div_fib {m : ℕ} (hm : 1 ≤ m) :
    (intLucas m : ℚ) = (Nat.fib (2 * m) : ℚ) / Nat.fib m := by
  have hpos : 0 < Nat.fib m := Nat.fib_pos.mpr hm
  have hne : (Nat.fib m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [eq_div_iff hne, mul_comm, cast_lucasV_one_neg_one_rat]
  have hdup := LinearRecurrence.lucasU_two_mul (1 : ℚ) (-1) m
  rw [LinearRecurrence.lucasU_one_neg_one_eq_fib,
    LinearRecurrence.lucasU_one_neg_one_eq_fib] at hdup
  exact hdup.symm

/-- For every odd `m : ℕ`, the Lucas--Fibonacci discriminant identity reduces to
`4 - 5 F_m^2 + L_m^2 = 0`. -/
theorem four_sub_five_mul_fib_sq_add_intLucas_sq_of_odd {m : ℕ} (hm : Odd m) :
    4 - 5 * (Nat.fib m : ℚ) ^ 2 + (intLucas m : ℚ) ^ 2 = 0 := by
  rw [cast_lucasV_one_neg_one_rat]
  have hdisc := LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq (1 : ℚ) (-1) m
  rw [LinearRecurrence.lucasU_one_neg_one_eq_fib, hm.neg_one_pow] at hdisc
  linarith

/-- For every odd `m : ℕ`, the raw squared-Fibonacci summation denominator
`10 * (Nat.fib m : ℚ) ^ 2 - 8` is nonzero. -/
theorem ten_mul_fib_sq_sub_eight_ne_zero_of_odd {m : ℕ} (hm : Odd m) :
    10 * (Nat.fib m : ℚ) ^ 2 - 8 ≠ 0 := by
  have hpos : 1 ≤ Nat.fib m := Nat.fib_pos.mpr hm.pos
  have hq : (1 : ℚ) ≤ Nat.fib m := by exact_mod_cast hpos
  nlinarith

/-- Raw `polysum` closed form for the sum of squared Fibonacci numbers along an odd-stride
arithmetic progression: for `Odd m` and `n : ℕ`,
`∑ k ∈ Finset.range n, F_{m k}^2 = (F_{m n}^2 (7 - 10 F_m^2) + (F_{m(n+1)}^2 - F_m^2)
(4 - 5 F_m^2) + F_{m(n+2)}^2 - F_{2 m}^2) / (10 F_m^2 - 8)`. -/
theorem sum_range_fib_mul_sq_raw {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.fib (m * k) : ℚ) ^ 2 =
      ((Nat.fib (m * n) : ℚ) ^ 2 * (7 - 10 * (Nat.fib m : ℚ) ^ 2) +
          ((Nat.fib (m * (n + 1)) : ℚ) ^ 2 - (Nat.fib m : ℚ) ^ 2) *
            (4 - 5 * (Nat.fib m : ℚ) ^ 2) +
        (Nat.fib (m * (n + 2)) : ℚ) ^ 2 - (Nat.fib (2 * m) : ℚ) ^ 2) /
        (10 * (Nat.fib m : ℚ) ^ 2 - 8) := by
  rw [eq_div_iff (ten_mul_fib_sq_sub_eight_ne_zero_of_odd hm)]
  induction n with
  | zero =>
    simp [mul_comm m 2]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hrec_int := fib_sq_mul_nat_recurrence (m := m) (n := k + 3) (by omega)
    rw [hm.neg_one_pow] at hrec_int
    have hrec : (Nat.fib (m * (k + 3)) : ℚ) ^ 2 =
        (5 * (Nat.fib m : ℚ) ^ 2 - 3) *
          ((Nat.fib (m * (k + 2)) : ℚ) ^ 2 + (Nat.fib (m * (k + 1)) : ℚ) ^ 2) -
          (Nat.fib (m * k) : ℚ) ^ 2 := by
      have hq := congrArg (Int.cast (R := ℚ)) hrec_int
      push_cast at hq
      linarith
    have hidx2 : k + 1 + 1 = k + 2 := by omega
    have hidx3 : k + 1 + 2 = k + 3 := by omega
    rw [hidx2, hidx3, hrec]
    ring

/-- Simplified closed-form sum of squared Fibonacci numbers along an odd-stride arithmetic
progression (`Int.fib` index form): for `Odd m` and `n : ℕ`,
`∑ k ∈ Finset.range n, F_{m k}^2 = F_{m n} F_{m (n - 1)} / L_m`. -/
theorem sum_range_intFib_mul_sq_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.fib (m * k) : ℚ) ^ 2 =
      (Int.fib (m * (n : ℤ)) : ℚ) * Int.fib (m * ((n : ℤ) - 1)) / intLucas m := by
  have hL : (intLucas m : ℚ) ≠ 0 := by exact_mod_cast intLucas_ne_zero m
  rw [eq_div_iff hL]
  suffices hint : (∑ k ∈ Finset.range n, (Nat.fib (m * k) : ℤ) ^ 2) * intLucas m =
      Int.fib ((m : ℤ) * n) * Int.fib ((m : ℤ) * ((n : ℤ) - 1)) by
    exact_mod_cast hint
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hrec := fib_natCast_mul_recurrence m (k + 1)
    have hm1 : Even (m + 1) := hm.add_one
    rw [hm1.neg_one_pow, one_mul, add_sub_cancel_right,
      show ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 by ring] at hrec
    have hcast_mk : (Nat.fib (m * k) : ℤ) = Int.fib ((m : ℤ) * k) := by
      rw [← Int.fib_natCast, Nat.cast_mul]
    have hsucc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
    rw [hsucc, add_sub_cancel_right, hrec, hcast_mk]
    ring

/-- Simplified closed-form sum of squared Fibonacci numbers along an odd-stride arithmetic
progression (`Nat.fib` index form): for `Odd m` and `n : ℕ`,
`∑ k ∈ Finset.range n, F_{m k}^2 = F_{m n} F_{m (n - 1)} / L_m`. -/
theorem sum_range_fib_mul_sq_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.fib (m * k) : ℚ) ^ 2 =
      (Nat.fib (m * n) : ℚ) * Nat.fib (m * (n - 1)) / intLucas m := by
  rw [sum_range_intFib_mul_sq_of_odd hm n]
  cases n with
  | zero => simp
  | succ k =>
    have h1 : Int.fib ((m : ℤ) * ((k + 1 : ℕ) : ℤ)) = Nat.fib (m * (k + 1)) := by
      rw [← Nat.cast_mul, Int.fib_natCast]
    have h2 : Int.fib ((m : ℤ) * (((k + 1 : ℕ) : ℤ) - 1)) = Nat.fib (m * k) := by
      rw [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_mul, Int.fib_natCast]
    rw [h1, h2, Nat.add_sub_cancel, Int.cast_natCast, Int.cast_natCast]

/-- Equivalence of the raw `polysum` rational expression and the simplified Lucas-quotient
formula for `∑_{k < n} F_{m k}^2` whenever `m` is odd. -/
theorem fib_mul_sq_raw_eq_simplified_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    ((Nat.fib (m * n) : ℚ) ^ 2 * (7 - 10 * (Nat.fib m : ℚ) ^ 2) +
        ((Nat.fib (m * (n + 1)) : ℚ) ^ 2 - (Nat.fib m : ℚ) ^ 2) *
          (4 - 5 * (Nat.fib m : ℚ) ^ 2) +
      (Nat.fib (m * (n + 2)) : ℚ) ^ 2 - (Nat.fib (2 * m) : ℚ) ^ 2) /
      (10 * (Nat.fib m : ℚ) ^ 2 - 8) =
      (Nat.fib (m * n) : ℚ) * Nat.fib (m * (n - 1)) / intLucas m :=
  (sum_range_fib_mul_sq_raw hm n).symm.trans (sum_range_fib_mul_sq_of_odd hm n)

/-- Sharpness witness for the odd-stride hypothesis: at even stride `m = 2` and `n = 3`,
`∑_{k < 3} F_{2 k}^2 = 10 ≠ 8 = F_6 F_4 / L_2`. -/
theorem not_sum_range_fib_mul_sq_even :
    ∑ k ∈ Finset.range 3, (Nat.fib (2 * k) : ℚ) ^ 2 ≠
      (Nat.fib (2 * 3) : ℚ) * Nat.fib (2 * (3 - 1)) / intLucas 2 := by
  have hL : intLucas 2 = 3 := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hL]
  norm_num

end Papers.arxiv_2206_14852

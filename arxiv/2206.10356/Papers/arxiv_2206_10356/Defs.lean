module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356v1, https://arxiv.org/abs/2206.10356v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Sums of Fibonacci Numbers Close to a Power of 2: Definitions and Elementary Bounds

This module defines the Diophantine closeness predicates for sums of two Fibonacci numbers and for
Lucas numbers, records the explicit solution sets, establishes Binet-formula estimates and numeric
bounds involving the golden ratio, proves the elementary exponential inequalities used in the
reduction step, and establishes the irrationality of `log 2 / log φ`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_10356.IsCloseToPowTwo`: closeness of a natural number to `2 ^ a`.
- `Papers.arxiv_2206_10356.IsFibSumCloseToPowTwo`: solution predicate for `|F_n + F_m - 2^a|`.
- `Papers.arxiv_2206_10356.IsLucasCloseToPowTwo`: solution predicate for `|L_n - 2^a|`.
- `Papers.arxiv_2206_10356.fibSumSolutions`, `Papers.arxiv_2206_10356.lucasSolutions`: the
  52 Fibonacci-sum solution triples and 9 Lucas solution pairs.
- `Papers.arxiv_2206_10356.goldenRatio_pow_eq_fib_add`,
  `Papers.arxiv_2206_10356.two_mul_goldenRatio_pow_eq_lucas_add_fib_sqrt_five`: algebraic
  expansions of powers of `Real.goldenRatio`.
- `Papers.arxiv_2206_10356.goldenRatio_zpow_sub_two_le_fib`,
  `Papers.arxiv_2206_10356.fib_le_goldenRatio_pow_sub_one`,
  `Papers.arxiv_2206_10356.fib_eq_goldenRatio_pow_mul`,
  `Papers.arxiv_2206_10356.fib_le_repaired_eq5`,
  `Papers.arxiv_2206_10356.fib_sum_lt_078_mul_goldenRatio_pow`,
  `Papers.arxiv_2206_10356.a_gt_eq7`, `Papers.arxiv_2206_10356.a_lt_eq7`: Binet-formula and
  logarithmic bounds relating `n` and `a`.
- `Papers.arxiv_2206_10356.abs_lt_two_mul_abs_exp_sub_one`: elementary bound on `|x|` from
  `|exp x - 1|`.
- `Papers.arxiv_2206_10356.gamma`, `Papers.arxiv_2206_10356.irrational_gamma`: the ratio
  `log 2 / log φ` and its irrationality.

## Source correspondence

Formalizes Sections 1, 2, 3.1 ((1.2), (2.1)–(2.2), (3.1)–(3.3)), 3.2 (elementary inequalities and
irrationality of `γ`), and the Appendix solution list of Elchin Hasanalizade,
*Sums of Fibonacci numbers close to a power of 2*, `arXiv:2206.10356v1`.

## Mathematical notes

- For odd `n ≥ 3`, `F_n = α^n (1 + α^{-2n}) / √5` exceeds `α^n (1 - α^{-6}) / √5`;
  `not_fib_three_le_source_eq5` witnesses this at `n = 3`, while `fib_le_repaired_eq5` proves the
  sharp upper bound `F_n ≤ α^n (1 + α^{-6}) / √5` for all `n ≥ 2`.
- Subtracting the upper bound (3.3) on `a` from `n` yields
  `n (log 2 - log α) / log 2 - 1 < n - a` (`n_sub_a_gt_repaired`), whereas the unscaled bound with
  `1 - log α` in the numerator fails at `(42, 29, 28)` (`not_n_sub_a_source_404`).
-/

public section

namespace Papers.arxiv_2206_10356

/-! ### Core Definitions and Solution Sets -/

/-- A natural number `m` is close to `2 ^ a` when `|(m : ℝ) - 2 ^ a| < 2 ^ (a / 2)`. -/
def IsCloseToPowTwo (m a : ℕ) : Prop :=
  |(m : ℝ) - (2 : ℝ) ^ a| < (2 : ℝ) ^ ((a : ℝ) / 2)

/-- Definitional equation for `IsCloseToPowTwo`. -/
theorem isCloseToPowTwo_def :
    IsCloseToPowTwo =
      fun (m a : ℕ) ↦ |(m : ℝ) - (2 : ℝ) ^ a| < (2 : ℝ) ^ ((a : ℝ) / 2) := by
  rfl

@[simp]
theorem isCloseToPowTwo_iff (m a : ℕ) :
    IsCloseToPowTwo m a ↔ |(m : ℝ) - (2 : ℝ) ^ a| < (2 : ℝ) ^ ((a : ℝ) / 2) :=
  Iff.rfl

/-- Closeness to `2 ^ a` is equivalent to the integer square inequality
`((m : ℤ) - 2 ^ a) ^ 2 < 2 ^ a`. -/
theorem isCloseToPowTwo_iff_sq_lt (m a : ℕ) :
    IsCloseToPowTwo m a ↔ ((m : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a := by
  rw [isCloseToPowTwo_iff]
  have hpow : ((2 : ℝ) ^ ((a : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ a := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((a : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    have hmul : (a : ℝ) / 2 * (2 : ℕ) = (a : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hpos : 0 < (2 : ℝ) ^ ((a : ℝ) / 2) := by positivity
  have hsq : |(m : ℝ) - (2 : ℝ) ^ a| < (2 : ℝ) ^ ((a : ℝ) / 2) ↔
      ((m : ℝ) - (2 : ℝ) ^ a) ^ 2 < (2 : ℝ) ^ a := by
    constructor
    · intro h
      have hneg : -((2 : ℝ) ^ ((a : ℝ) / 2)) < |(m : ℝ) - (2 : ℝ) ^ a| :=
        lt_of_lt_of_le (neg_lt_zero.mpr hpos) (abs_nonneg _)
      have h1 : |(m : ℝ) - (2 : ℝ) ^ a| ^ 2 < ((2 : ℝ) ^ ((a : ℝ) / 2)) ^ 2 :=
        sq_lt_sq' hneg h
      rwa [sq_abs, hpow] at h1
    · intro h
      have h1 : ((m : ℝ) - (2 : ℝ) ^ a) ^ 2 < ((2 : ℝ) ^ ((a : ℝ) / 2)) ^ 2 :=
        lt_of_lt_of_eq h hpow.symm
      exact abs_lt_of_sq_lt_sq h1 (le_of_lt hpos)
  rw [hsq]
  have hcast : (((((m : ℤ) - (2 : ℤ) ^ a) ^ 2 : ℤ) : ℝ) < (((2 : ℤ) ^ a : ℤ) : ℝ)) ↔
      ((m : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a := Int.cast_lt
  simpa using hcast

/-- A triple `(n, m, a)` of positive integers with `m ≤ n` such that `F_n + F_m` is close to
`2 ^ a`. -/
def IsFibSumCloseToPowTwo (n m a : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.fib n + Nat.fib m) a

/-- Definitional equation for `IsFibSumCloseToPowTwo`. -/
theorem isFibSumCloseToPowTwo_def :
    IsFibSumCloseToPowTwo = fun n m a ↦
      1 ≤ m ∧ m ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.fib n + Nat.fib m) a := by
  rfl

@[simp]
theorem isFibSumCloseToPowTwo_iff (n m a : ℕ) :
    IsFibSumCloseToPowTwo n m a ↔
      1 ≤ m ∧ m ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.fib n + Nat.fib m) a :=
  Iff.rfl

/-- Characterization of `IsFibSumCloseToPowTwo` via an exact integer square inequality. -/
theorem isFibSumCloseToPowTwo_iff_sq_lt (n m a : ℕ) :
    IsFibSumCloseToPowTwo n m a ↔
      1 ≤ m ∧ m ≤ n ∧ 1 ≤ a ∧
        ((Nat.fib n + Nat.fib m : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a := by
  rw [isFibSumCloseToPowTwo_iff, isCloseToPowTwo_iff_sq_lt]
  push_cast
  rfl

/-- Since `F_1 = F_2 = 1`, any solution `(n, 1, a)` with `2 ≤ n` yields a solution `(n, 2, a)`. -/
theorem isFibSumCloseToPowTwo_of_m_eq_one {n a : ℕ}
    (h : IsFibSumCloseToPowTwo n 1 a) (hn : 2 ≤ n) :
    IsFibSumCloseToPowTwo n 2 a := by
  rw [isFibSumCloseToPowTwo_iff] at h ⊢
  refine ⟨by omega, hn, h.2.2.1, ?_⟩
  simpa [Nat.fib_one, Nat.fib_two] using h.2.2.2

/-- A pair `(n, a)` of positive integers such that the Lucas number `L_n` is close to `2 ^ a`. -/
def IsLucasCloseToPowTwo (n a : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.lucas n) a

/-- Definitional equation for `IsLucasCloseToPowTwo`. -/
theorem isLucasCloseToPowTwo_def :
    IsLucasCloseToPowTwo = fun n a ↦ 1 ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.lucas n) a := by
  rfl

@[simp]
theorem isLucasCloseToPowTwo_iff (n a : ℕ) :
    IsLucasCloseToPowTwo n a ↔ 1 ≤ n ∧ 1 ≤ a ∧ IsCloseToPowTwo (Nat.lucas n) a :=
  Iff.rfl

/-- Characterization of `IsLucasCloseToPowTwo` via an exact integer square inequality. -/
theorem isLucasCloseToPowTwo_iff_sq_lt (n a : ℕ) :
    IsLucasCloseToPowTwo n a ↔
      1 ≤ n ∧ 1 ≤ a ∧ ((Nat.lucas n : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a := by
  rw [isLucasCloseToPowTwo_iff, isCloseToPowTwo_iff_sq_lt]

/-- For `1 ≤ n`, `L_{n + 1}` is close to `2 ^ a` if and only if `(n + 2, n, a)` is a Fibonacci-sum
solution, using `L_{n + 1} = F_n + F_{n + 2}`. -/
theorem isLucasCloseToPowTwo_succ_iff_fibSum {n a : ℕ} (hn : 1 ≤ n) :
    IsLucasCloseToPowTwo (n + 1) a ↔ IsFibSumCloseToPowTwo (n + 2) n a := by
  rw [isLucasCloseToPowTwo_iff, isFibSumCloseToPowTwo_iff,
    Nat.lucas_succ_eq_fib_add_fib_add_two, add_comm (Nat.fib n)]
  constructor
  · rintro ⟨_, ha, hclose⟩
    exact ⟨hn, by omega, ha, hclose⟩
  · rintro ⟨_, _, ha, hclose⟩
    exact ⟨by omega, ha, hclose⟩

/-- The 52 triples `(n, m, a)` of positive integers with `m ≤ n` such that `F_n + F_m` is close
to `2 ^ a`. -/
def fibSumSolutions : Finset (ℕ × ℕ × ℕ) :=
  { (1, 1, 1), (2, 1, 1), (2, 2, 1), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 2),
    (4, 1, 2), (4, 2, 2), (4, 3, 2), (4, 4, 3), (5, 1, 3), (5, 2, 3), (5, 3, 3), (5, 4, 3),
    (5, 5, 3), (6, 1, 3), (6, 2, 3), (6, 3, 3), (6, 5, 4), (6, 6, 4), (7, 1, 4), (7, 2, 4),
    (7, 3, 4), (7, 4, 4), (7, 5, 4), (8, 6, 5), (8, 7, 5), (9, 1, 5), (9, 2, 5), (9, 3, 5),
    (9, 4, 5), (9, 9, 6), (10, 3, 6), (10, 4, 6), (10, 5, 6), (10, 6, 6), (10, 7, 6),
    (11, 9, 7), (13, 6, 8), (13, 7, 8), (13, 8, 8), (13, 9, 8), (14, 12, 9), (16, 6, 10),
    (16, 7, 10), (16, 8, 10), (16, 9, 10), (16, 10, 10), (23, 19, 15), (42, 29, 28) }

/-- Definitional equation for `fibSumSolutions`. -/
theorem fibSumSolutions_def :
    fibSumSolutions =
      { (1, 1, 1), (2, 1, 1), (2, 2, 1), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 2),
        (4, 1, 2), (4, 2, 2), (4, 3, 2), (4, 4, 3), (5, 1, 3), (5, 2, 3), (5, 3, 3), (5, 4, 3),
        (5, 5, 3), (6, 1, 3), (6, 2, 3), (6, 3, 3), (6, 5, 4), (6, 6, 4), (7, 1, 4), (7, 2, 4),
        (7, 3, 4), (7, 4, 4), (7, 5, 4), (8, 6, 5), (8, 7, 5), (9, 1, 5), (9, 2, 5), (9, 3, 5),
        (9, 4, 5), (9, 9, 6), (10, 3, 6), (10, 4, 6), (10, 5, 6), (10, 6, 6), (10, 7, 6),
        (11, 9, 7), (13, 6, 8), (13, 7, 8), (13, 8, 8), (13, 9, 8), (14, 12, 9), (16, 6, 10),
        (16, 7, 10), (16, 8, 10), (16, 9, 10), (16, 10, 10), (23, 19, 15), (42, 29, 28) } := by
  rfl

/-- There are exactly 52 triples in `fibSumSolutions`. -/
theorem card_fibSumSolutions : fibSumSolutions.card = 52 := by
  decide

/-- Every triple `(n, m, a) ∈ fibSumSolutions` satisfies `n ≤ 42`. -/
theorem le_42_of_mem_fibSumSolutions {n m a : ℕ} (h : (n, m, a) ∈ fibSumSolutions) : n ≤ 42 := by
  have hall : ∀ p ∈ fibSumSolutions, p.1 ≤ 42 := by decide
  exact hall (n, m, a) h

/-- Every triple `(n, m, a) ∈ fibSumSolutions` satisfies `a ≤ 28`. -/
theorem le_28_of_mem_fibSumSolutions {n m a : ℕ} (h : (n, m, a) ∈ fibSumSolutions) : a ≤ 28 := by
  have hall : ∀ p ∈ fibSumSolutions, p.2.2 ≤ 28 := by decide
  exact hall (n, m, a) h

/-- Every triple in `fibSumSolutions` satisfies `IsFibSumCloseToPowTwo`. -/
theorem isFibSumCloseToPowTwo_of_mem_fibSumSolutions {n m a : ℕ}
    (h : (n, m, a) ∈ fibSumSolutions) : IsFibSumCloseToPowTwo n m a := by
  rw [isFibSumCloseToPowTwo_iff_sq_lt]
  have hall : ∀ p ∈ fibSumSolutions,
      1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧
        ((Nat.fib p.1 + Nat.fib p.2.1 : ℤ) - (2 : ℤ) ^ p.2.2) ^ 2 < (2 : ℤ) ^ p.2.2 := by
    decide
  exact hall (n, m, a) h

/-- The 9 pairs `(n, a)` of positive integers such that the Lucas number `L_n` is close to
`2 ^ a`. -/
def lucasSolutions : Finset (ℕ × ℕ) :=
  {(1, 1), (2, 1), (2, 2), (3, 2), (4, 3), (6, 4), (7, 5), (10, 7), (13, 9)}

/-- Definitional equation for `lucasSolutions`. -/
theorem lucasSolutions_def :
    lucasSolutions =
      {(1, 1), (2, 1), (2, 2), (3, 2), (4, 3), (6, 4), (7, 5), (10, 7), (13, 9)} := by
  rfl

/-- There are exactly 9 pairs in `lucasSolutions`. -/
theorem card_lucasSolutions : lucasSolutions.card = 9 := by
  decide

/-- Every pair in `lucasSolutions` satisfies `IsLucasCloseToPowTwo`. -/
theorem isLucasCloseToPowTwo_of_mem_lucasSolutions {n a : ℕ} (h : (n, a) ∈ lucasSolutions) :
    IsLucasCloseToPowTwo n a := by
  have hall : ∀ p ∈ lucasSolutions,
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        ((Nat.fib (p.1 - 1) + Nat.fib (p.1 + 1) : ℤ) - (2 : ℤ) ^ p.2) ^ 2 <
          (2 : ℤ) ^ p.2 := by
    decide
  obtain ⟨hn, ha, hsq⟩ := hall (n, a) h
  rw [isLucasCloseToPowTwo_iff_sq_lt]
  refine ⟨hn, ha, ?_⟩
  have hluc : Nat.lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using Nat.lucas_succ_eq_fib_add_fib_add_two k
  rw [hluc]
  simpa using hsq

/-! ### Golden Ratio Identities and Numeric Bounds -/

/-- For every `p ≥ 1`, `φ ^ p = F_p * φ + F_{p - 1}`. -/
theorem goldenRatio_pow_eq_fib_add {p : ℕ} (hp : 1 ≤ p) :
    Real.goldenRatio ^ p = (Nat.fib p : ℝ) * Real.goldenRatio + (Nat.fib (p - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h := Real.goldenRatio_mul_fib_succ_add_fib k
  simpa [mul_comm] using h.symm

/-- For every `p : ℕ`, `2 * φ ^ p = L_p + F_p * √5`. -/
theorem two_mul_goldenRatio_pow_eq_lucas_add_fib_sqrt_five (p : ℕ) :
    2 * Real.goldenRatio ^ p = (Nat.lucas p : ℝ) + (Nat.fib p : ℝ) * Real.sqrt 5 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 =>
      simp [Nat.lucas_zero]
    | 1 =>
      rw [pow_one, Nat.lucas_one, Nat.fib_one, Real.goldenRatio]
      push_cast
      ring
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hpow : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        rw [pow_add, Real.goldenRatio_sq]
        ring
      rw [hpow, Nat.lucas_add_two, Nat.fib_add_two]
      push_cast
      linarith

/-- Lower bound `2.236 < √5`. -/
theorem sqrt_five_gt : (2.236 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- Upper bound `√5 < 2.2361`. -/
theorem sqrt_five_lt : Real.sqrt 5 < (2.2361 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt_five_gt_tight : (2.23606 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_five_lt_tight : Real.sqrt 5 < (2.23608 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Lower bound `1.618 < φ`. -/
theorem goldenRatio_gt : (1.618 : ℝ) < Real.goldenRatio := by
  have h := sqrt_five_gt
  rw [Real.goldenRatio]
  linarith

/-- Upper bound `φ < 1.6181`. -/
theorem goldenRatio_lt : Real.goldenRatio < (1.6181 : ℝ) := by
  have h := sqrt_five_lt
  rw [Real.goldenRatio]
  linarith

private lemma goldenRatio_gt_tight : (1.61803 : ℝ) < Real.goldenRatio := by
  have h := sqrt_five_gt_tight
  rw [Real.goldenRatio]
  linarith

private lemma goldenRatio_lt_tight : Real.goldenRatio < (1.61804 : ℝ) := by
  have h := sqrt_five_lt_tight
  rw [Real.goldenRatio]
  linarith

/-- Lower bound `0.4812 < log φ`. -/
theorem log_goldenRatio_gt : (0.4812 : ℝ) < Real.log Real.goldenRatio := by
  have hlt : Real.log (1.61803 : ℝ) < Real.log Real.goldenRatio :=
    Real.log_lt_log (by norm_num) goldenRatio_gt_tight
  have hser := Real.sum_range_le_log_div (x := (61803 : ℝ) / 261803) (by norm_num) (by norm_num) 4
  have hdiv : (1 + (61803 : ℝ) / 261803) / (1 - (61803 : ℝ) / 261803) = (1.61803 : ℝ) := by
    norm_num
  rw [hdiv] at hser
  have hsum : (0.2406 : ℝ) ≤
      ∑ i ∈ Finset.range 4, ((61803 : ℝ) / 261803) ^ (2 * i + 1) / (2 * i + 1) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

private lemma log_goldenRatio_lt_tight : Real.log Real.goldenRatio < (0.48123 : ℝ) := by
  have hlt : Real.log Real.goldenRatio < Real.log (1.61804 : ℝ) :=
    Real.log_lt_log Real.goldenRatio_pos goldenRatio_lt_tight
  have hser := Real.sum_range_sub_log_div_le (x := (15451 : ℝ) / 65451)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num) 4
  have hdiv : (1 + (15451 : ℝ) / 65451) / (1 - (15451 : ℝ) / 65451) = (1.61804 : ℝ) := by
    norm_num
  rw [hdiv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15451 / 65451)] at hser
  have hle := (abs_sub_le_iff.mp hser).1
  have hnum : (∑ i ∈ Finset.range 4, ((15451 : ℝ) / 65451) ^ (2 * i + 1) / (2 * i + 1)) +
      ((15451 : ℝ) / 65451) ^ (2 * 4 + 1) / (1 - ((15451 : ℝ) / 65451) ^ 2) < (0.240615 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

/-- Upper bound `log φ < 0.4813`. -/
theorem log_goldenRatio_lt : Real.log Real.goldenRatio < (0.4813 : ℝ) :=
  lt_trans log_goldenRatio_lt_tight (by norm_num)

/-- Lower bound `0.6942 < log φ / log 2`. -/
theorem log_goldenRatio_div_log_two_gt :
    (0.6942 : ℝ) < Real.log Real.goldenRatio / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2_pos]
  have h1 := log_goldenRatio_gt
  have h2 := Real.log_two_lt_d9
  linarith

/-- Upper bound `log φ / log 2 < 0.6943`. -/
theorem log_goldenRatio_div_log_two_lt :
    Real.log Real.goldenRatio / Real.log 2 < (0.6943 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2_pos]
  have h1 := log_goldenRatio_lt_tight
  have h2 := Real.log_two_gt_d9
  linarith

/-! ### Binet Formula and Fibonacci Bounds -/

private lemma goldenRatio_zpow_add_two (m : ℤ) :
    Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  calc
    Real.goldenRatio ^ (m + 2)
        = Real.goldenRatio ^ m * Real.goldenRatio ^ (2 : ℤ) := zpow_add₀ hne m 2
    _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by
          norm_cast
          rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ m * Real.goldenRatio + Real.goldenRatio ^ m := by ring
    _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
          rw [zpow_add_one₀ hne m]

/-- For every `n ≥ 1`, `φ ^ (n - 2) ≤ F_n`. -/
theorem goldenRatio_zpow_sub_two_le_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have h1 : (1 : ℤ) - 2 = -1 := rfl
      rw [Nat.cast_one, h1, zpow_neg_one, Nat.fib_one, Nat.cast_one]
      have hgt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
      exact le_of_lt (inv_lt_one_of_one_lt₀ hgt)
    | 2 =>
      have h2 : (2 : ℤ) - 2 = 0 := rfl
      rw [Nat.cast_ofNat, h2, zpow_zero, Nat.fib_two, Nat.cast_one]
    | k + 3 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk2 := ih (k + 2) (by omega) (by omega)
      have hexp : ((k + 3 : ℕ) : ℤ) - 2 = (((k + 1 : ℕ) : ℤ) - 2) + 2 := by push_cast; ring
      have hexp1 : (((k + 1 : ℕ) : ℤ) - 2) + 1 = ((k + 2 : ℕ) : ℤ) - 2 := by push_cast; ring
      rw [hexp, goldenRatio_zpow_add_two, hexp1, Nat.fib_add_two]
      push_cast at hk1 hk2 ⊢
      linarith

/-- For every `n ≥ 1`, `F_n ≤ φ ^ (n - 1)`. -/
theorem fib_le_goldenRatio_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp
    | 2 =>
      simpa using le_of_lt Real.one_lt_goldenRatio
    | k + 3 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk2 := ih (k + 2) (by omega) (by omega)
      have hpow : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        rw [pow_add, Real.goldenRatio_sq]
        ring
      rw [show k + 1 - 1 = k by omega] at hk1
      rw [show k + 2 - 1 = k + 1 by omega] at hk2
      rw [show k + 3 - 1 = k + 2 by omega, Nat.fib_add_two, hpow]
      push_cast
      linarith

/-- Factored Binet identity: `F_n = φ ^ n * (1 - (-1) ^ n * φ ^ (-2n)) / √5`. -/
theorem fib_eq_goldenRatio_pow_mul (n : ℕ) :
    (Nat.fib n : ℝ) =
      Real.goldenRatio ^ n * (1 - (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))) /
        Real.sqrt 5 := by
  rw [Real.coe_fib_eq]
  congr 1
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by
    have := Real.inv_goldenRatio
    linarith
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hterm : Real.goldenRatio ^ n * ((-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))) =
      Real.goldenConj ^ n := by
    have hpow_conj : Real.goldenConj ^ n = (-1 : ℝ) ^ n * (Real.goldenRatio ^ n)⁻¹ := by
      rw [hpsi, neg_eq_neg_one_mul, mul_pow, inv_pow]
    rw [hpow_conj, ← zpow_natCast Real.goldenRatio n, mul_left_comm, ← zpow_add₀ hne]
    have hexp : (n : ℤ) + -(2 * (n : ℤ)) = -(n : ℤ) := by ring
    rw [hexp, zpow_neg, zpow_natCast]
  linarith

/-- Lower Binet bound: for `n ≥ 2`, `0.38 * φ ^ n < F_n`. -/
theorem fib_gt_038_mul_goldenRatio_pow {n : ℕ} (hn : 2 ≤ n) :
    0.38 * Real.goldenRatio ^ n < (Nat.fib n : ℝ) := by
  rw [fib_eq_goldenRatio_pow_mul]
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt1 : 1 ≤ Real.goldenRatio := le_of_lt Real.one_lt_goldenRatio
  have hpow_pos : 0 < Real.goldenRatio ^ n := pow_pos hphi_pos n
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hterm : (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ)) ≤
      Real.goldenRatio ^ (-4 : ℤ) := by
    have hneg : (-1 : ℝ) ^ n ≤ 1 := by
      rcases Nat.even_or_odd n with he | ho
      · simp [he.neg_one_pow]
      · rw [ho.neg_one_pow]; norm_num
    have hzp_pos : 0 ≤ Real.goldenRatio ^ (-(2 * n : ℤ)) := by positivity
    have hzp_le : Real.goldenRatio ^ (-(2 * n : ℤ)) ≤ Real.goldenRatio ^ (-4 : ℤ) := by
      apply zpow_le_zpow_right₀ hphi_gt1
      omega
    calc
      (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))
          ≤ 1 * Real.goldenRatio ^ (-(2 * n : ℤ)) := mul_le_mul_of_nonneg_right hneg hzp_pos
      _ = Real.goldenRatio ^ (-(2 * n : ℤ)) := one_mul _
      _ ≤ Real.goldenRatio ^ (-4 : ℤ) := hzp_le
  have hphi4 : (6.85 : ℝ) < Real.goldenRatio ^ 4 := by
    have hgt := goldenRatio_gt
    have h1 : (1.618 : ℝ) ^ 4 < Real.goldenRatio ^ 4 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith [show (6.85 : ℝ) < (1.618 : ℝ) ^ 4 by norm_num]
  have hinv4 : Real.goldenRatio ^ (-4 : ℤ) < (1 : ℝ) / 6.85 := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
    exact inv_strictAnti₀ (by norm_num) hphi4
  have hcoef : (0.38 : ℝ) < (1 - Real.goldenRatio ^ (-4 : ℤ)) / Real.sqrt 5 := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hs := sqrt_five_lt
    linarith
  have hstep : (1 - Real.goldenRatio ^ (-4 : ℤ)) / Real.sqrt 5 ≤
      (1 - (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))) / Real.sqrt 5 := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hsqrt_pos)
    linarith
  calc
    0.38 * Real.goldenRatio ^ n
        < (1 - Real.goldenRatio ^ (-4 : ℤ)) / Real.sqrt 5 * Real.goldenRatio ^ n :=
          mul_lt_mul_of_pos_right hcoef hpow_pos
    _ ≤ (1 - (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))) / Real.sqrt 5 *
          Real.goldenRatio ^ n := mul_le_mul_of_nonneg_right hstep (le_of_lt hpow_pos)
    _ = Real.goldenRatio ^ n *
          (1 - (-1 : ℝ) ^ n * Real.goldenRatio ^ (-(2 * n : ℤ))) / Real.sqrt 5 := by ring

/-- Repaired upper Binet bound: for `n ≥ 2`, `F_n ≤ φ ^ n * (1 + φ ^ (-6)) / √5`. -/
theorem fib_le_repaired_eq5 {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib n : ℝ) ≤
      Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5 := by
  rw [fib_eq_goldenRatio_pow_mul]
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt1 : 1 ≤ Real.goldenRatio := le_of_lt Real.one_lt_goldenRatio
  have hpow_pos : 0 ≤ Real.goldenRatio ^ n := by positivity
  have hsqrt_pos : 0 ≤ Real.sqrt 5 := by positivity
  apply div_le_div_of_nonneg_right _ hsqrt_pos
  apply mul_le_mul_of_nonneg_left _ hpow_pos
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul]
    have h1 : 0 ≤ Real.goldenRatio ^ (-(2 * n : ℤ)) := by positivity
    have h2 : 0 ≤ Real.goldenRatio ^ (-6 : ℤ) := by positivity
    linarith
  · rw [ho.neg_one_pow]
    have hn3 : 3 ≤ n := by
      rcases ho with ⟨k, rfl⟩
      omega
    have hzp : Real.goldenRatio ^ (-(2 * n : ℤ)) ≤ Real.goldenRatio ^ (-6 : ℤ) := by
      apply zpow_le_zpow_right₀ hphi_gt1
      omega
    linarith

/-- Outer upper Binet bound: for `n ≥ 2`, `F_n < 0.48 * φ ^ n`. -/
theorem fib_lt_048_mul_goldenRatio_pow {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib n : ℝ) < 0.48 * Real.goldenRatio ^ n := by
  have hle := fib_le_repaired_eq5 hn
  have hpow_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi6 : (17 : ℝ) < Real.goldenRatio ^ 6 := by
    have hgt := goldenRatio_gt
    have h1 : (1.618 : ℝ) ^ 6 < Real.goldenRatio ^ 6 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith [show (17 : ℝ) < (1.618 : ℝ) ^ 6 by norm_num]
  have hinv6 : Real.goldenRatio ^ (-6 : ℤ) < (1 : ℝ) / 17 := by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
    exact inv_strictAnti₀ (by norm_num) hphi6
  have hcoef : (1 + Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5 < 0.48 := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hs := sqrt_five_gt
    linarith
  calc
    (Nat.fib n : ℝ)
        ≤ Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5 := hle
    _ = (1 + Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5 * Real.goldenRatio ^ n := by ring
    _ < 0.48 * Real.goldenRatio ^ n := mul_lt_mul_of_pos_right hcoef hpow_pos

/-- Witness that the upper bound with `- φ ^ (-6)` fails at `n = 3`. -/
theorem not_fib_three_le_source_eq5 :
    ¬ (Nat.fib 3 : ℝ) ≤
        Real.goldenRatio ^ 3 * (1 - Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5 := by
  rw [fib_eq_goldenRatio_pow_mul 3]
  have hpow_pos : 0 < Real.goldenRatio ^ 3 := pow_pos Real.goldenRatio_pos 3
  have hzp_pos : 0 < Real.goldenRatio ^ (-6 : ℤ) := zpow_pos Real.goldenRatio_pos _
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : (-1 : ℝ) ^ 3 = -1 := by norm_num
  rw [show (-(2 * (3 : ℕ) : ℤ)) = (-6 : ℤ) by norm_num, hneg]
  intro hle
  have h1 : Real.goldenRatio ^ 3 * (1 - -1 * Real.goldenRatio ^ (-6 : ℤ)) ≤
      Real.goldenRatio ^ 3 * (1 - Real.goldenRatio ^ (-6 : ℤ)) :=
    (div_le_div_iff_of_pos_right hsqrt_pos).mp hle
  nlinarith

/-- Lower bound for a sum of two Fibonacci numbers: for `n ≥ 2`, `0.38 * φ ^ n < F_n + F_m`. -/
theorem fib_sum_gt_038_mul_goldenRatio_pow {n m : ℕ} (hn : 2 ≤ n) :
    0.38 * Real.goldenRatio ^ n < (Nat.fib n + Nat.fib m : ℝ) := by
  have h := fib_gt_038_mul_goldenRatio_pow hn
  have hm : (0 : ℝ) ≤ (Nat.fib m : ℝ) := Nat.cast_nonneg _
  linarith

/-- Upper bound for a sum of two distinct Fibonacci numbers with `2 ≤ m < n`:
`F_n + F_m < 0.78 * φ ^ n`. -/
theorem fib_sum_lt_078_mul_goldenRatio_pow {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (Nat.fib n + Nat.fib m : ℝ) < 0.78 * Real.goldenRatio ^ n := by
  have hn : 2 ≤ n := by omega
  have hfn := fib_lt_048_mul_goldenRatio_pow hn
  have hfm := fib_lt_048_mul_goldenRatio_pow hm
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt1 : 1 ≤ Real.goldenRatio := le_of_lt Real.one_lt_goldenRatio
  have hpow_le : Real.goldenRatio ^ m ≤ Real.goldenRatio ^ (n - 1) :=
    pow_le_pow_right₀ hphi_gt1 (by omega)
  have hpow_eq : Real.goldenRatio ^ (n - 1) * Real.goldenRatio = Real.goldenRatio ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow_pos : 0 < Real.goldenRatio ^ (n - 1) := pow_pos hphi_pos _
  have hphi_gt : (1.618 : ℝ) < Real.goldenRatio := goldenRatio_gt
  nlinarith

/-- General upper bound for a sum of two Fibonacci numbers with `2 ≤ n` and `m ≤ n`:
`F_n + F_m < φ ^ n`. -/
theorem fib_sum_lt_goldenRatio_pow {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) :
    (Nat.fib n + Nat.fib m : ℝ) < Real.goldenRatio ^ n := by
  have hfn := fib_lt_048_mul_goldenRatio_pow hn
  have hmono : (Nat.fib m : ℝ) ≤ (Nat.fib n : ℝ) := by
    exact_mod_cast Nat.fib_mono hmn
  have hpow_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
  linarith

/-! ### Logarithmic Relations Between `n` and `a` -/

/-- Lower bound on `a` in terms of `n` for any Fibonacci-sum solution with `n ≥ 2`. -/
theorem a_gt_eq7 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 2 ≤ n) :
    (n : ℝ) * (Real.log Real.goldenRatio / Real.log 2) + Real.log 0.38 / Real.log 2 - 1 <
      (a : ℝ) := by
  rw [isFibSumCloseToPowTwo_iff, isCloseToPowTwo_iff] at hsol
  obtain ⟨_, _, ha1, hclose⟩ := hsol
  have hsum_gt : 0.38 * Real.goldenRatio ^ n < (Nat.fib n + Nat.fib m : ℝ) :=
    fib_sum_gt_038_mul_goldenRatio_pow hn
  have hhalf_lt : (2 : ℝ) ^ ((a : ℝ) / 2) < (2 : ℝ) ^ a := by
    rw [← Real.rpow_natCast (2 : ℝ) a]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hupper : (Nat.fib n + Nat.fib m : ℝ) < (2 : ℝ) ^ (a + 1) := by
    have h1 : (Nat.fib n + Nat.fib m : ℝ) - (2 : ℝ) ^ a < (2 : ℝ) ^ ((a : ℝ) / 2) := by
      have := (abs_lt.mp hclose).2
      simpa using this
    rw [pow_succ]
    linarith
  have hlt : 0.38 * Real.goldenRatio ^ n < (2 : ℝ) ^ (a + 1) := lt_trans hsum_gt hupper
  have hpos_lhs : 0 < 0.38 * Real.goldenRatio ^ n := by
    have := pow_pos Real.goldenRatio_pos n
    positivity
  have hlog := Real.log_lt_log hpos_lhs hlt
  rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos Real.goldenRatio_pos n)),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (Real.log 0.38 + (n : ℝ) * Real.log Real.goldenRatio) / Real.log 2 <
      ((a : ℝ) + 1) * Real.log 2 / Real.log 2 :=
    div_lt_div_of_pos_right hlog hlog2_pos
  rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos), add_div, mul_div_assoc] at hdiv
  linarith

/-- Upper bound on `a` in terms of `n` for any Fibonacci-sum solution with `n ≥ 2` and `a ≥ 2`. -/
theorem a_lt_eq7 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 2 ≤ n) (ha : 2 ≤ a) :
    (a : ℝ) < (n : ℝ) * (Real.log Real.goldenRatio / Real.log 2) + 1 := by
  rw [isFibSumCloseToPowTwo_iff, isCloseToPowTwo_iff] at hsol
  obtain ⟨_, hmn, _, hclose⟩ := hsol
  have hsum_lt : (Nat.fib n + Nat.fib m : ℝ) < Real.goldenRatio ^ n :=
    fib_sum_lt_goldenRatio_pow hn hmn
  have hhalf_le : (2 : ℝ) ^ ((a : ℝ) / 2) ≤ (2 : ℝ) ^ (a - 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (a - 1)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hpow_split : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hlower : (2 : ℝ) ^ (a - 1) < (Nat.fib n + Nat.fib m : ℝ) := by
    have h1 : -((2 : ℝ) ^ ((a : ℝ) / 2)) < (Nat.fib n + Nat.fib m : ℝ) - (2 : ℝ) ^ a := by
      have := (abs_lt.mp hclose).1
      simpa using this
    linarith
  have hlt : (2 : ℝ) ^ (a - 1) < Real.goldenRatio ^ n := lt_trans hlower hsum_lt
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (a - 1)) hlt
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : ((a : ℝ) - 1) * Real.log 2 / Real.log 2 <
      (n : ℝ) * Real.log Real.goldenRatio / Real.log 2 :=
    div_lt_div_of_pos_right hlog hlog2_pos
  rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos), mul_div_assoc] at hdiv
  linarith

/-- For any Fibonacci-sum solution with `n > 250`, we have `170 ≤ a`. -/
theorem two_le_a_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 250 < n) :
    170 ≤ a := by
  have hgt := a_gt_eq7 hsol (by omega)
  have hratio := log_goldenRatio_div_log_two_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog038 : -2 * Real.log 2 < Real.log 0.38 := by
    have h1 : Real.log ((2 : ℝ) ^ (-2 : ℤ)) < Real.log 0.38 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_zpow] at h1
    simpa using h1
  have hdiv038 : (-2 : ℝ) < Real.log 0.38 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  have hn_cast : (251 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 251 ≤ n by omega)
  have ha_real : (170 : ℝ) < (a : ℝ) := by nlinarith
  have ha_nat : 170 < a := by exact_mod_cast ha_real
  omega

/-- For any Fibonacci-sum solution with `n > 250`, we have `a < n`. -/
theorem a_lt_n_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 250 < n) :
    a < n := by
  have ha170 := two_le_a_of_gt_250 hsol hn
  have hlt := a_lt_eq7 hsol (by omega) (by omega)
  have hratio := log_goldenRatio_div_log_two_lt
  have hn_cast : (251 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 251 ≤ n by omega)
  have ha_real : (a : ℝ) < (n : ℝ) := by nlinarith
  exact_mod_cast ha_real

/-- Repaired lower bound on `n - a` for any Fibonacci-sum solution with `n ≥ 2` and `a ≥ 2`:
`n * ((log 2 - log φ) / log 2) - 1 < n - a`. -/
theorem n_sub_a_gt_repaired {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 2 ≤ n) (ha : 2 ≤ a) :
    (n : ℝ) * ((Real.log 2 - Real.log Real.goldenRatio) / Real.log 2) - 1 <
      (n : ℝ) - (a : ℝ) := by
  have hlt := a_lt_eq7 hsol hn ha
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hrewrite :
      (n : ℝ) * ((Real.log 2 - Real.log Real.goldenRatio) / Real.log 2) =
        (n : ℝ) - (n : ℝ) * (Real.log Real.goldenRatio / Real.log 2) := by
    field_simp [hlog2_ne]
  linarith

/-- Witness that `(42, 29, 28)` is a Fibonacci-sum solution violating the unscaled bound with
`1 - log φ` in place of `log 2 - log φ`. -/
theorem not_n_sub_a_source_404 :
    IsFibSumCloseToPowTwo 42 29 28 ∧
      ¬ ((42 : ℝ) * ((1 - Real.log Real.goldenRatio) / Real.log 2) - 1 <
        (42 : ℝ) - (28 : ℝ)) := by
  refine ⟨isFibSumCloseToPowTwo_of_mem_fibSumSolutions (by decide), ?_⟩
  intro hlt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt := Real.log_two_lt_d9
  have hphi_lt := log_goldenRatio_lt
  have h1 : (42 : ℝ) * (1 - Real.log Real.goldenRatio) / Real.log 2 < 15 := by
    have : (42 : ℝ) * ((1 - Real.log Real.goldenRatio) / Real.log 2) < 15 := by linarith
    simpa [mul_div_assoc] using this
  have h2 := (div_lt_iff₀ hlog2_pos).mp h1
  linarith

/-! ### Elementary Exponential Bounds and Irrationality of `γ` -/

/-- For every positive real `x`, `x < exp x - 1`. -/
theorem lt_exp_sub_one_of_pos {x : ℝ} (hx : 0 < x) : x < Real.exp x - 1 := by
  have h := Real.add_one_lt_exp (ne_of_gt hx)
  linarith

/-- For every nonzero real `x` with `|exp x - 1| < 1 / 2`, we have `|x| < 2 * |exp x - 1|`. -/
theorem abs_lt_two_mul_abs_exp_sub_one {x : ℝ} (hx0 : x ≠ 0) (hx : |Real.exp x - 1| < 1 / 2) :
    |x| < 2 * |Real.exp x - 1| := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hexp_lt : Real.exp x < 1 := by
      simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hneg
    have habs_exp : |Real.exp x - 1| = 1 - Real.exp x := by
      rw [abs_of_neg (by linarith)]
      ring
    have hexp_gt : (1 : ℝ) / 2 < Real.exp x := by
      rw [habs_exp] at hx
      linarith
    have hneg_pos : 0 < -x := by linarith
    have hbound := lt_exp_sub_one_of_pos hneg_pos
    have hinv_lt : Real.exp (-x) < 2 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp x)⁻¹ < ((1 : ℝ) / 2)⁻¹ := inv_strictAnti₀ (by norm_num) hexp_gt
      simpa using h1
    have hfac : Real.exp (-x) - 1 = Real.exp (-x) * (1 - Real.exp x) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [abs_of_neg hneg, habs_exp]
    have hdiff_pos : 0 < 1 - Real.exp x := by linarith
    nlinarith
  · have hbound := lt_exp_sub_one_of_pos hpos
    have hdiff_pos : 0 < Real.exp x - 1 := by linarith
    rw [abs_of_pos hpos, abs_of_pos hdiff_pos]
    linarith

/-- The ratio `γ = log 2 / log φ` appearing in the linear forms in logarithms. -/
noncomputable def gamma : ℝ :=
  Real.log 2 / Real.log Real.goldenRatio

/-- Definitional equation for `gamma`. -/
theorem gamma_def : gamma = Real.log 2 / Real.log Real.goldenRatio := by
  rfl

/-- `γ = log 2 / log φ` is strictly positive. -/
theorem gamma_pos : 0 < gamma :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos Real.one_lt_goldenRatio)

/-- The ratio `γ = log 2 / log φ` is irrational. -/
theorem irrational_gamma : Irrational gamma := by
  rintro ⟨q, hq⟩
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq.symm ▸ gamma_pos
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hden_pos : 0 < q.den := q.pos
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have ha_pos : 1 ≤ a := by omega
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← ha_cast]
    push_cast
    rfl
  rw [hq_eq, gamma_def] at hq
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hlogphi_ne : Real.log Real.goldenRatio ≠ 0 :=
    ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
  have hcross : (a : ℝ) * Real.log Real.goldenRatio = (b : ℝ) * Real.log 2 := by
    have h1 := (div_eq_div_iff hb_ne hlogphi_ne).mp hq
    linarith
  have hlog_eq : Real.log (Real.goldenRatio ^ a) = Real.log ((2 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]
    exact hcross
  have hpow_eq : Real.goldenRatio ^ a = (2 : ℝ) ^ b := by
    have h1 := congrArg Real.exp hlog_eq
    rw [Real.exp_log (pow_pos Real.goldenRatio_pos a),
      Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)] at h1
    exact h1
  rw [goldenRatio_pow_eq_fib_add ha_pos] at hpow_eq
  have hfib_pos : 0 < Nat.fib a := Nat.fib_pos.mpr (by omega)
  have hfib_ne : (Nat.fib a : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hfib_pos)
  refine Real.goldenRatio_irrational ⟨((2 ^ b : ℕ) - (Nat.fib (a - 1) : ℚ)) / (Nat.fib a : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hfib_ne]
  linarith

end Papers.arxiv_2206_10356

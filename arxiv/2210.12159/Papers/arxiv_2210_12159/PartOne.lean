module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "New binomial Fibonacci sums", arXiv:2210.12159 (arXiv:2210.12159v1),
   https://arxiv.org/abs/2210.12159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2210_12159.Preliminaries

/-!
# Binomial Summation Identities, Part 1

This module formalizes Section 3 (Part 1, lines 232–365) of Kunle Adegoke, Robert Frontczak, and
Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`), under standard Lean axioms.

## Main declarations

* `two_mul_sum_choose_two_mul_zpow_add`, `sqrt_five_mul_sum_choose_two_mul_intFib`,
  `two_mul_sum_choose_two_mul_intLucas`: Laurent/power binomial bisection and two-variable sums.
* `two_mul_sum_two_mul_choose_two_mul_four_mul_intFib`,
  `two_mul_sum_two_mul_choose_two_mul_four_mul_intLucas`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas`: `4 * k + s` sums (`0 < n` for
  `2 * n - 1`), plus `n = 0` counterexamples `...intFib_zero_counterexample` and
  `...intLucas_zero_counterexample`.
* `two_mul_sum_choose_two_mul_intFib_two_mul_add`,
  `two_mul_sum_choose_two_mul_intLucas_two_mul_add`,
  `two_mul_sum_two_mul_choose_two_mul_intFib_two_mul_add`,
  `two_mul_sum_two_mul_choose_two_mul_intLucas_two_mul_add`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_intFib_two_mul`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_intLucas_two_mul`: `2 * k + s` sums and corollaries.
* `two_mul_sum_choose_two_mul_intFib_six_mul_add`,
  `two_mul_sum_choose_two_mul_intLucas_six_mul_add`, `sum_choose_two_mul_intFib_six_mul_add`,
  `sum_choose_two_mul_intLucas_six_mul_add`, `sum_two_mul_choose_two_mul_intFib_six_mul_add`,
  `sum_two_mul_choose_two_mul_intLucas_six_mul_add`,
  `sum_two_mul_sub_one_choose_two_mul_intFib_six_mul`,
  `sum_two_mul_sub_one_choose_two_mul_intLucas_six_mul`: `6 * k + s` sums and corollaries.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`), lines 232–365:
Lemma 7 (`eq.upvt5hu`, `eq.b7rf05c`, `eq.b5o7ghm`), Theorem `thm.rz6m834` (`eq.yqfik8x`–
`eq.blds4xe`), Theorem `eq.ffgnfzm`/`eq.j0dzhsw` and Corollaries (lines 297–326), and Theorem
`F_id_new1`/`L_id_new1` and Corollaries (`eq.rnor47h`, lines 337–365).

## Formalization Notes

* **Theorem `\label{thm.rz6m834}`, `\label{eq.dv1m3af}` and `\label{eq.blds4xe}`** (`main.tex`,
  lines 263, 270–271, `arXiv:2210.12159v1`): Stated for `n ≥ 0`, both `2 * n - 1` identities fail
  at `n = 0` when the empty sum (`= 0`) is compared against the `ℝ`-valued RHS with integer
  powers `2 * (n : ℤ) - 1` and `(n : ℤ) - 1` (`j = 1, s = 1` gives `2 / 5 ≠ 0` and `j = 1, s = 0`
  gives `2 ≠ 0`). Both hold for all `0 < n`.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Lemma 7 and algebraic binomial–power bisection -/

/-- Algebraic binomial bisection with Laurent/integer powers in any field for `z ≠ 0`. -/
theorem two_mul_sum_choose_two_mul_zpow_add {R : Type*} [Field R] (n : ℕ) (r s : ℤ) (x : R)
    {z : R} (hz : z ≠ 0) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : R) * x ^ (n - 2 * k) * z ^ (2 * r * (k : ℤ) + s) =
      z ^ s * (x + z ^ r) ^ n + z ^ s * (x - z ^ r) ^ n := by
  have hbis := congrArg (z ^ s * ·)
    (two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow n x (z ^ r))
  have hlhs :
      z ^ s * (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : R) * x ^ (n - 2 * k) * (z ^ r) ^ (2 * k)) =
        2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : R) * x ^ (n - 2 * k) * z ^ (2 * r * (k : ℤ) + s) := by
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow : z ^ s * (z ^ r) ^ (2 * k) = z ^ (2 * r * (k : ℤ) + s) := by
      rw [← zpow_natCast (z ^ r), ← zpow_mul, ← zpow_add₀ hz]; congr 1; push_cast; ring
    rw [← hzpow]; ring
  rw [hlhs] at hbis; linear_combination hbis

private lemma goldenRatio_zpow_step (j r s : ℤ) (k : ℕ) :
    φ ^ (j * (2 * r * (k : ℤ) + s)) = φ ^ (j * s) * (φ ^ (j * r)) ^ (2 * k) := by
  rw [show j * (2 * r * (k : ℤ) + s) = j * s + j * r * ((2 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_add₀ goldenRatio_ne_zero, show φ ^ (j * r * ((2 * k : ℕ) : ℤ)) = (φ ^ (j * r)) ^ (2 * k)
      by rw [zpow_mul, zpow_natCast]]

private lemma goldenConj_zpow_step (j r s : ℤ) (k : ℕ) :
    ψ ^ (j * (2 * r * (k : ℤ) + s)) = ψ ^ (j * s) * (ψ ^ (j * r)) ^ (2 * k) := by
  rw [show j * (2 * r * (k : ℤ) + s) = j * s + j * r * ((2 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_add₀ goldenConj_ne_zero, show ψ ^ (j * r * ((2 * k : ℕ) : ℤ)) = (ψ ^ (j * r)) ^ (2 * k)
      by rw [zpow_mul, zpow_natCast]]

private lemma sqrt_five_mul_coe_intFib (m : ℤ) : √5 * (Int.fib m : ℝ) = φ ^ m - ψ ^ m := by
  rw [coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]

/-- Two-variable even-index binomial Fibonacci summation identity over `ℝ`. -/
theorem sqrt_five_mul_sum_choose_two_mul_intFib (j r s : ℤ) (n : ℕ) (x z : ℝ) :
    2 * √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * s) * ((x + φ ^ (j * r) * z) ^ n + (x - φ ^ (j * r) * z) ^ n) -
        ψ ^ (j * s) * ((x + ψ ^ (j * r) * z) ^ n + (x - ψ ^ (j * r) * z) ^ n) := by
  have hterm (k : ℕ) :
      √5 * ((n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ)) =
        φ ^ (j * s) * ((n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k)) -
          ψ ^ (j * s) *
            ((n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k)) := by
    have hfib : √5 * (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
        φ ^ (j * s) * (φ ^ (j * r)) ^ (2 * k) - ψ ^ (j * s) * (ψ ^ (j * r)) ^ (2 * k) := by
      rw [sqrt_five_mul_coe_intFib, goldenRatio_zpow_step, goldenConj_zpow_step]
    rw [mul_pow, mul_pow]
    linear_combination (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) * hfib
  rw [mul_assoc, Finset.mul_sum]; simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_sub, ← mul_assoc, mul_comm (2 : ℝ) (φ ^ (j * s)), mul_assoc,
    ← mul_assoc 2 (ψ ^ (j * s)), mul_comm (2 : ℝ) (ψ ^ (j * s)), mul_assoc,
    two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow,
    two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow]

/-- Two-variable even-index binomial Lucas summation identity over `ℝ`. -/
theorem two_mul_sum_choose_two_mul_intLucas (j r s : ℤ) (n : ℕ) (x z : ℝ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * s) * ((x + φ ^ (j * r) * z) ^ n + (x - φ ^ (j * r) * z) ^ n) +
        ψ ^ (j * s) * ((x + ψ ^ (j * r) * z) ^ n + (x - ψ ^ (j * r) * z) ^ n) := by
  have hterm (k : ℕ) :
      (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
        φ ^ (j * s) * ((n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k)) +
          ψ ^ (j * s) *
            ((n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k)) := by
    have hluc : (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
        φ ^ (j * s) * (φ ^ (j * r)) ^ (2 * k) + ψ ^ (j * s) * (ψ ^ (j * r)) ^ (2 * k) := by
      rw [coe_intLucas_eq', goldenRatio_zpow_step, goldenConj_zpow_step]
    rw [mul_pow, mul_pow]
    linear_combination (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) * hluc
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, ← mul_assoc, mul_comm (2 : ℝ) (φ ^ (j * s)), mul_assoc,
    ← mul_assoc 2 (ψ ^ (j * s)), mul_comm (2 : ℝ) (ψ ^ (j * s)), mul_assoc,
    two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow,
    two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow]

/-! ### Step `4 * k + s` binomial sums and `n = 0` counterexamples -/

private lemma neg_one_zpow_sq (j : ℤ) : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show j + j = 2 * j by ring, zpow_mul]; norm_num

private lemma neg_one_zpow_pow_two_mul (j : ℤ) (n : ℕ) : ((-1 : ℝ) ^ j) ^ (2 * n) = 1 := by
  rw [pow_mul, show ((-1 : ℝ) ^ j) ^ 2 = 1 by linear_combination neg_one_zpow_sq j, one_pow]

private lemma neg_one_zpow_pow_two_mul_sub_one (j : ℤ) {n : ℕ} (hn : 0 < n) :
    ((-1 : ℝ) ^ j) ^ (2 * n - 1) = (-1 : ℝ) ^ j := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, neg_one_zpow_pow_two_mul, one_mul]

private lemma neg_sqrt_five_pow_two_mul_sub_one {n : ℕ} (hn : 0 < n) :
    (-√5 : ℝ) ^ (2 * n - 1) = -√5 * (5 : ℝ) ^ (n - 1) := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]; norm_num; ring

private lemma neg_one_zpow_pow_mul_sum_choose (n : ℕ) (j : ℤ) (c : ℝ) (f : ℕ → ℝ) :
    ((-1 : ℝ) ^ j) ^ n * (c * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * f k) =
      c * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * ((-1 : ℝ) ^ j) ^ (n - 2 * k) * (1 : ℝ) ^ (2 * k) * f k := by
  rw [mul_left_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hsub : ((-1 : ℝ) ^ j) ^ (n - 2 * k) = ((-1 : ℝ) ^ j) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 2 * k ≤ n)]
    rw [pow_add, neg_one_zpow_pow_two_mul, mul_one]
  rw [hsub, one_pow]; ring

private lemma goldenRatio_zpow_add_pow (j s : ℤ) (n : ℕ) :
    φ ^ (j * s) * (φ ^ j) ^ n = φ ^ (j * ((n : ℤ) + s)) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenRatio_ne_zero]; congr 1; ring

private lemma goldenConj_zpow_add_pow (j s : ℤ) (n : ℕ) :
    ψ ^ (j * s) * (ψ ^ j) ^ n = ψ ^ (j * ((n : ℤ) + s)) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenConj_ne_zero]; congr 1; ring

private lemma sum_choose_two_mul_four_mul_intFib_aux (n : ℕ) (s j : ℤ) :
    ((-1 : ℝ) ^ j) ^ n * (2 * √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.fib (j * (4 * (k : ℤ) + s)) : ℝ)) =
      (Int.lucas j : ℝ) ^ n * (φ ^ (j * ((n : ℤ) + s)) - ψ ^ (j * ((n : ℤ) + s))) +
        (-√5) ^ n * (Int.fib j : ℝ) ^ n *
          (φ ^ (j * ((n : ℤ) + s)) - (-1 : ℝ) ^ n * ψ ^ (j * ((n : ℤ) + s))) := by
  have h := sqrt_five_mul_sum_choose_two_mul_intFib j 2 s n ((-1 : ℝ) ^ j) 1
  simp only [show (2 : ℤ) * 2 = 4 by norm_num] at h
  rw [neg_one_zpow_pow_mul_sum_choose, h]
  simp only [mul_one, mul_comm j 2, neg_one_zpow_add_goldenRatio_two_mul,
    neg_one_zpow_sub_goldenRatio_two_mul, neg_one_zpow_add_goldenConj_two_mul,
    neg_one_zpow_sub_goldenConj_two_mul, mul_pow,
    show (√5 : ℝ) ^ n = (-1 : ℝ) ^ n * (-√5) ^ n by rw [← mul_pow]; ring_nf]
  linear_combination (Int.lucas j : ℝ) ^ n * goldenRatio_zpow_add_pow j s n -
    (Int.lucas j : ℝ) ^ n * goldenConj_zpow_add_pow j s n +
    (-√5) ^ n * (Int.fib j : ℝ) ^ n * goldenRatio_zpow_add_pow j s n -
    (-√5) ^ n * (Int.fib j : ℝ) ^ n * (-1 : ℝ) ^ n * goldenConj_zpow_add_pow j s n

private lemma sum_choose_two_mul_four_mul_intLucas_aux (n : ℕ) (s j : ℤ) :
    ((-1 : ℝ) ^ j) ^ n * (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas (j * (4 * (k : ℤ) + s)) : ℝ)) =
      (Int.lucas j : ℝ) ^ n * (φ ^ (j * ((n : ℤ) + s)) + ψ ^ (j * ((n : ℤ) + s))) +
        (-√5) ^ n * (Int.fib j : ℝ) ^ n *
          (φ ^ (j * ((n : ℤ) + s)) + (-1 : ℝ) ^ n * ψ ^ (j * ((n : ℤ) + s))) := by
  have h := two_mul_sum_choose_two_mul_intLucas j 2 s n ((-1 : ℝ) ^ j) 1
  simp only [show (2 : ℤ) * 2 = 4 by norm_num] at h
  rw [neg_one_zpow_pow_mul_sum_choose, h]
  simp only [mul_one, mul_comm j 2, neg_one_zpow_add_goldenRatio_two_mul,
    neg_one_zpow_sub_goldenRatio_two_mul, neg_one_zpow_add_goldenConj_two_mul,
    neg_one_zpow_sub_goldenConj_two_mul, mul_pow,
    show (√5 : ℝ) ^ n = (-1 : ℝ) ^ n * (-√5) ^ n by rw [← mul_pow]; ring_nf]
  linear_combination (Int.lucas j : ℝ) ^ n * goldenRatio_zpow_add_pow j s n +
    (Int.lucas j : ℝ) ^ n * goldenConj_zpow_add_pow j s n +
    (-√5) ^ n * (Int.fib j : ℝ) ^ n * goldenRatio_zpow_add_pow j s n +
    (-√5) ^ n * (Int.fib j : ℝ) ^ n * (-1 : ℝ) ^ n * goldenConj_zpow_add_pow j s n

/-- Even-index `4 * k + s` binomial Fibonacci identity. -/
theorem two_mul_sum_two_mul_choose_two_mul_four_mul_intFib (n : ℕ) (s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.fib (j * (4 * (k : ℤ) + s)) =
      (Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) *
        Int.fib (j * (2 * (n : ℤ) + s)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sum_choose_two_mul_four_mul_intFib_aux (2 * n) s j
  rw [show (2 * n) / 2 = n by omega, neg_one_zpow_pow_two_mul, one_mul,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    show (-√5 : ℝ) ^ (2 * n) = (5 : ℝ) ^ n by rw [pow_mul]; norm_num,
    ← sqrt_five_mul_coe_intFib] at h
  have hreal : √5 * (2 * ∑ k ∈ Finset.Icc 0 n,
      (((2 * n).choose (2 * k) : ℤ) : ℝ) * (Int.fib (j * (4 * (k : ℤ) + s)) : ℝ)) =
      √5 * (((Int.lucas j : ℝ) ^ (2 * n) + (5 : ℝ) ^ n * (Int.fib j : ℝ) ^ (2 * n)) *
        (Int.fib (j * (2 * (n : ℤ) + s)) : ℝ)) := by push_cast at h ⊢; linear_combination h
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- Even-index `4 * k + s` binomial Lucas identity. -/
theorem two_mul_sum_two_mul_choose_two_mul_four_mul_intLucas (n : ℕ) (s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.lucas (j * (4 * (k : ℤ) + s)) =
      (Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) *
        Int.lucas (j * (2 * (n : ℤ) + s)) := by
  have h := sum_choose_two_mul_four_mul_intLucas_aux (2 * n) s j
  rw [show (2 * n) / 2 = n by omega, neg_one_zpow_pow_two_mul, one_mul,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    show (-√5 : ℝ) ^ (2 * n) = (5 : ℝ) ^ n by rw [pow_mul]; norm_num, ← coe_intLucas_eq'] at h
  have hreal : (2 * ∑ k ∈ Finset.Icc 0 n,
      (((2 * n).choose (2 * k) : ℤ) : ℝ) * (Int.lucas (j * (4 * (k : ℤ) + s)) : ℝ)) =
      ((Int.lucas j : ℝ) ^ (2 * n) + (5 : ℝ) ^ n * (Int.fib j : ℝ) ^ (2 * n)) *
        (Int.lucas (j * (2 * (n : ℤ) + s)) : ℝ) := by push_cast at h ⊢; linear_combination h
  exact_mod_cast hreal

/-- Odd-index `4 * k + s` binomial Fibonacci identity for `0 < n`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib {n : ℕ} (hn : 0 < n)
    (s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℤ) * Int.fib (j * (4 * (k : ℤ) + s)) =
      (j.negOnePow : ℤ) *
        (Int.lucas j ^ (2 * n - 1) * Int.fib (j * (2 * (n : ℤ) + s - 1)) -
          5 ^ (n - 1) * Int.fib j ^ (2 * n - 1) * Int.lucas (j * (2 * (n : ℤ) + s - 1))) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sum_choose_two_mul_four_mul_intFib_aux (2 * n - 1) s j
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [show (2 * n - 1) / 2 = n - 1 by omega, neg_one_zpow_pow_two_mul_sub_one j hn,
    hodd.neg_one_pow, neg_one_mul, sub_neg_eq_add,
    neg_sqrt_five_pow_two_mul_sub_one hn,
    show ((2 * n - 1 : ℕ) : ℤ) + s = 2 * (n : ℤ) + s - 1 by omega,
    ← sqrt_five_mul_coe_intFib, ← coe_intLucas_eq'] at h
  have hmul := congrArg ((-1 : ℝ) ^ j * ·) h
  rw [← mul_assoc, neg_one_zpow_sq, one_mul] at hmul
  have hreal : √5 * (2 * ∑ k ∈ Finset.Icc 0 (n - 1),
      (((2 * n - 1).choose (2 * k) : ℤ) : ℝ) * (Int.fib (j * (4 * (k : ℤ) + s)) : ℝ)) =
      √5 * (((j.negOnePow : ℤ) : ℝ) *
        ((Int.lucas j : ℝ) ^ (2 * n - 1) * (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ) -
          (5 : ℝ) ^ (n - 1) * (Int.fib j : ℝ) ^ (2 * n - 1) *
            (Int.lucas (j * (2 * (n : ℤ) + s - 1)) : ℝ))) := by
    rw [Int.coe_negOnePow_zpow]; push_cast at hmul ⊢; linear_combination hmul
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- Odd-index `4 * k + s` binomial Lucas identity for `0 < n`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas {n : ℕ} (hn : 0 < n)
    (s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℤ) * Int.lucas (j * (4 * (k : ℤ) + s)) =
      (j.negOnePow : ℤ) *
        (Int.lucas j ^ (2 * n - 1) * Int.lucas (j * (2 * (n : ℤ) + s - 1)) -
          5 ^ n * Int.fib j ^ (2 * n - 1) * Int.fib (j * (2 * (n : ℤ) + s - 1))) := by
  have h := sum_choose_two_mul_four_mul_intLucas_aux (2 * n - 1) s j
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [show (2 * n - 1) / 2 = n - 1 by omega, neg_one_zpow_pow_two_mul_sub_one j hn,
    hodd.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, neg_sqrt_five_pow_two_mul_sub_one hn,
    show ((2 * n - 1 : ℕ) : ℤ) + s = 2 * (n : ℤ) + s - 1 by omega,
    ← sqrt_five_mul_coe_intFib, ← coe_intLucas_eq'] at h
  have hmul := congrArg ((-1 : ℝ) ^ j * ·) h
  have h5term : -√5 * (5 : ℝ) ^ (n - 1) * (Int.fib j : ℝ) ^ (2 * n - 1) *
        (√5 * (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ)) =
      -((5 : ℝ) ^ n * (Int.fib j : ℝ) ^ (2 * n - 1) *
        (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ)) := by
    have h5sq : √5 * √5 * (5 : ℝ) ^ (n - 1) = (5 : ℝ) ^ n := by
      rw [mul_self_sqrt (by norm_num), ← pow_succ', Nat.sub_add_cancel hn]
    linear_combination -(Int.fib j : ℝ) ^ (2 * n - 1) *
      (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ) * h5sq
  rw [← mul_assoc, neg_one_zpow_sq, one_mul, h5term] at hmul
  have hreal : (2 * ∑ k ∈ Finset.Icc 0 (n - 1),
      (((2 * n - 1).choose (2 * k) : ℤ) : ℝ) * (Int.lucas (j * (4 * (k : ℤ) + s)) : ℝ)) =
      ((j.negOnePow : ℤ) : ℝ) *
        ((Int.lucas j : ℝ) ^ (2 * n - 1) * (Int.lucas (j * (2 * (n : ℤ) + s - 1)) : ℝ) -
          (5 : ℝ) ^ n * (Int.fib j : ℝ) ^ (2 * n - 1) *
            (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ)) := by
    rw [Int.coe_negOnePow_zpow]; push_cast at hmul ⊢; linear_combination hmul
  exact_mod_cast hreal

/-- Counterexample refuting `\label{eq.dv1m3af}` at `n = 0, j = 1, s = 1` (`0 ≠ 2 / 5`). -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib_zero_counterexample :
    ∃ (n : ℕ) (s j : ℤ),
      2 * ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          Ring.choose (2 * (n : ℝ) - 1) (2 * k.natAbs) *
            (Int.fib (j * (4 * k + s)) : ℝ) ≠
        ((j.negOnePow : ℤ) : ℝ) *
          ((Int.lucas j : ℝ) ^ (2 * (n : ℤ) - 1) * (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ) -
            (5 : ℝ) ^ ((n : ℤ) - 1) * (Int.fib j : ℝ) ^ (2 * (n : ℤ) - 1) *
              (Int.lucas (j * (2 * (n : ℤ) + s - 1)) : ℝ)) := by
  refine ⟨0, 1, 1, ?_⟩
  rw [show Finset.Icc (0 : ℤ) ((0 : ℕ) - 1 : ℤ) = ∅ by decide, Finset.sum_empty, mul_zero]
  norm_num [Int.lucas_one, Int.fib_one, Int.fib_zero, Int.lucas_zero]

/-- Counterexample refuting `\label{eq.blds4xe}` at `n = 0, j = 1, s = 0` (`0 ≠ 2`). -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas_zero_counterexample :
    ∃ (n : ℕ) (s j : ℤ),
      2 * ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          Ring.choose (2 * (n : ℝ) - 1) (2 * k.natAbs) *
            (Int.lucas (j * (4 * k + s)) : ℝ) ≠
        ((j.negOnePow : ℤ) : ℝ) *
          ((Int.lucas j : ℝ) ^ (2 * (n : ℤ) - 1) *
              (Int.lucas (j * (2 * (n : ℤ) + s - 1)) : ℝ) -
            (5 : ℝ) ^ n * (Int.fib j : ℝ) ^ (2 * (n : ℤ) - 1) *
              (Int.fib (j * (2 * (n : ℤ) + s - 1)) : ℝ)) := by
  refine ⟨0, 0, 1, ?_⟩
  have hfibm1 : Int.fib (-1) = 1 := by
    rw [Int.fib_neg_eq_neg_negOnePow_mul]; norm_num [Int.fib_one]
  rw [show Finset.Icc (0 : ℤ) ((0 : ℕ) - 1 : ℤ) = ∅ by decide, Finset.sum_empty, mul_zero]
  norm_num [Int.lucas_one, Int.fib_one, Int.lucas_neg_one, hfibm1]

/-! ### Step `2 * k + s` binomial sums and specializations -/

private lemma goldenRatio_zpow_mul_goldenConj_pow (s : ℤ) (n : ℕ) :
    φ ^ s * ψ ^ n = ((s.negOnePow : ℤ) : ℝ) * ψ ^ ((n : ℤ) - s) := by
  rw [← zpow_natCast ψ]; nth_rw 1 [show (n : ℤ) = s + ((n : ℤ) - s) by ring]
  rw [zpow_add₀ goldenConj_ne_zero, ← mul_assoc, ← mul_zpow, goldenRatio_mul_goldenConj,
    ← Int.coe_negOnePow_zpow]

private lemma goldenConj_zpow_mul_goldenRatio_pow (s : ℤ) (n : ℕ) :
    ψ ^ s * φ ^ n = ((s.negOnePow : ℤ) : ℝ) * φ ^ ((n : ℤ) - s) := by
  rw [← zpow_natCast φ]; nth_rw 1 [show (n : ℤ) = s + ((n : ℤ) - s) by ring]
  rw [zpow_add₀ goldenRatio_ne_zero, ← mul_assoc, ← mul_zpow, mul_comm ψ φ,
    goldenRatio_mul_goldenConj, ← Int.coe_negOnePow_zpow]

private lemma goldenRatio_zpow_mul_pow (s : ℤ) (m : ℕ) : φ ^ s * φ ^ m = φ ^ ((m : ℤ) + s) := by
  rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero, add_comm]

private lemma goldenConj_zpow_mul_pow (s : ℤ) (m : ℕ) : ψ ^ s * ψ ^ m = ψ ^ ((m : ℤ) + s) := by
  rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero, add_comm]

private lemma goldenRatio_two_mul_rhs (n : ℕ) (s : ℤ) :
    φ ^ s * ((1 + φ ^ (1 : ℤ)) ^ n + (1 - φ ^ (1 : ℤ)) ^ n) =
      φ ^ (((2 * n : ℕ) : ℤ) + s) + ((s.negOnePow : ℤ) : ℝ) * ψ ^ ((n : ℤ) - s) := by
  rw [zpow_one, one_add_goldenRatio, one_sub_goldenConj, ← pow_mul, mul_add,
    goldenRatio_zpow_mul_pow, goldenRatio_zpow_mul_goldenConj_pow]

private lemma goldenConj_two_mul_rhs (n : ℕ) (s : ℤ) :
    ψ ^ s * ((1 + ψ ^ (1 : ℤ)) ^ n + (1 - ψ ^ (1 : ℤ)) ^ n) =
      ψ ^ (((2 * n : ℕ) : ℤ) + s) + ((s.negOnePow : ℤ) : ℝ) * φ ^ ((n : ℤ) - s) := by
  rw [zpow_one, one_add_goldenConj, one_sub_goldenRatio, ← pow_mul, mul_add,
    goldenConj_zpow_mul_pow, goldenConj_zpow_mul_goldenRatio_pow]

private lemma even_natCast_iff (n : ℕ) : Even (n : ℤ) ↔ Even n :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k.natAbs, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

private lemma negOnePow_natCast_add_of_odd {n : ℕ} (hn : Odd n) (s : ℤ) :
    (((n : ℤ) + s).negOnePow : ℤ) = -(s.negOnePow : ℤ) := by
  have hnz : Odd (n : ℤ) := by obtain ⟨k, hk⟩ := hn; exact ⟨k, by omega⟩
  rw [Int.negOnePow_add, Int.negOnePow_odd _ hnz]; simp

private lemma negOnePow_natCast_add_of_even {n : ℕ} (hn : Even n) (s : ℤ) :
    (((n : ℤ) + s).negOnePow : ℤ) = (s.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_even _ ((even_natCast_iff n).mpr hn)]; simp

/-- Unit-step binomial Fibonacci identity. -/
theorem two_mul_sum_choose_two_mul_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ) + s) =
      Int.fib (2 * (n : ℤ) + s) - (s.negOnePow : ℤ) * Int.fib ((n : ℤ) - s) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 1 s n 1 1
  simp only [one_pow, one_mul, mul_one] at h
  rw [goldenRatio_two_mul_rhs, goldenConj_two_mul_rhs] at h
  have hreal : √5 * (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (Int.fib (2 * (k : ℤ) + s) : ℝ)) =
      √5 * ((Int.fib (2 * (n : ℤ) + s) : ℝ) -
        ((s.negOnePow : ℤ) : ℝ) * (Int.fib ((n : ℤ) - s) : ℝ)) := by
    push_cast at h ⊢
    linear_combination h - sqrt_five_mul_coe_intFib (2 * (n : ℤ) + s) +
      ((s.negOnePow : ℤ) : ℝ) * sqrt_five_mul_coe_intFib ((n : ℤ) - s)
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- Unit-step binomial Lucas identity. -/
theorem two_mul_sum_choose_two_mul_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + s) =
      Int.lucas (2 * (n : ℤ) + s) + (s.negOnePow : ℤ) * Int.lucas ((n : ℤ) - s) := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 1 s n 1 1
  simp only [one_pow, one_mul, mul_one] at h
  rw [goldenRatio_two_mul_rhs, goldenConj_two_mul_rhs] at h
  have hreal : (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (Int.lucas (2 * (k : ℤ) + s) : ℝ)) =
      (Int.lucas (2 * (n : ℤ) + s) : ℝ) +
        ((s.negOnePow : ℤ) : ℝ) * (Int.lucas ((n : ℤ) - s) : ℝ) := by
    push_cast at h ⊢
    linear_combination h - coe_intLucas_eq' (2 * (n : ℤ) + s) -
      ((s.negOnePow : ℤ) : ℝ) * coe_intLucas_eq' ((n : ℤ) - s)
  exact_mod_cast hreal

/-- Even-index specialization of `two_mul_sum_choose_two_mul_intFib_two_mul_add`. -/
theorem two_mul_sum_two_mul_choose_two_mul_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ) + s) =
      if Odd n then Int.lucas ((n : ℤ) + s) * Int.fib (3 * (n : ℤ))
      else Int.fib ((n : ℤ) + s) * Int.lucas (3 * (n : ℤ)) := by
  have h := two_mul_sum_choose_two_mul_intFib_two_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega] at h; rw [h]
  have hadd : 3 * (n : ℤ) + ((n : ℤ) + s) = 2 * ((2 * n : ℕ) : ℤ) + s := by push_cast; ring
  have hsub : 3 * (n : ℤ) - ((n : ℤ) + s) = ((2 * n : ℕ) : ℤ) - s := by push_cast; ring
  by_cases hn : Odd n
  · simp only [hn, ↓reduceIte]
    have hv := Int.fib_add_add_negOnePow_mul_fib_sub (3 * (n : ℤ)) ((n : ℤ) + s)
    rw [hadd, hsub, negOnePow_natCast_add_of_odd hn] at hv; linear_combination hv
  · simp only [hn, ↓reduceIte]
    have hv := Int.fib_add_sub_negOnePow_mul_fib_sub (3 * (n : ℤ)) ((n : ℤ) + s)
    rw [hadd, hsub, negOnePow_natCast_add_of_even (Nat.not_odd_iff_even.mp hn)] at hv; exact hv

/-- Even-index specialization of `two_mul_sum_choose_two_mul_intLucas_two_mul_add`. -/
theorem two_mul_sum_two_mul_choose_two_mul_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + s) =
      if Odd n then 5 * Int.fib ((n : ℤ) + s) * Int.fib (3 * (n : ℤ))
      else Int.lucas ((n : ℤ) + s) * Int.lucas (3 * (n : ℤ)) := by
  have h := two_mul_sum_choose_two_mul_intLucas_two_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega] at h; rw [h]
  have hadd : 3 * (n : ℤ) + ((n : ℤ) + s) = 2 * ((2 * n : ℕ) : ℤ) + s := by push_cast; ring
  have hsub : 3 * (n : ℤ) - ((n : ℤ) + s) = ((2 * n : ℕ) : ℤ) - s := by push_cast; ring
  by_cases hn : Odd n
  · simp only [hn, ↓reduceIte]
    have hv := Int.lucas_add_sub_negOnePow_mul_lucas_sub (3 * (n : ℤ)) ((n : ℤ) + s)
    rw [hadd, hsub, negOnePow_natCast_add_of_odd hn] at hv; linear_combination hv
  · simp only [hn, ↓reduceIte]
    have hv := Int.lucas_add_add_negOnePow_mul_lucas_sub (3 * (n : ℤ)) ((n : ℤ) + s)
    rw [hadd, hsub, negOnePow_natCast_add_of_even (Nat.not_odd_iff_even.mp hn)] at hv; exact hv

private lemma fib_four_mul_sub_two_sub_fib_two_mul_sub_one (n : ℕ) :
    Int.fib (4 * (n : ℤ) - 2) - Int.fib (2 * (n : ℤ) - 1) =
      if Odd n then 5 * Int.fib ((n : ℤ) - 1) * Int.fib (n : ℤ) * Int.fib (2 * (n : ℤ) - 1)
      else Int.lucas ((n : ℤ) - 1) * Int.lucas (n : ℤ) * Int.fib (2 * (n : ℤ) - 1) := by
  have hdbl : Int.fib (4 * (n : ℤ) - 2) =
      Int.fib (2 * (n : ℤ) - 1) * Int.lucas (2 * (n : ℤ) - 1) := by
    rw [show 4 * (n : ℤ) - 2 = 2 * (2 * (n : ℤ) - 1) by ring, Int.fib_two_mul_eq_fib_mul_lucas]
  have hfac := lucas_sub_lucas_of_even_sub (⟨(n : ℤ) - 1, by ring⟩ : Even ((2 * (n : ℤ) - 1) - 1))
  rw [show ((2 * (n : ℤ) - 1) - 1) / 2 = (n : ℤ) - 1 by omega,
    show ((2 * (n : ℤ) - 1) + 1) / 2 = (n : ℤ) by omega] at hfac
  rw [hdbl, show Int.fib (2 * (n : ℤ) - 1) * Int.lucas (2 * (n : ℤ) - 1) -
      Int.fib (2 * (n : ℤ) - 1) =
      Int.fib (2 * (n : ℤ) - 1) * (Int.lucas (2 * (n : ℤ) - 1) - Int.lucas 1) by
    rw [Int.lucas_one]; ring, hfac]
  by_cases hn : Odd n
  · have hno : ¬ Odd ((n : ℤ) - 1) := by
      obtain ⟨k, hk⟩ := hn; rw [Int.not_odd_iff_even]; exact ⟨k, by omega⟩
    simp only [hn, hno, ↓reduceIte]; ring
  · have ho : Odd ((n : ℤ) - 1) := by
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn; exact ⟨k - 1, by omega⟩
    simp only [hn, ho, ↓reduceIte]; ring

/-- Odd-index `s = 0` specialization of `two_mul_sum_choose_two_mul_intFib_two_mul_add`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_intFib_two_mul {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ)) =
      if Odd n then 5 * Int.fib ((n : ℤ) - 1) * Int.fib (n : ℤ) * Int.fib (2 * (n : ℤ) - 1)
      else Int.lucas ((n : ℤ) - 1) * Int.lucas (n : ℤ) * Int.fib (2 * (n : ℤ) - 1) := by
  have h := two_mul_sum_choose_two_mul_intFib_two_mul_add (2 * n - 1) 0
  simp only [add_zero, sub_zero, Int.negOnePow_zero, Units.val_one, one_mul] at h
  rw [show (2 * n - 1) / 2 = n - 1 by omega, show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega,
    show 2 * (2 * (n : ℤ) - 1) = 4 * (n : ℤ) - 2 by ring] at h
  exact h.trans (fib_four_mul_sub_two_sub_fib_two_mul_sub_one n)

/-- Odd-index `s = 0` specialization of `two_mul_sum_choose_two_mul_intLucas_two_mul_add`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_intLucas_two_mul {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ)) =
      Int.lucas (4 * (n : ℤ) - 2) + Int.lucas (2 * (n : ℤ) - 1) := by
  have h := two_mul_sum_choose_two_mul_intLucas_two_mul_add (2 * n - 1) 0
  simp only [add_zero, sub_zero, Int.negOnePow_zero, Units.val_one, one_mul] at h
  rw [show (2 * n - 1) / 2 = n - 1 by omega, show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega,
    show 2 * (2 * (n : ℤ) - 1) = 4 * (n : ℤ) - 2 by ring] at h
  exact h

/-! ### Step `6 * k + s` binomial sums (`F_id_new1`, `L_id_new1`) and specializations -/

private lemma goldenRatio_six_mul_rhs (n : ℕ) (s : ℤ) :
    φ ^ s * ((1 + φ ^ (3 : ℤ)) ^ n + (1 - φ ^ (3 : ℤ)) ^ n) =
      (2 : ℝ) ^ n * (φ ^ (((2 * n : ℕ) : ℤ) + s) + (-1 : ℝ) ^ n * φ ^ ((n : ℤ) + s)) := by
  rw [show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, one_add_goldenRatio_cubed, one_sub_goldenRatio_cubed,
    mul_pow, mul_pow, ← pow_mul, show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, mul_add,
    mul_left_comm (φ ^ s) _ (φ ^ (2 * n)), mul_left_comm (φ ^ s) _ (φ ^ n),
    goldenRatio_zpow_mul_pow, goldenRatio_zpow_mul_pow]; ring

private lemma goldenConj_six_mul_rhs (n : ℕ) (s : ℤ) :
    ψ ^ s * ((1 + ψ ^ (3 : ℤ)) ^ n + (1 - ψ ^ (3 : ℤ)) ^ n) =
      (2 : ℝ) ^ n * (ψ ^ (((2 * n : ℕ) : ℤ) + s) + (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s)) := by
  rw [show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast, one_add_goldenConj_cubed,
    one_sub_goldenConj_cubed, mul_pow, mul_pow, ← pow_mul,
    show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, mul_add,
    mul_left_comm (ψ ^ s) _ (ψ ^ (2 * n)), mul_left_comm (ψ ^ s) _ (ψ ^ n),
    goldenConj_zpow_mul_pow, goldenConj_zpow_mul_pow]; ring

/-- Integer `2 * ∑` form of `\label{F_id_new1}`. -/
theorem two_mul_sum_choose_two_mul_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * Int.fib (6 * (k : ℤ) + s) =
      2 ^ n * (Int.fib (2 * (n : ℤ) + s) + (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s n 1 1
  simp only [one_pow, mul_one, one_mul] at h
  rw [goldenRatio_six_mul_rhs, goldenConj_six_mul_rhs] at h
  have hreal : √5 * (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (Int.fib (6 * (k : ℤ) + s) : ℝ)) =
      √5 * ((2 : ℝ) ^ n *
        ((Int.fib (2 * (n : ℤ) + s) : ℝ) + (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + s) : ℝ))) := by
    simp only [show (2 : ℤ) * 3 = 6 by norm_num] at h; push_cast at h ⊢
    linear_combination h - (2 : ℝ) ^ n * sqrt_five_mul_coe_intFib (2 * (n : ℤ) + s) -
      (2 : ℝ) ^ n * (-1 : ℝ) ^ n * sqrt_five_mul_coe_intFib ((n : ℤ) + s)
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- Integer `2 * ∑` form of `\label{L_id_new1}`. -/
theorem two_mul_sum_choose_two_mul_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * Int.lucas (6 * (k : ℤ) + s) =
      2 ^ n * (Int.lucas (2 * (n : ℤ) + s) + (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s)) := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s n 1 1
  simp only [one_pow, mul_one, one_mul] at h
  rw [goldenRatio_six_mul_rhs, goldenConj_six_mul_rhs] at h
  have hreal : (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (Int.lucas (6 * (k : ℤ) + s) : ℝ)) =
      (2 : ℝ) ^ n *
        ((Int.lucas (2 * (n : ℤ) + s) : ℝ) + (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + s) : ℝ)) := by
    simp only [show (2 : ℤ) * 3 = 6 by norm_num] at h; push_cast at h ⊢
    linear_combination h - (2 : ℝ) ^ n * coe_intLucas_eq' (2 * (n : ℤ) + s) -
      (2 : ℝ) ^ n * (-1 : ℝ) ^ n * coe_intLucas_eq' ((n : ℤ) + s)
  exact_mod_cast hreal

private lemma two_zpow_sub_one_mul_two (n : ℕ) : (2 : ℝ) ^ ((n : ℤ) - 1) * 2 = (2 : ℝ) ^ n := by
  rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel, zpow_natCast]

/-- Step `6 * k + s` binomial Fibonacci identity, valid for all `n : ℕ`. -/
theorem sum_choose_two_mul_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((Int.fib (2 * (n : ℤ) + s) : ℝ) + (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + s) : ℝ)) := by
  have h := congrArg ((↑) : ℤ → ℝ) (two_mul_sum_choose_two_mul_intFib_six_mul_add n s)
  push_cast at h
  linear_combination (h - ((Int.fib (2 * (n : ℤ) + s) : ℝ) +
    (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + s) : ℝ)) * two_zpow_sub_one_mul_two n) / 2

/-- Step `6 * k + s` binomial Lucas identity, valid for all `n : ℕ`. -/
theorem sum_choose_two_mul_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((Int.lucas (2 * (n : ℤ) + s) : ℝ) + (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + s) : ℝ)) := by
  have h := congrArg ((↑) : ℤ → ℝ) (two_mul_sum_choose_two_mul_intLucas_six_mul_add n s)
  push_cast at h
  linear_combination (h - ((Int.lucas (2 * (n : ℤ) + s) : ℝ) +
    (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + s) : ℝ)) * two_zpow_sub_one_mul_two n) / 2

/-- Even-index specialization of `sum_choose_two_mul_intFib_six_mul_add`. -/
theorem sum_two_mul_choose_two_mul_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) *
        if Even n then (Int.lucas n : ℝ) * (Int.fib (3 * (n : ℤ) + s) : ℝ)
        else (Int.fib n : ℝ) * (Int.lucas (3 * (n : ℤ) + s) : ℝ) := by
  have h := sum_choose_two_mul_intFib_six_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    show 2 * (2 * (n : ℤ)) + s = 4 * (n : ℤ) + s by ring] at h
  have hfac :=
    fib_add_fib_of_even_sub (⟨(n : ℤ), by ring⟩ : Even ((4 * (n : ℤ) + s) - (2 * (n : ℤ) + s)))
  rw [show ((4 * (n : ℤ) + s) - (2 * (n : ℤ) + s)) / 2 = (n : ℤ) by omega,
    show ((4 * (n : ℤ) + s) + (2 * (n : ℤ) + s)) / 2 = 3 * (n : ℤ) + s by omega] at hfac
  rw [h]; congr 1
  by_cases hn : Even n <;>
    simp only [hn, even_natCast_iff, ↓reduceIte] at hfac ⊢ <;> exact_mod_cast hfac

/-- Even-index specialization of `sum_choose_two_mul_intLucas_six_mul_add`. -/
theorem sum_two_mul_choose_two_mul_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) *
        if Even n then (Int.lucas n : ℝ) * (Int.lucas (3 * (n : ℤ) + s) : ℝ)
        else 5 * (Int.fib n : ℝ) * (Int.fib (3 * (n : ℤ) + s) : ℝ) := by
  have h := sum_choose_two_mul_intLucas_six_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    show 2 * (2 * (n : ℤ)) + s = 4 * (n : ℤ) + s by ring] at h
  have hfac := lucas_add_lucas_of_even_sub
    (⟨(n : ℤ), by ring⟩ : Even ((4 * (n : ℤ) + s) - (2 * (n : ℤ) + s)))
  rw [show ((4 * (n : ℤ) + s) - (2 * (n : ℤ) + s)) / 2 = (n : ℤ) by omega,
    show ((4 * (n : ℤ) + s) + (2 * (n : ℤ) + s)) / 2 = 3 * (n : ℤ) + s by omega] at hfac
  rw [h]; congr 1
  by_cases hn : Even n <;>
    simp only [hn, even_natCast_iff, ↓reduceIte] at hfac ⊢ <;> exact_mod_cast hfac

private lemma two_pow_two_mul_sub_one {n : ℕ} (hn : 0 < n) :
    (2 : ℤ) ^ (2 * n - 1) = 2 * 4 ^ (n - 1) := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ', pow_mul]; norm_num

/-- Odd-index `s = 0` specialization of `sum_choose_two_mul_intFib_six_mul_add` for `0 < n`. -/
theorem sum_two_mul_sub_one_choose_two_mul_intFib_six_mul {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℤ) * Int.fib (6 * (k : ℤ)) =
      4 ^ (n - 1) *
        if Odd n then 5 * Int.fib ((n : ℤ) - 1) * Int.fib (n : ℤ) * Int.fib (2 * (n : ℤ) - 1)
        else Int.lucas ((n : ℤ) - 1) * Int.lucas (n : ℤ) * Int.fib (2 * (n : ℤ) - 1) := by
  have h := two_mul_sum_choose_two_mul_intFib_six_mul_add (2 * n - 1) 0
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  simp only [add_zero] at h
  rw [show (2 * n - 1) / 2 = n - 1 by omega,
    show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega,
    show 2 * (2 * (n : ℤ) - 1) = 4 * (n : ℤ) - 2 by ring, hodd.neg_one_pow, neg_one_mul,
    ← sub_eq_add_neg, two_pow_two_mul_sub_one hn, mul_assoc] at h
  rw [mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h, fib_four_mul_sub_two_sub_fib_two_mul_sub_one]

/-- Odd-index `s = 0` specialization of `sum_choose_two_mul_intLucas_six_mul_add` for `0 < n`. -/
theorem sum_two_mul_sub_one_choose_two_mul_intLucas_six_mul {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℤ) * Int.lucas (6 * (k : ℤ)) =
      4 ^ (n - 1) * (Int.lucas (4 * (n : ℤ) - 2) - Int.lucas (2 * (n : ℤ) - 1)) := by
  have h := two_mul_sum_choose_two_mul_intLucas_six_mul_add (2 * n - 1) 0
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  simp only [add_zero] at h
  rw [show (2 * n - 1) / 2 = n - 1 by omega,
    show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega,
    show 2 * (2 * (n : ℤ) - 1) = 4 * (n : ℤ) - 2 by ring, hodd.neg_one_pow, neg_one_mul,
    ← sub_eq_add_neg, two_pow_two_mul_sub_one hn, mul_assoc] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

end Papers.arxiv_2210_12159

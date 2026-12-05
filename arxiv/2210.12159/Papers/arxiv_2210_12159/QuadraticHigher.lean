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
public import Papers.arxiv_2210_12159.Quadratic

/-!
# Quadratic Binomial Summation Identities (Part 2: Higher-Step Sums)

This module formalizes the second half of Section 6 (lines 800–881) together with the third
introductory preview identity in Section 1 (line 113) of Kunle Adegoke, Robert Frontczak, and
Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`), verified under standard Lean
axioms.

Combining the Vajda product-to-sum formulas with the `4 * k + s` and `6 * k + s` linear binomial
Fibonacci and Lucas sums from `PartOne` and `PartOneScaled` and the scalar even-binomial sums from
`Quadratic`, we establish:
* six general `j * (2 * k + r)` quadratic binomial summation identities over `ℤ` for `2 * n` and
  `2 * n - 1` (`0 < n`);
* the step-`3` quadratic product identity and three unweighted `3 * k + r` quadratic binomial sums
  over `ℝ` (`0 < n`);
* the odd-`n` closed form for `∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * F_{3k+r} * F_{3k+s}`
  over `ℤ`, plus an even-`n` counterexample for the unconditioned preview display;
* three `5 ^ k`-weighted `3 * k + r` quadratic binomial summation identities over `ℝ`, with the
  first exponent repaired from `5 ^ (k - 1)` to `5 ^ (k + 1)` and accompanied by a counterexample
  refuting the printed `5 ^ (k - 1)` formula.

## Main declarations

In `namespace Papers.arxiv_2210_12159`:
* `ten_mul_sum_two_mul_choose_two_mul_fib_step_two`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_fib_step_two`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_step_two`,
  `ten_mul_sum_two_mul_sub_one_choose_two_mul_fib_step_two`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_fib_step_two`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_step_two`: step-`2 * j` quadratic binomial
  sums over `ℤ` for `0 < n`.
* `five_mul_fib_three_mul_add_mul_fib_three_mul_add`,
  `five_mul_sum_choose_two_mul_fib_three_mul_add`,
  `sum_choose_two_mul_lucas_fib_three_mul_add`,
  `sum_choose_two_mul_lucas_three_mul_add`: step-`3` product linearization and unweighted
  quadratic binomial sums over `ℝ` for `0 < n`.
* `sum_two_mul_choose_two_mul_fib_three_mul_add_of_odd`,
  `sum_two_mul_choose_two_mul_fib_three_mul_add_even_counterexample`: odd-`n` closed form over `ℤ`
  and even-`n` counterexample (`n = 2, r = 0, s = 0`).
* `sum_choose_two_mul_five_pow_succ_fib_three_mul_add`,
  `sum_choose_two_mul_five_zpow_pred_fib_three_mul_add_printed_counterexample`,
  `sum_choose_two_mul_five_pow_lucas_fib_three_mul_add`,
  `sum_choose_two_mul_five_pow_lucas_three_mul_add`: `5 ^ k`-weighted step-`3` quadratic binomial
  sums over `ℝ` and counterexample to the printed `5 ^ (k - 1)` exponent.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 1, third preview display** (line 113) and **Section 6, Corollary** (lines 849–854):
  `sum_two_mul_choose_two_mul_fib_three_mul_add_of_odd` (`Odd n`) and
  `sum_two_mul_choose_two_mul_fib_three_mul_add_even_counterexample` (`Even n` witness).
* **Section 6, third theorem** (`\label{eq.o7fv5yt}`, lines 800–828):
  `ten_mul_sum_two_mul_choose_two_mul_fib_step_two`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_fib_step_two`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_step_two`,
  `ten_mul_sum_two_mul_sub_one_choose_two_mul_fib_step_two`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_fib_step_two`, and
  `two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_step_two`.
* **Section 6, fourth theorem** (`\label{eq.x9c3jzd}`, lines 829–846):
  `five_mul_fib_three_mul_add_mul_fib_three_mul_add`,
  `five_mul_sum_choose_two_mul_fib_three_mul_add`,
  `sum_choose_two_mul_lucas_fib_three_mul_add`, and
  `sum_choose_two_mul_lucas_three_mul_add`.
* **Section 6, fifth theorem** (`\label{eq.lopcp6m}`, lines 855–881):
  `sum_choose_two_mul_five_pow_succ_fib_three_mul_add` (repaired; printed exponent refuted by
  `sum_choose_two_mul_five_zpow_pred_fib_three_mul_add_printed_counterexample`),
  `sum_choose_two_mul_five_pow_lucas_fib_three_mul_add`, and
  `sum_choose_two_mul_five_pow_lucas_three_mul_add`.

## Formalization Notes

* **Section 1, third preview display** (`main.tex`, line 113, `arXiv:2210.12159v1`): The preview
  displays `\sum_{k=0}^n \binom{2n}{2k} F_{3k+r} F_{3k+s} = 2^{2n-1} F_n F_{3n+r+s}` without the
  condition that `n` is odd (which is stated in the corresponding Section 6 corollary on line 850).
  At `n = 2, r = 0, s = 0` (`0 < 2`, `Even 2`), the left-hand side equals `88` whereas the
  right-hand side equals `64` (`sum_two_mul_choose_two_mul_fib_three_mul_add_even_counterexample`).
* **Section 6, fifth theorem, `\label{eq.lopcp6m}`** (`main.tex`, lines 859 and 878,
  `arXiv:2210.12159v1`): Both the theorem statement and the displayed proof step print `5^{k-1}`
  instead of `5^{k+1}` on the left-hand side. Multiplying `5 F_{3k+r} F_{3k+s} = L_{6k+r+s} -
  (-1)^{k+s} L_{r-s}` by `\binom{n}{2k} 5^k` produces `\binom{n}{2k}
  5^{k+1} F_{3k+r} F_{3k+s}` (`sum_choose_two_mul_five_pow_succ_fib_three_mul_add`). At
  `n = 2, r = 0, s = 0` (`0 < 2`), the printed left-hand side with `5^{k-1}` equals `4` while the
  right-hand side equals `92 - 6 * (-2 / 3) * 2 = 100`
  (`sum_choose_two_mul_five_zpow_pred_fib_three_mul_add_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2210_12159

open Real

/-! ### Step-`2 * j` quadratic Fibonacci and Lucas binomial sums over `ℤ` -/

private lemma negOnePow_two_mul_mul_add (k j s : ℤ) :
    ((2 * k * j + s * j).negOnePow : ℤ) = ((j * s).negOnePow : ℤ) := by
  rw [show 2 * k * j + s * j = j * s + 2 * (k * j) by ring, Int.negOnePow_add,
    Int.negOnePow_even _ ⟨k * j, two_mul (k * j)⟩]
  simp

private lemma two_mul_sum_choose_two_mul_int {m : ℕ} (hm : 0 < m) :
    (2 : ℤ) * ∑ k ∈ Finset.Icc 0 (m / 2), (m.choose (2 * k) : ℤ) = 2 ^ m := by
  have h : ∑ k ∈ Finset.Icc 0 (m / 2), (m.choose (2 * k) : ℤ) = (2 : ℤ) ^ (m - 1) := by
    exact_mod_cast sum_choose_two_mul_eq_two_pow hm
  rw [h, ← pow_succ', Nat.sub_add_cancel hm]

private lemma step_two_quadratic_sum_eq {m : ℕ} (hm : 0 < m) (r s j c sgn : ℤ) (A B U : ℤ → ℤ)
    (hv : ∀ k : ℤ, c * A (2 * k * j + r * j) * B (2 * k * j + s * j) =
      U (2 * (2 * k * j) + r * j + s * j) +
        sgn * ((2 * k * j + s * j).negOnePow : ℤ) * U (r * j - s * j)) :
    2 * c * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℤ) * A (j * (2 * (k : ℤ) + r)) * B (j * (2 * (k : ℤ) + s)) =
      2 * ∑ k ∈ Finset.Icc 0 (m / 2),
          (m.choose (2 * k) : ℤ) * U (j * (4 * (k : ℤ) + (r + s))) +
        sgn * ((j * s).negOnePow : ℤ) * 2 ^ m * U (j * (r - s)) := by
  have hterm (k : ℕ) :
      2 * c * ((m.choose (2 * k) : ℤ) * A (j * (2 * (k : ℤ) + r)) *
          B (j * (2 * (k : ℤ) + s))) =
        2 * ((m.choose (2 * k) : ℤ) * U (j * (4 * (k : ℤ) + (r + s)))) +
          sgn * ((j * s).negOnePow : ℤ) * U (j * (r - s)) * (2 * (m.choose (2 * k) : ℤ)) := by
    have hvk := hv (k : ℤ)
    rw [negOnePow_two_mul_mul_add,
      show 2 * (k : ℤ) * j + r * j = j * (2 * (k : ℤ) + r) by ring,
      show 2 * (k : ℤ) * j + s * j = j * (2 * (k : ℤ) + s) by ring,
      show 2 * (2 * (k : ℤ) * j) + r * j + s * j = j * (4 * (k : ℤ) + (r + s)) by ring,
      show r * j - s * j = j * (r - s) by ring] at hvk
    linear_combination 2 * (m.choose (2 * k) : ℤ) * hvk
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    two_mul_sum_choose_two_mul_int hm]
  ring

private lemma step_two_vajda_fib_fib (r s j k : ℤ) :
    5 * Int.fib (2 * k * j + r * j) * Int.fib (2 * k * j + s * j) =
      Int.lucas (2 * (2 * k * j) + r * j + s * j) +
        (-1) * ((2 * k * j + s * j).negOnePow : ℤ) * Int.lucas (r * j - s * j) := by
  linarith [Int.five_mul_fib_add_mul_fib_add (2 * k * j) (r * j) (s * j)]

private lemma step_two_vajda_lucas_fib (r s j k : ℤ) :
    1 * Int.lucas (2 * k * j + r * j) * Int.fib (2 * k * j + s * j) =
      Int.fib (2 * (2 * k * j) + r * j + s * j) +
        (-1) * ((2 * k * j + s * j).negOnePow : ℤ) * Int.fib (r * j - s * j) := by
  linarith [Int.lucas_add_mul_fib_add (2 * k * j) (r * j) (s * j)]

private lemma step_two_vajda_lucas_lucas (r s j k : ℤ) :
    1 * Int.lucas (2 * k * j + r * j) * Int.lucas (2 * k * j + s * j) =
      Int.lucas (2 * (2 * k * j) + r * j + s * j) +
        1 * ((2 * k * j + s * j).negOnePow : ℤ) * Int.lucas (r * j - s * j) := by
  linarith [Int.lucas_add_mul_lucas_add (2 * k * j) (r * j) (s * j)]

private lemma two_pow_two_mul_eq_four_pow (n : ℕ) : (2 : ℤ) ^ (2 * n) = 4 ^ n := by
  rw [pow_mul]
  norm_num

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, ten times the
even-binomial sum of `Int.fib (j * (2 * k + r)) * Int.fib (j * (2 * k + s))` of order `2 * n`
equals
`(Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) * Int.lucas (j * (2 * n + r + s)) -
  (-1) ^ (j * s) * 4 ^ n * Int.lucas (j * (r - s))`. -/
theorem ten_mul_sum_two_mul_choose_two_mul_fib_step_two {n : ℕ} (hn : 0 < n) (r s j : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.fib (j * (2 * (k : ℤ) + r)) *
          Int.fib (j * (2 * (k : ℤ) + s)) =
      (Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) *
        Int.lucas (j * (2 * (n : ℤ) + r + s)) -
        ((j * s).negOnePow : ℤ) * 4 ^ n * Int.lucas (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n) r s j 5 (-1)
    Int.fib Int.fib Int.lucas (step_two_vajda_fib_fib r s j)
  rw [Nat.mul_div_right n zero_lt_two,
    two_mul_sum_two_mul_choose_two_mul_four_mul_intLucas n (r + s) j,
    two_pow_two_mul_eq_four_pow, show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring] at h
  linarith

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, twice the
even-binomial sum of `Int.lucas (j * (2 * k + r)) * Int.fib (j * (2 * k + s))` of order `2 * n`
equals
`(Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) * Int.fib (j * (2 * n + r + s)) -
  (-1) ^ (j * s) * 4 ^ n * Int.fib (j * (r - s))`. -/
theorem two_mul_sum_two_mul_choose_two_mul_lucas_fib_step_two {n : ℕ} (hn : 0 < n) (r s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.lucas (j * (2 * (k : ℤ) + r)) *
          Int.fib (j * (2 * (k : ℤ) + s)) =
      (Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) *
        Int.fib (j * (2 * (n : ℤ) + r + s)) -
        ((j * s).negOnePow : ℤ) * 4 ^ n * Int.fib (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n) r s j 1 (-1)
    Int.lucas Int.fib Int.fib (step_two_vajda_lucas_fib r s j)
  rw [Nat.mul_div_right n zero_lt_two,
    two_mul_sum_two_mul_choose_two_mul_four_mul_intFib n (r + s) j,
    two_pow_two_mul_eq_four_pow, show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring] at h
  linarith

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, twice the
even-binomial sum of `Int.lucas (j * (2 * k + r)) * Int.lucas (j * (2 * k + s))` of order `2 * n`
equals
`(Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) * Int.lucas (j * (2 * n + r + s)) +
  (-1) ^ (j * s) * 4 ^ n * Int.lucas (j * (r - s))`. -/
theorem two_mul_sum_two_mul_choose_two_mul_lucas_step_two {n : ℕ} (hn : 0 < n) (r s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.lucas (j * (2 * (k : ℤ) + r)) *
          Int.lucas (j * (2 * (k : ℤ) + s)) =
      (Int.lucas j ^ (2 * n) + 5 ^ n * Int.fib j ^ (2 * n)) *
        Int.lucas (j * (2 * (n : ℤ) + r + s)) +
        ((j * s).negOnePow : ℤ) * 4 ^ n * Int.lucas (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n) r s j 1 1
    Int.lucas Int.lucas Int.lucas (step_two_vajda_lucas_lucas r s j)
  rw [Nat.mul_div_right n zero_lt_two,
    two_mul_sum_two_mul_choose_two_mul_four_mul_intLucas n (r + s) j,
    two_pow_two_mul_eq_four_pow, show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring] at h
  linarith

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, ten times the
even-binomial sum of `Int.fib (j * (2 * k + r)) * Int.fib (j * (2 * k + s))` of order `2 * n - 1`
equals
`(-1) ^ j * Int.lucas j ^ (2 * n - 1) * Int.lucas (j * (2 * n + r + s - 1)) -
  (-1) ^ j * 5 ^ n * Int.fib j ^ (2 * n - 1) * Int.fib (j * (2 * n + r + s - 1)) -
  (-1) ^ (j * s) * 2 ^ (2 * n - 1) * Int.lucas (j * (r - s))`. -/
theorem ten_mul_sum_two_mul_sub_one_choose_two_mul_fib_step_two {n : ℕ} (hn : 0 < n)
    (r s j : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℤ) * Int.fib (j * (2 * (k : ℤ) + r)) *
          Int.fib (j * (2 * (k : ℤ) + s)) =
      (j.negOnePow : ℤ) * Int.lucas j ^ (2 * n - 1) *
          Int.lucas (j * (2 * (n : ℤ) + r + s - 1)) -
        (j.negOnePow : ℤ) * 5 ^ n * Int.fib j ^ (2 * n - 1) *
          Int.fib (j * (2 * (n : ℤ) + r + s - 1)) -
        ((j * s).negOnePow : ℤ) * 2 ^ (2 * n - 1) * Int.lucas (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n - 1) r s j 5 (-1)
    Int.fib Int.fib Int.lucas (step_two_vajda_fib_fib r s j)
  rw [show (2 * n - 1) / 2 = n - 1 by omega,
    two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas hn (r + s) j,
    show 2 * (n : ℤ) + (r + s) - 1 = 2 * (n : ℤ) + r + s - 1 by ring] at h
  linarith

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, twice the
even-binomial sum of `Int.lucas (j * (2 * k + r)) * Int.fib (j * (2 * k + s))` of order
`2 * n - 1` equals
`(-1) ^ j * Int.lucas j ^ (2 * n - 1) * Int.fib (j * (2 * n + r + s - 1)) -
  (-1) ^ j * 5 ^ (n - 1) * Int.fib j ^ (2 * n - 1) * Int.lucas (j * (2 * n + r + s - 1)) -
  (-1) ^ (j * s) * 2 ^ (2 * n - 1) * Int.fib (j * (r - s))`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_fib_step_two {n : ℕ} (hn : 0 < n)
    (r s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℤ) * Int.lucas (j * (2 * (k : ℤ) + r)) *
          Int.fib (j * (2 * (k : ℤ) + s)) =
      (j.negOnePow : ℤ) * Int.lucas j ^ (2 * n - 1) *
          Int.fib (j * (2 * (n : ℤ) + r + s - 1)) -
        (j.negOnePow : ℤ) * 5 ^ (n - 1) * Int.fib j ^ (2 * n - 1) *
          Int.lucas (j * (2 * (n : ℤ) + r + s - 1)) -
        ((j * s).negOnePow : ℤ) * 2 ^ (2 * n - 1) * Int.fib (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n - 1) r s j 1 (-1)
    Int.lucas Int.fib Int.fib (step_two_vajda_lucas_fib r s j)
  rw [show (2 * n - 1) / 2 = n - 1 by omega,
    two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib hn (r + s) j,
    show 2 * (n : ℤ) + (r + s) - 1 = 2 * (n : ℤ) + r + s - 1 by ring] at h
  linarith

/-- For every positive natural number `n` and all integers `r`, `s`, and `j`, twice the
even-binomial sum of `Int.lucas (j * (2 * k + r)) * Int.lucas (j * (2 * k + s))` of order
`2 * n - 1` equals
`(-1) ^ j * Int.lucas j ^ (2 * n - 1) * Int.lucas (j * (2 * n + r + s - 1)) -
  (-1) ^ j * 5 ^ n * Int.fib j ^ (2 * n - 1) * Int.fib (j * (2 * n + r + s - 1)) +
  (-1) ^ (j * s) * 2 ^ (2 * n - 1) * Int.lucas (j * (r - s))`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_lucas_step_two {n : ℕ} (hn : 0 < n)
    (r s j : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℤ) * Int.lucas (j * (2 * (k : ℤ) + r)) *
          Int.lucas (j * (2 * (k : ℤ) + s)) =
      (j.negOnePow : ℤ) * Int.lucas j ^ (2 * n - 1) *
          Int.lucas (j * (2 * (n : ℤ) + r + s - 1)) -
        (j.negOnePow : ℤ) * 5 ^ n * Int.fib j ^ (2 * n - 1) *
          Int.fib (j * (2 * (n : ℤ) + r + s - 1)) +
        ((j * s).negOnePow : ℤ) * 2 ^ (2 * n - 1) * Int.lucas (j * (r - s)) := by
  have h := step_two_quadratic_sum_eq (by omega : 0 < 2 * n - 1) r s j 1 1
    Int.lucas Int.lucas Int.lucas (step_two_vajda_lucas_lucas r s j)
  rw [show (2 * n - 1) / 2 = n - 1 by omega,
    two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas hn (r + s) j,
    show 2 * (n : ℤ) + (r + s) - 1 = 2 * (n : ℤ) + r + s - 1 by ring] at h
  linarith

/-! ### Step-`3` quadratic product linearization and unweighted binomial sums -/

private lemma negOnePow_three_mul_add (k s : ℤ) :
    ((3 * k + s).negOnePow : ℤ) = ((k + s).negOnePow : ℤ) := by
  rw [show 3 * k + s = (k + s) + 2 * k by ring, Int.negOnePow_add,
    Int.negOnePow_even _ ⟨k, two_mul k⟩]
  simp

/-- For all integers `k`, `r`, and `s`, five times the step-`3` Fibonacci product
`Int.fib (3 * k + r) * Int.fib (3 * k + s)` equals
`Int.lucas (6 * k + r + s) - (-1) ^ (k + s) * Int.lucas (r - s)`. -/
theorem five_mul_fib_three_mul_add_mul_fib_three_mul_add (k r s : ℤ) :
    5 * Int.fib (3 * k + r) * Int.fib (3 * k + s) =
      Int.lucas (6 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.lucas (r - s) := by
  have h := Int.five_mul_fib_add_mul_fib_add (3 * k) r s
  rw [show 2 * (3 * k) + r + s = 6 * k + r + s by ring, negOnePow_three_mul_add] at h
  exact h

private lemma weighted_step_three_quadratic_sum_eq (n : ℕ) (r s : ℤ) (w c sgn : ℝ) (A B U : ℤ → ℤ)
    (hv : ∀ k : ℤ, c * (A (3 * k + r) : ℝ) * (B (3 * k + s) : ℝ) =
      (U (6 * k + r + s) : ℝ) + sgn * (((k + s).negOnePow : ℤ) : ℝ) * (U (r - s) : ℝ)) :
    c * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * w ^ k *
          (A (3 * (k : ℤ) + r) : ℝ) * (B (3 * (k : ℤ) + s) : ℝ) =
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℝ) * w ^ k * (U (6 * (k : ℤ) + (r + s)) : ℝ) +
        sgn * (-1 : ℝ) ^ s * (U (r - s) : ℝ) *
          ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-w) ^ k := by
  have hterm (k : ℕ) :
      c * ((n.choose (2 * k) : ℝ) * w ^ k *
          (A (3 * (k : ℤ) + r) : ℝ) * (B (3 * (k : ℤ) + s) : ℝ)) =
        (n.choose (2 * k) : ℝ) * w ^ k * (U (6 * (k : ℤ) + (r + s)) : ℝ) +
          sgn * (-1 : ℝ) ^ s * (U (r - s) : ℝ) * ((n.choose (2 * k) : ℝ) * (-w) ^ k) := by
    have hvk := hv (k : ℤ)
    rw [Int.coe_negOnePow_zpow, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast,
      show 6 * (k : ℤ) + r + s = 6 * (k : ℤ) + (r + s) by ring] at hvk
    have hw : (-w) ^ k = w ^ k * (-1 : ℝ) ^ k := by rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
    rw [hw]
    linear_combination (n.choose (2 * k) : ℝ) * w ^ k * hvk
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma step_three_vajda_fib_fib_real (r s k : ℤ) :
    5 * (Int.fib (3 * k + r) : ℝ) * (Int.fib (3 * k + s) : ℝ) =
      (Int.lucas (6 * k + r + s) : ℝ) +
        (-1) * (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
  have h : (5 : ℝ) * (Int.fib (3 * k + r) : ℝ) * (Int.fib (3 * k + s) : ℝ) =
      (Int.lucas (6 * k + r + s) : ℝ) -
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
    exact_mod_cast five_mul_fib_three_mul_add_mul_fib_three_mul_add k r s
  linarith

private lemma step_three_vajda_lucas_fib_real (r s k : ℤ) :
    1 * (Int.lucas (3 * k + r) : ℝ) * (Int.fib (3 * k + s) : ℝ) =
      (Int.fib (6 * k + r + s) : ℝ) +
        (-1) * (((k + s).negOnePow : ℤ) : ℝ) * (Int.fib (r - s) : ℝ) := by
  have hZ := Int.lucas_add_mul_fib_add (3 * k) r s
  rw [show 2 * (3 * k) + r + s = 6 * k + r + s by ring, negOnePow_three_mul_add] at hZ
  have h : (Int.lucas (3 * k + r) : ℝ) * (Int.fib (3 * k + s) : ℝ) =
      (Int.fib (6 * k + r + s) : ℝ) -
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.fib (r - s) : ℝ) := by
    exact_mod_cast hZ
  linarith

private lemma step_three_vajda_lucas_lucas_real (r s k : ℤ) :
    1 * (Int.lucas (3 * k + r) : ℝ) * (Int.lucas (3 * k + s) : ℝ) =
      (Int.lucas (6 * k + r + s) : ℝ) +
        1 * (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
  have hZ := Int.lucas_add_mul_lucas_add (3 * k) r s
  rw [show 2 * (3 * k) + r + s = 6 * k + r + s by ring, negOnePow_three_mul_add] at hZ
  have h : (Int.lucas (3 * k + r) : ℝ) * (Int.lucas (3 * k + s) : ℝ) =
      (Int.lucas (6 * k + r + s) : ℝ) +
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
    exact_mod_cast hZ
  linarith

private lemma two_zpow_pred_eq_pow {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma sqrt_two_pow_eq_sqrt (n : ℕ) : (√2 : ℝ) ^ n = √((2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

/-- For every positive natural number `n` and all integers `r` and `s`, five times the even-index
binomial sum of `Int.fib (3 * k + r) * Int.fib (3 * k + s)` equals
`2 ^ (n - 1) * (Int.lucas (2 * n + r + s) + (-1) ^ n * Int.lucas (n + r + s)) -
  (-1) ^ s * √(2 ^ n) * cos (n * π / 4) * Int.lucas (r - s)`. -/
theorem five_mul_sum_choose_two_mul_fib_three_mul_add {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    5 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.fib (3 * (k : ℤ) + r) : ℝ) *
          (Int.fib (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (n - 1) *
        ((Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + r + s) : ℝ)) -
        (-1 : ℝ) ^ s * √((2 : ℝ) ^ n) * cos ((n : ℝ) * π / 4) * (Int.lucas (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 1 5 (-1)
    Int.fib Int.fib Int.lucas (step_three_vajda_fib_fib_real r s)
  simp only [one_pow, mul_one] at h
  rw [sum_choose_two_mul_intLucas_six_mul_add n (r + s), two_zpow_pred_eq_pow hn,
    sum_choose_two_mul_neg_one_pow, sqrt_two_pow_eq_sqrt,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring] at h
  linear_combination h

/-- For every positive natural number `n` and all integers `r` and `s`, the even-index binomial
sum of `Int.lucas (3 * k + r) * Int.fib (3 * k + s)` equals
`2 ^ (n - 1) * (Int.fib (2 * n + r + s) + (-1) ^ n * Int.fib (n + r + s)) -
  (-1) ^ s * √(2 ^ n) * cos (n * π / 4) * Int.fib (r - s)`. -/
theorem sum_choose_two_mul_lucas_fib_three_mul_add {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas (3 * (k : ℤ) + r) : ℝ) *
          (Int.fib (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (n - 1) *
        ((Int.fib (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + r + s) : ℝ)) -
        (-1 : ℝ) ^ s * √((2 : ℝ) ^ n) * cos ((n : ℝ) * π / 4) * (Int.fib (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 1 1 (-1)
    Int.lucas Int.fib Int.fib (step_three_vajda_lucas_fib_real r s)
  simp only [one_pow, mul_one, one_mul] at h
  rw [sum_choose_two_mul_intFib_six_mul_add n (r + s), two_zpow_pred_eq_pow hn,
    sum_choose_two_mul_neg_one_pow, sqrt_two_pow_eq_sqrt,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring] at h
  linear_combination h

/-- For every positive natural number `n` and all integers `r` and `s`, the even-index binomial
sum of `Int.lucas (3 * k + r) * Int.lucas (3 * k + s)` equals
`2 ^ (n - 1) * (Int.lucas (2 * n + r + s) + (-1) ^ n * Int.lucas (n + r + s)) +
  (-1) ^ s * √(2 ^ n) * cos (n * π / 4) * Int.lucas (r - s)`. -/
theorem sum_choose_two_mul_lucas_three_mul_add {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas (3 * (k : ℤ) + r) : ℝ) *
          (Int.lucas (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (n - 1) *
        ((Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * √((2 : ℝ) ^ n) * cos ((n : ℝ) * π / 4) * (Int.lucas (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 1 1 1
    Int.lucas Int.lucas Int.lucas (step_three_vajda_lucas_lucas_real r s)
  simp only [one_pow, mul_one, one_mul] at h
  rw [sum_choose_two_mul_intLucas_six_mul_add n (r + s), two_zpow_pred_eq_pow hn,
    sum_choose_two_mul_neg_one_pow, sqrt_two_pow_eq_sqrt,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring] at h
  linear_combination h

/-! ### Odd-`n` closed form and even-`n` counterexample -/

private lemma cos_two_mul_odd_mul_pi_div_four {n : ℕ} (hn : Odd n) :
    cos (((2 * n : ℕ) : ℝ) * π / 4) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hangle : ((2 * (2 * m + 1) : ℕ) : ℝ) * π / 4 = (m : ℝ) * π + π / 2 := by
    push_cast
    ring
  rw [hangle, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

/-- For every odd natural number `n` and all integers `r` and `s`, the even-binomial sum of
`Int.fib (3 * k + r) * Int.fib (3 * k + s)` of order `2 * n` factors over `ℤ` as
`2 ^ (2 * n - 1) * Int.fib n * Int.fib (3 * n + r + s)`. -/
theorem sum_two_mul_choose_two_mul_fib_three_mul_add_of_odd {n : ℕ} (hn : Odd n) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℤ) * Int.fib (3 * (k : ℤ) + r) *
          Int.fib (3 * (k : ℤ) + s) =
      2 ^ (2 * n - 1) * Int.fib n * Int.fib (3 * (n : ℤ) + r + s) := by
  have hpos : 0 < n := hn.pos
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  have h := weighted_step_three_quadratic_sum_eq (2 * n) r s 1 5 (-1)
    Int.fib Int.fib Int.lucas (step_three_vajda_fib_fib_real r s)
  simp only [one_pow, mul_one] at h
  rw [sum_choose_two_mul_neg_one_pow (2 * n), cos_two_mul_odd_mul_pi_div_four hn,
    Nat.mul_div_right n zero_lt_two, sum_two_mul_choose_two_mul_intLucas_six_mul_add n (r + s)] at h
  simp only [hnot, ↓reduceIte, mul_zero, add_zero] at h
  have hpow : (2 : ℝ) ^ (2 * (n : ℤ) - 1) = (2 : ℝ) ^ (2 * n - 1) := by
    rw [show 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hpow, show 3 * (n : ℤ) + (r + s) = 3 * (n : ℤ) + r + s by ring] at h
  have hreal :
      ((∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℤ) * Int.fib (3 * (k : ℤ) + r) *
            Int.fib (3 * (k : ℤ) + s) : ℤ) : ℝ) =
        ((2 ^ (2 * n - 1) * Int.fib n * Int.fib (3 * (n : ℤ) + r + s) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- Counterexample at `n = 2, r = 0, s = 0` (`0 < n` and `Even n`) showing that the factored
formula `2 ^ (2 * n - 1) * Int.fib n * Int.fib (3 * n + r + s)` fails when `n` is even, evaluating
to `64` while the left-hand sum equals `88`. -/
theorem sum_two_mul_choose_two_mul_fib_three_mul_add_even_counterexample :
    ∃ (n : ℕ) (r s : ℤ), 0 < n ∧ Even n ∧
      ∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℤ) * Int.fib (3 * (k : ℤ) + r) *
            Int.fib (3 * (k : ℤ) + s) ≠
        2 ^ (2 * n - 1) * Int.fib n * Int.fib (3 * (n : ℤ) + r + s) := by
  refine ⟨2, 0, 0, by decide, ⟨1, rfl⟩, ?_⟩
  decide

/-! ### `5 ^ k`-weighted step-`3` quadratic binomial sums over `ℝ` -/

/-- For every natural number `n` and all integers `r` and `s`, the `5 ^ (k + 1)`-weighted
even-binomial sum of `Int.fib (3 * k + r) * Int.fib (3 * k + s)` equals
`2 ^ (n - 1) * (2 ^ n * Int.lucas (2 * n + r + s) + (-1) ^ n * Int.lucas (3 * n + r + s)) -
  (-1) ^ s * √(6 ^ n) * cos (n * arctan √5) * Int.lucas (r - s)`. -/
theorem sum_choose_two_mul_five_pow_succ_fib_three_mul_add (n : ℕ) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ (k + 1) *
          (Int.fib (3 * (k : ℤ) + r) : ℝ) * (Int.fib (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + r + s) : ℝ)) -
        (-1 : ℝ) ^ s * √((6 : ℝ) ^ n) * cos ((n : ℝ) * arctan √5) * (Int.lucas (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 5 5 (-1)
    Int.fib Int.fib Int.lucas (step_three_vajda_fib_fib_real r s)
  have hlhs :
      5 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k *
            (Int.fib (3 * (k : ℤ) + r) : ℝ) * (Int.fib (3 * (k : ℤ) + s) : ℝ) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ (k + 1) *
            (Int.fib (3 * (k : ℤ) + r) : ℝ) * (Int.fib (3 * (k : ℤ) + s) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hlhs, sum_choose_two_mul_five_pow_intLucas_six_mul_add n (r + s),
    sum_choose_two_mul_neg_five_pow,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show 3 * (n : ℤ) + (r + s) = 3 * (n : ℤ) + r + s by ring] at h
  linear_combination h

/-- Counterexample at `n = 2, r = 0, s = 0` (`0 < n`) showing that replacing `(5 : ℝ) ^ (k + 1)`
by `(5 : ℝ) ^ ((k : ℤ) - 1)` in the `5`-power step-`3` Fibonacci product sum makes the left-hand
side equal `4` whereas the right-hand side equals `100`. -/
theorem sum_choose_two_mul_five_zpow_pred_fib_three_mul_add_printed_counterexample :
    ∃ (n : ℕ) (r s : ℤ), 0 < n ∧
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ ((k : ℤ) - 1) *
            (Int.fib (3 * (k : ℤ) + r) : ℝ) * (Int.fib (3 * (k : ℤ) + s) : ℝ) ≠
        (2 : ℝ) ^ ((n : ℤ) - 1) *
          ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
            (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + r + s) : ℝ)) -
          (-1 : ℝ) ^ s * √((6 : ℝ) ^ n) * cos ((n : ℝ) * arctan √5) *
            (Int.lucas (r - s) : ℝ) := by
  refine ⟨2, 0, 0, by norm_num, ?_⟩
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (2 / 2),
          ((2 : ℕ).choose (2 * k) : ℝ) * (5 : ℝ) ^ ((k : ℤ) - 1) *
            (Int.fib (3 * (k : ℤ) + 0) : ℝ) * (Int.fib (3 * (k : ℤ) + 0) : ℝ) = 4 := by
    rw [show Finset.Icc 0 (2 / 2) = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hf3 : (Int.fib (3 * ((1 : ℕ) : ℤ) + 0) : ℝ) = 2 := by
      rw [show (3 * ((1 : ℕ) : ℤ) + 0 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, Int.fib_natCast]
      norm_num [Nat.fib_add_two]
    rw [hf3]
    norm_num [Int.fib_zero]
  have hcos : cos (((2 : ℕ) : ℝ) * arctan √5) = -2 / 3 := by
    rw [Nat.cast_ofNat, cos_two_mul, cos_arctan]
    have hsq : (1 / √(1 + (√5 : ℝ) ^ 2)) ^ 2 = 1 / 6 := by
      rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [hsq]
    norm_num
  have hrhs :
      (2 : ℝ) ^ (((2 : ℕ) : ℤ) - 1) *
          ((2 : ℝ) ^ (2 : ℕ) * (Int.lucas (2 * ((2 : ℕ) : ℤ) + 0 + 0) : ℝ) +
            (-1 : ℝ) ^ (2 : ℕ) * (Int.lucas (3 * ((2 : ℕ) : ℤ) + 0 + 0) : ℝ)) -
          (-1 : ℝ) ^ (0 : ℤ) * √((6 : ℝ) ^ (2 : ℕ)) * cos (((2 : ℕ) : ℝ) * arctan √5) *
            (Int.lucas (0 - 0) : ℝ) = 100 := by
    have hl4 : (Int.lucas (2 * ((2 : ℕ) : ℤ) + 0 + 0) : ℝ) = 7 := by
      rw [Int.lucas_eq_fib_sub_one_add_fib_add_one]
      exact_mod_cast (by decide :
        Int.fib (2 * ((2 : ℕ) : ℤ) + 0 + 0 - 1) + Int.fib (2 * ((2 : ℕ) : ℤ) + 0 + 0 + 1) = 7)
    have hl6 : (Int.lucas (3 * ((2 : ℕ) : ℤ) + 0 + 0) : ℝ) = 18 := by
      rw [Int.lucas_eq_fib_sub_one_add_fib_add_one]
      exact_mod_cast (by decide :
        Int.fib (3 * ((2 : ℕ) : ℤ) + 0 + 0 - 1) + Int.fib (3 * ((2 : ℕ) : ℤ) + 0 + 0 + 1) = 18)
    rw [hl4, hl6, hcos, sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), sub_self, Int.lucas_zero]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- For every natural number `n` and all integers `r` and `s`, the `5 ^ k`-weighted even-binomial
sum of `Int.lucas (3 * k + r) * Int.fib (3 * k + s)` equals
`2 ^ (n - 1) * (2 ^ n * Int.fib (2 * n + r + s) + (-1) ^ n * Int.fib (3 * n + r + s)) -
  (-1) ^ s * √(6 ^ n) * cos (n * arctan √5) * Int.fib (r - s)`. -/
theorem sum_choose_two_mul_five_pow_lucas_fib_three_mul_add (n : ℕ) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k *
          (Int.lucas (3 * (k : ℤ) + r) : ℝ) * (Int.fib (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.fib (3 * (n : ℤ) + r + s) : ℝ)) -
        (-1 : ℝ) ^ s * √((6 : ℝ) ^ n) * cos ((n : ℝ) * arctan √5) * (Int.fib (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 5 1 (-1)
    Int.lucas Int.fib Int.fib (step_three_vajda_lucas_fib_real r s)
  simp only [one_mul] at h
  rw [sum_choose_two_mul_five_pow_intFib_six_mul_add n (r + s),
    sum_choose_two_mul_neg_five_pow,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show 3 * (n : ℤ) + (r + s) = 3 * (n : ℤ) + r + s by ring] at h
  linear_combination h

/-- For every natural number `n` and all integers `r` and `s`, the `5 ^ k`-weighted even-binomial
sum of `Int.lucas (3 * k + r) * Int.lucas (3 * k + s)` equals
`2 ^ (n - 1) * (2 ^ n * Int.lucas (2 * n + r + s) + (-1) ^ n * Int.lucas (3 * n + r + s)) +
  (-1) ^ s * √(6 ^ n) * cos (n * arctan √5) * Int.lucas (r - s)`. -/
theorem sum_choose_two_mul_five_pow_lucas_three_mul_add (n : ℕ) (r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k *
          (Int.lucas (3 * (k : ℤ) + r) : ℝ) * (Int.lucas (3 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * √((6 : ℝ) ^ n) * cos ((n : ℝ) * arctan √5) * (Int.lucas (r - s) : ℝ) := by
  have h := weighted_step_three_quadratic_sum_eq n r s 5 1 1
    Int.lucas Int.lucas Int.lucas (step_three_vajda_lucas_lucas_real r s)
  simp only [one_mul] at h
  rw [sum_choose_two_mul_five_pow_intLucas_six_mul_add n (r + s),
    sum_choose_two_mul_neg_five_pow,
    show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show 3 * (n : ℤ) + (r + s) = 3 * (n : ℤ) + r + s by ring] at h
  linear_combination h

end Papers.arxiv_2210_12159

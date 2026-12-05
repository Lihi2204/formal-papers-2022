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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_12159.PartOneScaled
public import Papers.arxiv_2210_12159.PartThree

/-!
# Quadratic Binomial Summation Identities (Part 1)

This module formalizes the first half of Section 6 (lines 712–799) of Kunle Adegoke, Robert
Frontczak, and Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`), verified under
standard Lean axioms.

Combining the quadratic Vajda product-to-sum identities from `PaperLib.Data.Int.LucasBinet`
with the even-binomial scalar cosine evaluations and the linear step-`2` Fibonacci and Lucas
binomial summation formulas from `PartOne` and `PartOneScaled`, we establish:
* five scalar even-index binomial summation identities with weights `(-1) ^ k`, `1`, `(-4) ^ k`,
  and `(-5) ^ k`;
* three unweighted quadratic even-binomial summation identities for `F_{k+r} F_{k+s}`,
  `L_{k+r} F_{k+s}`, and `L_{k+r} L_{k+s}`;
* six `4 ^ k`-weighted quadratic even- and odd-length binomial summation identities for products
  of Fibonacci and Lucas numbers, together with a counterexample refuting the printed odd-index
  binomial coefficient `\binom{2n - 1}{2k + 1}` in the fourth display.

## Main declarations

In `namespace Papers.arxiv_2210_12159`:
* `sum_choose_two_mul_neg_one_pow`, `sum_choose_two_mul_eq_two_pow`,
  `sum_pred_choose_two_mul_eq_two_pow`, `sum_choose_two_mul_neg_four_pow`,
  `sum_choose_two_mul_neg_five_pow`: scalar even-binomial summation identities.
* `ten_mul_sum_choose_two_mul_fib_mul_fib`, `two_mul_sum_choose_two_mul_lucas_mul_fib`,
  `two_mul_sum_choose_two_mul_lucas_mul_lucas`: unweighted quadratic Fibonacci and Lucas
  even-binomial sums.
* `ten_mul_sum_two_mul_choose_two_mul_four_pow_fib_mul_fib`,
  `ten_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_fib_mul_fib`,
  `two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_fib`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_fib`,
  `two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_lucas`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_lucas`: `4 ^ k`-weighted
  quadratic Fibonacci and Lucas binomial sums for `2 * n` and `2 * n - 1`.
* `two_mul_sum_odd_choose_odd_four_pow_lucas_mul_fib_printed_counterexample`:
  witness at `n = 2, r = 0, s = 0` (`0 < 2`) refuting the printed `\binom{2n - 1}{2k + 1}`
  coefficient in the odd-length `L_{k+r} F_{k+s}` identity.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`), Section 6, lines 712–799:
* **Lemma 11** (`\label{lem.lk77qra}`, lines 718–725): reused directly from
  `PaperLib.Data.Int.LucasBinet` as
  `Int.five_mul_fib_add_mul_fib_add`, `Int.lucas_add_mul_fib_add`, and
  `Int.lucas_add_mul_lucas_add`.
* **Lemma 12** (`\label{eq.wj9bwlz}`, lines 727–744): `sum_choose_two_mul_neg_one_pow`,
  `sum_choose_two_mul_eq_two_pow`, `sum_pred_choose_two_mul_eq_two_pow`,
  `sum_choose_two_mul_neg_four_pow`, and `sum_choose_two_mul_neg_five_pow`.
* **First Theorem of Section 6** (`\label{eq.jufkvyw}`, lines 745–761):
  `ten_mul_sum_choose_two_mul_fib_mul_fib`,
  `two_mul_sum_choose_two_mul_lucas_mul_fib`, and `two_mul_sum_choose_two_mul_lucas_mul_lucas`.
* **Second Theorem of Section 6** (`\label{eq.ul7brs8}`, and the four
  unnumbered displays on lines 773–788; lines 762–799):
  `ten_mul_sum_two_mul_choose_two_mul_four_pow_fib_mul_fib`,
  `ten_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_fib_mul_fib`,
  `two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_fib`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_fib` (repaired; printed typo
  refuted by `two_mul_sum_odd_choose_odd_four_pow_lucas_mul_fib_printed_counterexample`),
  `two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_lucas`, and
  `two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_lucas`.

## Formalization Notes

* **Section 6, second theorem, fourth display** (`main.tex`, lines 776–779, `arXiv:2210.12159v1`):
  The left-hand side prints `\binom{2n - 1}{2k + 1}` instead of `\binom{2n - 1}{2k}`. As shown
  in the paper's proof (`main.tex`, lines 792–798), expanding `L_{k+r} F_{k+s}` via
  `\label{eq.eh9zyvi}` and summing against `\binom{2n - 1}{2k} 4^k` via Theorem
  `\label{thm.gybpu6k}` and `\label{eq.rkbacph}` requires the even bottom index `2 * k`. At
  `n = 2, r = 0, s = 0` (`0 < 2`), the printed sum with `(2 * n - 1).choose (2 * k + 1)` equals
  `8` while the right-hand side equals `F_9 - 5 * L_0 = 34 - 10 = 24`
  (`two_mul_sum_odd_choose_odd_four_pow_lucas_mul_fib_printed_counterexample`),
  whereas the repaired identity with `(2 * n - 1).choose (2 * k)` holds for all `0 < n` and
  `r s : ℤ` (`two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_fib`).
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Scalar even-index binomial summation identities -/

private lemma sum_choose_two_mul_neg_sq_pow (n : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-(y ^ 2)) ^ k =
      √((1 + y ^ 2) ^ n) * cos ((n : ℝ) * arctan y) := by
  have h := sum_alt_choose_two_mul_intLucas 0 0 0 n zero_lt_one y
  simp only [zero_mul, mul_zero, zpow_zero, one_pow, one_mul, mul_one, div_one, Int.lucas_zero,
    Int.cast_ofNat] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (n / 2), (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * y ^ (2 * k) * 2 =
        2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-(y ^ 2)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hy : (-(y ^ 2)) ^ k = (-1 : ℝ) ^ k * y ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hy]
    ring
  rw [hlhs] at h
  linarith

private lemma sqrt_pow_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = (√a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul (pow_nonneg ha n), ih, pow_succ]

/-- For every natural number `n`, the alternating even-index binomial sum
`∑ k ∈ Finset.Icc 0 (n / 2), n.choose (2 * k) * (-1) ^ k` equals `(√2) ^ n * cos (n * π / 4)`. -/
theorem sum_choose_two_mul_neg_one_pow (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-1 : ℝ) ^ k =
      (√2 : ℝ) ^ n * cos ((n : ℝ) * π / 4) := by
  have h := sum_choose_two_mul_neg_sq_pow n 1
  norm_num [arctan_one] at h
  rw [sqrt_pow_nonneg (by positivity : (0 : ℝ) ≤ 2) n, ← mul_div_assoc] at h
  exact h

/-- For every positive natural number `n`, the sum of the even-indexed binomial coefficients
`n.choose (2 * k)` for `0 ≤ k ≤ n / 2` equals `2 ^ (n - 1)`. -/
theorem sum_choose_two_mul_eq_two_pow {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 0 (n / 2), n.choose (2 * k) = 2 ^ (n - 1) := by
  have h := two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow n (1 : ℤ) 1
  simp only [one_pow, mul_one, sub_self, zero_pow hn.ne', add_zero] at h
  have h2n : (1 + 1 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show (1 + 1 : ℤ) = 2 by norm_num, show n = n - 1 + 1 by omega, pow_succ']
  rw [h2n] at h
  have h' : ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) = (2 : ℤ) ^ (n - 1) :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
  exact_mod_cast h'

/-- For every natural number `n ≥ 2`, the sum of `(n - 1).choose (2 * k)` over `0 ≤ k ≤ n / 2`
equals `2 ^ (n - 2)`. -/
theorem sum_pred_choose_two_mul_eq_two_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n - 1).choose (2 * k) = 2 ^ (n - 2) := by
  have hsub : Finset.Icc 0 ((n - 1) / 2) ⊆ Finset.Icc 0 (n / 2) :=
    Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.sub_le n 1))
  rw [← Finset.sum_subset hsub]
  · rw [sum_choose_two_mul_eq_two_pow (by omega : 0 < n - 1), show n - 1 - 1 = n - 2 by omega]
  · intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- For every natural number `n`, the `(-4) ^ k`-weighted even-index binomial sum
`∑ k ∈ Finset.Icc 0 (n / 2), n.choose (2 * k) * (-4) ^ k` equals
`√(5 ^ n) * cos (n * arctan 2)`. -/
theorem sum_choose_two_mul_neg_four_pow (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-4 : ℝ) ^ k =
      √((5 : ℝ) ^ n) * cos ((n : ℝ) * arctan 2) := by
  have h := sum_choose_two_mul_neg_sq_pow n 2
  norm_num at h
  exact h

/-- For every natural number `n`, the `(-5) ^ k`-weighted even-index binomial sum
`∑ k ∈ Finset.Icc 0 (n / 2), n.choose (2 * k) * (-5) ^ k` equals
`√(6 ^ n) * cos (n * arctan √5)`. -/
theorem sum_choose_two_mul_neg_five_pow (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (-5 : ℝ) ^ k =
      √((6 : ℝ) ^ n) * cos ((n : ℝ) * arctan √5) := by
  have h := sum_choose_two_mul_neg_sq_pow n √5
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at h
  norm_num at h
  exact h

/-! ### General weighted Vajda linearization and unweighted quadratic sums -/

private lemma coe_negOnePow_natCast_add (k : ℕ) (s : ℤ) :
    ((((k : ℤ) + s).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ s := by
  rw [Int.coe_negOnePow_zpow, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]

private lemma weighted_quadratic_sum_eq (m : ℕ) (r s : ℤ) (w c sgn : ℝ) (A B U : ℤ → ℤ)
    (hv : ∀ k : ℤ, c * (A (k + r) : ℝ) * (B (k + s) : ℝ) =
      (U (2 * k + r + s) : ℝ) + sgn * (((k + s).negOnePow : ℤ) : ℝ) * (U (r - s) : ℝ)) :
    2 * c * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℝ) * w ^ k * (A ((k : ℤ) + r) : ℝ) * (B ((k : ℤ) + s) : ℝ) =
      2 * ∑ k ∈ Finset.Icc 0 (m / 2),
          (m.choose (2 * k) : ℝ) * w ^ k * (U (2 * (k : ℤ) + (r + s)) : ℝ) +
        2 * sgn * (-1 : ℝ) ^ s * (U (r - s) : ℝ) *
          ∑ k ∈ Finset.Icc 0 (m / 2), (m.choose (2 * k) : ℝ) * (-w) ^ k := by
  have hterm (k : ℕ) :
      2 * c * ((m.choose (2 * k) : ℝ) * w ^ k * (A ((k : ℤ) + r) : ℝ) * (B ((k : ℤ) + s) : ℝ)) =
        2 * ((m.choose (2 * k) : ℝ) * w ^ k * (U (2 * (k : ℤ) + (r + s)) : ℝ)) +
          2 * sgn * (-1 : ℝ) ^ s * (U (r - s) : ℝ) * ((m.choose (2 * k) : ℝ) * (-w) ^ k) := by
    have hvk := hv (k : ℤ)
    rw [coe_negOnePow_natCast_add, show 2 * (k : ℤ) + r + s = 2 * (k : ℤ) + (r + s) by ring] at hvk
    have hw : (-w) ^ k = w ^ k * (-1 : ℝ) ^ k := by rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
    rw [hw]
    linear_combination 2 * (m.choose (2 * k) : ℝ) * w ^ k * hvk
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma vajda_fib_fib_real (r s k : ℤ) :
    5 * (Int.fib (k + r) : ℝ) * (Int.fib (k + s) : ℝ) =
      (Int.lucas (2 * k + r + s) : ℝ) +
        (-1) * (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
  have h : (5 : ℝ) * (Int.fib (k + r) : ℝ) * (Int.fib (k + s) : ℝ) =
      (Int.lucas (2 * k + r + s) : ℝ) -
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
    exact_mod_cast Int.five_mul_fib_add_mul_fib_add k r s
  linarith

private lemma vajda_lucas_fib_real (r s k : ℤ) :
    1 * (Int.lucas (k + r) : ℝ) * (Int.fib (k + s) : ℝ) =
      (Int.fib (2 * k + r + s) : ℝ) +
        (-1) * (((k + s).negOnePow : ℤ) : ℝ) * (Int.fib (r - s) : ℝ) := by
  have h : (Int.lucas (k + r) : ℝ) * (Int.fib (k + s) : ℝ) =
      (Int.fib (2 * k + r + s) : ℝ) -
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.fib (r - s) : ℝ) := by
    exact_mod_cast Int.lucas_add_mul_fib_add k r s
  linarith

private lemma vajda_lucas_lucas_real (r s k : ℤ) :
    1 * (Int.lucas (k + r) : ℝ) * (Int.lucas (k + s) : ℝ) =
      (Int.lucas (2 * k + r + s) : ℝ) +
        1 * (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
  have h : (Int.lucas (k + r) : ℝ) * (Int.lucas (k + s) : ℝ) =
      (Int.lucas (2 * k + r + s) : ℝ) +
        (((k + s).negOnePow : ℤ) : ℝ) * (Int.lucas (r - s) : ℝ) := by
    exact_mod_cast Int.lucas_add_mul_lucas_add k r s
  linarith

private lemma two_mul_sqrt_two_pow (n : ℕ) :
    2 * (√2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by
  rw [sqrt_eq_rpow 2, ← rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) n,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  conv_lhs => lhs; rw [← rpow_one (2 : ℝ)]
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma two_mul_sum_intLucas_two_mul_real (n : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas (2 * (k : ℤ) + (r + s)) : ℝ) =
      (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
        (-1 : ℝ) ^ (r + s) * (Int.lucas ((n : ℤ) - r - s) : ℝ) := by
  have hZ := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_choose_two_mul_intLucas_two_mul_add n (r + s))
  push_cast at hZ
  rw [Int.coe_negOnePow_zpow, show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
    show (n : ℤ) - (r + s) = (n : ℤ) - r - s by ring] at hZ
  exact hZ

/-- For every natural number `n` and all integers `r` and `s`, ten times the even-index binomial
sum of products `Int.fib (k + r) * Int.fib (k + s)` equals
`Int.lucas (2 * n + r + s) + (-1) ^ (r + s) * Int.lucas (n - r - s) -
  (-1) ^ s * 2 ^ (n / 2 + 1) * cos (n * π / 4) * Int.lucas (r - s)`. -/
theorem ten_mul_sum_choose_two_mul_fib_mul_fib (n : ℕ) (r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
        (-1 : ℝ) ^ (r + s) * (Int.lucas ((n : ℤ) - r - s) : ℝ) -
        (-1 : ℝ) ^ s * (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * cos ((n : ℝ) * π / 4) *
          (Int.lucas (r - s) : ℝ) := by
  have h := weighted_quadratic_sum_eq n r s 1 5 (-1) Int.fib Int.fib Int.lucas
    (vajda_fib_fib_real r s)
  simp only [one_pow, mul_one] at h
  rw [two_mul_sum_intLucas_two_mul_real, sum_choose_two_mul_neg_one_pow] at h
  linear_combination h - (-1 : ℝ) ^ s * cos ((n : ℝ) * π / 4) * (Int.lucas (r - s) : ℝ) *
    two_mul_sqrt_two_pow n

/-- For every natural number `n` and all integers `r` and `s`, twice the even-index binomial sum
of mixed products `Int.lucas (k + r) * Int.fib (k + s)` equals
`Int.fib (2 * n + r + s) - (-1) ^ (r + s) * Int.fib (n - r - s) -
  (-1) ^ s * 2 ^ (n / 2 + 1) * cos (n * π / 4) * Int.fib (r - s)`. -/
theorem two_mul_sum_choose_two_mul_lucas_mul_fib (n : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.fib (2 * (n : ℤ) + r + s) : ℝ) -
        (-1 : ℝ) ^ (r + s) * (Int.fib ((n : ℤ) - r - s) : ℝ) -
        (-1 : ℝ) ^ s * (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * cos ((n : ℝ) * π / 4) *
          (Int.fib (r - s) : ℝ) := by
  have h := weighted_quadratic_sum_eq n r s 1 1 (-1) Int.lucas Int.fib Int.fib
    (vajda_lucas_fib_real r s)
  have hlin :
      2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℝ) * (Int.fib (2 * (k : ℤ) + (r + s)) : ℝ) =
        (Int.fib (2 * (n : ℤ) + r + s) : ℝ) -
          (-1 : ℝ) ^ (r + s) * (Int.fib ((n : ℤ) - r - s) : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ))
      (two_mul_sum_choose_two_mul_intFib_two_mul_add n (r + s))
    push_cast at hZ
    rw [Int.coe_negOnePow_zpow, show 2 * (n : ℤ) + (r + s) = 2 * (n : ℤ) + r + s by ring,
      show (n : ℤ) - (r + s) = (n : ℤ) - r - s by ring] at hZ
    exact hZ
  simp only [one_pow, mul_one] at h
  rw [hlin, sum_choose_two_mul_neg_one_pow] at h
  linear_combination h - (-1 : ℝ) ^ s * cos ((n : ℝ) * π / 4) * (Int.fib (r - s) : ℝ) *
    two_mul_sqrt_two_pow n

/-- For every natural number `n` and all integers `r` and `s`, twice the even-index binomial sum
of Lucas products `Int.lucas (k + r) * Int.lucas (k + s)` equals
`Int.lucas (2 * n + r + s) + (-1) ^ (r + s) * Int.lucas (n - r - s) +
  (-1) ^ s * 2 ^ (n / 2 + 1) * cos (n * π / 4) * Int.lucas (r - s)`. -/
theorem two_mul_sum_choose_two_mul_lucas_mul_lucas (n : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.lucas ((k : ℤ) + s) : ℝ) =
      (Int.lucas (2 * (n : ℤ) + r + s) : ℝ) +
        (-1 : ℝ) ^ (r + s) * (Int.lucas ((n : ℤ) - r - s) : ℝ) +
        (-1 : ℝ) ^ s * (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * cos ((n : ℝ) * π / 4) *
          (Int.lucas (r - s) : ℝ) := by
  have h := weighted_quadratic_sum_eq n r s 1 1 1 Int.lucas Int.lucas Int.lucas
    (vajda_lucas_lucas_real r s)
  simp only [one_pow, mul_one] at h
  rw [two_mul_sum_intLucas_two_mul_real, sum_choose_two_mul_neg_one_pow] at h
  linear_combination h + (-1 : ℝ) ^ s * cos ((n : ℝ) * π / 4) * (Int.lucas (r - s) : ℝ) *
    two_mul_sqrt_two_pow n

/-! ### `4 ^ k`-weighted quadratic Fibonacci and Lucas binomial sums -/

private lemma sqrt_five_pow_two_mul_eq (n : ℕ) : √((5 : ℝ) ^ (2 * n)) = (5 : ℝ) ^ n := by
  rw [show 2 * n = n * 2 by ring, pow_mul, sqrt_sq (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ n)]

private lemma sqrt_five_pow_two_mul_sub_one {n : ℕ} (hn : 0 < n) :
    √((5 : ℝ) ^ (2 * n - 1)) = (5 : ℝ) ^ ((n : ℝ) - 1 / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast (5 : ℝ) (2 * n - 1), ← rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  congr 1
  have h1 : 1 ≤ 2 * n := by omega
  rw [Nat.cast_sub h1]
  push_cast
  ring

private lemma two_mul_sum_four_pow_intLucas_real (m : ℕ) (t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℝ) * (4 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ) + t) : ℝ) =
      ((if Even m then Int.lucas (3 * (m : ℤ) + t) + 5 ^ (m / 2) * Int.lucas t
        else Int.lucas (3 * (m : ℤ) + t) - 5 ^ ((m + 1) / 2) * Int.fib t : ℤ) : ℝ) := by
  have hZ := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_choose_two_mul_four_pow_intLucas_two_mul_add m t)
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast, Int.cast_pow] using hZ

private lemma ten_mul_sum_four_pow_fib_mul_fib_general (m : ℕ) (r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.fib ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      ((if Even m then Int.lucas (3 * (m : ℤ) + (r + s)) + 5 ^ (m / 2) * Int.lucas (r + s)
        else Int.lucas (3 * (m : ℤ) + (r + s)) - 5 ^ ((m + 1) / 2) * Int.fib (r + s) : ℤ) : ℝ) -
        (-1 : ℝ) ^ s * √((5 : ℝ) ^ m) * 2 * (Int.lucas (r - s) : ℝ) *
          cos ((m : ℝ) * arctan 2) := by
  have h := weighted_quadratic_sum_eq m r s 4 5 (-1) Int.fib Int.fib Int.lucas
    (vajda_fib_fib_real r s)
  rw [two_mul_sum_four_pow_intLucas_real, sum_choose_two_mul_neg_four_pow] at h
  linear_combination h

private lemma two_mul_sum_four_pow_lucas_mul_fib_general (m : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      ((if Even m then Int.fib (3 * (m : ℤ) + (r + s)) + 5 ^ (m / 2) * Int.fib (r + s)
        else Int.fib (3 * (m : ℤ) + (r + s)) - 5 ^ ((m - 1) / 2) * Int.lucas (r + s) : ℤ) : ℝ) -
        (-1 : ℝ) ^ s * √((5 : ℝ) ^ m) * 2 * (Int.fib (r - s) : ℝ) *
          cos ((m : ℝ) * arctan 2) := by
  have h := weighted_quadratic_sum_eq m r s 4 1 (-1) Int.lucas Int.fib Int.fib
    (vajda_lucas_fib_real r s)
  have hlin :
      2 * ∑ k ∈ Finset.Icc 0 (m / 2),
          (m.choose (2 * k) : ℝ) * (4 : ℝ) ^ k * (Int.fib (2 * (k : ℤ) + (r + s)) : ℝ) =
        ((if Even m then Int.fib (3 * (m : ℤ) + (r + s)) + 5 ^ (m / 2) * Int.fib (r + s)
          else Int.fib (3 * (m : ℤ) + (r + s)) -
            5 ^ ((m - 1) / 2) * Int.lucas (r + s) : ℤ) : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ))
      (two_mul_sum_choose_two_mul_four_pow_intFib_two_mul_add m (r + s))
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast,
      Int.cast_pow] using hZ
  rw [hlin, sum_choose_two_mul_neg_four_pow] at h
  linear_combination h

private lemma two_mul_sum_four_pow_lucas_mul_lucas_general (m : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (m / 2),
        (m.choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.lucas ((k : ℤ) + s) : ℝ) =
      ((if Even m then Int.lucas (3 * (m : ℤ) + (r + s)) + 5 ^ (m / 2) * Int.lucas (r + s)
        else Int.lucas (3 * (m : ℤ) + (r + s)) - 5 ^ ((m + 1) / 2) * Int.fib (r + s) : ℤ) : ℝ) +
        (-1 : ℝ) ^ s * √((5 : ℝ) ^ m) * 2 * (Int.lucas (r - s) : ℝ) *
          cos ((m : ℝ) * arctan 2) := by
  have h := weighted_quadratic_sum_eq m r s 4 1 1 Int.lucas Int.lucas Int.lucas
    (vajda_lucas_lucas_real r s)
  rw [two_mul_sum_four_pow_intLucas_real, sum_choose_two_mul_neg_four_pow] at h
  linear_combination h

private lemma two_mul_index_shift (n : ℕ) (r s : ℤ) :
    3 * (2 * (n : ℤ)) + (r + s) = 6 * (n : ℤ) + r + s := by
  ring

private lemma two_mul_sub_one_not_even {n : ℕ} (hn : 0 < n) : ¬ Even (2 * n - 1) := by
  intro ⟨k, hk⟩
  omega

private lemma two_mul_sub_one_index_shift {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    3 * ((2 * n - 1 : ℕ) : ℤ) + (r + s) = 6 * (n : ℤ) + r + s - 3 := by
  have h1 : 1 ≤ 2 * n := by omega
  rw [Nat.cast_sub h1]
  push_cast
  ring

private lemma two_mul_sub_one_cast_real {n : ℕ} (hn : 0 < n) :
    ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
  have h1 : 1 ≤ 2 * n := by omega
  rw [Nat.cast_sub h1]
  push_cast
  rfl

/-- For every natural number `n` and all integers `r` and `s`, ten times the `4 ^ k`-weighted
even-binomial sum of `Int.fib (k + r) * Int.fib (k + s)` of order `2 * n` equals
`Int.lucas (6 * n + r + s) + 5 ^ n * Int.lucas (r + s) -
  (-1) ^ s * 5 ^ n * 2 * Int.lucas (r - s) * cos (2 * n * arctan 2)`. -/
theorem ten_mul_sum_two_mul_choose_two_mul_four_pow_fib_mul_fib (n : ℕ) (r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.fib ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.lucas (6 * (n : ℤ) + r + s) : ℝ) + (5 : ℝ) ^ n * (Int.lucas (r + s) : ℝ) -
        (-1 : ℝ) ^ s * (5 : ℝ) ^ n * 2 * (Int.lucas (r - s) : ℝ) *
          cos (2 * (n : ℝ) * arctan 2) := by
  have h := ten_mul_sum_four_pow_fib_mul_fib_general (2 * n) r s
  simpa only [even_two_mul n, ↓reduceIte, Nat.mul_div_right n zero_lt_two, two_mul_index_shift,
    sqrt_five_pow_two_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat] using h

/-- For every positive natural number `n` and all integers `r` and `s`, ten times the
`4 ^ k`-weighted even-binomial sum of `Int.fib (k + r) * Int.fib (k + s)` of order `2 * n - 1`
equals
`Int.lucas (6 * n + r + s - 3) - 5 ^ n * Int.fib (r + s) -
  (-1) ^ s * 5 ^ (n - 1 / 2) * 2 * Int.lucas (r - s) * cos ((2 * n - 1) * arctan 2)`. -/
theorem ten_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_fib_mul_fib {n : ℕ} (hn : 0 < n)
    (r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.fib ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.lucas (6 * (n : ℤ) + r + s - 3) : ℝ) - (5 : ℝ) ^ n * (Int.fib (r + s) : ℝ) -
        (-1 : ℝ) ^ s * (5 : ℝ) ^ ((n : ℝ) - 1 / 2) * 2 * (Int.lucas (r - s) : ℝ) *
          cos ((2 * (n : ℝ) - 1) * arctan 2) := by
  have h := ten_mul_sum_four_pow_fib_mul_fib_general (2 * n - 1) r s
  rw [show (2 * n - 1) / 2 = n - 1 by omega, show (2 * n - 1 + 1) / 2 = n by omega] at h
  simpa only [two_mul_sub_one_not_even hn, ↓reduceIte, two_mul_sub_one_index_shift hn,
    sqrt_five_pow_two_mul_sub_one hn, two_mul_sub_one_cast_real hn, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat] using h

/-- For every natural number `n` and all integers `r` and `s`, twice the `4 ^ k`-weighted
even-binomial sum of `Int.lucas (k + r) * Int.fib (k + s)` of order `2 * n` equals
`Int.fib (6 * n + r + s) + 5 ^ n * Int.fib (r + s) -
  (-1) ^ s * 5 ^ n * 2 * Int.fib (r - s) * cos (2 * n * arctan 2)`. -/
theorem two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_fib (n : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.fib (6 * (n : ℤ) + r + s) : ℝ) + (5 : ℝ) ^ n * (Int.fib (r + s) : ℝ) -
        (-1 : ℝ) ^ s * (5 : ℝ) ^ n * 2 * (Int.fib (r - s) : ℝ) *
          cos (2 * (n : ℝ) * arctan 2) := by
  have h := two_mul_sum_four_pow_lucas_mul_fib_general (2 * n) r s
  simpa only [even_two_mul n, ↓reduceIte, Nat.mul_div_right n zero_lt_two, two_mul_index_shift,
    sqrt_five_pow_two_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat] using h

/-- For every positive natural number `n` and all integers `r` and `s`, twice the `4 ^ k`-weighted
even-binomial sum of `Int.lucas (k + r) * Int.fib (k + s)` of order `2 * n - 1` equals
`Int.fib (6 * n + r + s - 3) - 5 ^ (n - 1) * Int.lucas (r + s) -
  (-1) ^ s * 5 ^ (n - 1 / 2) * 2 * Int.fib (r - s) * cos ((2 * n - 1) * arctan 2)`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_fib {n : ℕ} (hn : 0 < n)
    (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) =
      (Int.fib (6 * (n : ℤ) + r + s - 3) : ℝ) - (5 : ℝ) ^ (n - 1) * (Int.lucas (r + s) : ℝ) -
        (-1 : ℝ) ^ s * (5 : ℝ) ^ ((n : ℝ) - 1 / 2) * 2 * (Int.fib (r - s) : ℝ) *
          cos ((2 * (n : ℝ) - 1) * arctan 2) := by
  have h := two_mul_sum_four_pow_lucas_mul_fib_general (2 * n - 1) r s
  rw [show (2 * n - 1) / 2 = n - 1 by omega, show (2 * n - 1 - 1) / 2 = n - 1 by omega] at h
  simpa only [two_mul_sub_one_not_even hn, ↓reduceIte, two_mul_sub_one_index_shift hn,
    sqrt_five_pow_two_mul_sub_one hn, two_mul_sub_one_cast_real hn, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat] using h

/-- Counterexample at `n = 2, r = 0, s = 0` (`0 < n`) showing that replacing the even binomial
coefficient `(2 * n - 1).choose (2 * k)` by the odd binomial coefficient
`(2 * n - 1).choose (2 * k + 1)` in the `4 ^ k`-weighted `Int.lucas (k + r) * Int.fib (k + s)` sum
makes the left-hand side equal `8` whereas the right-hand side equals `24`. -/
theorem two_mul_sum_odd_choose_odd_four_pow_lucas_mul_fib_printed_counterexample :
    ∃ (n : ℕ) (r s : ℤ), 0 < n ∧
      2 * ∑ k ∈ Finset.Icc 0 (n - 1),
          ((2 * n - 1).choose (2 * k + 1) : ℝ) * (4 : ℝ) ^ k *
            (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.fib ((k : ℤ) + s) : ℝ) ≠
        (Int.fib (6 * (n : ℤ) + r + s - 3) : ℝ) -
          (5 : ℝ) ^ (n - 1) * (Int.lucas (r + s) : ℝ) -
          (-1 : ℝ) ^ s * (5 : ℝ) ^ ((n : ℝ) - 1 / 2) * 2 * (Int.fib (r - s) : ℝ) *
            cos ((2 * (n : ℝ) - 1) * arctan 2) := by
  refine ⟨2, 0, 0, by norm_num, ?_⟩
  have hlhs :
      2 * ∑ k ∈ Finset.Icc 0 (2 - 1),
          ((2 * 2 - 1 : ℕ).choose (2 * k + 1) : ℝ) * (4 : ℝ) ^ k *
            (Int.lucas ((k : ℤ) + 0) : ℝ) * (Int.fib ((k : ℤ) + 0) : ℝ) = 8 := by
    rw [show Finset.Icc 0 (2 - 1) = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [Int.lucas_zero, Int.lucas_one, Int.fib_zero, Int.fib_one]
  have hrhs :
      (Int.fib (6 * ((2 : ℕ) : ℤ) + 0 + 0 - 3) : ℝ) -
          (5 : ℝ) ^ (2 - 1) * (Int.lucas (0 + 0) : ℝ) -
          (-1 : ℝ) ^ (0 : ℤ) * (5 : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / 2) * 2 *
            (Int.fib (0 - 0) : ℝ) * cos ((2 * ((2 : ℕ) : ℝ) - 1) * arctan 2) = 24 := by
    have hf9 : (Int.fib (6 * ((2 : ℕ) : ℤ) + 0 + 0 - 3) : ℝ) = 34 := by
      rw [show (6 * ((2 : ℕ) : ℤ) + 0 + 0 - 3 : ℤ) = ((9 : ℕ) : ℤ) by norm_num, Int.fib_natCast]
      norm_num [Nat.fib_add_two]
    rw [hf9]
    norm_num [Int.lucas_zero, Int.fib_zero]
  rw [hlhs, hrhs]
  norm_num

/-- For every natural number `n` and all integers `r` and `s`, twice the `4 ^ k`-weighted
even-binomial sum of `Int.lucas (k + r) * Int.lucas (k + s)` of order `2 * n` equals
`Int.lucas (6 * n + r + s) + 5 ^ n * Int.lucas (r + s) +
  (-1) ^ s * 5 ^ n * 2 * Int.lucas (r - s) * cos (2 * n * arctan 2)`. -/
theorem two_mul_sum_two_mul_choose_two_mul_four_pow_lucas_mul_lucas (n : ℕ) (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.lucas ((k : ℤ) + s) : ℝ) =
      (Int.lucas (6 * (n : ℤ) + r + s) : ℝ) + (5 : ℝ) ^ n * (Int.lucas (r + s) : ℝ) +
        (-1 : ℝ) ^ s * (5 : ℝ) ^ n * 2 * (Int.lucas (r - s) : ℝ) *
          cos (2 * (n : ℝ) * arctan 2) := by
  have h := two_mul_sum_four_pow_lucas_mul_lucas_general (2 * n) r s
  simpa only [even_two_mul n, ↓reduceIte, Nat.mul_div_right n zero_lt_two, two_mul_index_shift,
    sqrt_five_pow_two_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat] using h

/-- For every positive natural number `n` and all integers `r` and `s`, twice the `4 ^ k`-weighted
even-binomial sum of `Int.lucas (k + r) * Int.lucas (k + s)` of order `2 * n - 1` equals
`Int.lucas (6 * n + r + s - 3) - 5 ^ n * Int.fib (r + s) +
  (-1) ^ s * 5 ^ (n - 1 / 2) * 2 * Int.lucas (r - s) * cos ((2 * n - 1) * arctan 2)`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_lucas {n : ℕ} (hn : 0 < n)
    (r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
          (Int.lucas ((k : ℤ) + r) : ℝ) * (Int.lucas ((k : ℤ) + s) : ℝ) =
      (Int.lucas (6 * (n : ℤ) + r + s - 3) : ℝ) - (5 : ℝ) ^ n * (Int.fib (r + s) : ℝ) +
        (-1 : ℝ) ^ s * (5 : ℝ) ^ ((n : ℝ) - 1 / 2) * 2 * (Int.lucas (r - s) : ℝ) *
          cos ((2 * (n : ℝ) - 1) * arctan 2) := by
  have h := two_mul_sum_four_pow_lucas_mul_lucas_general (2 * n - 1) r s
  rw [show (2 * n - 1) / 2 = n - 1 by omega, show (2 * n - 1 + 1) / 2 = n by omega] at h
  simpa only [two_mul_sub_one_not_even hn, ↓reduceIte, two_mul_sub_one_index_shift hn,
    sqrt_five_pow_two_mul_sub_one hn, two_mul_sub_one_cast_real hn, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat] using h

end Papers.arxiv_2210_12159

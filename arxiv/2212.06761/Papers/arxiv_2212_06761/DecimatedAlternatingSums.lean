module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and Taras Goy,
"Some notes on a Fibonacci–Lucas identity", arXiv:2212.06761 (v2),
https://arxiv.org/abs/2212.06761. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_06761.LucasGeneralizations

/-!
# Decimated and Alternating Fibonacci–Lucas Polynomial Sums (`arXiv:2212.06761v2`, Section 3)

This module formalizes the second half of Section 3 (*Discussion*, lines 395–459) of Kunle Adegoke,
Robert Frontczak, and Taras Goy, *"Some notes on a Fibonacci–Lucas identity"*
(`arXiv:2212.06761v2`), under standard Lean axioms.

Working directly on the two-sided Fibonacci and Lucas polynomials `Polynomial.fibonacciPolyZ` and
`Polynomial.lucasPolyZ` over `ℂ`, together with the two-sided integer sequences `Int.fib`,
`Int.lucas`, `Int.pell`, and `Int.pellLucas`, this module establishes:
- the odd- and even-step polynomial evaluations $L_k(L_m)$, $F_k(L_m)$, $L_k(i L_m)$, and
  $F_k(i L_m)$, and the resulting $m$-step decimated Fibonacci–Lucas summation identities valid for
  all $x \in \mathbb{C}$ and $m \in \mathbb{Z}$;
- the alternating Fibonacci and Lucas polynomial summation identities and their specializations to
  Fibonacci, Lucas, Pell, and Pell–Lucas numbers;
- the parity-split $m$-step decimated counterparts of the alternating summation identities, which
  are alternating when $m$ is odd and non-alternating when $m$ is even.

Both closed-interval sums over `Finset.Icc 0 n` (`-1 ≤ n`) and arbitrary two-sided integer-endpoint
sums via `Int.orientedSum 0 n` (`x ≠ 0`) are provided throughout.

## Main declarations

* `Papers.arxiv_2212_06761.eval_intLucas_lucasPolyZ_of_odd`,
  `Papers.arxiv_2212_06761.eval_intLucas_fibonacciPolyZ_of_odd`,
  `Papers.arxiv_2212_06761.eval_I_mul_intLucas_lucasPolyZ_of_even`,
  `Papers.arxiv_2212_06761.eval_I_mul_intLucas_fibonacciPolyZ_of_even`: evaluations of two-sided
  Lucas and Fibonacci polynomials at `L_m` (`m` odd) and `i * L_m` (`m` even).
* `Papers.arxiv_2212_06761.sum_Icc_decimated_fib_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_decimated_fib_lucas`,
  `Papers.arxiv_2212_06761.sum_Icc_decimated_five_fib_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_decimated_five_fib_lucas`: `m`-step decimated
  Fibonacci–Lucas weighted summation identities for arbitrary `m : ℤ`.
* `Papers.arxiv_2212_06761.sum_Icc_alt_fibPoly`,
  `Papers.arxiv_2212_06761.orientedSum_alt_fibPoly`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_lucasPoly`,
  `Papers.arxiv_2212_06761.orientedSum_alt_lucasPoly`: alternating weighted summation identities
  for two-sided Fibonacci and Lucas polynomials.
* `Papers.arxiv_2212_06761.sum_Icc_alt_lucas_add_fib`,
  `Papers.arxiv_2212_06761.orientedSum_alt_lucas_add_fib`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_alt_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.orientedSum_alt_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_four_pell_add_pellLucas`,
  `Papers.arxiv_2212_06761.orientedSum_alt_four_pell_add_pellLucas`: Fibonacci–Lucas and
  Pell–Pell–Lucas specializations of the alternating polynomial sums.
* `Papers.arxiv_2212_06761.sum_Icc_alt_decimated_fib_of_odd`,
  `Papers.arxiv_2212_06761.orientedSum_alt_decimated_fib_of_odd`,
  `Papers.arxiv_2212_06761.sum_Icc_decimated_fib_of_even`,
  `Papers.arxiv_2212_06761.orientedSum_decimated_fib_of_even`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_decimated_lucas_of_odd`,
  `Papers.arxiv_2212_06761.orientedSum_alt_decimated_lucas_of_odd`,
  `Papers.arxiv_2212_06761.sum_Icc_decimated_lucas_of_even`,
  `Papers.arxiv_2212_06761.orientedSum_decimated_lucas_of_even`: parity-split `m`-step decimated
  Fibonacci and Lucas summation identities.
* `Papers.arxiv_2212_06761.orientedSum_alt_decimated_fib_of_odd_witness`,
  `Papers.arxiv_2212_06761.orientedSum_alt_decimated_fib_of_odd_reversed_witness`,
  `Papers.arxiv_2212_06761.sum_Icc_decimated_lucas_of_even_witness`: non-degenerate complex
  intended-domain witnesses.

## Source correspondence

* `main.tex`, Section 3 (*Discussion*, lines 395–459):
  *  and , lines 396–410:
    * Proof polynomial evaluations at `L_m` and `i * L_m`, lines 405 & 408
      (`Papers.arxiv_2212_06761.eval_intLucas_lucasPolyZ_of_odd`,
      `Papers.arxiv_2212_06761.eval_intLucas_fibonacciPolyZ_of_odd`,
      `Papers.arxiv_2212_06761.eval_I_mul_intLucas_lucasPolyZ_of_even`,
      `Papers.arxiv_2212_06761.eval_I_mul_intLucas_fibonacciPolyZ_of_even`)
    * Decimated Fibonacci–Lucas sums, lines 399–400
      (`Papers.arxiv_2212_06761.sum_Icc_decimated_fib_lucas`,
      `Papers.arxiv_2212_06761.orientedSum_decimated_fib_lucas`,
      `Papers.arxiv_2212_06761.sum_Icc_decimated_five_fib_lucas`,
      `Papers.arxiv_2212_06761.orientedSum_decimated_five_fib_lucas`)
  *  and , lines 414–423
    (`Papers.arxiv_2212_06761.sum_Icc_alt_fibPoly`,
    `Papers.arxiv_2212_06761.orientedSum_alt_fibPoly`,
    `Papers.arxiv_2212_06761.sum_Icc_alt_lucasPoly`,
    `Papers.arxiv_2212_06761.orientedSum_alt_lucasPoly`)
  * Alternating Fibonacci–Lucas and Pell–Pell–Lucas corollary, lines 424–435:
    * First equation, line 427
      (`Papers.arxiv_2212_06761.sum_Icc_alt_lucas_add_fib`,
      `Papers.arxiv_2212_06761.orientedSum_alt_lucas_add_fib`)
    * Remaining three equations, lines 428–430
      (`Papers.arxiv_2212_06761.sum_Icc_alt_five_fib_add_lucas`,
      `Papers.arxiv_2212_06761.orientedSum_alt_five_fib_add_lucas`,
      `Papers.arxiv_2212_06761.sum_Icc_alt_pellLucas_add_pell`,
      `Papers.arxiv_2212_06761.orientedSum_alt_pellLucas_add_pell`,
      `Papers.arxiv_2212_06761.sum_Icc_alt_four_pell_add_pellLucas`,
      `Papers.arxiv_2212_06761.orientedSum_alt_four_pell_add_pellLucas`)
  * , , , and ,
    lines 441–458
    (`Papers.arxiv_2212_06761.sum_Icc_alt_decimated_fib_of_odd`,
    `Papers.arxiv_2212_06761.orientedSum_alt_decimated_fib_of_odd`,
    `Papers.arxiv_2212_06761.sum_Icc_decimated_fib_of_even`,
    `Papers.arxiv_2212_06761.orientedSum_decimated_fib_of_even`,
    `Papers.arxiv_2212_06761.sum_Icc_alt_decimated_lucas_of_odd`,
    `Papers.arxiv_2212_06761.orientedSum_alt_decimated_lucas_of_odd`,
    `Papers.arxiv_2212_06761.sum_Icc_decimated_lucas_of_even`,
    `Papers.arxiv_2212_06761.orientedSum_decimated_lucas_of_even`)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_06761

open Polynomial

/-! ### Private evaluation, parity, Binet, and weighted telescoping helpers -/

private lemma eval_fibonacciPolyZ_eq_lucasUZ (y : ℂ) (k : ℤ) :
    (fibonacciPolyZ ℂ k).eval y = LinearRecurrence.lucasUZ y (-1) k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, fibonacciPolyZ_natCast, LinearRecurrence.lucasUZ_natCast,
      eval_fibonacciPoly_eq_lucasU]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, fibonacciPolyZ_neg_natCast,
      LinearRecurrence.lucasUZ_neg_natCast, eval_mul, eval_pow, eval_neg, eval_one,
      eval_fibonacciPoly_eq_lucasU, pow_succ (-1 : ℂ) (n + 1), mul_neg, mul_one]
    have hpow : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination -LinearRecurrence.lucasU y (-1) (n + 1) * hsq

private lemma eval_lucasPolyZ_eq_lucasVZ (y : ℂ) (k : ℤ) :
    (lucasPolyZ ℂ k).eval y = LinearRecurrence.lucasVZ y (-1) k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, lucasPolyZ_natCast, LinearRecurrence.lucasVZ_natCast,
      eval_lucasPoly_eq_lucasV]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, lucasPolyZ_neg_natCast,
      LinearRecurrence.lucasVZ_neg_natCast, eval_mul, eval_pow, eval_neg, eval_one,
      eval_lucasPoly_eq_lucasV]
    have hpow : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination LinearRecurrence.lucasV y (-1) (n + 1) * hsq

private lemma neg_one_zpow_of_odd {m : ℤ} (hm : Odd m) : (-1 : ℂ) ^ m = -1 := by
  obtain ⟨r, rfl⟩ := hm
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [zpow_add₀ hneg1, zpow_one, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]

private lemma neg_one_zpow_of_even {m : ℤ} (hm : Even m) : (-1 : ℂ) ^ m = 1 := by
  obtain ⟨r, rfl⟩ := hm
  rw [← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]

private lemma neg_one_zpow_mul_self (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← zpow_add₀ hneg1 n n, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]

private lemma neg_one_zpow_sub (n k : ℤ) : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hk : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k hneg1
  rw [zpow_sub₀ hneg1, div_eq_iff hk, mul_assoc, neg_one_zpow_mul_self k, mul_one]

private lemma intFib_ne_zero_of_ne_zero {m : ℤ} (hm : m ≠ 0) : (Int.fib m : ℂ) ≠ 0 := by
  norm_cast
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hm ⊢
    have hn : 0 < n := by omega
    rw [Int.fib_natCast]
    exact Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hn).ne'
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, Int.fib_neg_natCast]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos n)).ne'

private lemma goldenRatio_sub_goldenConj_sq :
    (Real.goldenRatio - Real.goldenConj) ^ 2 = 5 := by
  have hsum := Real.goldenRatio_add_goldenConj
  have hmul := Real.goldenRatio_mul_goldenConj
  linear_combination (Real.goldenRatio + Real.goldenConj + 1) * hsum - 4 * hmul

private lemma goldenRatio_sub_goldenConj_ne_zero :
    Real.goldenRatio - Real.goldenConj ≠ 0 := by
  intro h0
  have hsq := goldenRatio_sub_goldenConj_sq
  rw [h0, zero_pow two_ne_zero] at hsq
  norm_num at hsq

private lemma sub_mul_intFib_real (n : ℤ) :
    (Real.goldenRatio - Real.goldenConj) * (Int.fib n : ℝ) =
      Real.goldenRatio ^ n - Real.goldenConj ^ n := by
  rw [intFib_eq_goldenRatio_sub_div,
    mul_div_cancel₀ _ goldenRatio_sub_goldenConj_ne_zero]

private lemma intFib_mul_intLucas_add (a b : ℤ) :
    (Int.fib a : ℂ) * (Int.lucas b : ℂ) + (Int.lucas a : ℂ) * (Int.fib b : ℂ) =
      2 * (Int.fib (a + b) : ℂ) := by
  suffices hR :
      (Int.fib a : ℝ) * (Int.lucas b : ℝ) + (Int.lucas a : ℝ) * (Int.fib b : ℝ) =
        2 * (Int.fib (a + b) : ℝ) by
    have hZ : Int.fib a * Int.lucas b + Int.lucas a * Int.fib b = 2 * Int.fib (a + b) := by
      exact_mod_cast hR
    exact_mod_cast hZ
  refine mul_left_cancel₀ goldenRatio_sub_goldenConj_ne_zero ?_
  calc
    (Real.goldenRatio - Real.goldenConj) *
        ((Int.fib a : ℝ) * (Int.lucas b : ℝ) + (Int.lucas a : ℝ) * (Int.fib b : ℝ))
      = ((Real.goldenRatio - Real.goldenConj) * (Int.fib a : ℝ)) * (Int.lucas b : ℝ) +
          (Int.lucas a : ℝ) * ((Real.goldenRatio - Real.goldenConj) * (Int.fib b : ℝ)) := by ring
    _ = 2 * (Real.goldenRatio ^ a * Real.goldenRatio ^ b -
          Real.goldenConj ^ a * Real.goldenConj ^ b) := by
          rw [sub_mul_intFib_real a, sub_mul_intFib_real b,
            intLucas_eq_goldenRatio_add a,
            intLucas_eq_goldenRatio_add b]
          ring
    _ = 2 * ((Real.goldenRatio - Real.goldenConj) * (Int.fib (a + b) : ℝ)) := by
          rw [sub_mul_intFib_real (a + b), zpow_add₀ Real.goldenRatio_ne_zero,
            zpow_add₀ Real.goldenConj_ne_zero]
    _ = (Real.goldenRatio - Real.goldenConj) * (2 * (Int.fib (a + b) : ℝ)) := by ring

private lemma five_mul_intFib_mul_intFib_add (a b : ℤ) :
    5 * (Int.fib a : ℂ) * (Int.fib b : ℂ) + (Int.lucas a : ℂ) * (Int.lucas b : ℂ) =
      2 * (Int.lucas (a + b) : ℂ) := by
  suffices hR :
      5 * (Int.fib a : ℝ) * (Int.fib b : ℝ) + (Int.lucas a : ℝ) * (Int.lucas b : ℝ) =
        2 * (Int.lucas (a + b) : ℝ) by
    have hZ : 5 * Int.fib a * Int.fib b + Int.lucas a * Int.lucas b = 2 * Int.lucas (a + b) := by
      exact_mod_cast hR
    exact_mod_cast hZ
  calc
    5 * (Int.fib a : ℝ) * (Int.fib b : ℝ) + (Int.lucas a : ℝ) * (Int.lucas b : ℝ)
      = ((Real.goldenRatio - Real.goldenConj) * (Int.fib a : ℝ)) *
          ((Real.goldenRatio - Real.goldenConj) * (Int.fib b : ℝ)) +
          (Int.lucas a : ℝ) * (Int.lucas b : ℝ) := by
          rw [← goldenRatio_sub_goldenConj_sq]
          ring
    _ = 2 * (Real.goldenRatio ^ a * Real.goldenRatio ^ b +
          Real.goldenConj ^ a * Real.goldenConj ^ b) := by
          rw [sub_mul_intFib_real a, sub_mul_intFib_real b,
            intLucas_eq_goldenRatio_add a,
            intLucas_eq_goldenRatio_add b]
          ring
    _ = 2 * (Int.lucas (a + b) : ℝ) := by
          rw [intLucas_eq_goldenRatio_add (a + b),
            zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]

private lemma intFib_mul_intLucas_succ_eq (m k : ℤ) :
    (Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) =
      (Int.lucas m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) -
        2 * (-1 : ℂ) ^ m * (Int.fib (m * k) : ℂ) := by
  have hR :
      (Int.fib m : ℝ) * (Int.lucas (m * (k + 1)) : ℝ) =
        (Int.lucas m : ℝ) * (Int.fib (m * (k + 1)) : ℝ) -
          2 * (-1 : ℝ) ^ m * (Int.fib (m * k) : ℝ) := by
    refine mul_left_cancel₀ goldenRatio_sub_goldenConj_ne_zero ?_
    have hidx : m * (k + 1) = m + m * k := by ring
    have hneg : (-1 : ℝ) ^ m = Real.goldenRatio ^ m * Real.goldenConj ^ m := by
      rw [← Real.goldenRatio_mul_goldenConj, mul_zpow]
    calc
      (Real.goldenRatio - Real.goldenConj) * ((Int.fib m : ℝ) * (Int.lucas (m * (k + 1)) : ℝ))
        = ((Real.goldenRatio - Real.goldenConj) * (Int.fib m : ℝ)) *
            (Int.lucas (m + m * k) : ℝ) := by rw [hidx]; ring
      _ = (Real.goldenRatio ^ m - Real.goldenConj ^ m) *
            (Real.goldenRatio ^ m * Real.goldenRatio ^ (m * k) +
              Real.goldenConj ^ m * Real.goldenConj ^ (m * k)) := by
            rw [sub_mul_intFib_real m, intLucas_eq_goldenRatio_add (m + m * k),
              zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
      _ = (Real.goldenRatio ^ m + Real.goldenConj ^ m) *
            (Real.goldenRatio ^ m * Real.goldenRatio ^ (m * k) -
              Real.goldenConj ^ m * Real.goldenConj ^ (m * k)) -
            2 * (Real.goldenRatio ^ m * Real.goldenConj ^ m) *
              (Real.goldenRatio ^ (m * k) - Real.goldenConj ^ (m * k)) := by ring
      _ = (Int.lucas m : ℝ) *
            ((Real.goldenRatio - Real.goldenConj) * (Int.fib (m + m * k) : ℝ)) -
            2 * (-1 : ℝ) ^ m *
              ((Real.goldenRatio - Real.goldenConj) * (Int.fib (m * k) : ℝ)) := by
            rw [intLucas_eq_goldenRatio_add m, sub_mul_intFib_real (m + m * k),
              sub_mul_intFib_real (m * k), zpow_add₀ Real.goldenRatio_ne_zero,
              zpow_add₀ Real.goldenConj_ne_zero, hneg]
      _ = (Real.goldenRatio - Real.goldenConj) *
            ((Int.lucas m : ℝ) * (Int.fib (m * (k + 1)) : ℝ) -
              2 * (-1 : ℝ) ^ m * (Int.fib (m * k) : ℝ)) := by rw [hidx]; ring
  have hC := congrArg Complex.ofReal hR
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_intCast] using hC

private lemma five_mul_intFib_mul_intFib_succ_eq (m k : ℤ) :
    5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) =
      (Int.lucas m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) -
        2 * (-1 : ℂ) ^ m * (Int.lucas (m * k) : ℂ) := by
  have hR :
      5 * (Int.fib m : ℝ) * (Int.fib (m * (k + 1)) : ℝ) =
        (Int.lucas m : ℝ) * (Int.lucas (m * (k + 1)) : ℝ) -
          2 * (-1 : ℝ) ^ m * (Int.lucas (m * k) : ℝ) := by
    have hidx : m * (k + 1) = m + m * k := by ring
    have hneg : (-1 : ℝ) ^ m = Real.goldenRatio ^ m * Real.goldenConj ^ m := by
      rw [← Real.goldenRatio_mul_goldenConj, mul_zpow]
    calc
      5 * (Int.fib m : ℝ) * (Int.fib (m * (k + 1)) : ℝ)
        = ((Real.goldenRatio - Real.goldenConj) * (Int.fib m : ℝ)) *
            ((Real.goldenRatio - Real.goldenConj) * (Int.fib (m + m * k) : ℝ)) := by
            rw [hidx, ← goldenRatio_sub_goldenConj_sq]; ring
      _ = (Real.goldenRatio ^ m - Real.goldenConj ^ m) *
            (Real.goldenRatio ^ m * Real.goldenRatio ^ (m * k) -
              Real.goldenConj ^ m * Real.goldenConj ^ (m * k)) := by
            rw [sub_mul_intFib_real m, sub_mul_intFib_real (m + m * k),
              zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
      _ = (Real.goldenRatio ^ m + Real.goldenConj ^ m) *
            (Real.goldenRatio ^ m * Real.goldenRatio ^ (m * k) +
              Real.goldenConj ^ m * Real.goldenConj ^ (m * k)) -
            2 * (Real.goldenRatio ^ m * Real.goldenConj ^ m) *
              (Real.goldenRatio ^ (m * k) + Real.goldenConj ^ (m * k)) := by ring
      _ = (Int.lucas m : ℝ) * (Int.lucas (m * (k + 1)) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.lucas (m * k) : ℝ) := by
            rw [hidx, intLucas_eq_goldenRatio_add m,
              intLucas_eq_goldenRatio_add (m + m * k),
              intLucas_eq_goldenRatio_add (m * k),
              zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero, hneg]
  have hC := congrArg Complex.ofReal hR
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_intCast] using hC

private lemma zpow_nonneg_succ (x : ℂ) {m : ℤ} (hm : 0 ≤ m) :
    x ^ (m + 1) = x ^ m * x := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  norm_cast

private lemma sum_Icc_zpow_step (x : ℂ) (f : ℤ → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * (x * f (k + 1) - f k) =
      x ^ (n + 1) * f (n + 1) - f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ k * f k
  have hcongr : ∀ k ∈ Finset.Icc 0 n, x ^ k * (x * f (k + 1) - f k) = g (k + 1) - g k := by
    intro k hk
    dsimp only [g]
    rw [zpow_nonneg_succ x (Finset.mem_Icc.mp hk).1]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub (by omega : (0 : ℤ) - 1 ≤ n) g]
  simp [g]

private lemma orientedSum_zpow_step (x : ℂ) (hx : x ≠ 0) (f : ℤ → ℂ) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ k * (x * f (k + 1) - f k)) =
      x ^ (n + 1) * f (n + 1) - f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ k * f k
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      x ^ k * (x * f (k + 1) - f k) = g (k + 1) - g k := by
    intro k _
    dsimp only [g]
    rw [zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub 0 n g]
  simp [g]

private lemma sum_Icc_alt_rev_zpow_step (x : ℂ) (f : ℤ → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : ℂ) ^ k * x ^ (n - k) * (f (k + 1) + x * f k) =
      (-1 : ℂ) ^ n * f (n + 1) + x ^ (n + 1) * f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * f k
  have hcongr : ∀ k ∈ Finset.Icc 0 n,
      (-1 : ℂ) ^ k * x ^ (n - k) * (f (k + 1) + x * f k) = (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k hk
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    dsimp only [g]
    rw [show n - (k + 1) + 1 = n - k by ring, zpow_nonneg_succ x hkn]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_neg_one_zpow_mul_succ_add (by omega) g]
  dsimp only [g]
  rw [show n - (n + 1) + 1 = 0 by ring]
  simp

private lemma orientedSum_alt_rev_zpow_step (x : ℂ) (hx : x ≠ 0) (f : ℤ → ℂ) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ (-1 : ℂ) ^ k * x ^ (n - k) * (f (k + 1) + x * f k)) =
      (-1 : ℂ) ^ n * f (n + 1) + x ^ (n + 1) * f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * f k
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      (-1 : ℂ) ^ k * x ^ (n - k) * (f (k + 1) + x * f k) = (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k _
    dsimp only [g]
    rw [show n - (k + 1) + 1 = n - k by ring, zpow_add_one₀ hx (n - k)]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_neg_one_zpow_mul_succ_add 0 n g]
  dsimp only [g]
  rw [show n - (n + 1) + 1 = 0 by ring]
  simp

private lemma sum_Icc_rev_zpow_step (x : ℂ) (f : ℤ → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ (n - k) * (f (k + 1) - x * f k) =
      f (n + 1) - x ^ (n + 1) * f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * f k
  have hcongr : ∀ k ∈ Finset.Icc 0 n, x ^ (n - k) * (f (k + 1) - x * f k) = g (k + 1) - g k := by
    intro k hk
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    dsimp only [g]
    rw [show n - (k + 1) + 1 = n - k by ring, zpow_nonneg_succ x hkn]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub (by omega : (0 : ℤ) - 1 ≤ n) g]
  dsimp only [g]
  rw [show n - (n + 1) + 1 = 0 by ring]
  simp

private lemma orientedSum_rev_zpow_step (x : ℂ) (hx : x ≠ 0) (f : ℤ → ℂ) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ (n - k) * (f (k + 1) - x * f k)) =
      f (n + 1) - x ^ (n + 1) * f 0 := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * f k
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      x ^ (n - k) * (f (k + 1) - x * f k) = g (k + 1) - g k := by
    intro k _
    dsimp only [g]
    rw [show n - (k + 1) + 1 = n - k by ring, zpow_add_one₀ hx (n - k)]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub 0 n g]
  dsimp only [g]
  rw [show n - (n + 1) + 1 = 0 by ring]
  simp

/-! ### Decimated Fibonacci–Lucas evaluations and sums -/

/-- For every odd integer `m` and every integer `k`, evaluating the two-sided Lucas polynomial
`lucasPolyZ ℂ k` at `(Int.lucas m : ℂ)` yields `(Int.lucas (m * k) : ℂ)`. -/
theorem eval_intLucas_lucasPolyZ_of_odd {m : ℤ} (hm : Odd m) (k : ℤ) :
    (lucasPolyZ ℂ k).eval (Int.lucas m : ℂ) = (Int.lucas (m * k) : ℂ) := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [eval_lucasPolyZ_eq_lucasVZ, cast_intLucas_eq_lucasVZ m,
    cast_intLucas_eq_lucasVZ (m * k), ← LinearRecurrence.lucasVZ_mul_eq hneg1 m k,
    neg_one_zpow_of_odd hm]

/-- For every odd integer `m` and every integer `k`, evaluating the two-sided Fibonacci polynomial
`fibonacciPolyZ ℂ k` at `(Int.lucas m : ℂ)` yields `(Int.fib (m * k) : ℂ) / (Int.fib m : ℂ)`. -/
theorem eval_intLucas_fibonacciPolyZ_of_odd {m : ℤ} (hm : Odd m) (k : ℤ) :
    (fibonacciPolyZ ℂ k).eval (Int.lucas m : ℂ) = (Int.fib (m * k) : ℂ) / (Int.fib m : ℂ) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hm
    omega
  have hFm : (Int.fib m : ℂ) ≠ 0 := intFib_ne_zero_of_ne_zero hm0
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) hneg1 m k
  rw [neg_one_zpow_of_odd hm, ← cast_intFib_eq_lucasUZ m,
    ← cast_intLucas_eq_lucasVZ m,
    ← cast_intFib_eq_lucasUZ (m * k), ← eval_fibonacciPolyZ_eq_lucasUZ] at hmul
  rw [eq_div_iff hFm, mul_comm, hmul]

/-- For every even integer `m` and every integer `k`, evaluating the two-sided Lucas polynomial
`lucasPolyZ ℂ k` at `Complex.I * (Int.lucas m : ℂ)` yields
`Complex.I ^ k * (Int.lucas (m * k) : ℂ)`. -/
theorem eval_I_mul_intLucas_lucasPolyZ_of_even {m : ℤ} (hm : Even m) (k : ℤ) :
    (lucasPolyZ ℂ k).eval (Complex.I * (Int.lucas m : ℂ)) =
      Complex.I ^ k * (Int.lucas (m * k) : ℂ) := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hmul := LinearRecurrence.lucasVZ_mul_eq (p := (1 : ℂ)) hneg1 m k
  rw [neg_one_zpow_of_even hm, ← cast_intLucas_eq_lucasVZ m,
    ← cast_intLucas_eq_lucasVZ (m * k)] at hmul
  rw [eval_lucasPolyZ_eq_lucasVZ, LinearRecurrence.lucasVZ_twist_sq_eq_neg_one Complex.I_sq k,
    hmul]

/-- For every nonzero even integer `m` and every integer `k`, evaluating the two-sided Fibonacci
polynomial `fibonacciPolyZ ℂ k` at `Complex.I * (Int.lucas m : ℂ)` yields
`Complex.I ^ (k - 1) * ((Int.fib (m * k) : ℂ) / (Int.fib m : ℂ))`. -/
theorem eval_I_mul_intLucas_fibonacciPolyZ_of_even {m : ℤ} (hm : Even m) (hm0 : m ≠ 0) (k : ℤ) :
    (fibonacciPolyZ ℂ k).eval (Complex.I * (Int.lucas m : ℂ)) =
      Complex.I ^ (k - 1) * ((Int.fib (m * k) : ℂ) / (Int.fib m : ℂ)) := by
  have hFm : (Int.fib m : ℂ) ≠ 0 := intFib_ne_zero_of_ne_zero hm0
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) hneg1 m k
  rw [neg_one_zpow_of_even hm, ← cast_intFib_eq_lucasUZ m,
    ← cast_intLucas_eq_lucasVZ m,
    ← cast_intFib_eq_lucasUZ (m * k)] at hmul
  have hdiv : LinearRecurrence.lucasUZ (Int.lucas m : ℂ) 1 k =
      (Int.fib (m * k) : ℂ) / (Int.fib m : ℂ) := by
    rw [eq_div_iff hFm, mul_comm, hmul]
  rw [eval_fibonacciPolyZ_eq_lucasUZ, LinearRecurrence.lucasUZ_twist_sq_eq_neg_one Complex.I_sq k,
    hdiv]

private lemma decimated_fib_lucas_step (x : ℂ) (m k : ℤ) :
    x ^ k *
        ((Int.fib m : ℂ) * (Int.lucas (m * k) : ℂ) +
          (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * (k + 1)) : ℂ)) =
      (Int.lucas m : ℂ) * (x ^ k * (x * (Int.fib (m * (k + 1)) : ℂ) - (Int.fib (m * k) : ℂ))) := by
  have h := intFib_mul_intLucas_add m (m * k)
  rw [show m + m * k = m * (k + 1) by ring] at h
  linear_combination x ^ k * h

private lemma decimated_five_fib_lucas_step (x : ℂ) (m k : ℤ) :
    x ^ k *
        (5 * (Int.fib m : ℂ) * (Int.fib (m * k) : ℂ) +
          (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * (k + 1)) : ℂ)) =
      (Int.lucas m : ℂ) *
        (x ^ k * (x * (Int.lucas (m * (k + 1)) : ℂ) - (Int.lucas (m * k) : ℂ))) := by
  have h := five_mul_intFib_mul_intFib_add m (m * k)
  rw [show m + m * k = m * (k + 1) by ring] at h
  linear_combination x ^ k * h

/-- **Decimated Fibonacci–Lucas summation identity (`Finset.Icc 0 n` form).** For all `x : ℂ`,
`m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (F_m * L_{m * k} + (x * L_m - 2) * F_{m * (k + 1)}) =
  x ^ (n + 1) * L_m * F_{m * (n + 1)}`. -/
theorem sum_Icc_decimated_fib_lucas (x : ℂ) (m : ℤ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k *
          ((Int.fib m : ℂ) * (Int.lucas (m * k) : ℂ) +
            (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * (k + 1)) : ℂ)) =
      x ^ (n + 1) * (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  simp_rw [decimated_fib_lucas_step, ← Finset.mul_sum]
  rw [sum_Icc_zpow_step x (fun k ↦ (Int.fib (m * k) : ℂ)) hn, mul_zero, Int.fib_zero,
    Int.cast_zero, sub_zero]
  ring

/-- **Decimated Fibonacci–Lucas summation identity (two-sided `Int.orientedSum` form).** For all
`x : ℂ` with `x ≠ 0` and all `m, n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ x ^ k * (F_m * L_{m * k} + (x * L_m - 2) * F_{m * (k + 1)})) =
  x ^ (n + 1) * L_m * F_{m * (n + 1)}`. -/
theorem orientedSum_decimated_fib_lucas (x : ℂ) (hx : x ≠ 0) (m n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k *
            ((Int.fib m : ℂ) * (Int.lucas (m * k) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * (k + 1)) : ℂ))) =
      x ^ (n + 1) * (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  simp_rw [decimated_fib_lucas_step, ← Int.mul_orientedSum]
  rw [orientedSum_zpow_step x hx (fun k ↦ (Int.fib (m * k) : ℂ)) n, mul_zero, Int.fib_zero,
    Int.cast_zero, sub_zero]
  ring

/-- **Companion decimated Lucas summation identity (`Finset.Icc 0 n` form).** For all `x : ℂ`,
`m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (5 * F_m * F_{m * k} + (x * L_m - 2) * L_{m * (k + 1)}) =
  L_m * (x ^ (n + 1) * L_{m * (n + 1)} - 2)`. -/
theorem sum_Icc_decimated_five_fib_lucas (x : ℂ) (m : ℤ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k *
          (5 * (Int.fib m : ℂ) * (Int.fib (m * k) : ℂ) +
            (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * (k + 1)) : ℂ)) =
      (Int.lucas m : ℂ) * (x ^ (n + 1) * (Int.lucas (m * (n + 1)) : ℂ) - 2) := by
  simp_rw [decimated_five_fib_lucas_step, ← Finset.mul_sum]
  rw [sum_Icc_zpow_step x (fun k ↦ (Int.lucas (m * k) : ℂ)) hn, mul_zero, Int.lucas_zero,
    Int.cast_ofNat]

/-- **Companion decimated Lucas summation identity (two-sided `Int.orientedSum` form).** For all
`x : ℂ` with `x ≠ 0` and all `m, n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ x ^ k * (5 * F_m * F_{m * k} + (x * L_m - 2) * L_{m * (k + 1)})) =
  L_m * (x ^ (n + 1) * L_{m * (n + 1)} - 2)`. -/
theorem orientedSum_decimated_five_fib_lucas (x : ℂ) (hx : x ≠ 0) (m n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k *
            (5 * (Int.fib m : ℂ) * (Int.fib (m * k) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * (k + 1)) : ℂ))) =
      (Int.lucas m : ℂ) * (x ^ (n + 1) * (Int.lucas (m * (n + 1)) : ℂ) - 2) := by
  simp_rw [decimated_five_fib_lucas_step, ← Int.mul_orientedSum]
  rw [orientedSum_zpow_step x hx (fun k ↦ (Int.lucas (m * k) : ℂ)) n, mul_zero, Int.lucas_zero,
    Int.cast_ofNat]

/-! ### Alternating Fibonacci and Lucas polynomial summation identities -/

/-- **Alternating Fibonacci–Lucas polynomial summation identity (`Finset.Icc 0 n` form).** For all
`x, y : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (L_{k + 1}(y) + (x * y - 2) * F_k(y)) =
  y * F_{n + 1}(y)`. -/
theorem sum_Icc_alt_fibPoly (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          ((lucasPolyZ ℂ (k + 1)).eval y + (x * y - 2) * (fibonacciPolyZ ℂ k).eval y) =
      y * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  have hz : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := sum_Icc_alt_lucas_first x y (-1) 1 hz (c := 0) (n := n) (by omega)
  simp only [one_zpow, mul_one, one_mul, LinearRecurrence.lucasUZ_zero, mul_zero, add_zero,
    ← eval_lucasPolyZ_eq_lucasVZ, ← eval_fibonacciPolyZ_eq_lucasUZ] at h
  rw [show x * y + 2 * (-1 : ℂ) = x * y - 2 by ring] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((lucasPolyZ ℂ (k + 1)).eval y + (x * y - 2) * (fibonacciPolyZ ℂ k).eval y) =
        (-1 : ℂ) ^ n *
          ∑ k ∈ Finset.Icc 0 n,
            (-1 : ℂ) ^ k * x ^ (n - k) *
              ((lucasPolyZ ℂ (k + 1)).eval y + (x * y - 2) * (fibonacciPolyZ ℂ k).eval y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs, h]
  linear_combination y * (fibonacciPolyZ ℂ (n + 1)).eval y * neg_one_zpow_mul_self n

/-- **Alternating Fibonacci–Lucas polynomial summation identity (two-sided `Int.orientedSum`
form).** For all `x, y : ℂ` with `x ≠ 0` and all `n : ℤ`,
`Int.orientedSum 0 n
  (fun k ↦ (-1) ^ (n - k) * x ^ (n - k) * (L_{k + 1}(y) + (x * y - 2) * F_k(y))) =
  y * F_{n + 1}(y)`. -/
theorem orientedSum_alt_fibPoly (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((lucasPolyZ ℂ (k + 1)).eval y + (x * y - 2) * (fibonacciPolyZ ℂ k).eval y)) =
      y * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  have hz : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := orientedSum_alt_lucas_first x y (-1) 1 hz hx one_ne_zero 0 n
  simp only [one_zpow, mul_one, one_mul, LinearRecurrence.lucasUZ_zero, mul_zero, add_zero,
    ← eval_lucasPolyZ_eq_lucasVZ, ← eval_fibonacciPolyZ_eq_lucasUZ] at h
  rw [show x * y + 2 * (-1 : ℂ) = x * y - 2 by ring] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              ((lucasPolyZ ℂ (k + 1)).eval y + (x * y - 2) * (fibonacciPolyZ ℂ k).eval y)) =
        (-1 : ℂ) ^ n *
          Int.orientedSum 0 n
            (fun k ↦
              (-1 : ℂ) ^ k * x ^ (n - k) *
                ((lucasPolyZ ℂ (k + 1)).eval y +
                  (x * y - 2) * (fibonacciPolyZ ℂ k).eval y)) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs, h]
  linear_combination y * (fibonacciPolyZ ℂ (n + 1)).eval y * neg_one_zpow_mul_self n

/-- **Alternating companion Lucas polynomial summation identity (`Finset.Icc 0 n` form).** For all
`x, y : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * ((y ^ 2 + 4) * F_{k + 1}(y) +
  (x * y - 2) * L_k(y)) = y * L_{n + 1}(y) + 2 * (-1) ^ n * y * x ^ (n + 1)`. -/
theorem sum_Icc_alt_lucasPoly (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
            (x * y - 2) * (lucasPolyZ ℂ k).eval y) =
      y * (lucasPolyZ ℂ (n + 1)).eval y + 2 * (-1 : ℂ) ^ n * y * x ^ (n + 1) := by
  have hz : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := sum_Icc_alt_lucas_second_of_nonneg x y (-1) 1 hz (c := 0) (n := n)
    le_rfl (by omega)
  simp only [one_zpow, mul_one, one_mul, zpow_zero, sub_zero, LinearRecurrence.lucasVZ_zero,
    ← eval_lucasPolyZ_eq_lucasVZ, ← eval_fibonacciPolyZ_eq_lucasUZ] at h
  rw [show y ^ 2 - 4 * (-1 : ℂ) = y ^ 2 + 4 by ring,
    show x * y + 2 * (-1 : ℂ) = x * y - 2 by ring] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
              (x * y - 2) * (lucasPolyZ ℂ k).eval y) =
        (-1 : ℂ) ^ n *
          ∑ k ∈ Finset.Icc 0 n,
            (-1 : ℂ) ^ k * x ^ (n - k) *
              ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
                (x * y - 2) * (lucasPolyZ ℂ k).eval y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs, h]
  linear_combination y * (lucasPolyZ ℂ (n + 1)).eval y * neg_one_zpow_mul_self n

/-- **Alternating companion Lucas polynomial summation identity (two-sided `Int.orientedSum`
form).** For all `x, y : ℂ` with `x ≠ 0` and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ (-1) ^ (n - k) * x ^ (n - k) * ((y ^ 2 + 4) * F_{k + 1}(y) +
  (x * y - 2) * L_k(y))) = y * L_{n + 1}(y) + 2 * (-1) ^ n * y * x ^ (n + 1)`. -/
theorem orientedSum_alt_lucasPoly (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
              (x * y - 2) * (lucasPolyZ ℂ k).eval y)) =
      y * (lucasPolyZ ℂ (n + 1)).eval y + 2 * (-1 : ℂ) ^ n * y * x ^ (n + 1) := by
  have hz : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := orientedSum_alt_lucas_second x y (-1) 1 hz hx one_ne_zero 0 n
  simp only [one_zpow, mul_one, one_mul, zpow_zero, sub_zero, LinearRecurrence.lucasVZ_zero,
    ← eval_lucasPolyZ_eq_lucasVZ, ← eval_fibonacciPolyZ_eq_lucasUZ] at h
  rw [show y ^ 2 - 4 * (-1 : ℂ) = y ^ 2 + 4 by ring,
    show x * y + 2 * (-1 : ℂ) = x * y - 2 by ring] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
                (x * y - 2) * (lucasPolyZ ℂ k).eval y)) =
        (-1 : ℂ) ^ n *
          Int.orientedSum 0 n
            (fun k ↦
              (-1 : ℂ) ^ k * x ^ (n - k) *
                ((y ^ 2 + 4) * (fibonacciPolyZ ℂ (k + 1)).eval y +
                  (x * y - 2) * (lucasPolyZ ℂ k).eval y)) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs, h]
  linear_combination y * (lucasPolyZ ℂ (n + 1)).eval y * neg_one_zpow_mul_self n

/-! ### Alternating Fibonacci–Lucas and Pell–Pell–Lucas specializations -/

/-- Alternating Fibonacci–Lucas summation identity (`Finset.Icc 0 n` form): for all `x : ℂ` and
`-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (L_{k + 1} + (x - 2) * F_k) = F_{n + 1}`.
-/
theorem sum_Icc_alt_lucas_add_fib (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ)) =
      (Int.fib (n + 1) : ℂ) := by
  have h := sum_Icc_alt_fibPoly x 1 hn
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, mul_one, one_mul] at h
  exact h

/-- Two-sided `Int.orientedSum` form of the alternating Fibonacci–Lucas summation identity for
`x ≠ 0` and all `n : ℤ`. -/
theorem orientedSum_alt_lucas_add_fib (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ))) =
      (Int.fib (n + 1) : ℂ) := by
  have h := orientedSum_alt_fibPoly x 1 hx n
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, mul_one, one_mul] at h
  exact h

/-- Alternating companion Fibonacci–Lucas summation identity (`Finset.Icc 0 n` form): for all
`x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (5 * F_{k + 1} + (x - 2) * L_k) =
  L_{n + 1} + 2 * (-1) ^ n * x ^ (n + 1)`. -/
theorem sum_Icc_alt_five_fib_add_lucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          (5 * (Int.fib (k + 1) : ℂ) + (x - 2) * (Int.lucas k : ℂ)) =
      (Int.lucas (n + 1) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1) := by
  have h := sum_Icc_alt_lucasPoly x 1 hn
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, mul_one, one_mul] at h
  rw [show (1 : ℂ) ^ 2 + 4 = 5 by norm_num] at h
  exact h

/-- Two-sided `Int.orientedSum` form of the alternating companion Fibonacci–Lucas summation
identity for `x ≠ 0` and all `n : ℤ`. -/
theorem orientedSum_alt_five_fib_add_lucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (5 * (Int.fib (k + 1) : ℂ) + (x - 2) * (Int.lucas k : ℂ))) =
      (Int.lucas (n + 1) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1) := by
  have h := orientedSum_alt_lucasPoly x 1 hx n
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, mul_one, one_mul] at h
  rw [show (1 : ℂ) ^ 2 + 4 = 5 by norm_num] at h
  exact h

/-- Alternating Pell–Pell–Lucas summation identity (`Finset.Icc 0 n` form): for all `x : ℂ` and
`-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (Q_{k + 1} + 2 * (x - 1) * P_k) =
  2 * P_{n + 1}`. -/
theorem sum_Icc_alt_pellLucas_add_pell (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          ((Int.pellLucas (k + 1) : ℂ) + 2 * (x - 1) * (Int.pell k : ℂ)) =
      2 * (Int.pell (n + 1) : ℂ) := by
  have h := sum_Icc_alt_fibPoly x 2 hn
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  rw [show x * (2 : ℂ) - 2 = 2 * (x - 1) by ring] at h
  exact h

/-- Two-sided `Int.orientedSum` form of the alternating Pell–Pell–Lucas summation identity for
`x ≠ 0` and all `n : ℤ`. -/
theorem orientedSum_alt_pellLucas_add_pell (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((Int.pellLucas (k + 1) : ℂ) + 2 * (x - 1) * (Int.pell k : ℂ))) =
      2 * (Int.pell (n + 1) : ℂ) := by
  have h := orientedSum_alt_fibPoly x 2 hx n
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  rw [show x * (2 : ℂ) - 2 = 2 * (x - 1) by ring] at h
  exact h

/-- Alternating companion Pell–Pell–Lucas summation identity (`Finset.Icc 0 n` form): for all
`x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (4 * P_{k + 1} + (x - 1) * Q_k) =
  Q_{n + 1} + 2 * (-1) ^ n * x ^ (n + 1)`. -/
theorem sum_Icc_alt_four_pell_add_pellLucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          (4 * (Int.pell (k + 1) : ℂ) + (x - 1) * (Int.pellLucas k : ℂ)) =
      (Int.pellLucas (n + 1) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1) := by
  have h := sum_Icc_alt_lucasPoly x 2 hn
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (((2 : ℂ) ^ 2 + 4) * (Int.pell (k + 1) : ℂ) +
              (x * 2 - 2) * (Int.pellLucas k : ℂ)) =
        2 * ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (4 * (Int.pell (k + 1) : ℂ) + (x - 1) * (Int.pellLucas k : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlhs] at h
  linear_combination h / 2

/-- Two-sided `Int.orientedSum` form of the alternating companion Pell–Pell–Lucas summation
identity for `x ≠ 0` and all `n : ℤ`. -/
theorem orientedSum_alt_four_pell_add_pellLucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (4 * (Int.pell (k + 1) : ℂ) + (x - 1) * (Int.pellLucas k : ℂ))) =
      (Int.pellLucas (n + 1) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1) := by
  have h := orientedSum_alt_lucasPoly x 2 hx n
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              (((2 : ℂ) ^ 2 + 4) * (Int.pell (k + 1) : ℂ) +
                (x * 2 - 2) * (Int.pellLucas k : ℂ))) =
        2 * Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              (4 * (Int.pell (k + 1) : ℂ) + (x - 1) * (Int.pellLucas k : ℂ))) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    ring
  rw [hlhs] at h
  linear_combination h / 2

/-! ### Parity-split decimated Fibonacci and Lucas summation identities -/

private lemma alt_decimated_fib_step_of_odd (x : ℂ) {m : ℤ} (hm : Odd m) (n k : ℤ) :
    (-1 : ℂ) ^ k * x ^ (n - k) *
        ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
          (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) =
      (Int.lucas m : ℂ) *
        ((-1 : ℂ) ^ k * x ^ (n - k) *
          ((Int.fib (m * (k + 1)) : ℂ) + x * (Int.fib (m * k) : ℂ))) := by
  rw [intFib_mul_intLucas_succ_eq m k, neg_one_zpow_of_odd hm]
  ring

private lemma decimated_fib_step_of_even (x : ℂ) {m : ℤ} (hm : Even m) (n k : ℤ) :
    x ^ (n - k) *
        ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) -
          (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) =
      (Int.lucas m : ℂ) *
        (x ^ (n - k) * ((Int.fib (m * (k + 1)) : ℂ) - x * (Int.fib (m * k) : ℂ))) := by
  rw [intFib_mul_intLucas_succ_eq m k, neg_one_zpow_of_even hm]
  ring

private lemma alt_decimated_lucas_step_of_odd (x : ℂ) {m : ℤ} (hm : Odd m) (n k : ℤ) :
    (-1 : ℂ) ^ k * x ^ (n - k) *
        (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
          (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) =
      (Int.lucas m : ℂ) *
        ((-1 : ℂ) ^ k * x ^ (n - k) *
          ((Int.lucas (m * (k + 1)) : ℂ) + x * (Int.lucas (m * k) : ℂ))) := by
  rw [five_mul_intFib_mul_intFib_succ_eq m k, neg_one_zpow_of_odd hm]
  ring

private lemma decimated_lucas_step_of_even (x : ℂ) {m : ℤ} (hm : Even m) (n k : ℤ) :
    x ^ (n - k) *
        (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) -
          (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) =
      (Int.lucas m : ℂ) *
        (x ^ (n - k) * ((Int.lucas (m * (k + 1)) : ℂ) - x * (Int.lucas (m * k) : ℂ))) := by
  rw [five_mul_intFib_mul_intFib_succ_eq m k, neg_one_zpow_of_even hm]
  ring

/-- **Odd-step alternating decimated Fibonacci–Lucas sum (`Finset.Icc 0 n` form).** For all
`x : ℂ`, odd `m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) *
  (F_m * L_{m * (k + 1)} + (x * L_m - 2) * F_{m * k}) = L_m * F_{m * (n + 1)}`. -/
theorem sum_Icc_alt_decimated_fib_of_odd (x : ℂ) {m : ℤ} (hm : Odd m) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
            (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) =
      (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) =
        (-1 : ℂ) ^ n *
          ∑ k ∈ Finset.Icc 0 n,
            (-1 : ℂ) ^ k * x ^ (n - k) *
              ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
                (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs]
  simp_rw [alt_decimated_fib_step_of_odd x hm n, ← Finset.mul_sum]
  rw [sum_Icc_alt_rev_zpow_step x (fun k ↦ (Int.fib (m * k) : ℂ)) hn, mul_zero, Int.fib_zero,
    Int.cast_zero, mul_zero, add_zero]
  linear_combination (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) * neg_one_zpow_mul_self n

/-- **Odd-step alternating decimated Fibonacci–Lucas sum (two-sided `Int.orientedSum` form).** For
all `x : ℂ` with `x ≠ 0`, odd `m : ℤ`, and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ (-1) ^ (n - k) * x ^ (n - k) *
  (F_m * L_{m * (k + 1)} + (x * L_m - 2) * F_{m * k})) = L_m * F_{m * (n + 1)}`. -/
theorem orientedSum_alt_decimated_fib_of_odd (x : ℂ) (hx : x ≠ 0) {m : ℤ} (hm : Odd m) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ))) =
      (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
                (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ))) =
        (-1 : ℂ) ^ n *
          Int.orientedSum 0 n
            (fun k ↦
              (-1 : ℂ) ^ k * x ^ (n - k) *
                ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) +
                  (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ))) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs]
  simp_rw [alt_decimated_fib_step_of_odd x hm n, ← Int.mul_orientedSum]
  rw [orientedSum_alt_rev_zpow_step x hx (fun k ↦ (Int.fib (m * k) : ℂ)) n, mul_zero, Int.fib_zero,
    Int.cast_zero, mul_zero, add_zero]
  linear_combination (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) * neg_one_zpow_mul_self n

/-- **Even-step non-alternating decimated Fibonacci–Lucas sum (`Finset.Icc 0 n` form).** For all
`x : ℂ`, even `m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ (n - k) * (F_m * L_{m * (k + 1)} - (x * L_m - 2) * F_{m * k}) =
  L_m * F_{m * (n + 1)}`. -/
theorem sum_Icc_decimated_fib_of_even (x : ℂ) {m : ℤ} (hm : Even m) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ (n - k) *
          ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) -
            (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ)) =
      (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  simp_rw [decimated_fib_step_of_even x hm n, ← Finset.mul_sum]
  rw [sum_Icc_rev_zpow_step x (fun k ↦ (Int.fib (m * k) : ℂ)) hn, mul_zero, Int.fib_zero,
    Int.cast_zero, mul_zero, sub_zero]

/-- **Even-step non-alternating decimated Fibonacci–Lucas sum (two-sided `Int.orientedSum` form).**
For all `x : ℂ` with `x ≠ 0`, even `m : ℤ`, and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ x ^ (n - k) * (F_m * L_{m * (k + 1)} - (x * L_m - 2) * F_{m * k})) =
  L_m * F_{m * (n + 1)}`. -/
theorem orientedSum_decimated_fib_of_even (x : ℂ) (hx : x ≠ 0) {m : ℤ} (hm : Even m) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ (n - k) *
            ((Int.fib m : ℂ) * (Int.lucas (m * (k + 1)) : ℂ) -
              (x * (Int.lucas m : ℂ) - 2) * (Int.fib (m * k) : ℂ))) =
      (Int.lucas m : ℂ) * (Int.fib (m * (n + 1)) : ℂ) := by
  simp_rw [decimated_fib_step_of_even x hm n, ← Int.mul_orientedSum]
  rw [orientedSum_rev_zpow_step x hx (fun k ↦ (Int.fib (m * k) : ℂ)) n, mul_zero, Int.fib_zero,
    Int.cast_zero, mul_zero, sub_zero]

/-- **Odd-step alternating decimated companion Lucas sum (`Finset.Icc 0 n` form).** For all `x : ℂ`,
odd `m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ (n - k) * x ^ (n - k) * (5 * F_m * F_{m * (k + 1)} +
  (x * L_m - 2) * L_{m * k}) = L_m * (L_{m * (n + 1)} + 2 * (-1) ^ n * x ^ (n + 1))`. -/
theorem sum_Icc_alt_decimated_lucas_of_odd (x : ℂ) {m : ℤ} (hm : Odd m) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
          (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
            (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) =
      (Int.lucas m : ℂ) * ((Int.lucas (m * (n + 1)) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1)) := by
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) =
        (-1 : ℂ) ^ n *
          ∑ k ∈ Finset.Icc 0 n,
            (-1 : ℂ) ^ k * x ^ (n - k) *
              (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
                (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs]
  simp_rw [alt_decimated_lucas_step_of_odd x hm n, ← Finset.mul_sum]
  rw [sum_Icc_alt_rev_zpow_step x (fun k ↦ (Int.lucas (m * k) : ℂ)) hn, mul_zero, Int.lucas_zero,
    Int.cast_ofNat]
  linear_combination
    (Int.lucas m : ℂ) * (Int.lucas (m * (n + 1)) : ℂ) * neg_one_zpow_mul_self n

/-- **Odd-step alternating decimated companion Lucas sum (two-sided `Int.orientedSum` form).** For
all `x : ℂ` with `x ≠ 0`, odd `m : ℤ`, and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ (-1) ^ (n - k) * x ^ (n - k) *
  (5 * F_m * F_{m * (k + 1)} + (x * L_m - 2) * L_{m * k})) =
  L_m * (L_{m * (n + 1)} + 2 * (-1) ^ n * x ^ (n + 1))`. -/
theorem orientedSum_alt_decimated_lucas_of_odd (x : ℂ) (hx : x ≠ 0) {m : ℤ} (hm : Odd m) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
            (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
              (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ))) =
      (Int.lucas m : ℂ) * ((Int.lucas (m * (n + 1)) : ℂ) + 2 * (-1 : ℂ) ^ n * x ^ (n + 1)) := by
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦
            (-1 : ℂ) ^ (n - k) * x ^ (n - k) *
              (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
                (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ))) =
        (-1 : ℂ) ^ n *
          Int.orientedSum 0 n
            (fun k ↦
              (-1 : ℂ) ^ k * x ^ (n - k) *
                (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) +
                  (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ))) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_one_zpow_sub n k]
    ring
  rw [hlhs]
  simp_rw [alt_decimated_lucas_step_of_odd x hm n, ← Int.mul_orientedSum]
  rw [orientedSum_alt_rev_zpow_step x hx (fun k ↦ (Int.lucas (m * k) : ℂ)) n, mul_zero,
    Int.lucas_zero, Int.cast_ofNat]
  linear_combination
    (Int.lucas m : ℂ) * (Int.lucas (m * (n + 1)) : ℂ) * neg_one_zpow_mul_self n

/-- **Even-step non-alternating decimated companion Lucas sum (`Finset.Icc 0 n` form).** For all
`x : ℂ`, even `m : ℤ`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ (n - k) * (5 * F_m * F_{m * (k + 1)} - (x * L_m - 2) * L_{m * k}) =
  L_m * (L_{m * (n + 1)} - 2 * x ^ (n + 1))`. -/
theorem sum_Icc_decimated_lucas_of_even (x : ℂ) {m : ℤ} (hm : Even m) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ (n - k) *
          (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) -
            (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ)) =
      (Int.lucas m : ℂ) * ((Int.lucas (m * (n + 1)) : ℂ) - 2 * x ^ (n + 1)) := by
  simp_rw [decimated_lucas_step_of_even x hm n, ← Finset.mul_sum]
  rw [sum_Icc_rev_zpow_step x (fun k ↦ (Int.lucas (m * k) : ℂ)) hn, mul_zero, Int.lucas_zero,
    Int.cast_ofNat, mul_comm (x ^ (n + 1)) 2]

/-- **Even-step non-alternating decimated companion Lucas sum (two-sided `Int.orientedSum` form).**
For all `x : ℂ` with `x ≠ 0`, even `m : ℤ`, and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ x ^ (n - k) *
  (5 * F_m * F_{m * (k + 1)} - (x * L_m - 2) * L_{m * k})) =
  L_m * (L_{m * (n + 1)} - 2 * x ^ (n + 1))`. -/
theorem orientedSum_decimated_lucas_of_even (x : ℂ) (hx : x ≠ 0) {m : ℤ} (hm : Even m) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ (n - k) *
            (5 * (Int.fib m : ℂ) * (Int.fib (m * (k + 1)) : ℂ) -
              (x * (Int.lucas m : ℂ) - 2) * (Int.lucas (m * k) : ℂ))) =
      (Int.lucas m : ℂ) * ((Int.lucas (m * (n + 1)) : ℂ) - 2 * x ^ (n + 1)) := by
  simp_rw [decimated_lucas_step_of_even x hm n, ← Int.mul_orientedSum]
  rw [orientedSum_rev_zpow_step x hx (fun k ↦ (Int.lucas (m * k) : ℂ)) n, mul_zero, Int.lucas_zero,
    Int.cast_ofNat, mul_comm (x ^ (n + 1)) 2]

/-! ### Non-degenerate complex intended-domain witnesses -/

private lemma two_add_I_ne_zero : (2 : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private lemma int_lucas_eq_fib_add (k : ℤ) :
    Int.lucas k = Int.fib (k - 1) + Int.fib (k + 1) := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (Polynomial.lucasPolyZ_eq_add (R := ℤ) k)
  simpa only [Polynomial.eval_add, Polynomial.eval_one_lucasPolyZ,
    Polynomial.eval_one_fibonacciPolyZ, Int.cast_id] using h

/-- Non-degenerate complex witness for `orientedSum_alt_decimated_fib_of_odd` at `x = 2 + I`,
negative odd step `m = -3`, and `n = 2`, evaluating explicitly to `-136` in `ℂ`. -/
theorem orientedSum_alt_decimated_fib_of_odd_witness :
    Int.orientedSum 0 2
        (fun k ↦
          (-1 : ℂ) ^ (2 - k) * (2 + Complex.I) ^ (2 - k) *
            ((Int.fib (-3) : ℂ) * (Int.lucas ((-3) * (k + 1)) : ℂ) +
              ((2 + Complex.I) * (Int.lucas (-3) : ℂ) - 2) * (Int.fib ((-3) * k) : ℂ))) =
      -136 := by
  have hm : Odd (-3 : ℤ) := ⟨-2, by ring⟩
  rw [orientedSum_alt_decimated_fib_of_odd (2 + Complex.I) two_add_I_ne_zero hm 2]
  have hL : Int.lucas (-3) = -4 := by
    rw [int_lucas_eq_fib_add, show (-3 : ℤ) - 1 = -((4 : ℕ) : ℤ) by norm_num,
      show (-3 : ℤ) + 1 = -((2 : ℕ) : ℤ) by norm_num, Int.fib_neg_natCast, Int.fib_neg_natCast]
    decide
  have hF : Int.fib ((-3 : ℤ) * (2 + 1)) = 34 := by
    rw [show (-3 : ℤ) * (2 + 1) = -((9 : ℕ) : ℤ) by norm_num, Int.fib_neg_natCast]
    decide
  rw [hL, hF]
  norm_num

/-- Non-degenerate reversed-orientation complex witness for `orientedSum_alt_decimated_fib_of_odd`
at `x = 2 + I`, `m = -3`, and `n = -2` (`n < -1`), evaluating explicitly to `-8` in `ℂ`. -/
theorem orientedSum_alt_decimated_fib_of_odd_reversed_witness :
    Int.orientedSum 0 (-2)
        (fun k ↦
          (-1 : ℂ) ^ (-2 - k) * (2 + Complex.I) ^ (-2 - k) *
            ((Int.fib (-3) : ℂ) * (Int.lucas ((-3) * (k + 1)) : ℂ) +
              ((2 + Complex.I) * (Int.lucas (-3) : ℂ) - 2) * (Int.fib ((-3) * k) : ℂ))) =
      -8 := by
  have hm : Odd (-3 : ℤ) := ⟨-2, by ring⟩
  rw [orientedSum_alt_decimated_fib_of_odd (2 + Complex.I) two_add_I_ne_zero hm (-2)]
  have hL : Int.lucas (-3) = -4 := by
    rw [int_lucas_eq_fib_add, show (-3 : ℤ) - 1 = -((4 : ℕ) : ℤ) by norm_num,
      show (-3 : ℤ) + 1 = -((2 : ℕ) : ℤ) by norm_num, Int.fib_neg_natCast, Int.fib_neg_natCast]
    decide
  have hF : Int.fib ((-3 : ℤ) * (-2 + 1)) = 2 := by
    rw [show (-3 : ℤ) * (-2 + 1) = ((3 : ℕ) : ℤ) by norm_num, Int.fib_natCast]
    decide
  rw [hL, hF]
  norm_num

/-- Non-degenerate complex witness for `sum_Icc_decimated_lucas_of_even` at `x = 2 + I`, negative
even step `m = -2`, and `n = 1`, evaluating explicitly to `3 - 24 * I` in `ℂ`. -/
theorem sum_Icc_decimated_lucas_of_even_witness :
    ∑ k ∈ Finset.Icc (0 : ℤ) 1,
        (2 + Complex.I) ^ (1 - k) *
          (5 * (Int.fib (-2) : ℂ) * (Int.fib ((-2) * (k + 1)) : ℂ) -
            ((2 + Complex.I) * (Int.lucas (-2) : ℂ) - 2) * (Int.lucas ((-2) * k) : ℂ)) =
      3 - 24 * Complex.I := by
  have hm : Even (-2 : ℤ) := ⟨-1, by ring⟩
  rw [sum_Icc_decimated_lucas_of_even (2 + Complex.I) hm (n := 1) (by omega)]
  have hL2 : Int.lucas (-2) = 3 := by
    rw [int_lucas_eq_fib_add, show (-2 : ℤ) - 1 = -((3 : ℕ) : ℤ) by norm_num,
      show (-2 : ℤ) + 1 = -((1 : ℕ) : ℤ) by norm_num, Int.fib_neg_natCast, Int.fib_neg_natCast]
    decide
  have hL4 : Int.lucas ((-2 : ℤ) * (1 + 1)) = 7 := by
    rw [int_lucas_eq_fib_add, show (-2 : ℤ) * (1 + 1) - 1 = -((5 : ℕ) : ℤ) by norm_num,
      show (-2 : ℤ) * (1 + 1) + 1 = -((3 : ℕ) : ℤ) by norm_num, Int.fib_neg_natCast,
      Int.fib_neg_natCast]
    decide
  rw [hL2, hL4]
  apply Complex.ext <;> norm_num [zpow_ofNat, pow_two]

end Papers.arxiv_2212_06761

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and Taras Goy,
"Some notes on a Fibonacci–Lucas identity", arXiv:2212.06761 (v2),
https://arxiv.org/abs/2212.06761. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.NumberTheory.Real.GoldenRatio

import Papers.arxiv_2212_06761.LucasGeneralizations

/-!
# Fibonacci and Lucas Polynomial Specializations (`arXiv:2212.06761v2`, Section 3, Part I)

This module formalizes the Fibonacci and Lucas polynomial specializations in the first part of
Section 3 (*Discussion*, lines 274–394) of Kunle Adegoke, Robert Frontczak, and Taras Goy,
*"Some notes on a Fibonacci–Lucas identity"* (`arXiv:2212.06761v2`), under standard Lean axioms.

The two-sided Fibonacci and Lucas polynomials are modeled via `Polynomial.fibonacciPolyZ` and
`Polynomial.lucasPolyZ`, and their special numerical evaluations via `Int.fib`, `Int.lucas`,
`Int.pell`, and `Int.pellLucas`. Every summation identity is proved both over standard closed
intervals `Finset.Icc 0 n` (`-1 ≤ n`) and over arbitrary two-sided integer endpoints via
`Int.orientedSum 0 n`.

## Main declarations

* `Papers.arxiv_2212_06761.eval_fibonacciPolyZ_eq_lucasUZ`,
  `Papers.arxiv_2212_06761.eval_lucasPolyZ_eq_lucasVZ`:
  two-sided evaluation bridges identifying `F_n(y)` and `L_n(y)` with
  `LinearRecurrence.lucasUZ y (-1) n` and `LinearRecurrence.lucasVZ y (-1) n` over any field.
* `Papers.arxiv_2212_06761.sum_Icc_fibPoly_edgar`,
  `Papers.arxiv_2212_06761.orientedSum_fibPoly_edgar`,
  `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_edgar`,
  `Papers.arxiv_2212_06761.orientedSum_lucasPoly_edgar`: coupled
  polynomial extensions of Edgar's Fibonacci–Lucas identity.
* `Papers.arxiv_2212_06761.sum_Icc_fibPoly_disconnected`,
  `Papers.arxiv_2212_06761.orientedSum_fibPoly_disconnected`,
  `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected`,
  `Papers.arxiv_2212_06761.orientedSum_lucasPoly_disconnected`,
  `Papers.arxiv_2212_06761.lucasPoly_disconnected_printed_counterexample`,
  `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected_ne_printed`: disconnected Fibonacci and
  Lucas polynomial sums together with the constant-term discrepancy analysis for the Lucas sum.
* `Papers.arxiv_2212_06761.sum_Icc_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.sum_Icc_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.orientedSum_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.sum_Icc_four_pell_add_pellLucas`,
  `Papers.arxiv_2212_06761.orientedSum_four_pell_add_pellLucas`:
  numerical specializations at `y = 1` and `y = 2` for Fibonacci, Lucas, Pell, and Pell–Lucas
  numbers.
* `Papers.arxiv_2212_06761.eval_four_fibonacciPolyZ`,
  `Papers.arxiv_2212_06761.eval_four_lucasPolyZ`,
  `Papers.arxiv_2212_06761.sum_Icc_lucas_three_mul_add_fib`,
  `Papers.arxiv_2212_06761.orientedSum_lucas_three_mul_add_fib`,
  `Papers.arxiv_2212_06761.sum_Icc_five_fib_three_mul_add_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_five_fib_three_mul_add_lucas`: evaluations at `y = 4` and
  triple-index Fibonacci–Lucas sums.
* `Papers.arxiv_2212_06761.sum_Icc_two_pow_mul_lucasPoly`,
  `Papers.arxiv_2212_06761.orientedSum_two_pow_mul_lucasPoly`,
  `Papers.arxiv_2212_06761.sum_Icc_two_pow_mul_fibPoly`,
  `Papers.arxiv_2212_06761.orientedSum_two_pow_mul_fibPoly`:
  cleared-denominator polynomial-weight sums of `2 ^ k * x ^ (n - k) * L_k(x)` and
  `2 ^ k * x ^ (n - k) * F_k(x)`.
* `Papers.arxiv_2212_06761.eval_I_mul_sq_add_two_lucasPolyZ`,
  `Papers.arxiv_2212_06761.eval_I_mul_sq_add_two_fibonacciPolyZ`,
  `Papers.arxiv_2212_06761.sum_Icc_even_fibPoly`,
  `Papers.arxiv_2212_06761.orientedSum_even_fibPoly`,
  `Papers.arxiv_2212_06761.sum_Icc_even_lucasPoly`,
  `Papers.arxiv_2212_06761.orientedSum_even_lucasPoly`: imaginary quadratic-argument evaluations
  and even-indexed Fibonacci and Lucas polynomial sums.
* `Papers.arxiv_2212_06761.sum_Icc_even_lucas_add_fib`,
  `Papers.arxiv_2212_06761.orientedSum_even_lucas_add_fib`,
  `Papers.arxiv_2212_06761.sum_Icc_even_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_even_five_fib_add_lucas`,
  `Papers.arxiv_2212_06761.sum_Icc_even_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.orientedSum_even_pellLucas_add_pell`,
  `Papers.arxiv_2212_06761.sum_Icc_even_eight_pell_add_pellLucas`,
  `Papers.arxiv_2212_06761.orientedSum_even_eight_pell_add_pellLucas`: even-indexed Fibonacci,
  Lucas, Pell, and Pell–Lucas sums.
* `Papers.arxiv_2212_06761.eval_sqrt_five_even_fibonacciPolyZ`,
  `Papers.arxiv_2212_06761.eval_sqrt_five_even_lucasPolyZ`,
  `Papers.arxiv_2212_06761.sum_Icc_three_lucas_four_mul_add_fib`,
  `Papers.arxiv_2212_06761.orientedSum_three_lucas_four_mul_add_fib`,
  `Papers.arxiv_2212_06761.sum_Icc_fifteen_fib_four_mul_add_lucas`,
  `Papers.arxiv_2212_06761.orientedSum_fifteen_fib_four_mul_add_lucas`: evaluations at `√5` and
  quadruple-index Fibonacci–Lucas sums.
* `Papers.arxiv_2212_06761.sum_Icc_sq_add_two_div_two_lucasPoly`,
  `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_lucasPoly`,
  `Papers.arxiv_2212_06761.sum_Icc_sq_add_two_div_two_fibPoly`,
  `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_fibPoly`: even-indexed rational-weight
  sums with base `(x ^ 2 + 2) / 2`.
* `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_witness`,
  `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_lucasPoly_reversed_witness`:
  non-degenerate complex intended-domain witnesses at `x = 1 + I` (`n = 1` and `n = -2`).

## Source correspondence

* `main.tex`, Section 3 (*Discussion*, lines 274–394):
  * Special polynomial evaluations `F_n(x) = u_n(x, -1)`, `L_n(x) = v_n(x, -1)`, `F_n(1) = F_n`,
    `L_n(1) = L_n`, `F_n(2) = P_n`, `L_n(2) = Q_n`, lines 284–285
    (`Papers.arxiv_2212_06761.eval_fibonacciPolyZ_eq_lucasUZ`,
    `Papers.arxiv_2212_06761.eval_lucasPolyZ_eq_lucasVZ`, together
    with `Polynomial.eval_one_fibonacciPolyZ`, `Polynomial.eval_one_lucasPolyZ`,
    `Polynomial.eval_two_fibonacciPolyZ`, and `Polynomial.eval_two_lucasPolyZ`)
  * , lines 287–297
    (`Papers.arxiv_2212_06761.sum_Icc_fibPoly_edgar`,
    `Papers.arxiv_2212_06761.orientedSum_fibPoly_edgar`,
    `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_edgar`,
    `Papers.arxiv_2212_06761.orientedSum_lucasPoly_edgar`)
  * Disconnected Fibonacci and Lucas polynomial sums, lines 300–308
    (`Papers.arxiv_2212_06761.sum_Icc_fibPoly_disconnected`,
    `Papers.arxiv_2212_06761.orientedSum_fibPoly_disconnected`,
    `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected`,
    `Papers.arxiv_2212_06761.orientedSum_lucasPoly_disconnected`,
    `Papers.arxiv_2212_06761.lucasPoly_disconnected_printed_counterexample`,
    `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected_ne_printed`)
  * Specializations at `y = 1` and `y = 2` (, , and companion
    Lucas / Pell–Lucas sums), lines 309–321 (`Papers.arxiv_2212_06761.edgar_sum_Icc` and
    `Papers.arxiv_2212_06761.edgar_orientedSum` for , together with
    `Papers.arxiv_2212_06761.sum_Icc_five_fib_add_lucas`,
    `Papers.arxiv_2212_06761.orientedSum_five_fib_add_lucas`,
    `Papers.arxiv_2212_06761.sum_Icc_pellLucas_add_pell`,
    `Papers.arxiv_2212_06761.orientedSum_pellLucas_add_pell`,
    `Papers.arxiv_2212_06761.sum_Icc_four_pell_add_pellLucas`,
    `Papers.arxiv_2212_06761.orientedSum_four_pell_add_pellLucas`)
  *  (specialization at `y = 4`), lines 323–332
    (`Papers.arxiv_2212_06761.eval_four_fibonacciPolyZ`,
    `Papers.arxiv_2212_06761.eval_four_lucasPolyZ`,
    `Papers.arxiv_2212_06761.sum_Icc_lucas_three_mul_add_fib`,
    `Papers.arxiv_2212_06761.orientedSum_lucas_three_mul_add_fib`,
    `Papers.arxiv_2212_06761.sum_Icc_five_fib_three_mul_add_lucas`,
    `Papers.arxiv_2212_06761.orientedSum_five_fib_three_mul_add_lucas`)
  * Cleared-denominator specializations at `x ↦ 2 / y`, lines 333–342
    (`Papers.arxiv_2212_06761.sum_Icc_two_pow_mul_lucasPoly`,
    `Papers.arxiv_2212_06761.orientedSum_two_pow_mul_lucasPoly`,
    `Papers.arxiv_2212_06761.sum_Icc_two_pow_mul_fibPoly`,
    `Papers.arxiv_2212_06761.orientedSum_two_pow_mul_fibPoly`)
  *  (, , and imaginary evaluations),
    lines 345–357 (`Papers.arxiv_2212_06761.eval_I_mul_sq_add_two_lucasPolyZ`,
    `Papers.arxiv_2212_06761.eval_I_mul_sq_add_two_fibonacciPolyZ`,
    `Papers.arxiv_2212_06761.sum_Icc_even_fibPoly`,
    `Papers.arxiv_2212_06761.orientedSum_even_fibPoly`,
    `Papers.arxiv_2212_06761.sum_Icc_even_lucasPoly`,
    `Papers.arxiv_2212_06761.orientedSum_even_lucasPoly`)
  * Even-indexed specializations at `y = 1` and `y = 2` (, ,
    and Pell / Pell–Lucas companions), lines 358–370
    (`Papers.arxiv_2212_06761.sum_Icc_even_lucas_add_fib`,
    `Papers.arxiv_2212_06761.orientedSum_even_lucas_add_fib`,
    `Papers.arxiv_2212_06761.sum_Icc_even_five_fib_add_lucas`,
    `Papers.arxiv_2212_06761.orientedSum_even_five_fib_add_lucas`,
    `Papers.arxiv_2212_06761.sum_Icc_even_pellLucas_add_pell`,
    `Papers.arxiv_2212_06761.orientedSum_even_pellLucas_add_pell`,
    `Papers.arxiv_2212_06761.sum_Icc_even_eight_pell_add_pellLucas`,
    `Papers.arxiv_2212_06761.orientedSum_even_eight_pell_add_pellLucas`)
  * Even-indexed specializations at `y = √5`, lines 371–381
    (`Papers.arxiv_2212_06761.eval_sqrt_five_even_fibonacciPolyZ`,
    `Papers.arxiv_2212_06761.eval_sqrt_five_even_lucasPolyZ`,
    `Papers.arxiv_2212_06761.sum_Icc_three_lucas_four_mul_add_fib`,
    `Papers.arxiv_2212_06761.orientedSum_three_lucas_four_mul_add_fib`,
    `Papers.arxiv_2212_06761.sum_Icc_fifteen_fib_four_mul_add_lucas`,
    `Papers.arxiv_2212_06761.orientedSum_fifteen_fib_four_mul_add_lucas`)
  *  (even-indexed rational-weight sums), lines 382–393
    (`Papers.arxiv_2212_06761.sum_Icc_sq_add_two_div_two_lucasPoly`,
    `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_lucasPoly`,
    `Papers.arxiv_2212_06761.sum_Icc_sq_add_two_div_two_fibPoly`,
    `Papers.arxiv_2212_06761.orientedSum_sq_add_two_div_two_fibPoly`)

## Formalization notes

* **Section 3, second unnumbered disconnected display (`main.tex`, line 307,
  `arXiv:2212.06761v2`)**:
  The preprint displays $\sum_{k=0}^n x^k (x L_{k+1}(y) - L_k(y)) = x^{n+1} L_{n+1}(y) - x y$.
  Telescoping from $k = 0$ subtracts $x^0 L_0(y) = 2$ rather than $x^1 L_1(y) = x y$, so the
  right-hand side is $x^{n+1} L_{n+1}(y) - 2$
  (`Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected`,
  `Papers.arxiv_2212_06761.orientedSum_lucasPoly_disconnected`), which differs from the printed
  expression whenever $x y \neq 2$
  (`Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected_ne_printed`; concrete witness at
  $x = 3, y = 2, n = 1$ in
  `Papers.arxiv_2212_06761.lucasPoly_disconnected_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2212_06761

open Polynomial

private lemma zpow_nonneg_succ (x : ℂ) {k : ℤ} (hk : 0 ≤ k) :
    x ^ (k + 1) = x ^ k * x := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  norm_cast

private lemma sum_Icc_zero_zpow_mul_step (x : ℂ) (g : ℤ → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * (x * g (k + 1) - g k) = x ^ (n + 1) * g (n + 1) - g 0 := by
  let F : ℤ → ℂ := fun k ↦ x ^ k * g k
  have hcongr : ∀ k ∈ Finset.Icc 0 n, x ^ k * (x * g (k + 1) - g k) = F (k + 1) - F k := by
    intro k hk
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [F]
    rw [zpow_nonneg_succ x hk0]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub (by omega : (0 : ℤ) - 1 ≤ n) F]
  simp [F]

private lemma orientedSum_zero_zpow_mul_step (x : ℂ) (hx : x ≠ 0) (g : ℤ → ℂ) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ k * (x * g (k + 1) - g k)) =
      x ^ (n + 1) * g (n + 1) - g 0 := by
  let F : ℤ → ℂ := fun k ↦ x ^ k * g k
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      x ^ k * (x * g (k + 1) - g k) = F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    rw [zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub 0 n F]
  simp [F]

private lemma sum_Icc_zero_zpow_rev_mul_step (a : ℂ) (g : ℤ → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, a ^ (n - k) * (g (k + 1) - a * g k) =
      g (n + 1) - a ^ (n + 1) * g 0 := by
  let F : ℤ → ℂ := fun k ↦ a ^ (n + 1 - k) * g k
  have hcongr : ∀ k ∈ Finset.Icc 0 n, a ^ (n - k) * (g (k + 1) - a * g k) = F (k + 1) - F k := by
    intro k hk
    have hnk : 0 ≤ n - k := by
      have hk_le := (Finset.mem_Icc.mp hk).2
      omega
    dsimp only [F]
    rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = n - k + 1 by omega,
      zpow_nonneg_succ a hnk]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub (by omega : (0 : ℤ) - 1 ≤ n) F]
  dsimp only [F]
  rw [sub_self, zpow_zero, one_mul, sub_zero]

private lemma orientedSum_zero_zpow_rev_mul_step (a : ℂ) (ha : a ≠ 0) (g : ℤ → ℂ) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ a ^ (n - k) * (g (k + 1) - a * g k)) =
      g (n + 1) - a ^ (n + 1) * g 0 := by
  let F : ℤ → ℂ := fun k ↦ a ^ (n + 1 - k) * g k
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      a ^ (n - k) * (g (k + 1) - a * g k) = F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = n - k + 1 by omega,
      zpow_add_one₀ ha (n - k)]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub 0 n F]
  dsimp only [F]
  rw [sub_self, zpow_zero, one_mul, sub_zero]

private lemma sq_add_four_ne_zero {x : ℂ} (hx2i : x ≠ 2 * Complex.I)
    (hxm2i : x ≠ -(2 * Complex.I)) : x ^ 2 + 4 ≠ 0 := by
  have hfac : x ^ 2 + 4 = (x - 2 * Complex.I) * (x - -(2 * Complex.I)) := by
    calc
      x ^ 2 + 4 = x ^ 2 - 4 * (-1) := by ring
      _ = x ^ 2 - 4 * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = (x - 2 * Complex.I) * (x - -(2 * Complex.I)) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr hx2i) (sub_ne_zero.mpr hxm2i)

private lemma sq_add_two_ne_zero {x : ℂ} (hxs2i : x ≠ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    (hxms2i : x ≠ -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) : x ^ 2 + 2 ≠ 0 := by
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hfac : x ^ 2 + 2 =
      (x - ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
        (x - -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) := by
    calc
      x ^ 2 + 2 = x ^ 2 - (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (-1) := by rw [hs2]; ring
      _ = x ^ 2 - (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = (x - ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
            (x - -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr hxs2i) (sub_ne_zero.mpr hxms2i)

/-! ### Two-sided polynomial-to-Lucas bridges -/

section FieldBridge

variable {K : Type*} [Field K]

/-- Over any field `K`, evaluating the two-sided Fibonacci polynomial `fibonacciPolyZ K n` at
`y : K` coincides with `LinearRecurrence.lucasUZ y (-1) n` for every `n : ℤ`. -/
theorem eval_fibonacciPolyZ_eq_lucasUZ (y : K) (n : ℤ) :
    (fibonacciPolyZ K n).eval y = LinearRecurrence.lucasUZ y (-1) n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, fibonacciPolyZ_natCast, LinearRecurrence.lucasUZ_natCast,
      eval_fibonacciPoly_eq_lucasU]
  · rw [Int.negSucc_eq, ← Nat.cast_add_one, fibonacciPolyZ_neg_natCast,
      LinearRecurrence.lucasUZ_neg_natCast, eval_mul, eval_pow, eval_neg, eval_one,
      eval_fibonacciPoly_eq_lucasU, pow_succ (-1 : K) (m + 1), mul_neg, mul_one]
    have hpow : (-1 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : K) ^ (m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination -LinearRecurrence.lucasU y (-1) (m + 1) * hsq

/-- Over any field `K`, evaluating the two-sided Lucas polynomial `lucasPolyZ K n` at `y : K`
coincides with `LinearRecurrence.lucasVZ y (-1) n` for every `n : ℤ`. -/
theorem eval_lucasPolyZ_eq_lucasVZ (y : K) (n : ℤ) :
    (lucasPolyZ K n).eval y = LinearRecurrence.lucasVZ y (-1) n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, lucasPolyZ_natCast, LinearRecurrence.lucasVZ_natCast,
      eval_lucasPoly_eq_lucasV]
  · rw [Int.negSucc_eq, ← Nat.cast_add_one, lucasPolyZ_neg_natCast,
      LinearRecurrence.lucasVZ_neg_natCast, eval_mul, eval_pow, eval_neg, eval_one,
      eval_lucasPoly_eq_lucasV]
    have hpow : (-1 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : K) ^ (m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination LinearRecurrence.lucasV y (-1) (m + 1) * hsq

end FieldBridge

/-! ### Coupled Fibonacci–Lucas polynomial extensions of Edgar's identity -/

/-- Closed-interval Fibonacci–Lucas polynomial summation identity: for all `x, y : ℂ` and
`-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (L_k(y) + (x * y - 2) * F_{k + 1}(y))` equals
`x ^ (n + 1) * y * F_{n + 1}(y)`. -/
theorem sum_Icc_fibPoly_edgar (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((lucasPolyZ ℂ k).eval y + (x * y - 2) * (fibonacciPolyZ ℂ (k + 1)).eval y) =
      x ^ (n + 1) * y * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  simp_rw [eval_lucasPolyZ_eq_lucasVZ, eval_fibonacciPolyZ_eq_lucasUZ]
  exact sum_Icc_zero_lucas_first x y (-1) (by norm_num) hn

/-- Two-sided `Int.orientedSum` Fibonacci–Lucas polynomial summation identity: for all `x, y : ℂ`
with `x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (L_k(y) + (x * y - 2) * F_{k + 1}(y))`
from `0` to `n` equals `x ^ (n + 1) * y * F_{n + 1}(y)`. -/
theorem orientedSum_fibPoly_edgar (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k * ((lucasPolyZ ℂ k).eval y + (x * y - 2) * (fibonacciPolyZ ℂ (k + 1)).eval y)) =
      x ^ (n + 1) * y * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  simp_rw [eval_lucasPolyZ_eq_lucasVZ, eval_fibonacciPolyZ_eq_lucasUZ]
  exact orientedSum_zero_lucas_first x y (-1) (by norm_num) hx n

/-- Closed-interval companion Lucas–Fibonacci polynomial summation identity: for all `x, y : ℂ`
and `-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * ((y ^ 2 + 4) * F_k(y) + (x * y - 2) * L_{k + 1}(y))`
equals `y * (x ^ (n + 1) * L_{n + 1}(y) - 2)`. -/
theorem sum_Icc_lucasPoly_edgar (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((y ^ 2 + 4) * (fibonacciPolyZ ℂ k).eval y +
          (x * y - 2) * (lucasPolyZ ℂ (k + 1)).eval y) =
      y * (x ^ (n + 1) * (lucasPolyZ ℂ (n + 1)).eval y - 2) := by
  have h := sum_Icc_zero_lucas_second x y (-1) (by norm_num) hn
  have hdisc : y ^ 2 + 4 = y ^ 2 - 4 * (-1 : ℂ) := by ring
  simp_rw [eval_fibonacciPolyZ_eq_lucasUZ, eval_lucasPolyZ_eq_lucasVZ, hdisc]
  linear_combination h

/-- Two-sided `Int.orientedSum` companion Lucas–Fibonacci polynomial summation identity: for all
`x, y : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * ((y ^ 2 + 4) * F_k(y) + (x * y - 2) * L_{k + 1}(y))` from `0` to `n` equals
`y * (x ^ (n + 1) * L_{n + 1}(y) - 2)`. -/
theorem orientedSum_lucasPoly_edgar (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k * ((y ^ 2 + 4) * (fibonacciPolyZ ℂ k).eval y +
            (x * y - 2) * (lucasPolyZ ℂ (k + 1)).eval y)) =
      y * (x ^ (n + 1) * (lucasPolyZ ℂ (n + 1)).eval y - 2) := by
  have h := orientedSum_zero_lucas_second x y (-1) (by norm_num) hx n
  have hdisc : y ^ 2 + 4 = y ^ 2 - 4 * (-1 : ℂ) := by ring
  simp_rw [eval_fibonacciPolyZ_eq_lucasUZ, eval_lucasPolyZ_eq_lucasVZ, hdisc]
  linear_combination h

/-! ### Disconnected Fibonacci and Lucas polynomial sums and constant-term discrepancy -/

/-- Closed-interval disconnected Fibonacci polynomial sum: for all `x, y : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (x * F_{k + 1}(y) - F_k(y)) = x ^ (n + 1) * F_{n + 1}(y)`. -/
theorem sum_Icc_fibPoly_disconnected (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (x * (fibonacciPolyZ ℂ (k + 1)).eval y - (fibonacciPolyZ ℂ k).eval y) =
      x ^ (n + 1) * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  rw [sum_Icc_zero_zpow_mul_step x (fun k ↦ (fibonacciPolyZ ℂ k).eval y) hn]
  simp

/-- Two-sided `Int.orientedSum` disconnected Fibonacci polynomial sum: for all `x, y : ℂ` with
`x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (x * F_{k + 1}(y) - F_k(y))` from `0` to `n`
equals `x ^ (n + 1) * F_{n + 1}(y)`. -/
theorem orientedSum_fibPoly_disconnected (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (x * (fibonacciPolyZ ℂ (k + 1)).eval y - (fibonacciPolyZ ℂ k).eval y)) =
      x ^ (n + 1) * (fibonacciPolyZ ℂ (n + 1)).eval y := by
  rw [orientedSum_zero_zpow_mul_step x hx (fun k ↦ (fibonacciPolyZ ℂ k).eval y) n]
  simp

/-- Closed-interval disconnected Lucas polynomial sum: for all `x, y : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (x * L_{k + 1}(y) - L_k(y)) = x ^ (n + 1) * L_{n + 1}(y) - 2`. -/
theorem sum_Icc_lucasPoly_disconnected (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (x * (lucasPolyZ ℂ (k + 1)).eval y - (lucasPolyZ ℂ k).eval y) =
      x ^ (n + 1) * (lucasPolyZ ℂ (n + 1)).eval y - 2 := by
  rw [sum_Icc_zero_zpow_mul_step x (fun k ↦ (lucasPolyZ ℂ k).eval y) hn]
  simp

/-- Two-sided `Int.orientedSum` disconnected Lucas polynomial sum: for all `x, y : ℂ` with `x ≠ 0`
and all `n : ℤ`, the oriented sum of `x ^ k * (x * L_{k + 1}(y) - L_k(y))` from `0` to `n` equals
`x ^ (n + 1) * L_{n + 1}(y) - 2`. -/
theorem orientedSum_lucasPoly_disconnected (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (x * (lucasPolyZ ℂ (k + 1)).eval y - (lucasPolyZ ℂ k).eval y)) =
      x ^ (n + 1) * (lucasPolyZ ℂ (n + 1)).eval y - 2 := by
  rw [orientedSum_zero_zpow_mul_step x hx (fun k ↦ (lucasPolyZ ℂ k).eval y) n]
  simp

/-- For all `x, y : ℂ` and `-1 ≤ n` satisfying `x * y ≠ 2`, the disconnected Lucas polynomial sum
`∑ k ∈ Finset.Icc 0 n, x ^ k * (x * L_{k + 1}(y) - L_k(y))` differs from
`x ^ (n + 1) * L_{n + 1}(y) - x * y`. -/
theorem sum_Icc_lucasPoly_disconnected_ne_printed (x y : ℂ) {n : ℤ} (hn : -1 ≤ n)
    (hxy : x * y ≠ 2) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (x * (lucasPolyZ ℂ (k + 1)).eval y - (lucasPolyZ ℂ k).eval y) ≠
      x ^ (n + 1) * (lucasPolyZ ℂ (n + 1)).eval y - x * y := by
  rw [sum_Icc_lucasPoly_disconnected x y hn]
  intro hEq
  exact hxy (by linear_combination hEq)

/-- Concrete numerical witness at `x = 3`, `y = 2`, `n = 1` showing that
`∑ k ∈ Finset.Icc 0 1, 3 ^ k * (3 * L_{k + 1}(2) - L_k(2))` (`= 52`) does not equal
`3 ^ 2 * L_2(2) - 3 * 2` (`= 48`). -/
theorem lucasPoly_disconnected_printed_counterexample :
    ∑ k ∈ Finset.Icc (0 : ℤ) 1,
        (3 : ℂ) ^ k * ((3 : ℂ) * (lucasPolyZ ℂ (k + 1)).eval 2 - (lucasPolyZ ℂ k).eval 2) ≠
      (3 : ℂ) ^ ((1 : ℤ) + 1) * (lucasPolyZ ℂ ((1 : ℤ) + 1)).eval 2 - 3 * 2 :=
  sum_Icc_lucasPoly_disconnected_ne_printed 3 2 (by omega) (by norm_num)

/-! ### Fibonacci, Lucas, Pell, and Pell–Lucas specializations (`y = 1` and `y = 2`) -/

/-- Closed-interval companion Lucas–Fibonacci identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (5 * F_k + (x - 2) * L_{k + 1}) = x ^ (n + 1) * L_{n + 1} - 2`. -/
theorem sum_Icc_five_fib_add_lucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * (5 * (Int.fib k : ℂ) + (x - 2) * (Int.lucas (k + 1) : ℂ)) =
      x ^ (n + 1) * (Int.lucas (n + 1) : ℂ) - 2 := by
  have h := sum_Icc_lucasPoly_edgar x 1 hn
  have h5 : (1 : ℂ) ^ 2 + 4 = 5 := by norm_num
  simpa only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, h5, mul_one, one_mul] using h

/-- Two-sided `Int.orientedSum` companion Lucas–Fibonacci identity: for all `x : ℂ` with `x ≠ 0`
and all `n : ℤ`, the oriented sum of `x ^ k * (5 * F_k + (x - 2) * L_{k + 1})` from `0` to `n`
equals `x ^ (n + 1) * L_{n + 1} - 2`. -/
theorem orientedSum_five_fib_add_lucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (5 * (Int.fib k : ℂ) + (x - 2) * (Int.lucas (k + 1) : ℂ))) =
      x ^ (n + 1) * (Int.lucas (n + 1) : ℂ) - 2 := by
  have h := orientedSum_lucasPoly_edgar x 1 hx n
  have h5 : (1 : ℂ) ^ 2 + 4 = 5 := by norm_num
  simpa only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ, h5, mul_one, one_mul] using h

/-- Closed-interval Pell and Pell–Lucas summation identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (Q_k + 2 * (x - 1) * P_{k + 1}) = 2 * x ^ (n + 1) * P_{n + 1}`. -/
theorem sum_Icc_pellLucas_add_pell (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((Int.pellLucas k : ℂ) + 2 * (x - 1) * (Int.pell (k + 1) : ℂ)) =
      2 * x ^ (n + 1) * (Int.pell (n + 1) : ℂ) := by
  have h := sum_Icc_fibPoly_edgar x 2 hn
  simp only [eval_two_lucasPolyZ, eval_two_fibonacciPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.pellLucas k : ℂ) + (x * 2 - 2) * (Int.pell (k + 1) : ℂ)) =
        ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.pellLucas k : ℂ) + 2 * (x - 1) * (Int.pell (k + 1) : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Two-sided `Int.orientedSum` Pell and Pell–Lucas summation identity: for all `x : ℂ` with
`x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (Q_k + 2 * (x - 1) * P_{k + 1})` from `0` to
`n` equals `2 * x ^ (n + 1) * P_{n + 1}`. -/
theorem orientedSum_pellLucas_add_pell (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * ((Int.pellLucas k : ℂ) + 2 * (x - 1) * (Int.pell (k + 1) : ℂ))) =
      2 * x ^ (n + 1) * (Int.pell (n + 1) : ℂ) := by
  have h := orientedSum_fibPoly_edgar x 2 hx n
  simp only [eval_two_lucasPolyZ, eval_two_fibonacciPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((Int.pellLucas k : ℂ) + (x * 2 - 2) * (Int.pell (k + 1) : ℂ))) =
        Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((Int.pellLucas k : ℂ) + 2 * (x - 1) * (Int.pell (k + 1) : ℂ))) :=
    Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Closed-interval companion Pell–Lucas summation identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (4 * P_k + (x - 1) * Q_{k + 1}) = x ^ (n + 1) * Q_{n + 1} - 2`. -/
theorem sum_Icc_four_pell_add_pellLucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (4 * (Int.pell k : ℂ) + (x - 1) * (Int.pellLucas (k + 1) : ℂ)) =
      x ^ (n + 1) * (Int.pellLucas (n + 1) : ℂ) - 2 := by
  have h := sum_Icc_lucasPoly_edgar x 2 hn
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (((2 : ℂ) ^ 2 + 4) * (Int.pell k : ℂ) +
            (x * 2 - 2) * (Int.pellLucas (k + 1) : ℂ)) =
        2 * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (4 * (Int.pell k : ℂ) + (x - 1) * (Int.pellLucas (k + 1) : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-- Two-sided `Int.orientedSum` companion Pell–Lucas summation identity: for all `x : ℂ` with
`x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (4 * P_k + (x - 1) * Q_{k + 1})` from `0` to
`n` equals `x ^ (n + 1) * Q_{n + 1} - 2`. -/
theorem orientedSum_four_pell_add_pellLucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (4 * (Int.pell k : ℂ) + (x - 1) * (Int.pellLucas (k + 1) : ℂ))) =
      x ^ (n + 1) * (Int.pellLucas (n + 1) : ℂ) - 2 := by
  have h := orientedSum_lucasPoly_edgar x 2 hx n
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (((2 : ℂ) ^ 2 + 4) * (Int.pell k : ℂ) +
            (x * 2 - 2) * (Int.pellLucas (k + 1) : ℂ))) =
        2 * Int.orientedSum 0 n
          (fun k ↦ x ^ k * (4 * (Int.pell k : ℂ) + (x - 1) * (Int.pellLucas (k + 1) : ℂ))) := by
    rw [Int.mul_orientedSum]
    exact Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-! ### Specializations at `y = 4` and triple-index Fibonacci–Lucas sums -/

/-- Evaluating the two-sided Fibonacci polynomial `fibonacciPolyZ ℂ n` at `4` yields
`(Int.fib (3 * n) : ℂ) / 2` for every `n : ℤ`. -/
theorem eval_four_fibonacciPolyZ (n : ℤ) :
    (fibonacciPolyZ ℂ n).eval 4 = (Int.fib (3 * n) : ℂ) / 2 := by
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ)) (by norm_num) 3 n
  have hV3 : LinearRecurrence.lucasVZ (1 : ℂ) (-1) 3 = 4 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_three]
    norm_num
  have hU3 : LinearRecurrence.lucasUZ (1 : ℂ) (-1) 3 = 2 := by
    rw [← eval_fibonacciPolyZ_eq_lucasUZ, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      fibonacciPolyZ_natCast, fibonacciPoly_three]
    norm_num
  have hq3 : (-1 : ℂ) ^ (3 : ℤ) = -1 := by norm_num
  rw [hV3, hU3, hq3, ← eval_fibonacciPolyZ_eq_lucasUZ,
    ← cast_intFib_eq_lucasUZ] at hmul
  linear_combination hmul / 2

/-- Evaluating the two-sided Lucas polynomial `lucasPolyZ ℂ n` at `4` yields
`(Int.lucas (3 * n) : ℂ)` for every `n : ℤ`. -/
theorem eval_four_lucasPolyZ (n : ℤ) :
    (lucasPolyZ ℂ n).eval 4 = (Int.lucas (3 * n) : ℂ) := by
  have hmul := LinearRecurrence.lucasVZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ)) (by norm_num) 3 n
  have hV3 : LinearRecurrence.lucasVZ (1 : ℂ) (-1) 3 = 4 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_three]
    norm_num
  have hq3 : (-1 : ℂ) ^ (3 : ℤ) = -1 := by norm_num
  rw [hV3, hq3, ← eval_lucasPolyZ_eq_lucasVZ, ← cast_intLucas_eq_lucasVZ] at hmul
  exact hmul

/-- Closed-interval triple-index Fibonacci–Lucas summation identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (L_{3k} + (2 * x - 1) * F_{3k + 3}) =
2 * x ^ (n + 1) * F_{3n + 3}`. -/
theorem sum_Icc_lucas_three_mul_add_fib (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((Int.lucas (3 * k) : ℂ) + (2 * x - 1) * (Int.fib (3 * k + 3) : ℂ)) =
      2 * x ^ (n + 1) * (Int.fib (3 * n + 3) : ℂ) := by
  have h := sum_Icc_fibPoly_edgar x 4 hn
  simp only [eval_four_lucasPolyZ, eval_four_fibonacciPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.lucas (3 * k) : ℂ) + (x * 4 - 2) * ((Int.fib (3 * (k + 1)) : ℂ) / 2)) =
        ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.lucas (3 * k) : ℂ) + (2 * x - 1) * (Int.fib (3 * k + 3) : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 3 * (k + 1) = 3 * k + 3 by ring]
    ring
  rw [hlhs, show 3 * (n + 1) = 3 * n + 3 by ring] at h
  linear_combination h

/-- Two-sided `Int.orientedSum` triple-index Fibonacci–Lucas summation identity: for all `x : ℂ`
with `x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (L_{3k} + (2 * x - 1) * F_{3k + 3})`
from `0` to `n` equals `2 * x ^ (n + 1) * F_{3n + 3}`. -/
theorem orientedSum_lucas_three_mul_add_fib (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * ((Int.lucas (3 * k) : ℂ) + (2 * x - 1) * (Int.fib (3 * k + 3) : ℂ))) =
      2 * x ^ (n + 1) * (Int.fib (3 * n + 3) : ℂ) := by
  have h := orientedSum_fibPoly_edgar x 4 hx n
  simp only [eval_four_lucasPolyZ, eval_four_fibonacciPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k *
            ((Int.lucas (3 * k) : ℂ) + (x * 4 - 2) * ((Int.fib (3 * (k + 1)) : ℂ) / 2))) =
        Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((Int.lucas (3 * k) : ℂ) + (2 * x - 1) * (Int.fib (3 * k + 3) : ℂ))) :=
    Int.orientedSum_congr fun k _ ↦ by
      rw [show 3 * (k + 1) = 3 * k + 3 by ring]
      ring
  rw [hlhs, show 3 * (n + 1) = 3 * n + 3 by ring] at h
  linear_combination h

/-- Closed-interval companion triple-index Lucas–Fibonacci summation identity: for all `x : ℂ` and
`-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (5 * F_{3k} + (2 * x - 1) * L_{3k + 3}) =
2 * x ^ (n + 1) * L_{3n + 3} - 4`. -/
theorem sum_Icc_five_fib_three_mul_add_lucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (5 * (Int.fib (3 * k) : ℂ) + (2 * x - 1) * (Int.lucas (3 * k + 3) : ℂ)) =
      2 * x ^ (n + 1) * (Int.lucas (3 * n + 3) : ℂ) - 4 := by
  have h := sum_Icc_lucasPoly_edgar x 4 hn
  simp only [eval_four_fibonacciPolyZ, eval_four_lucasPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (((4 : ℂ) ^ 2 + 4) * ((Int.fib (3 * k) : ℂ) / 2) +
            (x * 4 - 2) * (Int.lucas (3 * (k + 1)) : ℂ)) =
        2 * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (5 * (Int.fib (3 * k) : ℂ) + (2 * x - 1) * (Int.lucas (3 * k + 3) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 3 * (k + 1) = 3 * k + 3 by ring]
    ring
  rw [hlhs, show 3 * (n + 1) = 3 * n + 3 by ring] at h
  linear_combination h / 2

/-- Two-sided `Int.orientedSum` companion triple-index Lucas–Fibonacci summation identity: for all
`x : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * (5 * F_{3k} + (2 * x - 1) * L_{3k + 3})` from `0` to `n` equals
`2 * x ^ (n + 1) * L_{3n + 3} - 4`. -/
theorem orientedSum_five_fib_three_mul_add_lucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (5 * (Int.fib (3 * k) : ℂ) + (2 * x - 1) * (Int.lucas (3 * k + 3) : ℂ))) =
      2 * x ^ (n + 1) * (Int.lucas (3 * n + 3) : ℂ) - 4 := by
  have h := orientedSum_lucasPoly_edgar x 4 hx n
  simp only [eval_four_fibonacciPolyZ, eval_four_lucasPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (((4 : ℂ) ^ 2 + 4) * ((Int.fib (3 * k) : ℂ) / 2) +
            (x * 4 - 2) * (Int.lucas (3 * (k + 1)) : ℂ))) =
        2 * Int.orientedSum 0 n
          (fun k ↦
            x ^ k * (5 * (Int.fib (3 * k) : ℂ) + (2 * x - 1) * (Int.lucas (3 * k + 3) : ℂ))) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [show 3 * (k + 1) = 3 * k + 3 by ring]
    ring
  rw [hlhs, show 3 * (n + 1) = 3 * n + 3 by ring] at h
  linear_combination h / 2

/-! ### Cleared-denominator polynomial sums (`2 ^ k * x ^ (n - k) * L_k(x)` and `F_k(x)`) -/

private lemma eval_lucasPolyZ_eq_two_mul_fib_succ_sub (x : ℂ) (k : ℤ) :
    (lucasPolyZ ℂ k).eval x =
      2 * (fibonacciPolyZ ℂ (k + 1)).eval x - x * (fibonacciPolyZ ℂ k).eval x := by
  have h1 := congrArg (eval x) (lucasPolyZ_eq_add ℂ k)
  have h2 := congrArg (eval x) (fibonacciPolyZ_add_one ℂ k)
  simp only [eval_add, eval_mul, eval_X] at h1 h2
  linear_combination h1 - h2

private lemma sq_add_four_mul_eval_fibPolyZ_eq_two_mul_lucas_succ_sub (x : ℂ) (k : ℤ) :
    (x ^ 2 + 4) * (fibonacciPolyZ ℂ k).eval x =
      2 * (lucasPolyZ ℂ (k + 1)).eval x - x * (lucasPolyZ ℂ k).eval x := by
  have h1 := congrArg (eval x) (X_sq_add_four_mul_fibonacciPolyZ ℂ k)
  have h2 := congrArg (eval x) (lucasPolyZ_add_one ℂ k)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h1 h2
  linear_combination h1 - h2

/-- Closed-interval cleared-denominator Lucas polynomial sum: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, 2 ^ k * x ^ (n - k) * L_k(x) = 2 ^ (n + 1) * F_{n + 1}(x)`. -/
theorem sum_Icc_two_pow_mul_lucasPoly (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, (2 : ℂ) ^ k * x ^ (n - k) * (lucasPolyZ ℂ k).eval x =
      (2 : ℂ) ^ (n + 1) * (fibonacciPolyZ ℂ (n + 1)).eval x := by
  let g : ℤ → ℂ := fun k ↦ (2 : ℂ) ^ k * (fibonacciPolyZ ℂ k).eval x
  have hcongr : ∀ k ∈ Finset.Icc 0 n,
      (2 : ℂ) ^ k * x ^ (n - k) * (lucasPolyZ ℂ k).eval x =
        x ^ (n - k) * (g (k + 1) - x * g k) := by
    intro k _
    dsimp only [g]
    rw [eval_lucasPolyZ_eq_two_mul_fib_succ_sub x k, zpow_add_one₀ two_ne_zero k]
    ring
  rw [Finset.sum_congr rfl hcongr, sum_Icc_zero_zpow_rev_mul_step x g hn]
  simp only [g, fibonacciPolyZ_zero, eval_zero, mul_zero, sub_zero]

/-- Two-sided `Int.orientedSum` cleared-denominator Lucas polynomial sum: for all `x : ℂ` with
`x ≠ 0` and all `n : ℤ`, the oriented sum of `2 ^ k * x ^ (n - k) * L_k(x)` from `0` to `n`
equals `2 ^ (n + 1) * F_{n + 1}(x)`. -/
theorem orientedSum_two_pow_mul_lucasPoly (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ (2 : ℂ) ^ k * x ^ (n - k) * (lucasPolyZ ℂ k).eval x) =
      (2 : ℂ) ^ (n + 1) * (fibonacciPolyZ ℂ (n + 1)).eval x := by
  let g : ℤ → ℂ := fun k ↦ (2 : ℂ) ^ k * (fibonacciPolyZ ℂ k).eval x
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      (2 : ℂ) ^ k * x ^ (n - k) * (lucasPolyZ ℂ k).eval x =
        x ^ (n - k) * (g (k + 1) - x * g k) := by
    intro k _
    dsimp only [g]
    rw [eval_lucasPolyZ_eq_two_mul_fib_succ_sub x k, zpow_add_one₀ two_ne_zero k]
    ring
  rw [Int.orientedSum_congr hcongr, orientedSum_zero_zpow_rev_mul_step x hx g n]
  simp only [g, fibonacciPolyZ_zero, eval_zero, mul_zero, sub_zero]

/-- Closed-interval cleared-denominator Fibonacci polynomial sum: for all `x : ℂ` with
`x ≠ 2 * I`, `x ≠ -(2 * I)`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, 2 ^ k * x ^ (n - k) * F_k(x) =
2 / (x ^ 2 + 4) * (2 ^ n * L_{n + 1}(x) - x ^ (n + 1))`. -/
theorem sum_Icc_two_pow_mul_fibPoly (x : ℂ) (hx2i : x ≠ 2 * Complex.I)
    (hxm2i : x ≠ -(2 * Complex.I)) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, (2 : ℂ) ^ k * x ^ (n - k) * (fibonacciPolyZ ℂ k).eval x =
      2 / (x ^ 2 + 4) * ((2 : ℂ) ^ n * (lucasPolyZ ℂ (n + 1)).eval x - x ^ (n + 1)) := by
  have hx4 : x ^ 2 + 4 ≠ 0 := sq_add_four_ne_zero hx2i hxm2i
  let g : ℤ → ℂ := fun k ↦ (2 : ℂ) ^ k * (lucasPolyZ ℂ k).eval x
  have hlhs :
      (x ^ 2 + 4) * ∑ k ∈ Finset.Icc 0 n,
          (2 : ℂ) ^ k * x ^ (n - k) * (fibonacciPolyZ ℂ k).eval x =
        ∑ k ∈ Finset.Icc 0 n, x ^ (n - k) * (g (k + 1) - x * g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    have hstep := sq_add_four_mul_eval_fibPolyZ_eq_two_mul_lucas_succ_sub x k
    rw [zpow_add_one₀ two_ne_zero k]
    linear_combination (2 : ℂ) ^ k * x ^ (n - k) * hstep
  rw [sum_Icc_zero_zpow_rev_mul_step x g hn] at hlhs
  simp only [g, zpow_zero, one_mul, lucasPolyZ_zero, eval_ofNat,
    zpow_add_one₀ (two_ne_zero : (2 : ℂ) ≠ 0) n] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff hx4, mul_comm]
  linear_combination hlhs

/-- Two-sided `Int.orientedSum` cleared-denominator Fibonacci polynomial sum: for all `x : ℂ` with
`x ≠ 0`, `x ≠ 2 * I`, `x ≠ -(2 * I)`, and all `n : ℤ`, the oriented sum of
`2 ^ k * x ^ (n - k) * F_k(x)` from `0` to `n` equals
`2 / (x ^ 2 + 4) * (2 ^ n * L_{n + 1}(x) - x ^ (n + 1))`. -/
theorem orientedSum_two_pow_mul_fibPoly (x : ℂ) (hx : x ≠ 0) (hx2i : x ≠ 2 * Complex.I)
    (hxm2i : x ≠ -(2 * Complex.I)) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ (2 : ℂ) ^ k * x ^ (n - k) * (fibonacciPolyZ ℂ k).eval x) =
      2 / (x ^ 2 + 4) * ((2 : ℂ) ^ n * (lucasPolyZ ℂ (n + 1)).eval x - x ^ (n + 1)) := by
  have hx4 : x ^ 2 + 4 ≠ 0 := sq_add_four_ne_zero hx2i hxm2i
  let g : ℤ → ℂ := fun k ↦ (2 : ℂ) ^ k * (lucasPolyZ ℂ k).eval x
  have hlhs :
      (x ^ 2 + 4) * Int.orientedSum 0 n
          (fun k ↦ (2 : ℂ) ^ k * x ^ (n - k) * (fibonacciPolyZ ℂ k).eval x) =
        Int.orientedSum 0 n (fun k ↦ x ^ (n - k) * (g (k + 1) - x * g k)) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    dsimp only [g]
    have hstep := sq_add_four_mul_eval_fibPolyZ_eq_two_mul_lucas_succ_sub x k
    rw [zpow_add_one₀ two_ne_zero k]
    linear_combination (2 : ℂ) ^ k * x ^ (n - k) * hstep
  rw [orientedSum_zero_zpow_rev_mul_step x hx g n] at hlhs
  simp only [g, zpow_zero, one_mul, lucasPolyZ_zero, eval_ofNat,
    zpow_add_one₀ (two_ne_zero : (2 : ℂ) ≠ 0) n] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff hx4, mul_comm]
  linear_combination hlhs

/-! ### Imaginary quadratic-argument evaluations and even-indexed polynomial sums -/

/-- Evaluating `lucasPolyZ ℂ n` at `I * (x ^ 2 + 2)` yields `I ^ n * L_{2n}(x)` for all `x : ℂ` and
`n : ℤ`. -/
theorem eval_I_mul_sq_add_two_lucasPolyZ (x : ℂ) (n : ℤ) :
    (lucasPolyZ ℂ n).eval (Complex.I * (x ^ 2 + 2)) =
      Complex.I ^ n * (lucasPolyZ ℂ (2 * n)).eval x := by
  have hmul := LinearRecurrence.lucasVZ_mul_eq (p := x) (q := (-1 : ℂ)) (by norm_num) 2 n
  have hV2 : LinearRecurrence.lucasVZ x (-1) 2 = x ^ 2 + 2 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_two, eval_add, eval_pow, eval_X, eval_ofNat]
  have hq2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hV2, hq2, ← eval_lucasPolyZ_eq_lucasVZ] at hmul
  rw [eval_lucasPolyZ_eq_lucasVZ, LinearRecurrence.lucasVZ_twist_sq_eq_neg_one Complex.I_sq n,
    hmul]

/-- Evaluating `fibonacciPolyZ ℂ n` at `I * (x ^ 2 + 2)` yields
`I ^ (n - 1) * (F_{2n}(x) / x)` for all `x : ℂ` with `x ≠ 0` and all `n : ℤ`. -/
theorem eval_I_mul_sq_add_two_fibonacciPolyZ (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    (fibonacciPolyZ ℂ n).eval (Complex.I * (x ^ 2 + 2)) =
      Complex.I ^ (n - 1) * ((fibonacciPolyZ ℂ (2 * n)).eval x / x) := by
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := x) (q := (-1 : ℂ)) (by norm_num) 2 n
  have hV2 : LinearRecurrence.lucasVZ x (-1) 2 = x ^ 2 + 2 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_two, eval_add, eval_pow, eval_X, eval_ofNat]
  have hU2 : LinearRecurrence.lucasUZ x (-1) 2 = x := by
    rw [← eval_fibonacciPolyZ_eq_lucasUZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      fibonacciPolyZ_natCast, fibonacciPoly_two, eval_X]
  have hq2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hV2, hU2, hq2, ← eval_fibonacciPolyZ_eq_lucasUZ] at hmul
  have hdiv : LinearRecurrence.lucasUZ (x ^ 2 + 2) 1 n = (fibonacciPolyZ ℂ (2 * n)).eval x / x := by
    rw [eq_div_iff hx, mul_comm]
    exact hmul
  rw [eval_fibonacciPolyZ_eq_lucasUZ, LinearRecurrence.lucasUZ_twist_sq_eq_neg_one Complex.I_sq n,
    hdiv]

private lemma even_fibPoly_step (x y : ℂ) (m : ℤ) :
    y * (lucasPolyZ ℂ m).eval y + (x * (y ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (m + 2)).eval y =
      (y ^ 2 + 2) * (x * (fibonacciPolyZ ℂ (m + 2)).eval y - (fibonacciPolyZ ℂ m).eval y) := by
  have h1 := congrArg (eval y) (lucasPolyZ_eq_add ℂ m)
  have h2 := congrArg (eval y) (fibonacciPolyZ_add_one ℂ m)
  have h3 := congrArg (eval y) (fibonacciPolyZ_add_two ℂ m)
  simp only [eval_add, eval_mul, eval_X] at h1 h2 h3
  linear_combination y * h1 - y * h2 - 2 * h3

private lemma even_lucasPoly_step (x y : ℂ) (m : ℤ) :
    y * (y ^ 2 + 4) * (fibonacciPolyZ ℂ m).eval y +
        (x * (y ^ 2 + 2) - 2) * (lucasPolyZ ℂ (m + 2)).eval y =
      (y ^ 2 + 2) * (x * (lucasPolyZ ℂ (m + 2)).eval y - (lucasPolyZ ℂ m).eval y) := by
  have h1 := congrArg (eval y) (X_sq_add_four_mul_fibonacciPolyZ ℂ m)
  have h2 := congrArg (eval y) (lucasPolyZ_add_one ℂ m)
  have h3 := congrArg (eval y) (lucasPolyZ_add_two ℂ m)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h1 h2 h3
  linear_combination y * h1 - y * h2 - 2 * h3

/-- Closed-interval even-indexed Fibonacci–Lucas polynomial summation identity: for all `x, y : ℂ`
and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (y * L_{2k}(y) + (x * (y ^ 2 + 2) - 2) * F_{2k + 2}(y))`
equals `x ^ (n + 1) * (y ^ 2 + 2) * F_{2n + 2}(y)`. -/
theorem sum_Icc_even_fibPoly (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (y * (lucasPolyZ ℂ (2 * k)).eval y +
          (x * (y ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval y) =
      x ^ (n + 1) * (y ^ 2 + 2) * (fibonacciPolyZ ℂ (2 * n + 2)).eval y := by
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (y * (lucasPolyZ ℂ (2 * k)).eval y +
            (x * (y ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval y) =
        (y ^ 2 + 2) * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (x * (fibonacciPolyZ ℂ (2 * (k + 1))).eval y -
            (fibonacciPolyZ ℂ (2 * k)).eval y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [even_fibPoly_step x y (2 * k), show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  rw [hlhs, sum_Icc_zero_zpow_mul_step x (fun k ↦ (fibonacciPolyZ ℂ (2 * k)).eval y) hn,
    show 2 * (n + 1) = 2 * n + 2 by ring]
  simp
  ring

/-- Two-sided `Int.orientedSum` even-indexed Fibonacci–Lucas polynomial summation identity: for all
`x, y : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * (y * L_{2k}(y) + (x * (y ^ 2 + 2) - 2) * F_{2k + 2}(y))` from `0` to `n` equals
`x ^ (n + 1) * (y ^ 2 + 2) * F_{2n + 2}(y)`. -/
theorem orientedSum_even_fibPoly (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (y * (lucasPolyZ ℂ (2 * k)).eval y +
          (x * (y ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval y)) =
      x ^ (n + 1) * (y ^ 2 + 2) * (fibonacciPolyZ ℂ (2 * n + 2)).eval y := by
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (y * (lucasPolyZ ℂ (2 * k)).eval y +
            (x * (y ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval y)) =
        (y ^ 2 + 2) * Int.orientedSum 0 n
          (fun k ↦ x ^ k * (x * (fibonacciPolyZ ℂ (2 * (k + 1))).eval y -
            (fibonacciPolyZ ℂ (2 * k)).eval y)) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [even_fibPoly_step x y (2 * k), show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  rw [hlhs, orientedSum_zero_zpow_mul_step x hx (fun k ↦ (fibonacciPolyZ ℂ (2 * k)).eval y) n,
    show 2 * (n + 1) = 2 * n + 2 by ring]
  simp
  ring

/-- Closed-interval even-indexed companion Lucas–Fibonacci polynomial summation identity: for all
`x, y : ℂ` and `-1 ≤ n`, the sum of
`x ^ k * (y * (y ^ 2 + 4) * F_{2k}(y) + (x * (y ^ 2 + 2) - 2) * L_{2k + 2}(y))` over
`Finset.Icc 0 n` equals `(y ^ 2 + 2) * (x ^ (n + 1) * L_{2n + 2}(y) - 2)`. -/
theorem sum_Icc_even_lucasPoly (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (y * (y ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval y +
          (x * (y ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval y) =
      (y ^ 2 + 2) * (x ^ (n + 1) * (lucasPolyZ ℂ (2 * n + 2)).eval y - 2) := by
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (y * (y ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval y +
            (x * (y ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval y) =
        (y ^ 2 + 2) * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (x * (lucasPolyZ ℂ (2 * (k + 1))).eval y -
            (lucasPolyZ ℂ (2 * k)).eval y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [even_lucasPoly_step x y (2 * k), show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  rw [hlhs, sum_Icc_zero_zpow_mul_step x (fun k ↦ (lucasPolyZ ℂ (2 * k)).eval y) hn,
    show 2 * (n + 1) = 2 * n + 2 by ring]
  simp

/-- Two-sided `Int.orientedSum` even-indexed companion Lucas–Fibonacci polynomial summation
identity: for all `x, y : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * (y * (y ^ 2 + 4) * F_{2k}(y) + (x * (y ^ 2 + 2) - 2) * L_{2k + 2}(y))` from `0` to `n`
equals `(y ^ 2 + 2) * (x ^ (n + 1) * L_{2n + 2}(y) - 2)`. -/
theorem orientedSum_even_lucasPoly (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (y * (y ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval y +
          (x * (y ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval y)) =
      (y ^ 2 + 2) * (x ^ (n + 1) * (lucasPolyZ ℂ (2 * n + 2)).eval y - 2) := by
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (y * (y ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval y +
            (x * (y ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval y)) =
        (y ^ 2 + 2) * Int.orientedSum 0 n
          (fun k ↦ x ^ k * (x * (lucasPolyZ ℂ (2 * (k + 1))).eval y -
            (lucasPolyZ ℂ (2 * k)).eval y)) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [even_lucasPoly_step x y (2 * k), show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  rw [hlhs, orientedSum_zero_zpow_mul_step x hx (fun k ↦ (lucasPolyZ ℂ (2 * k)).eval y) n,
    show 2 * (n + 1) = 2 * n + 2 by ring]
  simp

/-! ### Even-indexed Fibonacci, Lucas, Pell, and Pell–Lucas specializations (`y = 1` and `y = 2`) -/

/-- Closed-interval even-indexed Fibonacci–Lucas identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (L_{2k} + (3 * x - 2) * F_{2k + 2}) =
3 * x ^ (n + 1) * F_{2n + 2}`. -/
theorem sum_Icc_even_lucas_add_fib (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((Int.lucas (2 * k) : ℂ) + (3 * x - 2) * (Int.fib (2 * k + 2) : ℂ)) =
      3 * x ^ (n + 1) * (Int.fib (2 * n + 2) : ℂ) := by
  have h := sum_Icc_even_fibPoly x 1 hn
  simp only [eval_one_lucasPolyZ, eval_one_fibonacciPolyZ, one_mul] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.lucas (2 * k) : ℂ) +
            (x * ((1 : ℂ) ^ 2 + 2) - 2) * (Int.fib (2 * k + 2) : ℂ)) =
        ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.lucas (2 * k) : ℂ) + (3 * x - 2) * (Int.fib (2 * k + 2) : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Two-sided `Int.orientedSum` even-indexed Fibonacci–Lucas identity: for all `x : ℂ` with `x ≠ 0`
and all `n : ℤ`, the oriented sum of `x ^ k * (L_{2k} + (3 * x - 2) * F_{2k + 2})` from `0` to `n`
equals `3 * x ^ (n + 1) * F_{2n + 2}`. -/
theorem orientedSum_even_lucas_add_fib (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * ((Int.lucas (2 * k) : ℂ) + (3 * x - 2) * (Int.fib (2 * k + 2) : ℂ))) =
      3 * x ^ (n + 1) * (Int.fib (2 * n + 2) : ℂ) := by
  have h := orientedSum_even_fibPoly x 1 hx n
  simp only [eval_one_lucasPolyZ, eval_one_fibonacciPolyZ, one_mul] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((Int.lucas (2 * k) : ℂ) +
            (x * ((1 : ℂ) ^ 2 + 2) - 2) * (Int.fib (2 * k + 2) : ℂ))) =
        Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((Int.lucas (2 * k) : ℂ) + (3 * x - 2) * (Int.fib (2 * k + 2) : ℂ))) :=
    Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Closed-interval even-indexed companion Lucas–Fibonacci identity: for all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (5 * F_{2k} + (3 * x - 2) * L_{2k + 2}) =
3 * (x ^ (n + 1) * L_{2n + 2} - 2)`. -/
theorem sum_Icc_even_five_fib_add_lucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (5 * (Int.fib (2 * k) : ℂ) + (3 * x - 2) * (Int.lucas (2 * k + 2) : ℂ)) =
      3 * (x ^ (n + 1) * (Int.lucas (2 * n + 2) : ℂ) - 2) := by
  have h := sum_Icc_even_lucasPoly x 1 hn
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((1 : ℂ) * ((1 : ℂ) ^ 2 + 4) * (Int.fib (2 * k) : ℂ) +
            (x * ((1 : ℂ) ^ 2 + 2) - 2) * (Int.lucas (2 * k + 2) : ℂ)) =
        ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (5 * (Int.fib (2 * k) : ℂ) + (3 * x - 2) * (Int.lucas (2 * k + 2) : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Two-sided `Int.orientedSum` even-indexed companion Lucas–Fibonacci identity: for all `x : ℂ`
with `x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (5 * F_{2k} + (3 * x - 2) * L_{2k + 2})`
from `0` to `n` equals `3 * (x ^ (n + 1) * L_{2n + 2} - 2)`. -/
theorem orientedSum_even_five_fib_add_lucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (5 * (Int.fib (2 * k) : ℂ) + (3 * x - 2) * (Int.lucas (2 * k + 2) : ℂ))) =
      3 * (x ^ (n + 1) * (Int.lucas (2 * n + 2) : ℂ) - 2) := by
  have h := orientedSum_even_lucasPoly x 1 hx n
  simp only [eval_one_fibonacciPolyZ, eval_one_lucasPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((1 : ℂ) * ((1 : ℂ) ^ 2 + 4) * (Int.fib (2 * k) : ℂ) +
            (x * ((1 : ℂ) ^ 2 + 2) - 2) * (Int.lucas (2 * k + 2) : ℂ))) =
        Int.orientedSum 0 n
          (fun k ↦
            x ^ k * (5 * (Int.fib (2 * k) : ℂ) + (3 * x - 2) * (Int.lucas (2 * k + 2) : ℂ))) :=
    Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h

/-- Closed-interval even-indexed Pell and Pell–Lucas summation identity: for all `x : ℂ` and
`-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (Q_{2k} + (3 * x - 1) * P_{2k + 2}) =
3 * x ^ (n + 1) * P_{2n + 2}`. -/
theorem sum_Icc_even_pellLucas_add_pell (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((Int.pellLucas (2 * k) : ℂ) + (3 * x - 1) * (Int.pell (2 * k + 2) : ℂ)) =
      3 * x ^ (n + 1) * (Int.pell (2 * n + 2) : ℂ) := by
  have h := sum_Icc_even_fibPoly x 2 hn
  simp only [eval_two_lucasPolyZ, eval_two_fibonacciPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((2 : ℂ) * (Int.pellLucas (2 * k) : ℂ) +
            (x * ((2 : ℂ) ^ 2 + 2) - 2) * (Int.pell (2 * k + 2) : ℂ)) =
        2 * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((Int.pellLucas (2 * k) : ℂ) + (3 * x - 1) * (Int.pell (2 * k + 2) : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-- Two-sided `Int.orientedSum` even-indexed Pell and Pell–Lucas summation identity: for all `x : ℂ`
with `x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (Q_{2k} + (3 * x - 1) * P_{2k + 2})`
from `0` to `n` equals `3 * x ^ (n + 1) * P_{2n + 2}`. -/
theorem orientedSum_even_pellLucas_add_pell (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * ((Int.pellLucas (2 * k) : ℂ) + (3 * x - 1) * (Int.pell (2 * k + 2) : ℂ))) =
      3 * x ^ (n + 1) * (Int.pell (2 * n + 2) : ℂ) := by
  have h := orientedSum_even_fibPoly x 2 hx n
  simp only [eval_two_lucasPolyZ, eval_two_fibonacciPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((2 : ℂ) * (Int.pellLucas (2 * k) : ℂ) +
            (x * ((2 : ℂ) ^ 2 + 2) - 2) * (Int.pell (2 * k + 2) : ℂ))) =
        2 * Int.orientedSum 0 n
          (fun k ↦
            x ^ k * ((Int.pellLucas (2 * k) : ℂ) + (3 * x - 1) * (Int.pell (2 * k + 2) : ℂ))) := by
    rw [Int.mul_orientedSum]
    exact Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-- Closed-interval even-indexed companion Pell–Lucas summation identity: for all `x : ℂ` and
`-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (8 * P_{2k} + (3 * x - 1) * Q_{2k + 2}) =
3 * (x ^ (n + 1) * Q_{2n + 2} - 2)`. -/
theorem sum_Icc_even_eight_pell_add_pellLucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (8 * (Int.pell (2 * k) : ℂ) + (3 * x - 1) * (Int.pellLucas (2 * k + 2) : ℂ)) =
      3 * (x ^ (n + 1) * (Int.pellLucas (2 * n + 2) : ℂ) - 2) := by
  have h := sum_Icc_even_lucasPoly x 2 hn
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * ((2 : ℂ) * ((2 : ℂ) ^ 2 + 4) * (Int.pell (2 * k) : ℂ) +
            (x * ((2 : ℂ) ^ 2 + 2) - 2) * (Int.pellLucas (2 * k + 2) : ℂ)) =
        2 * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (8 * (Int.pell (2 * k) : ℂ) + (3 * x - 1) * (Int.pellLucas (2 * k + 2) : ℂ)) :=
    by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-- Two-sided `Int.orientedSum` even-indexed companion Pell–Lucas summation identity: for all
`x : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * (8 * P_{2k} + (3 * x - 1) * Q_{2k + 2})` from `0` to `n` equals
`3 * (x ^ (n + 1) * Q_{2n + 2} - 2)`. -/
theorem orientedSum_even_eight_pell_add_pellLucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k * (8 * (Int.pell (2 * k) : ℂ) + (3 * x - 1) * (Int.pellLucas (2 * k + 2) : ℂ))) =
      3 * (x ^ (n + 1) * (Int.pellLucas (2 * n + 2) : ℂ) - 2) := by
  have h := orientedSum_even_lucasPoly x 2 hx n
  simp only [eval_two_fibonacciPolyZ, eval_two_lucasPolyZ] at h
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * ((2 : ℂ) * ((2 : ℂ) ^ 2 + 4) * (Int.pell (2 * k) : ℂ) +
            (x * ((2 : ℂ) ^ 2 + 2) - 2) * (Int.pellLucas (2 * k + 2) : ℂ))) =
        2 * Int.orientedSum 0 n
          (fun k ↦
            x ^ k *
              (8 * (Int.pell (2 * k) : ℂ) + (3 * x - 1) * (Int.pellLucas (2 * k + 2) : ℂ))) := by
    rw [Int.mul_orientedSum]
    exact Int.orientedSum_congr fun _ _ ↦ by ring
  rw [hlhs] at h
  linear_combination h / 2

/-! ### Even-indexed specializations at `y = √5` and quadruple-index sums -/

private lemma complex_sqrt_five_sq : (((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 = 5 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private lemma complex_sqrt_five_ne_zero : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hsq := complex_sqrt_five_sq
  rw [h0, zero_pow two_ne_zero] at hsq
  norm_num at hsq

/-- Evaluating `fibonacciPolyZ ℂ (2 * n)` at `√5` yields `(√5 / 3) * (Int.fib (4 * n) : ℂ)` for
every `n : ℤ`. -/
theorem eval_sqrt_five_even_fibonacciPolyZ (n : ℤ) :
    (fibonacciPolyZ ℂ (2 * n)).eval ((Real.sqrt 5 : ℝ) : ℂ) =
      ((Real.sqrt 5 : ℝ) : ℂ) / 3 * (Int.fib (4 * n) : ℂ) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hm2 := LinearRecurrence.lucasUZ_mul_eq (p := s) (q := (-1 : ℂ)) (by norm_num) 2 n
  have hVs2 : LinearRecurrence.lucasVZ s (-1) 2 = 7 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_two, eval_add, eval_pow, eval_X, eval_ofNat, complex_sqrt_five_sq]
    norm_num
  have hUs2 : LinearRecurrence.lucasUZ s (-1) 2 = s := by
    rw [← eval_fibonacciPolyZ_eq_lucasUZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      fibonacciPolyZ_natCast, fibonacciPoly_two, eval_X]
  have hq2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hVs2, hUs2, hq2, ← eval_fibonacciPolyZ_eq_lucasUZ] at hm2
  have hm4 := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ)) (by norm_num) 4 n
  have hV4 : LinearRecurrence.lucasVZ (1 : ℂ) (-1) 4 = 7 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (4 : ℤ) = ((2 + 2 : ℕ) : ℤ) by rfl,
      lucasPolyZ_natCast, lucasPoly_add_two, lucasPoly_three, lucasPoly_two]
    norm_num
  have hU4 : LinearRecurrence.lucasUZ (1 : ℂ) (-1) 4 = 3 := by
    rw [← eval_fibonacciPolyZ_eq_lucasUZ, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      fibonacciPolyZ_natCast, fibonacciPoly_four]
    norm_num
  have hq4 : (-1 : ℂ) ^ (4 : ℤ) = 1 := by norm_num
  rw [hV4, hU4, hq4, ← cast_intFib_eq_lucasUZ] at hm4
  linear_combination -hm2 + (s / 3) * hm4

/-- Evaluating `lucasPolyZ ℂ (2 * n)` at `√5` yields `(Int.lucas (4 * n) : ℂ)` for every `n : ℤ`. -/
theorem eval_sqrt_five_even_lucasPolyZ (n : ℤ) :
    (lucasPolyZ ℂ (2 * n)).eval ((Real.sqrt 5 : ℝ) : ℂ) = (Int.lucas (4 * n) : ℂ) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hm2 := LinearRecurrence.lucasVZ_mul_eq (p := s) (q := (-1 : ℂ)) (by norm_num) 2 n
  have hVs2 : LinearRecurrence.lucasVZ s (-1) 2 = 7 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lucasPolyZ_natCast,
      lucasPoly_two, eval_add, eval_pow, eval_X, eval_ofNat, complex_sqrt_five_sq]
    norm_num
  have hq2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hVs2, hq2, ← eval_lucasPolyZ_eq_lucasVZ] at hm2
  have hm4 := LinearRecurrence.lucasVZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ)) (by norm_num) 4 n
  have hV4 : LinearRecurrence.lucasVZ (1 : ℂ) (-1) 4 = 7 := by
    rw [← eval_lucasPolyZ_eq_lucasVZ, show (4 : ℤ) = ((2 + 2 : ℕ) : ℤ) by rfl,
      lucasPolyZ_natCast, lucasPoly_add_two, lucasPoly_three, lucasPoly_two]
    norm_num
  have hq4 : (-1 : ℂ) ^ (4 : ℤ) = 1 := by norm_num
  rw [hV4, hq4, ← cast_intLucas_eq_lucasVZ] at hm4
  exact hm2.symm.trans hm4

/-- Closed-interval quadruple-index Fibonacci–Lucas summation identity: for all `x : ℂ` and
`-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (3 * L_{4k} + (7 * x - 2) * F_{4k + 4}) =
7 * x ^ (n + 1) * F_{4n + 4}`. -/
theorem sum_Icc_three_lucas_four_mul_add_fib (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (3 * (Int.lucas (4 * k) : ℂ) + (7 * x - 2) * (Int.fib (4 * k + 4) : ℂ)) =
      7 * x ^ (n + 1) * (Int.fib (4 * n + 4) : ℂ) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs0 : s / 3 ≠ 0 := div_ne_zero complex_sqrt_five_ne_zero (by norm_num)
  have h := sum_Icc_even_fibPoly x s hn
  have hs2 : s ^ 2 + 2 = 7 := by rw [complex_sqrt_five_sq]; norm_num
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (s * (lucasPolyZ ℂ (2 * k)).eval s +
            (x * (s ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval s) =
        (s / 3) * ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (3 * (Int.lucas (4 * k) : ℂ) + (7 * x - 2) * (Int.fib (4 * k + 4) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, eval_sqrt_five_even_lucasPolyZ,
      eval_sqrt_five_even_fibonacciPolyZ, hs2, show 4 * (k + 1) = 4 * k + 4 by ring]
    ring
  rw [hlhs, show 2 * n + 2 = 2 * (n + 1) by ring, eval_sqrt_five_even_fibonacciPolyZ, hs2,
    show 4 * (n + 1) = 4 * n + 4 by ring] at h
  exact mul_left_cancel₀ hs0 (by linear_combination h)

/-- Two-sided `Int.orientedSum` quadruple-index Fibonacci–Lucas summation identity: for all `x : ℂ`
with `x ≠ 0` and all `n : ℤ`, the oriented sum of `x ^ k * (3 * L_{4k} + (7 * x - 2) * F_{4k + 4})`
from `0` to `n` equals `7 * x ^ (n + 1) * F_{4n + 4}`. -/
theorem orientedSum_three_lucas_four_mul_add_fib (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * (3 * (Int.lucas (4 * k) : ℂ) + (7 * x - 2) * (Int.fib (4 * k + 4) : ℂ))) =
      7 * x ^ (n + 1) * (Int.fib (4 * n + 4) : ℂ) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs0 : s / 3 ≠ 0 := div_ne_zero complex_sqrt_five_ne_zero (by norm_num)
  have h := orientedSum_even_fibPoly x s hx n
  have hs2 : s ^ 2 + 2 = 7 := by rw [complex_sqrt_five_sq]; norm_num
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (s * (lucasPolyZ ℂ (2 * k)).eval s +
            (x * (s ^ 2 + 2) - 2) * (fibonacciPolyZ ℂ (2 * k + 2)).eval s)) =
        (s / 3) * Int.orientedSum 0 n
          (fun k ↦
            x ^ k * (3 * (Int.lucas (4 * k) : ℂ) + (7 * x - 2) * (Int.fib (4 * k + 4) : ℂ))) := by
    rw [Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, eval_sqrt_five_even_lucasPolyZ,
      eval_sqrt_five_even_fibonacciPolyZ, hs2, show 4 * (k + 1) = 4 * k + 4 by ring]
    ring
  rw [hlhs, show 2 * n + 2 = 2 * (n + 1) by ring, eval_sqrt_five_even_fibonacciPolyZ, hs2,
    show 4 * (n + 1) = 4 * n + 4 by ring] at h
  exact mul_left_cancel₀ hs0 (by linear_combination h)

/-- Closed-interval companion quadruple-index Lucas–Fibonacci summation identity: for all `x : ℂ`
and `-1 ≤ n`, `∑ k ∈ Finset.Icc 0 n, x ^ k * (15 * F_{4k} + (7 * x - 2) * L_{4k + 4}) =
7 * (x ^ (n + 1) * L_{4n + 4} - 2)`. -/
theorem sum_Icc_fifteen_fib_four_mul_add_lucas (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * (15 * (Int.fib (4 * k) : ℂ) + (7 * x - 2) * (Int.lucas (4 * k + 4) : ℂ)) =
      7 * (x ^ (n + 1) * (Int.lucas (4 * n + 4) : ℂ) - 2) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 5 := complex_sqrt_five_sq
  have h := sum_Icc_even_lucasPoly x s hn
  have hlhs :
      ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (s * (s ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval s +
            (x * (s ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval s) =
        ∑ k ∈ Finset.Icc 0 n,
          x ^ k * (15 * (Int.fib (4 * k) : ℂ) + (7 * x - 2) * (Int.lucas (4 * k + 4) : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, eval_sqrt_five_even_fibonacciPolyZ,
      eval_sqrt_five_even_lucasPolyZ, show 4 * (k + 1) = 4 * k + 4 by ring, hs_sq]
    linear_combination x ^ k * 3 * (Int.fib (4 * k) : ℂ) * hs_sq
  rw [hlhs, show 2 * n + 2 = 2 * (n + 1) by ring, eval_sqrt_five_even_lucasPolyZ,
    show 4 * (n + 1) = 4 * n + 4 by ring, hs_sq] at h
  linear_combination h

/-- Two-sided `Int.orientedSum` companion quadruple-index Lucas–Fibonacci summation identity: for
all `x : ℂ` with `x ≠ 0` and all `n : ℤ`, the oriented sum of
`x ^ k * (15 * F_{4k} + (7 * x - 2) * L_{4k + 4})` from `0` to `n` equals
`7 * (x ^ (n + 1) * L_{4n + 4} - 2)`. -/
theorem orientedSum_fifteen_fib_four_mul_add_lucas (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k * (15 * (Int.fib (4 * k) : ℂ) + (7 * x - 2) * (Int.lucas (4 * k + 4) : ℂ))) =
      7 * (x ^ (n + 1) * (Int.lucas (4 * n + 4) : ℂ) - 2) := by
  set s := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 5 := complex_sqrt_five_sq
  have h := orientedSum_even_lucasPoly x s hx n
  have hlhs :
      Int.orientedSum 0 n
          (fun k ↦ x ^ k * (s * (s ^ 2 + 4) * (fibonacciPolyZ ℂ (2 * k)).eval s +
            (x * (s ^ 2 + 2) - 2) * (lucasPolyZ ℂ (2 * k + 2)).eval s)) =
        Int.orientedSum 0 n
          (fun k ↦
            x ^ k * (15 * (Int.fib (4 * k) : ℂ) + (7 * x - 2) * (Int.lucas (4 * k + 4) : ℂ))) := by
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, eval_sqrt_five_even_fibonacciPolyZ,
      eval_sqrt_five_even_lucasPolyZ, show 4 * (k + 1) = 4 * k + 4 by ring, hs_sq]
    linear_combination x ^ k * 3 * (Int.fib (4 * k) : ℂ) * hs_sq
  rw [hlhs, show 2 * n + 2 = 2 * (n + 1) by ring, eval_sqrt_five_even_lucasPolyZ,
    show 4 * (n + 1) = 4 * n + 4 by ring, hs_sq] at h
  linear_combination h

/-! ### Even-indexed rational-weight polynomial sums (`((x ^ 2 + 2) / 2) ^ (n - k)`) -/

/-- Closed-interval even-indexed rational-weight Lucas polynomial sum: for all `x : ℂ` with `x ≠ 0`
and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, ((x ^ 2 + 2) / 2) ^ (n - k) * L_{2k}(x) = (2 / x) * F_{2n + 2}(x)`. -/
theorem sum_Icc_sq_add_two_div_two_lucasPoly (x : ℂ) (hx0 : x ≠ 0) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, ((x ^ 2 + 2) / 2) ^ (n - k) * (lucasPolyZ ℂ (2 * k)).eval x =
      2 / x * (fibonacciPolyZ ℂ (2 * n + 2)).eval x := by
  let a : ℂ := (x ^ 2 + 2) / 2
  let g : ℤ → ℂ := fun k ↦ (fibonacciPolyZ ℂ (2 * k)).eval x
  have hlhs :
      x * ∑ k ∈ Finset.Icc 0 n, a ^ (n - k) * (lucasPolyZ ℂ (2 * k)).eval x =
        2 * ∑ k ∈ Finset.Icc 0 n, a ^ (n - k) * (g (k + 1) - a * g k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a, g]
    have hstep := even_fibPoly_step 0 x (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    linear_combination ((x ^ 2 + 2) / 2) ^ (n - k) * hstep
  rw [sum_Icc_zero_zpow_rev_mul_step a g hn] at hlhs
  simp only [g, mul_zero, fibonacciPolyZ_zero, eval_zero, sub_zero,
    show 2 * (n + 1) = 2 * n + 2 by ring] at hlhs
  dsimp only [a] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff hx0, mul_comm]
  exact hlhs

/-- Two-sided `Int.orientedSum` even-indexed rational-weight Lucas polynomial sum: for all `x : ℂ`
with `x ≠ 0`, `x ≠ √2 * I`, `x ≠ -(√2 * I)`, and all `n : ℤ`, the oriented sum of
`((x ^ 2 + 2) / 2) ^ (n - k) * L_{2k}(x)` from `0` to `n` equals `(2 / x) * F_{2n + 2}(x)`. -/
theorem orientedSum_sq_add_two_div_two_lucasPoly (x : ℂ) (hx0 : x ≠ 0)
    (hxs2i : x ≠ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    (hxms2i : x ≠ -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ ((x ^ 2 + 2) / 2) ^ (n - k) * (lucasPolyZ ℂ (2 * k)).eval x) =
      2 / x * (fibonacciPolyZ ℂ (2 * n + 2)).eval x := by
  have hx2 : x ^ 2 + 2 ≠ 0 := sq_add_two_ne_zero hxs2i hxms2i
  let a : ℂ := (x ^ 2 + 2) / 2
  have ha : a ≠ 0 := div_ne_zero hx2 two_ne_zero
  let g : ℤ → ℂ := fun k ↦ (fibonacciPolyZ ℂ (2 * k)).eval x
  have hlhs :
      x * Int.orientedSum 0 n (fun k ↦ a ^ (n - k) * (lucasPolyZ ℂ (2 * k)).eval x) =
        2 * Int.orientedSum 0 n (fun k ↦ a ^ (n - k) * (g (k + 1) - a * g k)) := by
    rw [Int.mul_orientedSum, Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    dsimp only [a, g]
    have hstep := even_fibPoly_step 0 x (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    linear_combination ((x ^ 2 + 2) / 2) ^ (n - k) * hstep
  rw [orientedSum_zero_zpow_rev_mul_step a ha g n] at hlhs
  simp only [g, mul_zero, fibonacciPolyZ_zero, eval_zero, sub_zero,
    show 2 * (n + 1) = 2 * n + 2 by ring] at hlhs
  dsimp only [a] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff hx0, mul_comm]
  exact hlhs

/-- Closed-interval even-indexed rational-weight Fibonacci polynomial sum: for all `x : ℂ` with
`x ≠ 0`, `x ≠ 2 * I`, `x ≠ -(2 * I)`, and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, ((x ^ 2 + 2) / 2) ^ (n - k) * F_{2k}(x) =
2 / (x * (x ^ 2 + 4)) * (L_{2n + 2}(x) - 2 * ((x ^ 2 + 2) / 2) ^ (n + 1))`. -/
theorem sum_Icc_sq_add_two_div_two_fibPoly (x : ℂ) (hx0 : x ≠ 0) (hx2i : x ≠ 2 * Complex.I)
    (hxm2i : x ≠ -(2 * Complex.I)) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, ((x ^ 2 + 2) / 2) ^ (n - k) * (fibonacciPolyZ ℂ (2 * k)).eval x =
      2 / (x * (x ^ 2 + 4)) *
        ((lucasPolyZ ℂ (2 * n + 2)).eval x - 2 * ((x ^ 2 + 2) / 2) ^ (n + 1)) := by
  have hx4 : x ^ 2 + 4 ≠ 0 := sq_add_four_ne_zero hx2i hxm2i
  let a : ℂ := (x ^ 2 + 2) / 2
  let g : ℤ → ℂ := fun k ↦ (lucasPolyZ ℂ (2 * k)).eval x
  have hlhs :
      (x * (x ^ 2 + 4)) *
          ∑ k ∈ Finset.Icc 0 n, a ^ (n - k) * (fibonacciPolyZ ℂ (2 * k)).eval x =
        2 * ∑ k ∈ Finset.Icc 0 n, a ^ (n - k) * (g (k + 1) - a * g k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a, g]
    have hstep := even_lucasPoly_step 0 x (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    linear_combination ((x ^ 2 + 2) / 2) ^ (n - k) * hstep
  rw [sum_Icc_zero_zpow_rev_mul_step a g hn] at hlhs
  simp only [g, mul_zero, lucasPolyZ_zero, eval_ofNat,
    show 2 * (n + 1) = 2 * n + 2 by ring] at hlhs
  dsimp only [a] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hx0 hx4), mul_comm]
  linear_combination hlhs

/-- Two-sided `Int.orientedSum` even-indexed rational-weight Fibonacci polynomial sum: for all
`x : ℂ` with `x ≠ 0`, `x ≠ 2 * I`, `x ≠ -(2 * I)`, `x ≠ √2 * I`, `x ≠ -(√2 * I)`, and all `n : ℤ`,
the oriented sum of `((x ^ 2 + 2) / 2) ^ (n - k) * F_{2k}(x)` from `0` to `n` equals
`2 / (x * (x ^ 2 + 4)) * (L_{2n + 2}(x) - 2 * ((x ^ 2 + 2) / 2) ^ (n + 1))`. -/
theorem orientedSum_sq_add_two_div_two_fibPoly (x : ℂ) (hx0 : x ≠ 0) (hx2i : x ≠ 2 * Complex.I)
    (hxm2i : x ≠ -(2 * Complex.I)) (hxs2i : x ≠ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    (hxms2i : x ≠ -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ ((x ^ 2 + 2) / 2) ^ (n - k) * (fibonacciPolyZ ℂ (2 * k)).eval x) =
      2 / (x * (x ^ 2 + 4)) *
        ((lucasPolyZ ℂ (2 * n + 2)).eval x - 2 * ((x ^ 2 + 2) / 2) ^ (n + 1)) := by
  have hx2 : x ^ 2 + 2 ≠ 0 := sq_add_two_ne_zero hxs2i hxms2i
  have hx4 : x ^ 2 + 4 ≠ 0 := sq_add_four_ne_zero hx2i hxm2i
  let a : ℂ := (x ^ 2 + 2) / 2
  have ha : a ≠ 0 := div_ne_zero hx2 two_ne_zero
  let g : ℤ → ℂ := fun k ↦ (lucasPolyZ ℂ (2 * k)).eval x
  have hlhs :
      (x * (x ^ 2 + 4)) *
          Int.orientedSum 0 n (fun k ↦ a ^ (n - k) * (fibonacciPolyZ ℂ (2 * k)).eval x) =
        2 * Int.orientedSum 0 n (fun k ↦ a ^ (n - k) * (g (k + 1) - a * g k)) := by
    rw [Int.mul_orientedSum, Int.mul_orientedSum]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    dsimp only [a, g]
    have hstep := even_lucasPoly_step 0 x (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    linear_combination ((x ^ 2 + 2) / 2) ^ (n - k) * hstep
  rw [orientedSum_zero_zpow_rev_mul_step a ha g n] at hlhs
  simp only [g, mul_zero, lucasPolyZ_zero, eval_ofNat,
    show 2 * (n + 1) = 2 * n + 2 by ring] at hlhs
  dsimp only [a] at hlhs
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hx0 hx4), mul_comm]
  linear_combination hlhs

/-! ### Non-degenerate complex intended-domain witnesses -/

private lemma one_add_I_ne_of_re_zero {z : ℂ} (hz : z.re = 0) : (1 : ℂ) + Complex.I ≠ z := by
  intro h
  have hre := congrArg Complex.re h
  simp [hz] at hre

/-- Joint satisfiability of all five nonzero hypotheses of `sum_Icc_sq_add_two_div_two_fibPoly` and
`orientedSum_sq_add_two_div_two_fibPoly` at the non-real point `x = 1 + I`, together with explicit
evaluations of the two rational-weight sums at `n = 1` (`= 4 + 4 * I` and `= 1 + I`). -/
theorem orientedSum_sq_add_two_div_two_witness :
    ∑ k ∈ Finset.Icc (0 : ℤ) 1,
        (((1 + Complex.I) ^ 2 + 2) / 2) ^ (1 - k) *
          (lucasPolyZ ℂ (2 * k)).eval (1 + Complex.I) = 4 + 4 * Complex.I ∧
    ∑ k ∈ Finset.Icc (0 : ℤ) 1,
        (((1 + Complex.I) ^ 2 + 2) / 2) ^ (1 - k) *
          (fibonacciPolyZ ℂ (2 * k)).eval (1 + Complex.I) = 1 + Complex.I ∧
    Int.orientedSum 0 1
        (fun k ↦ (((1 + Complex.I) ^ 2 + 2) / 2) ^ (1 - k) *
          (lucasPolyZ ℂ (2 * k)).eval (1 + Complex.I)) = 4 + 4 * Complex.I ∧
    Int.orientedSum 0 1
        (fun k ↦ (((1 + Complex.I) ^ 2 + 2) / 2) ^ (1 - k) *
          (fibonacciPolyZ ℂ (2 * k)).eval (1 + Complex.I)) = 1 + Complex.I := by
  have hx0 : (1 : ℂ) + Complex.I ≠ 0 := one_add_I_ne_of_re_zero (by simp)
  have hx2i : (1 : ℂ) + Complex.I ≠ 2 * Complex.I := one_add_I_ne_of_re_zero (by simp)
  have hxm2i : (1 : ℂ) + Complex.I ≠ -(2 * Complex.I) := one_add_I_ne_of_re_zero (by simp)
  have hxs2i : (1 : ℂ) + Complex.I ≠ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I :=
    one_add_I_ne_of_re_zero (by simp)
  have hxms2i : (1 : ℂ) + Complex.I ≠ -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) :=
    one_add_I_ne_of_re_zero (by simp)
  rw [sum_Icc_sq_add_two_div_two_lucasPoly (1 + Complex.I) hx0 (n := 1) (by omega),
    sum_Icc_sq_add_two_div_two_fibPoly (1 + Complex.I) hx0 hx2i hxm2i (n := 1) (by omega),
    orientedSum_sq_add_two_div_two_lucasPoly (1 + Complex.I) hx0 hxs2i hxms2i 1,
    orientedSum_sq_add_two_div_two_fibPoly (1 + Complex.I) hx0 hx2i hxm2i hxs2i hxms2i 1]
  have hF4 : (fibonacciPolyZ ℂ (2 * (1 : ℤ) + 2)).eval (1 + Complex.I) = 4 * Complex.I := by
    rw [show (2 * (1 : ℤ) + 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, fibonacciPolyZ_natCast,
      fibonacciPoly_four]
    apply Complex.ext <;> norm_num [pow_succ, pow_two]
  have hL4 : (lucasPolyZ ℂ (2 * (1 : ℤ) + 2)).eval (1 + Complex.I) = -2 + 8 * Complex.I := by
    rw [show (2 * (1 : ℤ) + 2 : ℤ) = ((2 + 2 : ℕ) : ℤ) by norm_num, lucasPolyZ_natCast,
      lucasPoly_add_two, lucasPoly_three, lucasPoly_two]
    apply Complex.ext <;> norm_num [pow_succ, pow_two]
  have hsq2 : ((1 + Complex.I) ^ 2 + 2) / 2 = 1 + Complex.I := by
    apply Complex.ext <;> norm_num [pow_two]
  have hsq4 : (1 + Complex.I) ^ 2 + 4 = 4 + 2 * Complex.I := by
    apply Complex.ext <;> norm_num [pow_two]
  have hden : (1 + Complex.I) * (4 + 2 * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hL_val : 2 / (1 + Complex.I) * (4 * Complex.I) = 4 + 4 * Complex.I := by
    rw [div_mul_eq_mul_div, div_eq_iff hx0]
    apply Complex.ext <;> norm_num
  have hF_val :
      2 / ((1 + Complex.I) * (4 + 2 * Complex.I)) *
          (-2 + 8 * Complex.I - 2 * (1 + Complex.I) ^ ((1 : ℤ) + 1)) =
        1 + Complex.I := by
    rw [show ((1 : ℤ) + 1 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      div_mul_eq_mul_div, div_eq_iff hden]
    apply Complex.ext <;> norm_num [pow_two]
  rw [hF4, hL4, hsq2, hsq4]
  exact ⟨hL_val, hF_val, hL_val, hF_val⟩

/-- Reversed-orientation (`n = -2 < -1`) complex witness for
`orientedSum_sq_add_two_div_two_lucasPoly` at `x = 1 + I`, evaluating explicitly to `-2`. -/
theorem orientedSum_sq_add_two_div_two_lucasPoly_reversed_witness :
    Int.orientedSum 0 (-2)
        (fun k ↦
          (((1 + Complex.I) ^ 2 + 2) / 2) ^ ((-2 : ℤ) - k) *
            (lucasPolyZ ℂ (2 * k)).eval (1 + Complex.I)) =
      -2 := by
  have hx0 : (1 : ℂ) + Complex.I ≠ 0 := one_add_I_ne_of_re_zero (by simp)
  have hxs2i : (1 : ℂ) + Complex.I ≠ ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I :=
    one_add_I_ne_of_re_zero (by simp)
  have hxms2i : (1 : ℂ) + Complex.I ≠ -(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) :=
    one_add_I_ne_of_re_zero (by simp)
  rw [orientedSum_sq_add_two_div_two_lucasPoly (1 + Complex.I) hx0 hxs2i hxms2i (-2)]
  have hFm2 : (fibonacciPolyZ ℂ (2 * (-2 : ℤ) + 2)).eval (1 + Complex.I) = -(1 + Complex.I) := by
    rw [show (2 * (-2 : ℤ) + 2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, fibonacciPolyZ_neg_natCast,
      fibonacciPoly_two]
    simp [pow_succ]
  rw [hFm2, div_mul_eq_mul_div, div_eq_iff hx0]
  ring

end Papers.arxiv_2212_06761

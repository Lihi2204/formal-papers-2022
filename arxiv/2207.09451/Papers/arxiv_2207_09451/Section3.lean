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

public import Papers.arxiv_2207_09451.Balancing
public import Papers.arxiv_2207_09451.ArctanLog
public import Papers.arxiv_2207_09451.Section2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# Section 3 (Part 1): Squared-Coefficient Arctangent Series

Closed-form evaluations of alternating odd-index inverse power series with squared balancing
polynomial coefficients `B_{2n + 1}(x) ^ 2` and squared Lucas-balancing polynomial coefficients
`C_{2n + 1}(x) ^ 2`, together with the unconditional two-arctan repair and sharp single-arctan
repair for the Lucas-balancing squared series, an explicit rational counterexample at
`(x, z) = (3 / 8, 11 / 4)`, and the squared even-index and odd-index Fibonacci and Lucas series.

## Main declarations

* `hasSum_balancingPoly_sq_odd_div_pow`, `tsum_balancingPoly_sq_odd_div_pow`,
  `hasSum_balancingPoly_sq_odd_div_pow_real`, `tsum_balancingPoly_sq_odd_div_pow_real`:
  complex and real arctangent series with squared balancing polynomial coefficients
  `B_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` (`1 / 3 < x`, `lambda1 x ^ 2 < ‖z‖`).
* `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_two_arctan`,
  `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real`,
  `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_real_one_third`: unconditional complex and real
  two-arctan expansions for `C_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` and the `x = 1 / 3` degenerate
  case (`1 < z`).
* `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`,
  `hasSum_lucasBalancingPoly_sq_odd_div_pow_real`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_real`: sharp single-arctan repair under denominator
  positivity and unconditional single-arctan identity for `(1 + √5) / (6 * √2) ≤ x`.
* `lucasBalancingPoly_sq_counterexample_admissible`,
  `not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample`,
  `tsum_lucasBalancingPoly_sq_odd_div_pow_ne_counterexample`,
  `exists_not_hasSum_lucasBalancingPoly_sq_odd_div_pow`: explicit rational counterexample at
  `(x, z) = (3 / 8, 11 / 4)` to the unrestricted single-arctan Lucas-balancing squared formula.
* `hasSum_fib_even_sq_odd_div_pow`, `tsum_fib_even_sq_odd_div_pow`,
  `hasSum_fib_even_sq_odd_div_pow_real`, `tsum_fib_even_sq_odd_div_pow_real`: complex and real
  arctangent series with squared even-indexed Fibonacci coefficients `F_{2m(2n + 1)} ^ 2`.
* `hasSum_lucas_even_sq_odd_div_pow_real_zero`, `tsum_lucas_even_sq_odd_div_pow_real_zero`,
  `hasSum_lucas_even_sq_odd_div_pow_real_of_pos`,
  `tsum_lucas_even_sq_odd_div_pow_real_of_pos`,
  `hasSum_lucas_even_sq_odd_div_pow_real`, `tsum_lucas_even_sq_odd_div_pow_real`,
  `not_hasSum_lucas_even_sq_odd_div_pow_zero_two`,
  `tsum_lucas_even_sq_odd_div_pow_zero_two_ne`,
  `exists_not_hasSum_lucas_even_sq_odd_div_pow`: squared even-indexed Lucas arctangent series
  for `m = 0` (`1 + √2 < z`) and `1 ≤ m` (`φ ^ (4m) < z`), and the `(m, z) = (0, 2)`
  counterexample.
* `hasSum_fib_odd_sq_odd_div_pow_real_of_pos`, `tsum_fib_odd_sq_odd_div_pow_real_of_pos`:
  squared odd-indexed Fibonacci arctangent series for `F_{(2m + 1)(2n + 1)} ^ 2` under
  denominator positivity.

## Source correspondence

* `main.tex` (Section 3, lines 387--446):
  * `\label{Bal_quad}` (lines 389--399) — `hasSum_balancingPoly_sq_odd_div_pow`,
    `tsum_balancingPoly_sq_odd_div_pow`, `hasSum_balancingPoly_sq_odd_div_pow_real`, and
    `tsum_balancingPoly_sq_odd_div_pow_real`.
  * `\label{LucBal_quad}` (lines 400--404) — repaired by
    `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan`,
    `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`, and
    `hasSum_lucasBalancingPoly_sq_odd_div_pow_real`, with counterexample
    `not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample`.
  * Eqs. (36)--(37) (lines 437--446) — `hasSum_fib_even_sq_odd_div_pow`,
    `hasSum_fib_even_sq_odd_div_pow_real`, `hasSum_lucas_even_sq_odd_div_pow_real_of_pos`,
    `hasSum_lucas_even_sq_odd_div_pow_real`, `hasSum_lucas_even_sq_odd_div_pow_real_zero`, and
    counterexample `not_hasSum_lucas_even_sq_odd_div_pow_zero_two`.
  * Odd-index squared Fibonacci specialization (`x = √5 / 6 * F_{2m + 1}`, preparing
    `\label{cas2}` and `\label{cas2_1}`) — `hasSum_fib_odd_sq_odd_div_pow_real_of_pos` and
    `tsum_fib_odd_sq_odd_div_pow_real_of_pos`.

## Formalization Notes

* In `main.tex` (Section 3, lines
  400--404), the identity for `∑ (-1) ^ n / (2n + 1) * C_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` is
  stated for all `x > 1 / 3` and `z > λ₁(x) ^ 2` with a single `arctan` on the right-hand side.
  While the two-arctangent sum `(1 / 4) * (arctan u₁ + arctan u₂)` holds unconditionally for all
  `1 / 3 < x` and `λ₁(x) ^ 2 < ‖z‖` (`hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan`), the
  real single-arctangent formula requires `u₁ * u₂ < 1`, i.e.
  `z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1 > 0`
  (`hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`). When `1 / 3 < x < (1 + √5) / (6 * √2)`,
  this denominator can be nonpositive for `z > λ₁(x) ^ 2`: at `(x, z) = (3 / 8, 11 / 4)`, we have
  `1 / 3 < 3 / 8` and `λ₁(3 / 8) ^ 2 < 11 / 4`, yet the series sums to a value strictly greater
  than `π / 8 > 0` while the right-hand side evaluates to a negative arctangent
  (`not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample`). The single-arctangent formula
  holds for all `z > λ₁(x) ^ 2` whenever `(1 + √5) / (6 * √2) ≤ x`
  (`hasSum_lucasBalancingPoly_sq_odd_div_pow_real`).
* In `main.tex` (Section 3, Eq. (37), lines 437--446), the
  specialization `x = L_{2m} / 6` in `\label{LucBal_quad}` fails at `m = 0` (`L_0 / 6 = 1 / 3`) on
  the interval `1 < z ≤ 1 + √2`: at `(m, z) = (0, 2)`, we have `φ ^ (4 * 0) = 1 < 2`, while the
  series sums to `4 * arctan (1 / 2) > π / 2 > 0` and the right-hand side is negative
  (`not_hasSum_lucas_even_sq_odd_div_pow_zero_two`). For `m = 0`, the single-arctangent identity
  holds for `1 + √2 < z` (`hasSum_lucas_even_sq_odd_div_pow_real_zero`), and for all `1 ≤ m` it
  holds for all `φ ^ (4m) < z` (`hasSum_lucas_even_sq_odd_div_pow_real`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

/-! ### Auxiliary threshold and root-division lemmas -/

section Helpers

private lemma sq_setup {x : ℝ} (hx : 1 / 3 < x) {z : ℂ} (hz : lambda1 x ^ 2 < ‖z‖) :
    1 < ‖z‖ ∧ z ≠ 0 ∧
      |lambda1 x| < ‖z / (lambda1 x : ℂ)‖ ∧
      |lambda1 x| < ‖z / (lambda2 x : ℂ)‖ ∧
      z ^ 2 + (lambda1 x : ℂ) ^ 2 ≠ 0 ∧
      z ^ 2 + (lambda2 x : ℂ) ^ 2 ≠ 0 ∧
      z ^ 2 - (lambda1 x : ℂ) ^ 2 ≠ 0 ∧
      z ^ 2 - (lambda2 x : ℂ) ^ 2 ≠ 0 ∧
      ‖2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda1 x) * z / (z ^ 2 + (lambda1 x : ℂ) ^ 2)‖ < 1 ∧
      ‖2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda2 x) * z / (z ^ 2 + (lambda2 x : ℂ) ^ 2)‖ < 1 := by
  have h1gt : 1 < lambda1 x := one_lt_lambda1 hx
  have h1pos : 0 < lambda1 x := lambda1_pos hx.le
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have h2lt : lambda2 x < 1 := lambda2_lt_one hx
  have hmul : lambda1 x * lambda2 x = 1 := lambda1_mul_lambda2 hx.le
  have hdiff : 2 * √(9 * x ^ 2 - 1) = lambda1 x - lambda2 x := (lambda1_sub_lambda2 x).symm
  have h1sq : 1 < lambda1 x ^ 2 := by nlinarith
  have hz1 : 1 < ‖z‖ := h1sq.trans hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz1).ne'
  have h1abs : |lambda1 x| = lambda1 x := abs_of_pos h1pos
  have hz_div1 : |lambda1 x| < ‖z / (lambda1 x : ℂ)‖ := by
    rw [h1abs, norm_div, Complex.norm_real, Real.norm_eq_abs, h1abs, lt_div_iff₀ h1pos, ← sq]
    exact hz
  have hz_div2 : |lambda1 x| < ‖z / (lambda2 x : ℂ)‖ := by
    rw [h1abs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pos,
      ← lambda1_inv hx.le, div_inv_eq_mul]
    nlinarith
  have htri1 : ‖z ^ 2‖ ≤ ‖z ^ 2 + (lambda1 x : ℂ) ^ 2‖ + ‖(lambda1 x : ℂ) ^ 2‖ := by
    calc
      ‖z ^ 2‖ = ‖(z ^ 2 + (lambda1 x : ℂ) ^ 2) - (lambda1 x : ℂ) ^ 2‖ := by
        congr 1; ring
      _ ≤ ‖z ^ 2 + (lambda1 x : ℂ) ^ 2‖ + ‖(lambda1 x : ℂ) ^ 2‖ := norm_sub_le _ _
  have htri2 : ‖z ^ 2‖ ≤ ‖z ^ 2 + (lambda2 x : ℂ) ^ 2‖ + ‖(lambda2 x : ℂ) ^ 2‖ := by
    calc
      ‖z ^ 2‖ = ‖(z ^ 2 + (lambda2 x : ℂ) ^ 2) - (lambda2 x : ℂ) ^ 2‖ := by
        congr 1; ring
      _ ≤ ‖z ^ 2 + (lambda2 x : ℂ) ^ 2‖ + ‖(lambda2 x : ℂ) ^ 2‖ := norm_sub_le _ _
  have hl1 : ‖(lambda1 x : ℂ) ^ 2‖ = lambda1 x ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pos]
  have hl2 : ‖(lambda2 x : ℂ) ^ 2‖ = lambda2 x ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pos]
  rw [norm_pow, hl1] at htri1
  rw [norm_pow, hl2] at htri2
  have hbd1 : (lambda1 x ^ 2 - 1) * ‖z‖ < ‖z ^ 2 + (lambda1 x : ℂ) ^ 2‖ := by nlinarith
  have hbd2 : (1 - lambda2 x ^ 2) * ‖z‖ < ‖z ^ 2 + (lambda2 x : ℂ) ^ 2‖ := by nlinarith
  have hpos1 : 0 < ‖z ^ 2 + (lambda1 x : ℂ) ^ 2‖ := by nlinarith
  have hpos2 : 0 < ‖z ^ 2 + (lambda2 x : ℂ) ^ 2‖ := by nlinarith
  have hadd1_ne : z ^ 2 + (lambda1 x : ℂ) ^ 2 ≠ 0 := norm_ne_zero_iff.mp hpos1.ne'
  have hadd2_ne : z ^ 2 + (lambda2 x : ℂ) ^ 2 ≠ 0 := norm_ne_zero_iff.mp hpos2.ne'
  have hsub1_ne : z ^ 2 - (lambda1 x : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, hl1] at hn
    nlinarith
  have hsub2_ne : z ^ 2 - (lambda2 x : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, hl2] at hn
    nlinarith
  have hnum1 : ‖2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda1 x) * z‖ = (lambda1 x ^ 2 - 1) * ‖z‖ := by
    have hcoeff : 2 * √(9 * x ^ 2 - 1) * lambda1 x = lambda1 x ^ 2 - 1 := by
      rw [hdiff]; linear_combination -hmul
    have hcast : 2 * (√(9 * x ^ 2 - 1) : ℂ) * (lambda1 x : ℂ) = ((lambda1 x ^ 2 - 1 : ℝ) : ℂ) := by
      exact_mod_cast hcoeff
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  have hnum2 : ‖2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda2 x) * z‖ = (1 - lambda2 x ^ 2) * ‖z‖ := by
    have hcoeff : 2 * √(9 * x ^ 2 - 1) * lambda2 x = 1 - lambda2 x ^ 2 := by
      rw [hdiff]; linear_combination hmul
    have hcast : 2 * (√(9 * x ^ 2 - 1) : ℂ) * (lambda2 x : ℂ) = ((1 - lambda2 x ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hcoeff
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  exact ⟨hz1, hz0, hz_div1, hz_div2, hadd1_ne, hadd2_ne, hsub1_ne, hsub2_ne,
    by rw [norm_div, hnum1, div_lt_one hpos1]; exact hbd1,
    by rw [norm_div, hnum2, div_lt_one hpos2]; exact hbd2⟩

private lemma norm_real_gt_of_lt {a z : ℝ} (ha : 0 ≤ a) (hz : a < z) : a < ‖(z : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt ha hz)]
  exact hz

private lemma one_third_lt_threshold : (1 / 3 : ℝ) < (1 + √5) / (6 * √2) := by
  have hs5 : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ((1 / 3 : ℝ)) ^ 2 < ((1 + √5) / (6 * √2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, hs2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hpos : 0 < (1 + √5) / (6 * √2) := by positivity
  nlinarith

private lemma threshold_le_half : (1 + √5) / (6 * √2) ≤ 1 / 2 := by
  have hs5 : √5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : 1 + √5 < 3 * √2 := by
    have hsq : (1 + √5) ^ 2 < (3 * √2) ^ 2 := by
      have hs5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma lucasBalancing_den_pos_of_threshold {x z : ℝ}
    (hx : (1 + √5) / (6 * √2) ≤ x) (hz : lambda1 x ^ 2 < z) :
    0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1 := by
  have hx' : 1 / 3 < x := one_third_lt_threshold.trans_le hx
  have h1gt : 1 < lambda1 x := one_lt_lambda1 hx'
  have h2pos : 0 < lambda2 x := lambda2_pos hx'.le
  have h2lt : lambda2 x < 1 := lambda2_lt_one hx'
  have hmul : lambda1 x * lambda2 x = 1 := lambda1_mul_lambda2 hx'.le
  have hsq_sum : lambda1 x ^ 2 + lambda2 x ^ 2 = 36 * x ^ 2 - 2 :=
    lambda1_sq_add_lambda2_sq hx'.le
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_sq : 3 + √5 ≤ 36 * x ^ 2 := by
    have hpow : ((1 + √5) / (6 * √2)) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    rw [div_pow, mul_pow, hs2] at hpow
    linear_combination 36 * hpow - hs5 / 2
  have hpoly : 0 ≤ (36 * x ^ 2) ^ 2 - 6 * (36 * x ^ 2) + 4 := by
    have hsq : 5 ≤ (36 * x ^ 2 - 3) ^ 2 := by
      rw [← hs5]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg 5) (by linarith) 2
    linarith
  have hpow4 : lambda1 x ^ 4 + lambda2 x ^ 4 - 2 * (36 * x ^ 2 - 1) =
      (36 * x ^ 2) ^ 2 - 6 * (36 * x ^ 2) + 4 := by
    have h12 : (lambda1 x ^ 2 + lambda2 x ^ 2) ^ 2 = (36 * x ^ 2 - 2) ^ 2 := by rw [hsq_sum]
    linear_combination h12 - 2 * (lambda1 x * lambda2 x + 1) * hmul
  have hlam4_gt : 36 * x ^ 2 - 1 < lambda1 x ^ 4 := by
    have h24 : lambda2 x ^ 4 < 1 := pow_lt_one₀ h2pos.le h2lt (by norm_num)
    have h14 : 1 < lambda1 x ^ 4 := one_lt_pow₀ h1gt (by norm_num)
    linarith
  have hat : 0 ≤ (lambda1 x ^ 4) ^ 2 - 2 * (36 * x ^ 2 - 1) * lambda1 x ^ 4 + 1 := by
    have hnn : 0 ≤ lambda1 x ^ 4 * (lambda1 x ^ 4 + lambda2 x ^ 4 - 2 * (36 * x ^ 2 - 1)) :=
      mul_nonneg (by positivity) (by linarith)
    have hmul4 : (lambda1 x * lambda2 x) ^ 4 = 1 := by rw [hmul, one_pow]
    linear_combination hnn + hmul4
  have hz4 : lambda1 x ^ 4 < z ^ 2 := by
    have h12_pos : 0 ≤ lambda1 x ^ 2 := sq_nonneg _
    nlinarith
  have hdiff : (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) -
      ((lambda1 x ^ 4) ^ 2 - 2 * (36 * x ^ 2 - 1) * lambda1 x ^ 4 + 1) =
      (z ^ 2 - lambda1 x ^ 4) * (z ^ 2 + lambda1 x ^ 4 - 2 * (36 * x ^ 2 - 1)) := by ring
  have hpos_prod : 0 < (z ^ 2 - lambda1 x ^ 4) * (z ^ 2 + lambda1 x ^ 4 - 2 * (36 * x ^ 2 - 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

end Helpers

/-! ### General squared balancing polynomial series -/

section BalancingSquared

/-- Complex arctangent series with squared odd-index balancing polynomial coefficients
`B_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` for `1 / 3 < x` and `λ₁(x) ^ 2 < ‖z‖`. -/
theorem hasSum_balancingPoly_sq_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : lambda1 x ^ 2 < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)))
      (1 / (4 * (9 * ↑x ^ 2 - 1)) *
        Complex.arctan
          (4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
            (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1))) := by
  obtain ⟨_, hz0, hz1, hz2, hadd1_ne, hadd2_ne, _, _, hw1, hw2⟩ := sq_setup hx hz
  have h1ne : (lambda1 x : ℂ) ≠ 0 := by exact_mod_cast (lambda1_pos hx.le).ne'
  have h2ne : (lambda2 x : ℂ) ≠ 0 := by exact_mod_cast (lambda2_pos hx.le).ne'
  have hx9 : 0 < 9 * x ^ 2 - 1 := by nlinarith
  have hsqrt_sq : (√(9 * x ^ 2 - 1) : ℂ) ^ 2 = 9 * ↑x ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt hx9.le
  have hsqrt_ne : (2 * (√(9 * x ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  set w₁ : ℂ := 2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda1 x) * z / (z ^ 2 + (lambda1 x : ℂ) ^ 2)
  set w₂ : ℂ := 2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda2 x) * z / (z ^ 2 + (lambda2 x : ℂ) ^ 2)
  have hsum1 := hasSum_balancingPoly_odd_div_pow hx hz1
  have hsum2 := hasSum_balancingPoly_odd_div_pow hx hz2
  have hsub := (hsum1.sub hsum2).mul_left (1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)))
  have harg1 : 2 * ↑√(9 * x ^ 2 - 1) * (z / ↑(lambda1 x)) / ((z / ↑(lambda1 x)) ^ 2 + 1) = w₁ := by
    dsimp [w₁]; field_simp [h1ne, hadd1_ne]
  have harg2 : 2 * ↑√(9 * x ^ 2 - 1) * (z / ↑(lambda2 x)) / ((z / ↑(lambda2 x)) ^ 2 + 1) = w₂ := by
    dsimp [w₂]; field_simp [h2ne, hadd2_ne]
  have hmul_c : (lambda1 x : ℂ) * lambda2 x = 1 := by
    exact_mod_cast lambda1_mul_lambda2 hx.le
  have hdiff_c : (lambda1 x : ℂ) - lambda2 x = 2 * ↑√(9 * x ^ 2 - 1) := by
    exact_mod_cast lambda1_sub_lambda2 x
  have hsqsum_c : (lambda1 x : ℂ) ^ 2 + (lambda2 x : ℂ) ^ 2 = 36 * ↑x ^ 2 - 2 := by
    exact_mod_cast lambda1_sq_add_lambda2_sq hx.le
  have hw_sub :
      w₁ - w₂ = 4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
        ((z ^ 2 + (lambda1 x : ℂ) ^ 2) * (z ^ 2 + (lambda2 x : ℂ) ^ 2)) := by
    dsimp [w₁, w₂]
    rw [div_sub_div _ _ hadd1_ne hadd2_ne]
    congr 1
    calc
      2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda1 x) * z * (z ^ 2 + (lambda2 x : ℂ) ^ 2) -
          (z ^ 2 + (lambda1 x : ℂ) ^ 2) * (2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda2 x) * z)
        = 2 * ↑√(9 * x ^ 2 - 1) * z *
            (((lambda1 x : ℂ) - lambda2 x) * z ^ 2 -
              (lambda1 x : ℂ) * lambda2 x * ((lambda1 x : ℂ) - lambda2 x)) := by ring
      _ = 2 * ↑√(9 * x ^ 2 - 1) * z *
            (2 * ↑√(9 * x ^ 2 - 1) * z ^ 2 - 1 * (2 * ↑√(9 * x ^ 2 - 1))) := by
          rw [hdiff_c, hmul_c]
      _ = 4 * (√(9 * x ^ 2 - 1) : ℂ) ^ 2 * z * (z ^ 2 - 1) := by ring
      _ = 4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) := by rw [hsqrt_sq]
  have hw_den :
      1 + w₁ * w₂ = (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1) /
        ((z ^ 2 + (lambda1 x : ℂ) ^ 2) * (z ^ 2 + (lambda2 x : ℂ) ^ 2)) := by
    dsimp [w₁, w₂]
    have hprod_ne : (z ^ 2 + (lambda1 x : ℂ) ^ 2) * (z ^ 2 + (lambda2 x : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero hadd1_ne hadd2_ne
    rw [div_mul_div_comm, one_add_div hprod_ne]
    congr 1
    calc
      (z ^ 2 + (lambda1 x : ℂ) ^ 2) * (z ^ 2 + (lambda2 x : ℂ) ^ 2) +
          2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda1 x) * z *
            (2 * ↑√(9 * x ^ 2 - 1) * ↑(lambda2 x) * z)
        = z ^ 4 +
            ((lambda1 x : ℂ) ^ 2 + (lambda2 x : ℂ) ^ 2 +
              4 * (√(9 * x ^ 2 - 1) : ℂ) ^ 2 * ((lambda1 x : ℂ) * lambda2 x)) * z ^ 2 +
            ((lambda1 x : ℂ) * lambda2 x) ^ 2 := by ring
      _ = z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1 := by
          rw [hsqsum_c, hsqrt_sq, hmul_c]; ring
  have hrat :
      (w₁ - w₂) / (1 + w₁ * w₂) =
        4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
          (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1) := by
    rw [hw_sub, hw_den, div_div_div_cancel_right₀ (mul_ne_zero hadd1_ne hadd2_ne)]
  have hlim :
      1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) *
          (1 / (2 * ↑√(9 * x ^ 2 - 1)) *
              Complex.arctan
                (2 * ↑√(9 * x ^ 2 - 1) * (z / ↑(lambda1 x)) / ((z / ↑(lambda1 x)) ^ 2 + 1)) -
            1 / (2 * ↑√(9 * x ^ 2 - 1)) *
              Complex.arctan
                (2 * ↑√(9 * x ^ 2 - 1) * (z / ↑(lambda2 x)) / ((z / ↑(lambda2 x)) ^ 2 + 1))) =
        1 / (4 * (9 * ↑x ^ 2 - 1)) *
          Complex.arctan
            (4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
              (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1)) := by
    rw [harg1, harg2, ← mul_sub, complex_arctan_sub_of_norm_lt_one hw1 hw2, hrat,
      ← mul_assoc]
    congr 1
    calc
      1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) * (1 / (2 * ↑√(9 * x ^ 2 - 1)))
        = 1 / (4 * (√(9 * x ^ 2 - 1) : ℂ) ^ 2) := by ring
      _ = 1 / (4 * (9 * ↑x ^ 2 - 1)) := by rw [hsqrt_sq]
  rw [hlim] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hb := eval_balancingPoly_eq_binet hx (2 * n + 1)
  rw [lambda1_sub_lambda2] at hb
  have hbin : (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) =
      ((lambda1 x : ℂ) ^ (2 * n + 1) - (lambda2 x : ℂ) ^ (2 * n + 1)) /
        (2 * ↑√(9 * x ^ 2 - 1)) := by exact_mod_cast hb
  rw [div_pow, div_pow]
  have hpow1 : (lambda1 x : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ h1ne
  have hpow2 : (lambda2 x : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ h2ne
  symm
  calc
    1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) *
        ((-1 : ℂ) ^ n / ↑(2 * n + 1) *
            (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) /
              (z ^ (2 * n + 1) / ↑(lambda1 x) ^ (2 * n + 1))) -
          (-1 : ℂ) ^ n / ↑(2 * n + 1) *
            (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) /
              (z ^ (2 * n + 1) / ↑(lambda2 x) ^ (2 * n + 1))))
      = (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          ((((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) *
            (((lambda1 x : ℂ) ^ (2 * n + 1) - (lambda2 x : ℂ) ^ (2 * n + 1)) /
              (2 * ↑√(9 * x ^ 2 - 1))) / z ^ (2 * n + 1)) := by
          field_simp [hsqrt_ne, hpow1, hpow2]
    _ = (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)) := by
          rw [← hbin]; push_cast; ring

/-- Complex `tsum` form of `hasSum_balancingPoly_sq_odd_div_pow`. -/
theorem tsum_balancingPoly_sq_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : lambda1 x ^ 2 < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      1 / (4 * (9 * ↑x ^ 2 - 1)) *
        Complex.arctan
          (4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
            (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_balancingPoly_sq_odd_div_pow hx hz).tsum_eq

/-- Real arctangent series with squared odd-index balancing polynomial coefficients
`B_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` for `1 / 3 < x` and `λ₁(x) ^ 2 < z`. -/
theorem hasSum_balancingPoly_sq_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((balancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)))
      (1 / (4 * (9 * x ^ 2 - 1)) *
        Real.arctan
          (4 * (9 * x ^ 2 - 1) * z * (z ^ 2 - 1) /
            (z ^ 4 + 6 * (12 * x ^ 2 - 1) * z ^ 2 + 1))) := by
  refine real_hasSum_of_complex ?_
  have hc := hasSum_balancingPoly_sq_odd_div_pow hx (norm_real_gt_of_lt (sq_nonneg _) hz)
  push_cast [Complex.ofReal_arctan] at hc ⊢
  exact hc

/-- Real `tsum` form of `hasSum_balancingPoly_sq_odd_div_pow_real`. -/
theorem tsum_balancingPoly_sq_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((balancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)) =
      1 / (4 * (9 * x ^ 2 - 1)) *
        Real.arctan
          (4 * (9 * x ^ 2 - 1) * z * (z ^ 2 - 1) /
            (z ^ 4 + 6 * (12 * x ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_balancingPoly_sq_odd_div_pow_real hx hz).tsum_eq

end BalancingSquared

/-! ### General squared Lucas-balancing polynomial series, erratum, and repairs -/

section LucasBalancingSquared

/-- Unconditional complex two-arctangent series with squared odd-index Lucas-balancing polynomial
coefficients `C_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` for `1 / 3 < x` and `λ₁(x) ^ 2 < ‖z‖`. -/
theorem hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : lambda1 x ^ 2 < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)))
      ((1 / 4 : ℂ) *
        (Complex.arctan (6 * ↑x * ↑(lambda1 x) * z / (z ^ 2 - ↑(lambda1 x) ^ 2)) +
          Complex.arctan (6 * ↑x * ↑(lambda2 x) * z / (z ^ 2 - ↑(lambda2 x) ^ 2)))) := by
  obtain ⟨_, _, hz1, hz2, _, _, hsub1_ne, hsub2_ne, _, _⟩ := sq_setup hx hz
  have h1ne : (lambda1 x : ℂ) ≠ 0 := by exact_mod_cast (lambda1_pos hx.le).ne'
  have h2ne : (lambda2 x : ℂ) ≠ 0 := by exact_mod_cast (lambda2_pos hx.le).ne'
  have hsum1 := hasSum_lucasBalancingPoly_odd_div_pow hx hz1
  have hsum2 := hasSum_lucasBalancingPoly_odd_div_pow hx hz2
  have hadd := (hsum1.add hsum2).mul_left (1 / 2 : ℂ)
  have harg1 :
      6 * ↑x * (z / ↑(lambda1 x)) / ((z / ↑(lambda1 x)) ^ 2 - 1) =
        6 * ↑x * ↑(lambda1 x) * z / (z ^ 2 - ↑(lambda1 x) ^ 2) := by
    field_simp [h1ne, hsub1_ne]
  have harg2 :
      6 * ↑x * (z / ↑(lambda2 x)) / ((z / ↑(lambda2 x)) ^ 2 - 1) =
        6 * ↑x * ↑(lambda2 x) * z / (z ^ 2 - ↑(lambda2 x) ^ 2) := by
    field_simp [h2ne, hsub2_ne]
  have hlim :
      (1 / 2 : ℂ) *
          ((1 / 2 : ℂ) *
              Complex.arctan (6 * ↑x * (z / ↑(lambda1 x)) / ((z / ↑(lambda1 x)) ^ 2 - 1)) +
            (1 / 2 : ℂ) *
              Complex.arctan (6 * ↑x * (z / ↑(lambda2 x)) / ((z / ↑(lambda2 x)) ^ 2 - 1))) =
        (1 / 4 : ℂ) *
          (Complex.arctan (6 * ↑x * ↑(lambda1 x) * z / (z ^ 2 - ↑(lambda1 x) ^ 2)) +
            Complex.arctan (6 * ↑x * ↑(lambda2 x) * z / (z ^ 2 - ↑(lambda2 x) ^ 2))) := by
    rw [harg1, harg2]; ring
  rw [hlim] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  have hbin : (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) =
      ((lambda1 x : ℂ) ^ (2 * n + 1) + (lambda2 x : ℂ) ^ (2 * n + 1)) / 2 := by
    exact_mod_cast eval_lucasBalancingPoly_eq_binet hx.le (2 * n + 1)
  rw [div_pow, div_pow]
  have hpow1 : (lambda1 x : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ h1ne
  have hpow2 : (lambda2 x : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ h2ne
  symm
  calc
    (1 / 2 : ℂ) *
        ((-1 : ℂ) ^ n / ↑(2 * n + 1) *
            (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) /
              (z ^ (2 * n + 1) / ↑(lambda1 x) ^ (2 * n + 1))) +
          (-1 : ℂ) ^ n / ↑(2 * n + 1) *
            (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) /
              (z ^ (2 * n + 1) / ↑(lambda2 x) ^ (2 * n + 1))))
      = (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          ((((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) *
            (((lambda1 x : ℂ) ^ (2 * n + 1) + (lambda2 x : ℂ) ^ (2 * n + 1)) / 2) /
              z ^ (2 * n + 1)) := by
          field_simp [hpow1, hpow2]
    _ = (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)) := by
          rw [← hbin]; push_cast; ring

/-- Complex `tsum` form of `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_two_arctan {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : lambda1 x ^ 2 < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      (1 / 4 : ℂ) *
        (Complex.arctan (6 * ↑x * ↑(lambda1 x) * z / (z ^ 2 - ↑(lambda1 x) ^ 2)) +
          Complex.arctan (6 * ↑x * ↑(lambda2 x) * z / (z ^ 2 - ↑(lambda2 x) ^ 2))) :=
  (hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan hx hz).tsum_eq

/-- Unconditional real two-arctangent series with squared odd-index Lucas-balancing polynomial
coefficients `C_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` for `1 / 3 < x` and `λ₁(x) ^ 2 < z`. -/
theorem hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)))
      ((1 / 4 : ℝ) *
        (Real.arctan (6 * x * lambda1 x * z / (z ^ 2 - lambda1 x ^ 2)) +
          Real.arctan (6 * x * lambda2 x * z / (z ^ 2 - lambda2 x ^ 2)))) := by
  refine real_hasSum_of_complex ?_
  have hc := hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan hx
    (norm_real_gt_of_lt (sq_nonneg _) hz)
  push_cast [Complex.ofReal_arctan] at hc ⊢
  exact hc

/-- Real `tsum` form of `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)) =
      (1 / 4 : ℝ) *
        (Real.arctan (6 * x * lambda1 x * z / (z ^ 2 - lambda1 x ^ 2)) +
          Real.arctan (6 * x * lambda2 x * z / (z ^ 2 - lambda2 x ^ 2))) :=
  (hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real hx hz).tsum_eq

/-- Degenerate `x = 1 / 3` real squared Lucas-balancing series for `1 < z`: since
`C_{2n + 1}(1 / 3) = 1`, the series evaluates to `arctan (1 / z)`. -/
theorem hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third {z : ℝ} (hz : 1 < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval (1 / 3 : ℝ) ^ 2 / z ^ (2 * n + 1)))
      (Real.arctan (1 / z)) := by
  have hzpos : 0 < z := zero_lt_one.trans hz
  have hw : ‖((1 / z : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hzpos]
    exact inv_lt_one_of_one_lt₀ hz
  have hc := Complex.hasSum_arctan hw
  rw [← Complex.ofReal_arctan] at hc
  refine real_hasSum_of_complex (hc.congr_fun fun n ↦ ?_)
  rw [eval_lucasBalancingPoly_one_third, one_pow]
  push_cast
  rw [div_pow, one_pow]
  ring

/-- `tsum` form of `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_real_one_third {z : ℝ} (hz : 1 < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval (1 / 3 : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      Real.arctan (1 / z) :=
  (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third hz).tsum_eq

private lemma lucasBalancing_two_arctan_combine {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) :
    let u₁ := 6 * x * lambda1 x * z / (z ^ 2 - lambda1 x ^ 2)
    let u₂ := 6 * x * lambda2 x * z / (z ^ 2 - lambda2 x ^ 2)
    0 < u₁ ∧ 0 < u₂ ∧
      1 - u₁ * u₂ =
        (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) /
          ((z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2)) ∧
      (u₁ + u₂) / (1 - u₁ * u₂) =
        36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) ∧
      0 < (z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2) := by
  intro u₁ u₂
  have h1gt : 1 < lambda1 x := one_lt_lambda1 hx
  have h1pos : 0 < lambda1 x := lambda1_pos hx.le
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have h2lt : lambda2 x < 1 := lambda2_lt_one hx
  have hz1 : 1 < z := (by nlinarith : 1 < lambda1 x ^ 2).trans hz
  have hden1 : 0 < z ^ 2 - lambda1 x ^ 2 := by nlinarith
  have hden2 : 0 < z ^ 2 - lambda2 x ^ 2 := by nlinarith
  have hu1 : 0 < u₁ := div_pos (by positivity) hden1
  have hu2 : 0 < u₂ := div_pos (by positivity) hden2
  have hadd : lambda1 x + lambda2 x = 6 * x := lambda1_add_lambda2 x
  have hmul : lambda1 x * lambda2 x = 1 := lambda1_mul_lambda2 hx.le
  have hsq : lambda1 x ^ 2 + lambda2 x ^ 2 = 36 * x ^ 2 - 2 := lambda1_sq_add_lambda2_sq hx.le
  have hprod_den :
      1 - u₁ * u₂ =
        (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) /
          ((z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2)) := by
    dsimp [u₁, u₂]
    have hne : (z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2) ≠ 0 :=
      mul_ne_zero hden1.ne' hden2.ne'
    rw [div_mul_div_comm, one_sub_div hne]
    congr 1
    calc
      (z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2) -
          6 * x * lambda1 x * z * (6 * x * lambda2 x * z)
        = z ^ 4 - ((lambda1 x ^ 2 + lambda2 x ^ 2) + 36 * x ^ 2 * (lambda1 x * lambda2 x)) * z ^ 2 +
            (lambda1 x * lambda2 x) ^ 2 := by ring
      _ = z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1 := by rw [hsq, hmul]; ring
  have hsum_num :
      u₁ + u₂ =
        36 * x ^ 2 * z * (z ^ 2 - 1) / ((z ^ 2 - lambda1 x ^ 2) * (z ^ 2 - lambda2 x ^ 2)) := by
    dsimp [u₁, u₂]
    rw [div_add_div _ _ hden1.ne' hden2.ne']
    congr 1
    calc
      6 * x * lambda1 x * z * (z ^ 2 - lambda2 x ^ 2) +
          (z ^ 2 - lambda1 x ^ 2) * (6 * x * lambda2 x * z)
        = 6 * x * z * ((lambda1 x + lambda2 x) * z ^ 2 -
            (lambda1 x * lambda2 x) * (lambda1 x + lambda2 x)) := by ring
      _ = 36 * x ^ 2 * z * (z ^ 2 - 1) := by rw [hadd, hmul]; ring
  have hquot :
      (u₁ + u₂) / (1 - u₁ * u₂) =
        36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) := by
    rw [hsum_num, hprod_den, div_div_div_cancel_right₀ (mul_ne_zero hden1.ne' hden2.ne')]
  exact ⟨hu1, hu2, hprod_den, hquot, mul_pos hden1 hden2⟩

/-- Sharp single-arctangent repair for the squared Lucas-balancing polynomial series under the
exact positivity condition `0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1`. -/
theorem hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) (hden : 0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)))
      ((1 / 4 : ℝ) *
        Real.arctan
          (36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1))) := by
  have htwo := hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real hx hz
  obtain ⟨_, _, hprod, hquot, hpos_den⟩ := lucasBalancing_two_arctan_combine hx hz
  have hu_lt :
      (6 * x * lambda1 x * z / (z ^ 2 - lambda1 x ^ 2)) *
          (6 * x * lambda2 x * z / (z ^ 2 - lambda2 x ^ 2)) < 1 := by
    linarith [div_pos hden hpos_den]
  rw [Real.arctan_add hu_lt, hquot] at htwo
  exact htwo

/-- `tsum` form of `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x ^ 2 < z) (hden : 0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)) =
      (1 / 4 : ℝ) *
        Real.arctan
          (36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos hx hz hden).tsum_eq

/-- Unconditional single-arctangent identity for the squared Lucas-balancing polynomial series
whenever `(1 + √5) / (6 * √2) ≤ x` and `λ₁(x) ^ 2 < z`. -/
theorem hasSum_lucasBalancingPoly_sq_odd_div_pow_real {x z : ℝ}
    (hx : (1 + √5) / (6 * √2) ≤ x) (hz : lambda1 x ^ 2 < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)))
      ((1 / 4 : ℝ) *
        Real.arctan
          (36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1))) :=
  hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos (one_third_lt_threshold.trans_le hx) hz
    (lucasBalancing_den_pos_of_threshold hx hz)

/-- `tsum` form of `hasSum_lucasBalancingPoly_sq_odd_div_pow_real`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_real {x z : ℝ}
    (hx : (1 + √5) / (6 * √2) ≤ x) (hz : lambda1 x ^ 2 < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)) =
      (1 / 4 : ℝ) *
        Real.arctan
          (36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_lucasBalancingPoly_sq_odd_div_pow_real hx hz).tsum_eq

/-- The rational counterexample pair `(x, z) = (3 / 8, 11 / 4)` satisfies both standing domain
inequalities `1 / 3 < x` and `λ₁(x) ^ 2 < z`. -/
theorem lucasBalancingPoly_sq_counterexample_admissible :
    (1 / 3 : ℝ) < 3 / 8 ∧ lambda1 (3 / 8) ^ 2 < 11 / 4 := by
  refine ⟨by norm_num, ?_⟩
  have hlam : lambda1 (3 / 8) = (9 + √17) / 8 := by
    rw [lambda1_def]
    have hrad : 9 * (3 / 8 : ℝ) ^ 2 - 1 = 17 / 64 := by norm_num
    rw [hrad, Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have hs17_sq : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs17_lt : 9 * √17 < 39 := by
    have hsq : (9 * √17) ^ 2 < 39 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 17]
  rw [hlam]
  nlinarith

/-- Explicit rational counterexample at `(x, z) = (3 / 8, 11 / 4)` showing that the unrestricted
single-arctangent formula for `C_{2n + 1}(x) ^ 2 / z ^ (2n + 1)` fails for
`1 / 3 < x < (1 + √5) / (6 * √2)`: the series sums to a value strictly greater than `π / 8 > 0`,
whereas the single-arctangent right-hand side is negative. -/
theorem not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample :
    ¬ HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval (3 / 8) ^ 2 / (11 / 4 : ℝ) ^ (2 * n + 1)))
      ((1 / 4 : ℝ) *
        Real.arctan
          (36 * (3 / 8 : ℝ) ^ 2 * (11 / 4) * ((11 / 4) ^ 2 - 1) /
            ((11 / 4) ^ 4 - 2 * (36 * (3 / 8) ^ 2 - 1) * (11 / 4) ^ 2 + 1))) := by
  obtain ⟨hx, hz⟩ := lucasBalancingPoly_sq_counterexample_admissible
  have htwo := hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real hx hz
  obtain ⟨hu1, hu2, hprod, _, hpos_den⟩ := lucasBalancing_two_arctan_combine hx hz
  have hden_neg :
      (11 / 4 : ℝ) ^ 4 - 2 * (36 * (3 / 8 : ℝ) ^ 2 - 1) * (11 / 4 : ℝ) ^ 2 + 1 < 0 := by norm_num
  have hu_gt :
      1 < (6 * (3 / 8 : ℝ) * lambda1 (3 / 8) * (11 / 4) / ((11 / 4) ^ 2 - lambda1 (3 / 8) ^ 2)) *
        (6 * (3 / 8 : ℝ) * lambda2 (3 / 8) * (11 / 4) / ((11 / 4) ^ 2 - lambda2 (3 / 8) ^ 2)) := by
    have hlt := div_neg_of_neg_of_pos hden_neg hpos_den
    linarith
  set u₁ : ℝ :=
    6 * (3 / 8 : ℝ) * lambda1 (3 / 8) * (11 / 4) / ((11 / 4) ^ 2 - lambda1 (3 / 8) ^ 2)
  set u₂ : ℝ :=
    6 * (3 / 8 : ℝ) * lambda2 (3 / 8) * (11 / 4) / ((11 / 4) ^ 2 - lambda2 (3 / 8) ^ 2)
  have hinv_lt : u₁⁻¹ < u₂ := by
    rw [inv_lt_iff_one_lt_mul₀ hu1]
    exact mul_comm u₁ u₂ ▸ hu_gt
  have harc_sum : Real.pi / 2 < Real.arctan u₁ + Real.arctan u₂ := by
    have hmono := Real.arctan_strictMono hinv_lt
    rw [Real.arctan_inv_of_pos hu1] at hmono
    linarith
  have hactual_pos :
      0 < (1 / 4 : ℝ) * (Real.arctan u₁ + Real.arctan u₂) := by
    linarith [Real.pi_pos]
  have hrhs_neg :
      (1 / 4 : ℝ) *
        Real.arctan
          (36 * (3 / 8 : ℝ) ^ 2 * (11 / 4) * ((11 / 4) ^ 2 - 1) /
            ((11 / 4) ^ 4 - 2 * (36 * (3 / 8) ^ 2 - 1) * (11 / 4) ^ 2 + 1)) < 0 := by
    have harg_neg :
        36 * (3 / 8 : ℝ) ^ 2 * (11 / 4) * ((11 / 4) ^ 2 - 1) /
          ((11 / 4) ^ 4 - 2 * (36 * (3 / 8) ^ 2 - 1) * (11 / 4) ^ 2 + 1) < 0 := by norm_num
    have harc_neg : Real.arctan _ < 0 := Real.arctan_lt_zero.mpr harg_neg
    linarith
  intro hfalse
  have heq := htwo.unique hfalse
  linarith

/-- `tsum` inequality form of `not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample`. -/
theorem tsum_lucasBalancingPoly_sq_odd_div_pow_ne_counterexample :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval (3 / 8) ^ 2 / (11 / 4 : ℝ) ^ (2 * n + 1)) ≠
      (1 / 4 : ℝ) *
        Real.arctan
          (36 * (3 / 8 : ℝ) ^ 2 * (11 / 4) * ((11 / 4) ^ 2 - 1) /
            ((11 / 4) ^ 4 - 2 * (36 * (3 / 8) ^ 2 - 1) * (11 / 4) ^ 2 + 1)) := by
  obtain ⟨hx, hz⟩ := lucasBalancingPoly_sq_counterexample_admissible
  have hs := (hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real hx hz).summable
  intro heq
  exact not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample (heq ▸ hs.hasSum)

/-- Existential refutation of the unrestricted single-arctangent identity for squared
Lucas-balancing polynomials. -/
theorem exists_not_hasSum_lucasBalancingPoly_sq_odd_div_pow :
    ∃ x z : ℝ, 1 / 3 < x ∧ lambda1 x ^ 2 < z ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ n / ↑(2 * n + 1) *
            ((lucasBalancingPoly ℝ (2 * n + 1)).eval x ^ 2 / z ^ (2 * n + 1)))
        ((1 / 4 : ℝ) *
          Real.arctan
            (36 * x ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1))) :=
  ⟨3 / 8, 11 / 4, lucasBalancingPoly_sq_counterexample_admissible.1,
    lucasBalancingPoly_sq_counterexample_admissible.2,
    not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample⟩

end LucasBalancingSquared

/-! ### Even-index squared Fibonacci and Lucas series -/

section EvenFibLucasSquared

/-- Complex arctangent series with squared even-indexed Fibonacci coefficients
`F_{2m(2n + 1)} ^ 2 / z ^ (2n + 1)` for all `m : ℕ` and `φ ^ (4m) < ‖z‖`. -/
theorem hasSum_fib_even_sq_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (4 * m) < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib (2 * m * (2 * n + 1)) : ℂ) ^ 2 / z ^ (2 * n + 1)))
      ((1 / 5 : ℂ) *
        Complex.arctan
          (5 * (Nat.fib (2 * m) : ℂ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℂ) ^ 2 + 1) * z ^ 2 + 1))) := by
  cases m with
  | zero =>
    have harc0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
    simp only [Nat.fib_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_div, harc0]
    exact hasSum_zero
  | succ k =>
    set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    set x : ℝ := (Nat.lucas (2 * m) : ℝ) / 6
    have hx : 1 / 3 < x := one_third_lt_lucas_even_div_six hm
    have hlam : lambda1 x ^ 2 < ‖z‖ := by
      rw [lambda1_lucas_even_div_six, ← pow_mul, show 2 * m * 2 = 4 * m by ring]
      exact hz
    have hbase := (hasSum_balancingPoly_sq_odd_div_pow hx hlam).mul_left ((Nat.fib (2 * m) : ℂ) ^ 2)
    have hfib_ne : (Nat.fib (2 * m) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    have hL2 : (Nat.lucas (2 * m) : ℝ) ^ 2 = 5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 4 := by
      have hr : (Nat.lucas (2 * m) : ℝ) ^ 2 - 5 * (Nat.fib (2 * m) : ℝ) ^ 2 =
          4 * (-1 : ℝ) ^ (2 * m) := by
        exact_mod_cast Nat.lucas_sq_sub_five_mul_fib_sq (2 * m)
      rw [pow_mul] at hr
      norm_num at hr
      linarith
    have h49 : 4 * (9 * (x : ℂ) ^ 2 - 1) = 5 * (Nat.fib (2 * m) : ℂ) ^ 2 := by
      have hr : 4 * (9 * x ^ 2 - 1) = 5 * (Nat.fib (2 * m) : ℝ) ^ 2 := by
        dsimp [x]
        linear_combination hL2
      exact_mod_cast hr
    have h612 : 6 * (12 * (x : ℂ) ^ 2 - 1) = 2 * (5 * (Nat.fib (2 * m) : ℂ) ^ 2 + 1) := by
      have hr : 6 * (12 * x ^ 2 - 1) = 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) := by
        dsimp [x]
        linear_combination 2 * hL2
      exact_mod_cast hr
    have hlim :
        (Nat.fib (2 * m) : ℂ) ^ 2 *
            (1 / (4 * (9 * ↑x ^ 2 - 1)) *
              Complex.arctan
                (4 * (9 * ↑x ^ 2 - 1) * z * (z ^ 2 - 1) /
                  (z ^ 4 + 6 * (12 * ↑x ^ 2 - 1) * z ^ 2 + 1))) =
          (1 / 5 : ℂ) *
            Complex.arctan
              (5 * (Nat.fib (2 * m) : ℂ) ^ 2 * z * (z ^ 2 - 1) /
                (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℂ) ^ 2 + 1) * z ^ 2 + 1)) := by
      rw [h49, h612]
      field_simp [hfib_ne]
    rw [hlim] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    have hevr : (balancingPoly ℝ (2 * n + 1)).eval x =
        (Nat.fib (2 * m * (2 * n + 1)) : ℝ) / Nat.fib (2 * m) :=
      eval_lucas_div_six_balancingPoly hm (2 * n + 1)
    rw [hevr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_pow]
    field_simp [hfib_ne]

/-- Complex `tsum` form of `hasSum_fib_even_sq_odd_div_pow`. -/
theorem tsum_fib_even_sq_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (4 * m) < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * m * (2 * n + 1)) : ℂ) ^ 2 / z ^ (2 * n + 1)) =
      (1 / 5 : ℂ) *
        Complex.arctan
          (5 * (Nat.fib (2 * m) : ℂ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℂ) ^ 2 + 1) * z ^ 2 + 1)) :=
  (hasSum_fib_even_sq_odd_div_pow m hz).tsum_eq

/-- Real arctangent series with squared even-indexed Fibonacci coefficients
`F_{2m(2n + 1)} ^ 2 / z ^ (2n + 1)` for all `m : ℕ` and `φ ^ (4m) < z`. -/
theorem hasSum_fib_even_sq_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)))
      ((1 / 5 : ℝ) *
        Real.arctan
          (5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 + 1))) := by
  refine real_hasSum_of_complex ?_
  have hc := hasSum_fib_even_sq_odd_div_pow m
    (norm_real_gt_of_lt (pow_nonneg Real.goldenRatio_pos.le _) hz)
  push_cast [Complex.ofReal_arctan] at hc ⊢
  exact hc

/-- Real `tsum` form of `hasSum_fib_even_sq_odd_div_pow_real`. -/
theorem tsum_fib_even_sq_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      (1 / 5 : ℝ) *
        Real.arctan
          (5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 + 1)) :=
  (hasSum_fib_even_sq_odd_div_pow_real m hz).tsum_eq

/-- Degenerate `m = 0` squared even-indexed Lucas arctangent series, valid for `1 + √2 < z`. -/
theorem hasSum_lucas_even_sq_odd_div_pow_real_zero {z : ℝ} (hz : 1 + √2 < z) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((4 : ℝ) / z ^ (2 * n + 1)))
      (Real.arctan (4 * z * (z ^ 2 - 1) / (z ^ 4 - 6 * z ^ 2 + 1))) := by
  have hs2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hz1 : 1 < z := by linarith
  have hzpos : 0 < z := zero_lt_one.trans hz1
  have h1z_lt : 1 / z < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hz1
  have h1z_gt : (-1 : ℝ) < 1 / z := by linarith [show (0 : ℝ) < 1 / z by positivity]
  have htwo1 := Real.two_mul_arctan h1z_gt h1z_lt
  have harg1 : 2 * (1 / z) / (1 - (1 / z) ^ 2) = 2 * z / (z ^ 2 - 1) := by
    have hz2 : z ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hzpos.ne', hz2]
  rw [harg1] at htwo1
  have hz2m1 : 0 < z ^ 2 - 1 := by nlinarith
  have hquad_pos : 0 < z ^ 2 - 2 * z - 1 := by
    have hs2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : 2 < (z - 1) ^ 2 := by
      rw [← hs2sq]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    linarith
  have h2z_lt : 2 * z / (z ^ 2 - 1) < 1 := by rw [div_lt_one hz2m1]; linarith
  have h2z_gt : (-1 : ℝ) < 2 * z / (z ^ 2 - 1) := by
    linarith [div_pos (by positivity : 0 < 2 * z) hz2m1]
  have htwo2 := Real.two_mul_arctan h2z_gt h2z_lt
  have harg2 :
      2 * (2 * z / (z ^ 2 - 1)) / (1 - (2 * z / (z ^ 2 - 1)) ^ 2) =
        4 * z * (z ^ 2 - 1) / (z ^ 4 - 6 * z ^ 2 + 1) := by
    have hden_pos : 0 < z ^ 4 - 6 * z ^ 2 + 1 := by
      have hfac : z ^ 4 - 6 * z ^ 2 + 1 = (z ^ 2 - 2 * z - 1) * (z ^ 2 + 2 * z - 1) := by ring
      rw [hfac]
      exact mul_pos hquad_pos (by nlinarith)
    field_simp [hz2m1.ne', hden_pos.ne']
    ring
  rw [harg2] at htwo2
  have hfour :
      4 * Real.arctan (1 / z) = Real.arctan (4 * z * (z ^ 2 - 1) / (z ^ 4 - 6 * z ^ 2 + 1)) := by
    linarith
  have hbase := (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third hz1).mul_left (4 : ℝ)
  rw [hfour] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [eval_lucasBalancingPoly_one_third, one_pow]
  ring

/-- `tsum` form of `hasSum_lucas_even_sq_odd_div_pow_real_zero`. -/
theorem tsum_lucas_even_sq_odd_div_pow_real_zero {z : ℝ} (hz : 1 + √2 < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((4 : ℝ) / z ^ (2 * n + 1)) =
      Real.arctan (4 * z * (z ^ 2 - 1) / (z ^ 4 - 6 * z ^ 2 + 1)) :=
  (hasSum_lucas_even_sq_odd_div_pow_real_zero hz).tsum_eq

/-- Sharp squared even-indexed Lucas arctangent series under denominator positivity, valid for
all `m : ℕ` and `φ ^ (4m) < z`. -/
theorem hasSum_lucas_even_sq_odd_div_pow_real_of_pos (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z)
    (hden : 0 < z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)))
      (Real.arctan
        ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) := by
  cases m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.lucas_zero, Nat.cast_ofNat, pow_zero] at hz hden ⊢
    have hz1 : 1 < z := hz
    have hpos_p : 0 < z ^ 2 + 2 * z - 1 := by nlinarith
    have hden' : 0 < (z ^ 2 - 2 * z - 1) * (z ^ 2 + 2 * z - 1) := by
      have hfac : (z ^ 2 - 2 * z - 1) * (z ^ 2 + 2 * z - 1) =
          z ^ 4 - 2 * (2 ^ 2 - 1) * z ^ 2 + 1 := by ring
      linarith
    have hq_pos : 0 < z ^ 2 - 2 * z - 1 := pos_of_mul_pos_left hden' hpos_p.le
    have hs2_lt : √2 < z - 1 := by
      rw [Real.sqrt_lt' (by linarith)]
      linarith
    have hbase := hasSum_lucas_even_sq_odd_div_pow_real_zero (by linarith : 1 + √2 < z)
    have hrhs :
        Real.arctan (4 * z * (z ^ 2 - 1) / (z ^ 4 - 6 * z ^ 2 + 1)) =
          Real.arctan (2 ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (2 ^ 2 - 1) * z ^ 2 + 1)) := by
      congr 1; ring
    rw [← hrhs]
    exact hbase.congr_fun fun _ ↦ by norm_num
  | succ k =>
    set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    set x : ℝ := (Nat.lucas (2 * m) : ℝ) / 6
    have hx : 1 / 3 < x := one_third_lt_lucas_even_div_six hm
    have hlam : lambda1 x ^ 2 < z := by
      rw [lambda1_lucas_even_div_six, ← pow_mul, show 2 * m * 2 = 4 * m by ring]
      exact hz
    have h36 : 36 * x ^ 2 = (Nat.lucas (2 * m) : ℝ) ^ 2 := by dsimp [x]; ring
    have hden' : 0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1 := by rwa [h36]
    have hbase := (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos hx hlam hden').mul_left 4
    rw [h36] at hbase
    have hlim :
        4 * ((1 / 4 : ℝ) *
            Real.arctan
              ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
                (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) =
          Real.arctan
            ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
              (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1)) := by ring
    rw [hlim] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    rw [eval_lucas_div_six_lucasBalancingPoly m (2 * n + 1)]
    ring

/-- Real `tsum` form of `hasSum_lucas_even_sq_odd_div_pow_real_of_pos`. -/
theorem tsum_lucas_even_sq_odd_div_pow_real_of_pos (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z)
    (hden : 0 < z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      Real.arctan
        ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_lucas_even_sq_odd_div_pow_real_of_pos m hz hden).tsum_eq

/-- Unconditional squared even-indexed Lucas arctangent series for all `1 ≤ m` and
`φ ^ (4m) < z` (since `L_{2m} / 6 ≥ 1 / 2 > (1 + √5) / (6 * √2)`). -/
theorem hasSum_lucas_even_sq_odd_div_pow_real {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)))
      (Real.arctan
        ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) := by
  set x : ℝ := (Nat.lucas (2 * m) : ℝ) / 6
  have hx_half : (1 / 2 : ℝ) ≤ x := by
    have h13 := one_third_lt_lucas_even_div_six hm
    have hL3 : (3 : ℝ) ≤ Nat.lucas (2 * m) := by
      have hL_lt : 2 < Nat.lucas (2 * m) := by
        have : (2 : ℝ) < Nat.lucas (2 * m) := by linarith
        exact_mod_cast this
      exact_mod_cast Nat.succ_le_of_lt hL_lt
    dsimp [x]
    linarith
  have hx : (1 + √5) / (6 * √2) ≤ x := threshold_le_half.trans hx_half
  have hlam : lambda1 x ^ 2 < z := by
    rw [lambda1_lucas_even_div_six, ← pow_mul, show 2 * m * 2 = 4 * m by ring]
    exact hz
  exact hasSum_lucas_even_sq_odd_div_pow_real_of_pos m hz
    (by
      have hden := lucasBalancing_den_pos_of_threshold hx hlam
      have h36 : 36 * x ^ 2 = (Nat.lucas (2 * m) : ℝ) ^ 2 := by dsimp [x]; ring
      rwa [h36] at hden)

/-- Real `tsum` form of `hasSum_lucas_even_sq_odd_div_pow_real`. -/
theorem tsum_lucas_even_sq_odd_div_pow_real {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      Real.arctan
        ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_lucas_even_sq_odd_div_pow_real hm hz).tsum_eq

/-- Counterexample at `m = 0, z = 2` to the unrestricted `m ≥ 0` single-arctangent squared
even-indexed Lucas formula: although `φ ^ (4 * 0) = 1 < 2`, the series sums to
`4 * arctan (1 / 2) > π / 2 > 0`, whereas the right-hand side is negative. -/
theorem not_hasSum_lucas_even_sq_odd_div_pow_zero_two :
    ¬ HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (2 * 0 * (2 * n + 1)) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n + 1)))
      (Real.arctan
        ((Nat.lucas (2 * 0) : ℝ) ^ 2 * 2 * (2 ^ 2 - 1) /
          (2 ^ 4 - 2 * ((Nat.lucas (2 * 0) : ℝ) ^ 2 - 1) * 2 ^ 2 + 1))) := by
  have hbase :=
    (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third (z := 2) (by norm_num)).mul_left 4
  have hactual :
      HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ n / ↑(2 * n + 1) *
            ((Nat.lucas (2 * 0 * (2 * n + 1)) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n + 1)))
        (4 * Real.arctan (1 / 2)) := by
    refine hbase.congr_fun fun n ↦ ?_
    rw [eval_lucasBalancingPoly_one_third, one_pow, Nat.mul_zero, Nat.zero_mul, Nat.lucas_zero]
    norm_num
    ring
  have hs2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt_half : 1 / (1 + √2) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have harc_gt : Real.pi / 2 < 4 * Real.arctan (1 / 2) := by
    have hmono := Real.arctan_strictMono hlt_half
    rw [real_arctan_inv_one_add_sqrt_two] at hmono
    linarith
  have hrhs_neg :
      Real.arctan
        ((Nat.lucas (2 * 0) : ℝ) ^ 2 * 2 * (2 ^ 2 - 1) /
          (2 ^ 4 - 2 * ((Nat.lucas (2 * 0) : ℝ) ^ 2 - 1) * 2 ^ 2 + 1)) < 0 := by
    rw [Nat.mul_zero, Nat.lucas_zero]
    have harg :
        (2 : ℝ) ^ 2 * 2 * (2 ^ 2 - 1) / (2 ^ 4 - 2 * ((2 : ℝ) ^ 2 - 1) * 2 ^ 2 + 1) < 0 := by
      norm_num
    exact Real.arctan_lt_zero.mpr harg
  intro hfalse
  have heq := hactual.unique hfalse
  linarith [Real.pi_pos]

/-- `tsum` inequality form of `not_hasSum_lucas_even_sq_odd_div_pow_zero_two`. -/
theorem tsum_lucas_even_sq_odd_div_pow_zero_two_ne :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * 0 * (2 * n + 1)) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n + 1)) ≠
      Real.arctan
        ((Nat.lucas (2 * 0) : ℝ) ^ 2 * 2 * (2 ^ 2 - 1) /
          (2 ^ 4 - 2 * ((Nat.lucas (2 * 0) : ℝ) ^ 2 - 1) * 2 ^ 2 + 1)) := by
  have hs :
      Summable
        (fun n : ℕ ↦
          (-1 : ℝ) ^ n / ↑(2 * n + 1) *
            ((Nat.lucas (2 * 0 * (2 * n + 1)) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n + 1))) := by
    have hbase :=
      ((hasSum_lucasBalancingPoly_sq_odd_div_pow_real_one_third (z := 2) (by norm_num)).mul_left
        4).summable
    refine hbase.congr fun n ↦ ?_
    rw [eval_lucasBalancingPoly_one_third, one_pow, Nat.mul_zero, Nat.zero_mul, Nat.lucas_zero]
    norm_num
    ring
  intro heq
  exact not_hasSum_lucas_even_sq_odd_div_pow_zero_two (heq ▸ hs.hasSum)

/-- Existential refutation of the unrestricted `m ≥ 0` single-arctangent formula for squared
even-indexed Lucas numbers. -/
theorem exists_not_hasSum_lucas_even_sq_odd_div_pow :
    ∃ m : ℕ, ∃ z : ℝ, Real.goldenRatio ^ (4 * m) < z ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ n / ↑(2 * n + 1) *
            ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)))
        (Real.arctan
          ((Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) :=
  ⟨0, 2, by norm_num, not_hasSum_lucas_even_sq_odd_div_pow_zero_two⟩

end EvenFibLucasSquared

/-! ### Odd-index squared Fibonacci general identity -/

section OddFibSquared

/-- General real single-arctangent identity for squared odd-indexed Fibonacci coefficients
`F_{(2m + 1)(2n + 1)} ^ 2 / z ^ (2n + 1)` under denominator positivity, valid for all `m : ℕ`
and `φ ^ (4m + 2) < z`. -/
theorem hasSum_fib_odd_sq_odd_div_pow_real_of_pos (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m + 2) < z)
    (hden : 0 < z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)))
      ((1 / 5 : ℝ) *
        Real.arctan
          (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) := by
  set x : ℝ := √5 / 6 * (Nat.fib (2 * m + 1) : ℝ)
  have hx : 1 / 3 < x := one_third_lt_sqrt_five_mul_fib_odd_div_six m
  have hlam : lambda1 x ^ 2 < z := by
    rw [lambda1_sqrt_five_mul_fib_odd_div_six, ← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
    exact hz
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h36 : 36 * x ^ 2 = 5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 := by
    dsimp [x]
    linear_combination (Nat.fib (2 * m + 1) : ℝ) ^ 2 * hs5
  have hden' : 0 < z ^ 4 - 2 * (36 * x ^ 2 - 1) * z ^ 2 + 1 := by rwa [h36]
  have hbase :=
    (hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos hx hlam hden').mul_left (4 / 5 : ℝ)
  rw [h36] at hbase
  have hlim :
      (4 / 5 : ℝ) *
          ((1 / 4 : ℝ) *
            Real.arctan
              (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
                (z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1))) =
        (1 / 5 : ℝ) *
          Real.arctan
            (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
              (z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1)) := by ring
  rw [hlim] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly m n]
  have hmul_sq : (√5 / 2 * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ)) ^ 2 =
      5 / 4 * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) ^ 2 := by
    linear_combination (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) ^ 2 / 4 * hs5
  rw [hmul_sq]
  ring

/-- `tsum` form of `hasSum_fib_odd_sq_odd_div_pow_real_of_pos`. -/
theorem tsum_fib_odd_sq_odd_div_pow_real_of_pos (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (4 * m + 2) < z)
    (hden : 0 < z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) ^ 2 / z ^ (2 * n + 1)) =
      (1 / 5 : ℝ) *
        Real.arctan
          (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
            (z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1)) :=
  (hasSum_fib_odd_sq_odd_div_pow_real_of_pos m hz hden).tsum_eq

end OddFibSquared

end Papers.arxiv_2207_09451

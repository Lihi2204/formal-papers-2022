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
public import Papers.arxiv_2207_09451.Section2
public import Papers.arxiv_2207_09451.Section3
public import Papers.arxiv_2207_09451.Section3Quartics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# Section 3 (Part 2): Squared $\pi$-Series and Castellanos' Squared Fibonacci Series

Closed-form evaluations of squared-coefficient series for `\pi` arising from Section 3 and the
corresponding Castellanos identities from Section 1 and Section 2, including the squared
Lucas-balancing series for `\pi / 16`, the non-existence of convergent arctangent-`1` roots for
squared balancing numbers and squared even-indexed Fibonacci numbers, Castellanos' squared
odd-indexed Fibonacci series for `\pi / 20` and its comparison with the linear Lucas-balancing
series of the same denominator, and the general squared even-indexed Lucas series for `\pi / 4`
with its `m = 0` and `m = 1` specializations for `\pi / 16`.

## Main declarations

* `hasSum_pi_div_sixteen_lucasBalancingNum_sq`, `tsum_pi_div_sixteen_lucasBalancingNum_sq`,
  `no_convergent_root_balancingSq_one`: squared Lucas-balancing series for `\pi / 16` at `x = 1`
  and non-existence of convergent arctangent-`1` roots (`z < λ₁(1) ^ 2`) for squared
  balancing numbers.
* `hasSum_castellanos_fib_odd_sq`, `tsum_castellanos_fib_odd_sq`,
  `hasSum_castellanos_fib_odd_sq_zero`, `tsum_castellanos_fib_odd_sq_zero`,
  `tsum_castellanos_eq_lucasBalancingNum`: Castellanos' squared odd-indexed Fibonacci series for
  `\pi / 20` (`m : ℕ` and `m = 0`) and its shared-denominator comparison with the
  scaled linear Lucas-balancing series.
* `hasSum_pi_div_four_lucas_even_sq`, `tsum_pi_div_four_lucas_even_sq`,
  `hasSum_pi_div_sixteen_quad_zero`, `tsum_pi_div_sixteen_quad_zero`,
  `hasSum_pi_div_sixteen_quad_one`, `tsum_pi_div_sixteen_quad_one`: squared even-indexed Lucas
  series for `\pi / 4` (`m : ℕ`) and the `m = 0, 1` specializations for `\pi / 16`.
* `no_convergent_root_fib_even_sq`, `no_convergent_root_fib_even_sq_zero`,
  `no_convergent_root_fib_even_sq_one`, `no_convergent_root_fib_even_sq_lt_two`,
  `no_convergent_root_fib_even_sq_zero_complex`,
  `no_convergent_root_fib_even_sq_one_complex`: non-existence of convergent arctangent-`1` roots
  for the squared even-indexed Fibonacci series (`z < φ ^ (4m)` for `2 ≤ m`, and no real
  solutions or convergent complex solutions for `m = 0, 1`).

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{cas2}`, lines 88--99) —
    `hasSum_castellanos_fib_odd_sq`, `tsum_castellanos_fib_odd_sq`,
    `hasSum_castellanos_fib_odd_sq_zero`, and `tsum_castellanos_fib_odd_sq_zero`.
  * Section 2 (Remark 3, unnumbered comparison display, lines 195--202) —
    `tsum_castellanos_eq_lucasBalancingNum`.
  * Section 3 (`\label{deg4eqn1}` for `B_{2n + 1}^2`, lines 405--414) —
    `no_convergent_root_balancingSq_one`.
  * Section 3 (`\label{pi33}`, lines 415--435) — `hasSum_pi_div_sixteen_lucasBalancingNum_sq`
    and `tsum_pi_div_sixteen_lucasBalancingNum_sq`.
  * Section 3 (Theorem 7 `\label{thm_quadC}`, lines 474--493) — `hasSum_pi_div_four_lucas_even_sq`,
    `tsum_pi_div_four_lucas_even_sq`, `hasSum_pi_div_sixteen_quad_zero`,
    `tsum_pi_div_sixteen_quad_zero`, `hasSum_pi_div_sixteen_quad_one`, and
    `tsum_pi_div_sixteen_quad_one`.
  * Section 3 (lines 516--518) — `no_convergent_root_fib_even_sq`,
    `no_convergent_root_fib_even_sq_zero`, `no_convergent_root_fib_even_sq_one`,
    `no_convergent_root_fib_even_sq_lt_two`, `no_convergent_root_fib_even_sq_zero_complex`, and
    `no_convergent_root_fib_even_sq_one_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

/-! ### Squared `x = 1` Lucas-balancing series and balancing non-convergence -/

section XOneSquaredSeries

/-- Squared Lucas-balancing series at `x = 1` evaluating to `π / 16`. -/
theorem hasSum_pi_div_sixteen_lucasBalancingNum_sq :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingNum (2 * n + 1) : ℝ) ^ 2 /
            (9 + 7 * √2 + 3 * √(20 + 14 * √2)) ^ (2 * n + 1)))
      (π / 16) := by
  set zStar : ℝ := 9 + 7 * √2 + 3 * √(20 + 14 * √2)
  obtain ⟨_, hlam, hden_raw, harg_raw, _⟩ := lucasBalancingSq_one_root_props
  have hden : 0 < zStar ^ 4 - 2 * (36 * (1 : ℝ) ^ 2 - 1) * zStar ^ 2 + 1 := by
    linear_combination hden_raw
  have hbase :=
    hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos (x := 1) (by norm_num) hlam hden
  have harg :
      36 * (1 : ℝ) ^ 2 * zStar * (zStar ^ 2 - 1) /
          (zStar ^ 4 - 2 * (36 * (1 : ℝ) ^ 2 - 1) * zStar ^ 2 + 1) = 1 := by
    rw [show (36 : ℝ) * (1 : ℝ) ^ 2 = 36 by norm_num,
      show 2 * ((36 : ℝ) - 1) = 70 by norm_num]
    exact harg_raw
  rw [harg, Real.arctan_one, show (1 / 4 : ℝ) * (π / 4) = π / 16 by ring] at hbase
  exact hbase.congr_fun fun n ↦ by rw [eval_one_lucasBalancingPoly]

/-- `tsum` form of `hasSum_pi_div_sixteen_lucasBalancingNum_sq`. -/
theorem tsum_pi_div_sixteen_lucasBalancingNum_sq :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingNum (2 * n + 1) : ℝ) ^ 2 /
          (9 + 7 * √2 + 3 * √(20 + 14 * √2)) ^ (2 * n + 1)) =
      π / 16 :=
  hasSum_pi_div_sixteen_lucasBalancingNum_sq.tsum_eq

/-- Every real solution `z` to the arctangent-`1` equation for the squared balancing series at
`x = 1` satisfies `z < λ₁(1) ^ 2`, so no solution lies in the domain of convergence. -/
theorem no_convergent_root_balancingSq_one {z : ℝ}
    (hz : 4 * (9 * (1 : ℝ) ^ 2 - 1) * z * (z ^ 2 - 1) /
      (z ^ 4 + 6 * (12 * (1 : ℝ) ^ 2 - 1) * z ^ 2 + 1) = 1) :
    z < lambda1 1 ^ 2 := by
  have hden_eq : z ^ 4 + 6 * (12 * (1 : ℝ) ^ 2 - 1) * z ^ 2 + 1 = z ^ 4 + 66 * z ^ 2 + 1 := by
    ring
  have hden : 0 < z ^ 4 + 6 * (12 * (1 : ℝ) ^ 2 - 1) * z ^ 2 + 1 := by
    rw [hden_eq]
    positivity
  have heq := (div_eq_one_iff_eq hden.ne').mp hz
  exact quartic_balancingSq_one_root_lt_lambda1_sq (by linear_combination -heq)

end XOneSquaredSeries

/-! ### Castellanos' squared odd-Fibonacci series and Lucas-balancing comparison -/

section CastellanosSquared

/-- Castellanos' squared odd-indexed Fibonacci series for `π / 20`, valid for all `m : ℕ`. -/
theorem hasSum_castellanos_fib_odd_sq (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib ((2 * n + 1) * (2 * m + 1)) : ℝ) ^ 2 /
            (castellanosSqParam m + √(castellanosSqParam m ^ 2 + 1)) ^ (2 * n + 1)))
      (π / 20) := by
  obtain ⟨hz, hden, harg⟩ := castellanosSq_root_props m
  have hbase := hasSum_fib_odd_sq_odd_div_pow_real_of_pos m hz hden
  rw [harg, Real.arctan_one, show (1 / 5 : ℝ) * (π / 4) = π / 20 by ring] at hbase
  exact hbase.congr_fun fun n ↦ by rw [Nat.mul_comm (2 * n + 1) (2 * m + 1)]

/-- `tsum` form of `hasSum_castellanos_fib_odd_sq`. -/
theorem tsum_castellanos_fib_odd_sq (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib ((2 * n + 1) * (2 * m + 1)) : ℝ) ^ 2 /
          (castellanosSqParam m + √(castellanosSqParam m ^ 2 + 1)) ^ (2 * n + 1)) =
      π / 20 :=
  (hasSum_castellanos_fib_odd_sq m).tsum_eq

/-- Specialization `m = 0` of Castellanos' squared odd-indexed Fibonacci series for `π / 20`. -/
theorem hasSum_castellanos_fib_odd_sq_zero :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib (2 * n + 1) : ℝ) ^ 2 / (3 + √10) ^ (2 * n + 1)))
      (π / 20) := by
  have hbase := hasSum_castellanos_fib_odd_sq 0
  rw [castellanosSqParam_zero.2] at hbase
  exact hbase.congr_fun fun n ↦ by rw [show (2 * n + 1) * (2 * 0 + 1) = 2 * n + 1 by ring]

/-- `tsum` form of `hasSum_castellanos_fib_odd_sq_zero`. -/
theorem tsum_castellanos_fib_odd_sq_zero :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * n + 1) : ℝ) ^ 2 / (3 + √10) ^ (2 * n + 1)) =
      π / 20 :=
  hasSum_castellanos_fib_odd_sq_zero.tsum_eq

/-- Comparison identity showing that Castellanos' `m = 0` squared Fibonacci series and the
`(2 / 5)`-scaled linear Lucas-balancing series share the same denominator `(3 + √10) ^ (2n + 1)`
and sum `π / 20` despite having distinct numerators. -/
theorem tsum_castellanos_eq_lucasBalancingNum :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * n + 1) : ℝ) ^ 2 / (3 + √10) ^ (2 * n + 1))) = π / 20 ∧
      π / 20 = ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((2 / 5 : ℝ) * lucasBalancingNum (2 * n + 1)) / (3 + √10) ^ (2 * n + 1) :=
  ⟨tsum_castellanos_fib_odd_sq_zero, tsum_pi_div_twenty_two_fifths_lucasBalancingNum.symm⟩

end CastellanosSquared

/-! ### Even-index squared Lucas series for `\pi` and even-Fibonacci non-convergence -/

section EvenLucasSquaredSeries

/-- Squared even-indexed Lucas series for `π / 4`, valid for all `m : ℕ`. -/
theorem hasSum_pi_div_four_lucas_even_sq (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 /
            (lucasEvenQuarticParam m + √(lucasEvenQuarticParam m ^ 2 + 1)) ^ (2 * n + 1)))
      (π / 4) := by
  obtain ⟨hz, _, _, _, hden, harg, _⟩ := lucasEven_root_props m
  have hbase := hasSum_lucas_even_sq_odd_div_pow_real_of_pos m hz hden
  rwa [harg, Real.arctan_one] at hbase

/-- `tsum` form of `hasSum_pi_div_four_lucas_even_sq`. -/
theorem tsum_pi_div_four_lucas_even_sq (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) ^ 2 /
          (lucasEvenQuarticParam m + √(lucasEvenQuarticParam m ^ 2 + 1)) ^ (2 * n + 1)) =
      π / 4 :=
  (hasSum_pi_div_four_lucas_even_sq m).tsum_eq

/-- Specialization `m = 0` of `hasSum_pi_div_four_lucas_even_sq` evaluating to `π / 16`. -/
theorem hasSum_pi_div_sixteen_quad_zero :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (1 / (1 + √2 + √(4 + 2 * √2)) ^ (2 * n + 1)))
      (π / 16) := by
  have hbase := (hasSum_pi_div_four_lucas_even_sq 0).mul_left (1 / 4 : ℝ)
  rw [lucasEvenQuarticParam_zero.2, show (1 / 4 : ℝ) * (π / 4) = π / 16 by ring] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [Nat.mul_zero, Nat.zero_mul, Nat.lucas_zero, Nat.cast_ofNat]
  ring

/-- `tsum` form of `hasSum_pi_div_sixteen_quad_zero`. -/
theorem tsum_pi_div_sixteen_quad_zero :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (1 / (1 + √2 + √(4 + 2 * √2)) ^ (2 * n + 1)) =
      π / 16 :=
  hasSum_pi_div_sixteen_quad_zero.tsum_eq

/-- Specialization `m = 1` of `hasSum_pi_div_four_lucas_even_sq` evaluating to `π / 16`. -/
theorem hasSum_pi_div_sixteen_quad_one :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (4 * n + 2) : ℝ) ^ 2 * (4 : ℝ) ^ (2 * n) /
            (9 + √137 + 3 * √(26 + 2 * √137)) ^ (2 * n + 1)))
      (π / 16) := by
  have hbase := (hasSum_pi_div_four_lucas_even_sq 1).mul_left (1 / 4 : ℝ)
  rw [lucasEvenQuarticParam_one.2, show (1 / 4 : ℝ) * (π / 4) = π / 16 by ring] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hd : 0 < 9 + √137 + 3 * √(26 + 2 * √137) := by positivity
  rw [show 2 * 1 * (2 * n + 1) = 4 * n + 2 by ring, div_pow, pow_succ (4 : ℝ) (2 * n)]
  field_simp [hd.ne']

/-- `tsum` form of `hasSum_pi_div_sixteen_quad_one`. -/
theorem tsum_pi_div_sixteen_quad_one :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (4 * n + 2) : ℝ) ^ 2 * (4 : ℝ) ^ (2 * n) /
          (9 + √137 + 3 * √(26 + 2 * √137)) ^ (2 * n + 1)) =
      π / 16 :=
  hasSum_pi_div_sixteen_quad_one.tsum_eq

/-- For `2 ≤ m`, every real solution `z` to the arctangent-`1` equation for the squared
even-indexed Fibonacci series satisfies `z < φ ^ (4m)`, so no solution exceeds the convergence
threshold. -/
theorem no_convergent_root_fib_even_sq {m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : 5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 + 1) = 1) :
    z < Real.goldenRatio ^ (4 * m) := by
  have hden : 0 < z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 + 1 := by
    positivity
  have heq := (div_eq_one_iff_eq hden.ne').mp hz
  exact quartic_fibEven_root_lt_goldenRatio hm (by linear_combination -heq)

/-- For `m = 0`, no real number `z` satisfies the arctangent-`1` equation for the squared
even-indexed Fibonacci series. -/
theorem no_convergent_root_fib_even_sq_zero (z : ℝ) :
    5 * (Nat.fib (2 * 0) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * 0) : ℝ) ^ 2 + 1) * z ^ 2 + 1) ≠ 1 := by
  simp

/-- For `m = 1`, no real number `z` satisfies the arctangent-`1` equation for the squared
even-indexed Fibonacci series. -/
theorem no_convergent_root_fib_even_sq_one (z : ℝ) :
    5 * (Nat.fib (2 * 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * 1) : ℝ) ^ 2 + 1) * z ^ 2 + 1) ≠ 1 := by
  intro hz
  have hden : 0 < z ^ 4 + 2 * (5 * (Nat.fib (2 * 1) : ℝ) ^ 2 + 1) * z ^ 2 + 1 := by
    positivity
  have heq := (div_eq_one_iff_eq hden.ne').mp hz
  have hfib2 : (Nat.fib (2 * 1) : ℝ) = 1 := by norm_num
  rw [hfib2] at heq
  exact quartic_fibEven_one_complex.1 z (by linear_combination -heq)

/-- For `m < 2`, no real number `z` satisfies the arctangent-`1` equation for the squared
even-indexed Fibonacci series. -/
theorem no_convergent_root_fib_even_sq_lt_two {m : ℕ} (hm : m < 2) (z : ℝ) :
    5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 + 1) ≠ 1 := by
  match m with
  | 0 => exact no_convergent_root_fib_even_sq_zero z
  | 1 => exact no_convergent_root_fib_even_sq_one z

/-- For `m = 0`, no complex number `z` satisfies the arctangent-`1` equation for the squared
even-indexed Fibonacci series. -/
theorem no_convergent_root_fib_even_sq_zero_complex (z : ℂ) :
    5 * (Nat.fib (2 * 0) : ℂ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * 0) : ℂ) ^ 2 + 1) * z ^ 2 + 1) ≠ 1 := by
  simp

/-- For `m = 1`, any complex solution `z` to the arctangent-`1` equation for the squared
even-indexed Fibonacci series satisfies `‖z‖ < φ ^ 4`, so no solution lies in the domain of
convergence. -/
theorem no_convergent_root_fib_even_sq_one_complex {z : ℂ}
    (hz : 5 * (Nat.fib (2 * 1) : ℂ) ^ 2 * z * (z ^ 2 - 1) /
      (z ^ 4 + 2 * (5 * (Nat.fib (2 * 1) : ℂ) ^ 2 + 1) * z ^ 2 + 1) = 1) :
    ‖z‖ < Real.goldenRatio ^ 4 := by
  have hden : z ^ 4 + 2 * (5 * (Nat.fib (2 * 1) : ℂ) ^ 2 + 1) * z ^ 2 + 1 ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hz
    exact zero_ne_one hz
  have heq := (div_eq_one_iff_eq hden).mp hz
  have hfib2 : (Nat.fib (2 * 1) : ℂ) = 1 := by norm_num
  rw [hfib2] at heq
  exact (quartic_fibEven_one_complex.2 z (by linear_combination -heq)).2

end EvenLucasSquaredSeries

end Papers.arxiv_2207_09451

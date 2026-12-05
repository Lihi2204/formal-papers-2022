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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 (Part 1): Balancing and Even-Index Fibonacci and Lucas Series

Closed-form evaluations of alternating odd-index inverse power series with balancing and
Lucas-balancing polynomial coefficients `B_{2n + 1}(x)` and `C_{2n + 1}(x)` in terms of the
complex and real arctangent, together with specializations to Lucas-balancing numbers, Mez\H{o}'s
logarithmic Lucas series, even-indexed Fibonacci and Lucas arctangent series, quadratic
convergence-threshold root analyses, and even-index Lucas series for `\pi / 4`, `\pi / 5`,
`\pi / 6`, `\pi / 8`, and `\pi / 12`.

## Main declarations

* `hasSum_balancingPoly_odd_div_pow`, `tsum_balancingPoly_odd_div_pow`,
  `hasSum_lucasBalancingPoly_odd_div_pow`, `tsum_lucasBalancingPoly_odd_div_pow`,
  `hasSum_balancingPoly_odd_div_pow_real`, `tsum_balancingPoly_odd_div_pow_real`,
  `hasSum_lucasBalancingPoly_odd_div_pow_real`, `tsum_lucasBalancingPoly_odd_div_pow_real`:
  complex and real arctangent expansions for `B_{2n + 1}(x) / z ^ (2n + 1)` and
  `C_{2n + 1}(x) / z ^ (2n + 1)` (`1 / 3 < x`, `|lambda1 x| < ‖z‖`).
* `hasSum_pi_div_eight_lucasBalancingNum`, `tsum_pi_div_eight_lucasBalancingNum`,
  `hasSum_pi_div_twenty_two_fifths_lucasBalancingNum`,
  `tsum_pi_div_twenty_two_fifths_lucasBalancingNum`,
  `hasSum_mezo_lucas_div_mul_pow_two`, `tsum_mezo_lucas_div_mul_pow_two`,
  `hasSum_mezo_two_div_mul_pow_two`, `tsum_mezo_two_div_mul_pow_two`:
  series for `\pi / 8`, `\pi / 20`, and `2 * Real.log 2`.
* `hasSum_fib_even_mul_odd_div_pow`, `tsum_fib_even_mul_odd_div_pow`,
  `hasSum_fib_even_mul_odd_div_pow_real`, `tsum_fib_even_mul_odd_div_pow_real`,
  `hasSum_lucas_even_mul_odd_div_pow`, `tsum_lucas_even_mul_odd_div_pow`,
  `hasSum_lucas_even_mul_odd_div_pow_real`, `tsum_lucas_even_mul_odd_div_pow_real`,
  `hasSum_fib_even_mul_odd_div_lucas_pow`, `tsum_fib_even_mul_odd_div_lucas_pow`,
  `hasSum_lucas_even_mul_odd_div_lucas_pow`, `tsum_lucas_even_mul_odd_div_lucas_pow`,
  `hasSum_fib_even_mul_odd_div_fib_add_two_pow`, `tsum_fib_even_mul_odd_div_fib_add_two_pow`,
  `hasSum_lucas_even_mul_odd_div_fib_add_two_pow`,
  `tsum_lucas_even_mul_odd_div_fib_add_two_pow`: even-indexed Fibonacci and Lucas arctangent
  series and specializations at `z = L_{2m}` and `z = F_{2m + 2}`.
* `roots_fib_even_arctan_one_lt_goldenRatio`, `roots_lucas_even_arctan_one`,
  `hasSum_pi_div_four_lucas_even`, `tsum_pi_div_four_lucas_even`,
  `hasSum_pi_div_eight_inv_one_add_sqrt_two`, `tsum_pi_div_eight_inv_one_add_sqrt_two`,
  `hasSum_pi_div_four_lucas_four_add_two`, `tsum_pi_div_four_lucas_four_add_two`,
  `hasSum_pi_div_six_lucas_even`, `tsum_pi_div_six_lucas_even`,
  `hasSum_pi_div_twelve_lucas_even`, `tsum_pi_div_twelve_lucas_even`,
  `hasSum_pi_div_five_lucas_even`, `tsum_pi_div_five_lucas_even`: quadratic root analyses and
  even-index Lucas series for `\pi`.

## Source correspondence

* `main.tex` (Section 2, lines 157–317):
  * Theorem 1 —
    `hasSum_balancingPoly_odd_div_pow`, `hasSum_lucasBalancingPoly_odd_div_pow`, and `_real` forms.
  * Corollary 2 and Remark 3 — `hasSum_pi_div_eight_lucasBalancingNum`,
    `hasSum_pi_div_twenty_two_fifths_lucasBalancingNum`, `hasSum_mezo_lucas_div_mul_pow_two`, and
    `hasSum_mezo_two_div_mul_pow_two`.
  * Subsection 2.1 (`\label{main1FibC}`, `z = L_{2m}`, `z = F_{2m+2}`,
    Theorems 4–5 `\label{thm2C}`) — even-index series, root analyses, and `\pi`
    series.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

private lemma sqrt_three_bounds : 1 < √3 ∧ √3 < 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma five_sub_two_sqrt_five_bounds : 0 < 5 - 2 * √5 ∧ 5 - 2 * √5 ≤ 1 := by
  have hlt : 2 * √5 < 5 := by
    have : (2 * √5) ^ 2 < 5 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hgt : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-! ### Theorem 1: Complex and real arctangent series for balancing polynomials -/

section BalancingSeries

private lemma theorem1_setup {x : ℝ} (hx : 1 / 3 < x) {z : ℂ} (hz : |lambda1 x| < ‖z‖) :
    z ≠ 0 ∧ z ^ 2 + 1 ≠ 0 ∧ z ^ 2 - 1 ≠ 0 ∧
      ‖(lambda1 x : ℂ) / z‖ < 1 ∧ ‖(lambda2 x : ℂ) / z‖ < 1 := by
  have h1abs : |lambda1 x| = lambda1 x := abs_of_pos (lambda1_pos hx.le)
  have hz_gt : 1 < ‖z‖ := (one_lt_lambda1 hx).trans (h1abs ▸ hz)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_gt; linarith
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt
  have hz2p1 : z ^ 2 + 1 ≠ 0 := fun h ↦ by
    have hnorm := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h)
    rw [norm_pow, norm_neg, norm_one] at hnorm; nlinarith
  have hz2m1 : z ^ 2 - 1 ≠ 0 := fun h ↦ by
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, norm_one] at hnorm; nlinarith
  refine ⟨hz0, hz2p1, hz2m1, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one hz_pos]; exact hz
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lambda2_pos hx.le),
      div_lt_one hz_pos]
    exact (lambda2_lt_lambda1 hx).trans (h1abs ▸ hz)

/-- Arctangent expansion for odd-index balancing polynomials `B_{2n + 1}(x) / z ^ (2n + 1)`
valid for `1 / 3 < x` and `|λ₁(x)| < ‖z‖`. -/
theorem hasSum_balancingPoly_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) / z ^ (2 * n + 1)))
      (1 / (2 * ↑√(9 * x ^ 2 - 1)) *
        Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1))) := by
  obtain ⟨hz0, hz2p1, _, hw1, hw2⟩ := theorem1_setup hx hz
  set w₁ : ℂ := (lambda1 x : ℂ) / z
  set w₂ : ℂ := (lambda2 x : ℂ) / z
  have hx9 : 0 < 9 * x ^ 2 - 1 := by nlinarith
  have hsqrt_ne : (2 * (√(9 * x ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hdiff : (lambda1 x : ℂ) - lambda2 x = 2 * ↑√(9 * x ^ 2 - 1) := by
    norm_cast; exact lambda1_sub_lambda2 x
  have hmul : (lambda1 x : ℂ) * lambda2 x = 1 := by norm_cast; exact lambda1_mul_lambda2 hx.le
  have hsum := ((Complex.hasSum_arctan hw1).sub (Complex.hasSum_arctan hw2)).mul_left
    ((1 : ℂ) / (2 * (√(9 * x ^ 2 - 1) : ℝ)))
  have harg : (w₁ - w₂) / (1 + w₁ * w₂) = 2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1) := by
    have hwsub : w₁ - w₂ = 2 * ↑√(9 * x ^ 2 - 1) / z := by
      dsimp [w₁, w₂]; rw [← sub_div, hdiff]
    have hwprod : 1 + w₁ * w₂ = (z ^ 2 + 1) / z ^ 2 := by
      dsimp [w₁, w₂]; rw [div_mul_div_comm, hmul, ← sq]; field_simp [hz0]
    rw [hwsub, hwprod]; field_simp [hz0, hz2p1]
  rw [complex_arctan_sub_of_norm_lt_one hw1 hw2, harg] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hb := eval_balancingPoly_eq_binet hx (2 * n + 1)
  rw [lambda1_sub_lambda2] at hb
  have hbin : (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) =
      ((lambda1 x : ℂ) ^ (2 * n + 1) - (lambda2 x : ℂ) ^ (2 * n + 1)) /
        (2 * ↑√(9 * x ^ 2 - 1)) := by exact_mod_cast hb
  rw [hbin]; dsimp [w₁, w₂]; rw [div_pow, div_pow]; field_simp [hsqrt_ne]

/-- `tsum` form of `hasSum_balancingPoly_odd_div_pow`. -/
theorem tsum_balancingPoly_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        (((balancingPoly ℝ (2 * n + 1)).eval x : ℝ) / z ^ (2 * n + 1)) =
      1 / (2 * ↑√(9 * x ^ 2 - 1)) *
        Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) :=
  (hasSum_balancingPoly_odd_div_pow hx hz).tsum_eq

/-- Arctangent expansion for odd-index Lucas-balancing polynomials `C_{2n + 1}(x) / z ^ (2n + 1)`
valid for `1 / 3 < x` and `|λ₁(x)| < ‖z‖`. -/
theorem hasSum_lucasBalancingPoly_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) / z ^ (2 * n + 1)))
      ((1 / 2 : ℂ) * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1))) := by
  obtain ⟨hz0, _, hz2m1, hw1, hw2⟩ := theorem1_setup hx hz
  set w₁ : ℂ := (lambda1 x : ℂ) / z
  set w₂ : ℂ := (lambda2 x : ℂ) / z
  have hadd : (lambda1 x : ℂ) + lambda2 x = 6 * ↑x := by norm_cast; exact lambda1_add_lambda2 x
  have hmul : (lambda1 x : ℂ) * lambda2 x = 1 := by norm_cast; exact lambda1_mul_lambda2 hx.le
  have hsum := ((Complex.hasSum_arctan hw1).add (Complex.hasSum_arctan hw2)).mul_left (1 / 2 : ℂ)
  have harg : (w₁ + w₂) / (1 - w₁ * w₂) = 6 * ↑x * z / (z ^ 2 - 1) := by
    have hwadd : w₁ + w₂ = 6 * ↑x / z := by dsimp [w₁, w₂]; rw [← add_div, hadd]
    have hwprod : 1 - w₁ * w₂ = (z ^ 2 - 1) / z ^ 2 := by
      dsimp [w₁, w₂]; rw [div_mul_div_comm, hmul, ← sq]; field_simp [hz0]
    rw [hwadd, hwprod]; field_simp [hz0, hz2m1]
  rw [complex_arctan_add_of_norm_lt_one hw1 hw2, harg] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hbin : (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) : ℂ) =
      ((lambda1 x : ℂ) ^ (2 * n + 1) + (lambda2 x : ℂ) ^ (2 * n + 1)) / 2 := by
    exact_mod_cast eval_lucasBalancingPoly_eq_binet hx.le (2 * n + 1)
  rw [hbin]; dsimp [w₁, w₂]; rw [div_pow, div_pow]; ring

/-- `tsum` form of `hasSum_lucasBalancingPoly_odd_div_pow`. -/
theorem tsum_lucasBalancingPoly_odd_div_pow {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        (((lucasBalancingPoly ℝ (2 * n + 1)).eval x : ℝ) / z ^ (2 * n + 1)) =
      (1 / 2 : ℂ) * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1)) :=
  (hasSum_lucasBalancingPoly_odd_div_pow hx hz).tsum_eq

private lemma abs_lambda1_lt_norm_of_lt {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    |lambda1 x| < ‖(z : ℂ)‖ := by
  rw [abs_of_pos (lambda1_pos hx.le), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ((lambda1_pos hx.le).trans hz)]
  exact hz

/-- Real specialization of `hasSum_balancingPoly_odd_div_pow` for `1 / 3 < x` and `λ₁(x) < z`. -/
theorem hasSum_balancingPoly_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((balancingPoly ℝ (2 * n + 1)).eval x / z ^ (2 * n + 1)))
      (1 / (2 * √(9 * x ^ 2 - 1)) * Real.arctan (2 * √(9 * x ^ 2 - 1) * z / (z ^ 2 + 1))) := by
  refine real_hasSum_of_complex ?_
  have hc := hasSum_balancingPoly_odd_div_pow hx (abs_lambda1_lt_norm_of_lt hx hz)
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_balancingPoly_odd_div_pow_real`. -/
theorem tsum_balancingPoly_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((balancingPoly ℝ (2 * n + 1)).eval x / z ^ (2 * n + 1)) =
      1 / (2 * √(9 * x ^ 2 - 1)) * Real.arctan (2 * √(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) :=
  (hasSum_balancingPoly_odd_div_pow_real hx hz).tsum_eq

/-- Real specialization of `hasSum_lucasBalancingPoly_odd_div_pow` for `1 / 3 < x` and
`λ₁(x) < z`. -/
theorem hasSum_lucasBalancingPoly_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((lucasBalancingPoly ℝ (2 * n + 1)).eval x / z ^ (2 * n + 1)))
      ((1 / 2 : ℝ) * Real.arctan (6 * x * z / (z ^ 2 - 1))) := by
  refine real_hasSum_of_complex ?_
  have hc := hasSum_lucasBalancingPoly_odd_div_pow hx (abs_lambda1_lt_norm_of_lt hx hz)
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_lucasBalancingPoly_odd_div_pow_real`. -/
theorem tsum_lucasBalancingPoly_odd_div_pow_real {x z : ℝ} (hx : 1 / 3 < x)
    (hz : lambda1 x < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((lucasBalancingPoly ℝ (2 * n + 1)).eval x / z ^ (2 * n + 1)) =
      (1 / 2 : ℝ) * Real.arctan (6 * x * z / (z ^ 2 - 1)) :=
  (hasSum_lucasBalancingPoly_odd_div_pow_real hx hz).tsum_eq

end BalancingSeries

/-! ### Lucas-balancing series for π / 8, π / 20, and Mez\H{o}'s logarithmic series -/

section CorollaryAndRemark

/-- Series for `π / 8` in terms of odd-indexed Lucas-balancing numbers `C_{2n + 1}` and
`3 + √10`. -/
theorem hasSum_pi_div_eight_lucasBalancingNum :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (lucasBalancingNum (2 * n + 1) : ℝ) /
          (3 + √10) ^ (2 * n + 1))
      (π / 8) := by
  have hlt : lambda1 1 < 3 + √10 := by
    rw [lambda1_def, show (9 : ℝ) * 1 ^ 2 - 1 = 8 by norm_num]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) < 10)]
  have hbase := hasSum_lucasBalancingPoly_odd_div_pow_real (x := 1) (by norm_num) hlt
  have harg : 6 * (1 : ℝ) * (3 + √10) / ((3 + √10) ^ 2 - 1) = 1 := by
    have hs10 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hpos : 3 + √10 ≠ 0 := by positivity
    have hden : (3 + √10) ^ 2 - 1 ≠ 0 := by
      have : (3 + √10) ^ 2 - 1 = 6 * (3 + √10) := by linear_combination hs10
      rw [this]; positivity
    field_simp [hpos, hden]; linear_combination -hs10
  rw [harg, Real.arctan_one, show (1 / 2 : ℝ) * (π / 4) = π / 8 by ring] at hbase
  exact hbase.congr_fun fun n ↦ by rw [eval_one_lucasBalancingPoly, ← mul_div_assoc']

/-- `tsum` form of `hasSum_pi_div_eight_lucasBalancingNum`. -/
theorem tsum_pi_div_eight_lucasBalancingNum :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (lucasBalancingNum (2 * n + 1) : ℝ) /
        (3 + √10) ^ (2 * n + 1) =
      π / 8 :=
  hasSum_pi_div_eight_lucasBalancingNum.tsum_eq

/-- Scaled Lucas-balancing series for `π / 20`. -/
theorem hasSum_pi_div_twenty_two_fifths_lucasBalancingNum :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((2 / 5 : ℝ) * lucasBalancingNum (2 * n + 1)) /
          (3 + √10) ^ (2 * n + 1))
      (π / 20) := by
  have h := hasSum_pi_div_eight_lucasBalancingNum.mul_left (2 / 5 : ℝ)
  rw [show (2 / 5 : ℝ) * (π / 8) = π / 20 by ring] at h
  exact h.congr_fun fun n ↦ by ring

/-- `tsum` form of `hasSum_pi_div_twenty_two_fifths_lucasBalancingNum`. -/
theorem tsum_pi_div_twenty_two_fifths_lucasBalancingNum :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((2 / 5 : ℝ) * lucasBalancingNum (2 * n + 1)) /
        (3 + √10) ^ (2 * n + 1) =
      π / 20 :=
  hasSum_pi_div_twenty_two_fifths_lucasBalancingNum.tsum_eq

/-- Mez\H{o}'s series `∑_{n ≥ 1} L_n / (n * 2 ^ n) = 2 * log 2`. -/
theorem hasSum_mezo_lucas_div_mul_pow_two :
    HasSum (fun n : ℕ ↦ (Nat.lucas (n + 1) : ℝ) / (↑(n + 1) * (2 : ℝ) ^ (n + 1)))
      (2 * Real.log 2) := by
  have hphi_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hpsi_eq : Real.goldenConj = 1 - Real.goldenRatio := by
    rw [Real.goldenConj, Real.goldenRatio]; ring
  have hz1 : ‖((Real.goldenRatio / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hz2 : ‖((Real.goldenConj / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hpsi_eq, abs_div, abs_two, div_lt_one (by norm_num),
      abs_lt]
    constructor <;> linarith
  have h1_pos : 0 < 1 - Real.goldenRatio / 2 := by linarith
  have h2_pos : 0 < 1 - Real.goldenConj / 2 := by rw [hpsi_eq]; linarith
  have hadd := (Complex.hasSum_taylorSeries_neg_log' hz1).add
    (Complex.hasSum_taylorSeries_neg_log' hz2)
  have hlim : -Complex.log (1 - ((Real.goldenRatio / 2 : ℝ) : ℂ)) +
        -Complex.log (1 - ((Real.goldenConj / 2 : ℝ) : ℂ)) = ((2 * Real.log 2 : ℝ) : ℂ) := by
    have hlog1 : Complex.log (1 - ((Real.goldenRatio / 2 : ℝ) : ℂ)) =
        ((Real.log (1 - Real.goldenRatio / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1_pos.le]
    have hlog2 : Complex.log (1 - ((Real.goldenConj / 2 : ℝ) : ℂ)) =
        ((Real.log (1 - Real.goldenConj / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h2_pos.le]
    rw [hlog1, hlog2, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]
    congr 1
    have hmul : (1 - Real.goldenRatio / 2) * (1 - Real.goldenConj / 2) = 1 / 4 := by
      have hprod : Real.goldenRatio * Real.goldenConj = -1 := by
        rw [Real.goldenRatio, Real.goldenConj]
        linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
      linear_combination -(by linarith : Real.goldenRatio + Real.goldenConj = 1) / 2 + hprod / 4
    rw [← neg_add, ← Real.log_mul h1_pos.ne' h2_pos.ne', hmul,
      show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
  rw [hlim] at hadd
  refine real_hasSum_of_complex (hadd.congr_fun fun n ↦ ?_)
  have hcast : ((Nat.lucas (n + 1) : ℝ) : ℂ) =
      (Real.goldenRatio : ℂ) ^ (n + 1) + (Real.goldenConj : ℂ) ^ (n + 1) := by
    exact_mod_cast coe_lucas_eq_goldenRatio_add_goldenConj (n + 1)
  have hnat : ((↑(n + 1) : ℝ) : ℂ) = (n : ℂ) + 1 := by norm_cast
  have h1 : ((Real.goldenRatio / 2 : ℝ) : ℂ) ^ (n + 1) =
      (Real.goldenRatio : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_pow]
  have h2 : ((Real.goldenConj / 2 : ℝ) : ℂ) ^ (n + 1) =
      (Real.goldenConj : ℂ) ^ (n + 1) / (2 : ℂ) ^ (n + 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_pow]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    hcast, hnat, h1, h2, ← add_div, ← add_div, div_div, mul_comm ((2 : ℂ) ^ (n + 1))]

/-- `tsum` form of `hasSum_mezo_lucas_div_mul_pow_two`. -/
theorem tsum_mezo_lucas_div_mul_pow_two :
    ∑' n : ℕ, (Nat.lucas (n + 1) : ℝ) / (↑(n + 1) * (2 : ℝ) ^ (n + 1)) = 2 * Real.log 2 :=
  hasSum_mezo_lucas_div_mul_pow_two.tsum_eq

/-- Companion series `∑_{n ≥ 1} 2 / (n * 2 ^ n) = 2 * log 2`. -/
theorem hasSum_mezo_two_div_mul_pow_two :
    HasSum (fun n : ℕ ↦ (2 : ℝ) / (↑(n + 1) * (2 : ℝ) ^ (n + 1))) (2 * Real.log 2) := by
  have hz : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
  have h := (Complex.hasSum_taylorSeries_neg_log' hz).mul_left (2 : ℂ)
  have hlim : (2 : ℂ) * -Complex.log (1 - ((1 / 2 : ℝ) : ℂ)) = ((2 * Real.log 2 : ℝ) : ℂ) := by
    have hhalf : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_log (by norm_num), one_div, Real.log_inv]; push_cast; ring
  rw [hlim] at h
  refine real_hasSum_of_complex (h.congr_fun fun n ↦ ?_)
  have hnat : ((↑(n + 1) : ℝ) : ℂ) = (n : ℂ) + 1 := by norm_cast
  have h12 : ((1 / 2 : ℝ) : ℂ) ^ (n + 1) = ((2 : ℂ) ^ (n + 1))⁻¹ := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    hnat, h12, inv_div_left]; ring

/-- `tsum` form of `hasSum_mezo_two_div_mul_pow_two`. -/
theorem tsum_mezo_two_div_mul_pow_two :
    ∑' n : ℕ, (2 : ℝ) / (↑(n + 1) * (2 : ℝ) ^ (n + 1)) = 2 * Real.log 2 :=
  hasSum_mezo_two_div_mul_pow_two.tsum_eq

end CorollaryAndRemark

/-! ### Subsection 2.1: Even-indexed Fibonacci and Lucas series -/

section EvenFibLucas

private lemma sqrt_lucas_even_div_six {m : ℕ} :
    2 * √(9 * ((Nat.lucas (2 * m) : ℝ) / 6) ^ 2 - 1) = √5 * (Nat.fib (2 * m) : ℝ) := by
  have hx := one_third_le_lucas_even_div_six m
  have h1 := lambda1_lucas_even_div_six m
  have h2 : lambda2 ((Nat.lucas (2 * m) : ℝ) / 6) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [← lambda1_inv hx, h1, inv_pow]
  have hsub := lambda1_sub_lambda2 ((Nat.lucas (2 * m) : ℝ) / 6)
  rw [h1, h2] at hsub
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have heven : (-Real.goldenRatio⁻¹) ^ (2 * m) = Real.goldenRatio⁻¹ ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [← hsub, Real.coe_fib_eq, hpsi, heven]
  have hs5 : √5 ≠ 0 := by positivity
  field_simp

/-- Complex arctangent series with even-indexed Fibonacci coefficients `F_{2m(2n + 1)}`, valid
for all `m : ℕ` and `φ ^ (2m) < ‖z‖`. -/
theorem hasSum_fib_even_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m) < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) * ((Nat.fib (2 * m * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)))
      (1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m)) * z / (z ^ 2 + 1))) := by
  cases m with
  | zero =>
    have harc0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
    simp only [Nat.fib_zero, Nat.cast_zero, zero_div, mul_zero, zero_mul, harc0]; exact hasSum_zero
  | succ k =>
    set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hx : 1 / 3 < (Nat.lucas (2 * m) : ℝ) / 6 := one_third_lt_lucas_even_div_six hm
    have hlam : |lambda1 ((Nat.lucas (2 * m) : ℝ) / 6)| < ‖z‖ := by
      rw [lambda1_lucas_even_div_six, abs_of_pos (pow_pos Real.goldenRatio_pos _)]; exact hz
    have hbase := (hasSum_balancingPoly_odd_div_pow hx hlam).mul_left (Nat.fib (2 * m) : ℂ)
    have hsq : 2 * ↑√(9 * ((Nat.lucas (2 * m) : ℝ) / 6) ^ 2 - 1) =
        (↑√5 * (Nat.fib (2 * m) : ℂ)) := by exact_mod_cast sqrt_lucas_even_div_six (m := m)
    have hfib_ne : (Nat.fib (2 * m) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    have hlim : (Nat.fib (2 * m) : ℂ) *
        (1 / (2 * ↑√(9 * ((Nat.lucas (2 * m) : ℝ) / 6) ^ 2 - 1)) *
          Complex.arctan (2 * ↑√(9 * ((Nat.lucas (2 * m) : ℝ) / 6) ^ 2 - 1) * z /
            (z ^ 2 + 1))) =
        1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m)) * z / (z ^ 2 + 1)) := by
      rw [hsq]; field_simp [hfib_ne]
    rw [hlim] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    have hevr : (balancingPoly ℝ (2 * n + 1)).eval ((Nat.lucas (2 * m) : ℝ) / 6) =
        (Nat.fib (2 * m * (2 * n + 1)) : ℝ) / Nat.fib (2 * m) :=
      eval_lucas_div_six_balancingPoly hm (2 * n + 1)
    rw [hevr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hfib_ne]

/-- `tsum` form of `hasSum_fib_even_mul_odd_div_pow`. -/
theorem tsum_fib_even_mul_odd_div_pow (m : ℕ) {z : ℂ} (hz : Real.goldenRatio ^ (2 * m) < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * m * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)) =
      1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m)) * z / (z ^ 2 + 1)) :=
  (hasSum_fib_even_mul_odd_div_pow m hz).tsum_eq

/-- Real specialization of `hasSum_fib_even_mul_odd_div_pow` for `φ ^ (2m) < z`. -/
theorem hasSum_fib_even_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * ((Nat.fib (2 * m * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)))
      (1 / √5 * Real.arctan (√5 * (Nat.fib (2 * m) : ℝ) * z / (z ^ 2 + 1))) := by
  have hzc : Real.goldenRatio ^ (2 * m) < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((pow_pos Real.goldenRatio_pos _).trans hz)]; exact hz
  refine real_hasSum_of_complex ?_
  have hc := hasSum_fib_even_mul_odd_div_pow m hzc
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_fib_even_mul_odd_div_pow_real`. -/
theorem tsum_fib_even_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * m * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)) =
      1 / √5 * Real.arctan (√5 * (Nat.fib (2 * m) : ℝ) * z / (z ^ 2 + 1)) :=
  (hasSum_fib_even_mul_odd_div_pow_real m hz).tsum_eq

/-- Complex arctangent series with even-indexed Lucas coefficients `L_{2m(2n + 1)}`, valid for
all `m : ℕ` and `φ ^ (2m) < ‖z‖`. -/
theorem hasSum_lucas_even_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m) < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) * ((Nat.lucas (2 * m * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)))
      (Complex.arctan (↑(Nat.lucas (2 * m)) * z / (z ^ 2 - 1))) := by
  cases m with
  | zero =>
    rw [show 2 * 0 = 0 by rfl, Nat.lucas_zero, Nat.cast_ofNat]
    have hz1 : 1 < ‖z‖ := by simpa using hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; linarith
    have hz2m1 : z ^ 2 - 1 ≠ 0 := fun h ↦ by
      have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
      rw [norm_pow, norm_one] at hnorm; nlinarith
    have hw : ‖(1 / z : ℂ)‖ < 1 := by
      rw [norm_div, norm_one, div_lt_one (zero_lt_one.trans hz1)]; exact hz1
    have hadd := (Complex.hasSum_arctan hw).add (Complex.hasSum_arctan hw)
    have hlim : Complex.arctan (1 / z) + Complex.arctan (1 / z) =
        Complex.arctan (2 * z / (z ^ 2 - 1)) := by
      rw [complex_arctan_add_of_norm_lt_one hw hw]; congr 1; field_simp [hz0, hz2m1]; ring
    rw [hlim] at hadd
    refine hadd.congr_fun fun n ↦ ?_
    rw [show 0 * (2 * n + 1) = 0 by ring, Nat.lucas_zero, Nat.cast_ofNat, one_div, inv_pow]; ring
  | succ k =>
    set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hx : 1 / 3 < (Nat.lucas (2 * m) : ℝ) / 6 := one_third_lt_lucas_even_div_six hm
    have hlam : |lambda1 ((Nat.lucas (2 * m) : ℝ) / 6)| < ‖z‖ := by
      rw [lambda1_lucas_even_div_six, abs_of_pos (pow_pos Real.goldenRatio_pos _)]; exact hz
    have hbase := (hasSum_lucasBalancingPoly_odd_div_pow hx hlam).mul_left (2 : ℂ)
    have hlim : (2 : ℂ) * ((1 / 2 : ℂ) *
        Complex.arctan (6 * ↑((Nat.lucas (2 * m) : ℝ) / 6) * z / (z ^ 2 - 1))) =
        Complex.arctan (↑(Nat.lucas (2 * m)) * z / (z ^ 2 - 1)) := by
      have h6 : (6 : ℂ) * ↑((Nat.lucas (2 * m) : ℝ) / 6) = (Nat.lucas (2 * m) : ℂ) := by
        push_cast; ring
      rw [h6]; ring
    rw [hlim] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    have hevr : (lucasBalancingPoly ℝ (2 * n + 1)).eval ((Nat.lucas (2 * m) : ℝ) / 6) =
        (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) / 2 :=
      eval_lucas_div_six_lucasBalancingPoly m (2 * n + 1)
    rw [hevr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]; ring

/-- `tsum` form of `hasSum_lucas_even_mul_odd_div_pow`. -/
theorem tsum_lucas_even_mul_odd_div_pow (m : ℕ) {z : ℂ} (hz : Real.goldenRatio ^ (2 * m) < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * m * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)) =
      Complex.arctan (↑(Nat.lucas (2 * m)) * z / (z ^ 2 - 1)) :=
  (hasSum_lucas_even_mul_odd_div_pow m hz).tsum_eq

/-- Real specialization of `hasSum_lucas_even_mul_odd_div_pow` for `φ ^ (2m) < z`. -/
theorem hasSum_lucas_even_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)))
      (Real.arctan ((Nat.lucas (2 * m) : ℝ) * z / (z ^ 2 - 1))) := by
  have hzc : Real.goldenRatio ^ (2 * m) < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((pow_pos Real.goldenRatio_pos _).trans hz)]; exact hz
  refine real_hasSum_of_complex ?_
  have hc := hasSum_lucas_even_mul_odd_div_pow m hzc
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_lucas_even_mul_odd_div_pow_real`. -/
theorem tsum_lucas_even_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas (2 * m * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)) =
      Real.arctan ((Nat.lucas (2 * m) : ℝ) * z / (z ^ 2 - 1)) :=
  (hasSum_lucas_even_mul_odd_div_pow_real m hz).tsum_eq

/-- Even-index Fibonacci series specialized at `z = L_{2m}`. -/
theorem hasSum_fib_even_mul_odd_div_lucas_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * m * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m) : ℝ) ^ (2 * n + 1))
      (1 / √5 *
        Real.arctan (√5 * ((Nat.fib (4 * m) : ℝ) / ((Nat.lucas (2 * m) : ℝ) ^ 2 + 1)))) := by
  have h := hasSum_fib_even_mul_odd_div_pow_real m (goldenRatio_pow_lt_lucas_even m)
  have h4m : (Nat.fib (4 * m) : ℝ) = (Nat.fib (2 * m) : ℝ) * Nat.lucas (2 * m) := by
    rw [show 4 * m = 2 * (2 * m) by ring]
    exact_mod_cast Nat.fib_two_mul_eq_fib_mul_lucas (2 * m)
  rw [h4m, show √5 * ((Nat.fib (2 * m) : ℝ) * Nat.lucas (2 * m) / ((Nat.lucas (2 * m) : ℝ) ^ 2 + 1))
    = √5 * (Nat.fib (2 * m) : ℝ) * Nat.lucas (2 * m) / ((Nat.lucas (2 * m) : ℝ) ^ 2 + 1) by ring]
  exact h.congr_fun fun n ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_fib_even_mul_odd_div_lucas_pow`. -/
theorem tsum_fib_even_mul_odd_div_lucas_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * m * (2 * n + 1)) : ℝ) /
        (Nat.lucas (2 * m) : ℝ) ^ (2 * n + 1) =
      1 / √5 *
        Real.arctan (√5 * ((Nat.fib (4 * m) : ℝ) / ((Nat.lucas (2 * m) : ℝ) ^ 2 + 1))) :=
  (hasSum_fib_even_mul_odd_div_lucas_pow m).tsum_eq

/-- Even-index Lucas series specialized at `z = L_{2m}`. -/
theorem hasSum_lucas_even_mul_odd_div_lucas_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m) : ℝ) ^ (2 * n + 1))
      (Real.arctan ((Nat.lucas (2 * m) : ℝ) ^ 2 / ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1))) := by
  have h := hasSum_lucas_even_mul_odd_div_pow_real m (goldenRatio_pow_lt_lucas_even m)
  rw [← sq] at h; exact h.congr_fun fun n ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_lucas_even_mul_odd_div_lucas_pow`. -/
theorem tsum_lucas_even_mul_odd_div_lucas_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) /
        (Nat.lucas (2 * m) : ℝ) ^ (2 * n + 1) =
      Real.arctan ((Nat.lucas (2 * m) : ℝ) ^ 2 / ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1)) :=
  (hasSum_lucas_even_mul_odd_div_lucas_pow m).tsum_eq

/-- Even-index Fibonacci series specialized at `z = F_{2m + 2}` for `1 ≤ m`. -/
theorem hasSum_fib_even_mul_odd_div_fib_add_two_pow {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * m * (2 * n + 1)) : ℝ) /
          (Nat.fib (2 * m + 2) : ℝ) ^ (2 * n + 1))
      (1 / √5 *
        Real.arctan
          (√5 * (((Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 2)) /
            ((Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3))))) := by
  have h := hasSum_fib_even_mul_odd_div_pow_real m (goldenRatio_pow_even_lt_fib_two_mul_add_two hm)
  have hcat : (Nat.fib (2 * m + 2) : ℝ) ^ 2 + 1 =
      (Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3) := by
    exact_mod_cast (fib_two_mul_add_two_sq_add_one m).trans (Nat.mul_comm _ _)
  rw [hcat, show √5 * (Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 2) /
      ((Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3)) =
    √5 * (((Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 2)) /
      ((Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3))) by ring] at h
  exact h.congr_fun fun n ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_fib_even_mul_odd_div_fib_add_two_pow`. -/
theorem tsum_fib_even_mul_odd_div_fib_add_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * m * (2 * n + 1)) : ℝ) /
        (Nat.fib (2 * m + 2) : ℝ) ^ (2 * n + 1) =
      1 / √5 *
        Real.arctan
          (√5 * (((Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 2)) /
            ((Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3)))) :=
  (hasSum_fib_even_mul_odd_div_fib_add_two_pow hm).tsum_eq

/-- Even-index Lucas series specialized at `z = F_{2m + 2}` for `1 ≤ m`. -/
theorem hasSum_lucas_even_mul_odd_div_fib_add_two_pow {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) /
          (Nat.fib (2 * m + 2) : ℝ) ^ (2 * n + 1))
      (Real.arctan
        (((Nat.lucas (2 * m) : ℝ) * Nat.fib (2 * m + 2)) /
          ((Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 4)))) := by
  have h :=
    hasSum_lucas_even_mul_odd_div_pow_real m (goldenRatio_pow_even_lt_fib_two_mul_add_two hm)
  have hcat : (Nat.fib (2 * m + 2) : ℝ) ^ 2 - 1 =
      (Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 4) := by
    have hint := fib_two_mul_add_two_sq_sub_one m
    have hr : ((Nat.fib (2 * m + 2) : ℤ) ^ 2 - 1 : ℤ) =
        (Nat.fib (2 * m) : ℤ) * Nat.fib (2 * m + 4) := by linarith
    exact_mod_cast hr
  rw [hcat] at h
  exact h.congr_fun fun n ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_lucas_even_mul_odd_div_fib_add_two_pow`. -/
theorem tsum_lucas_even_mul_odd_div_fib_add_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) /
        (Nat.fib (2 * m + 2) : ℝ) ^ (2 * n + 1) =
      Real.arctan
        (((Nat.lucas (2 * m) : ℝ) * Nat.fib (2 * m + 2)) /
          ((Nat.fib (2 * m) : ℝ) * Nat.fib (2 * m + 4))) :=
  (hasSum_lucas_even_mul_odd_div_fib_add_two_pow hm).tsum_eq

/-- For `1 ≤ m`, both roots of `z ^ 2 - √5 * F_{2m} * z + 1 = 0` lie strictly in
`(0, φ ^ (2m))`. -/
theorem roots_fib_even_arctan_one_lt_goldenRatio {m : ℕ} (hm : 1 ≤ m) :
    let z₁ := (√5 * (Nat.fib (2 * m) : ℝ) + √(5 * (Nat.fib (2 * m) : ℝ) ^ 2 - 4)) / 2
    let z₂ := (√5 * (Nat.fib (2 * m) : ℝ) - √(5 * (Nat.fib (2 * m) : ℝ) ^ 2 - 4)) / 2
    z₁ ^ 2 - √5 * (Nat.fib (2 * m) : ℝ) * z₁ + 1 = 0 ∧
      z₂ ^ 2 - √5 * (Nat.fib (2 * m) : ℝ) * z₂ + 1 = 0 ∧
      0 < z₂ ∧ z₂ < z₁ ∧ z₁ < Real.goldenRatio ^ (2 * m) := by
  intro z₁ z₂
  set F : ℝ := ↑(Nat.fib (2 * m))
  set L : ℝ := ↑(Nat.lucas (2 * m))
  have hF1 : 1 ≤ F := by dsimp [F]; exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (by omega))
  have hdisc : 0 < 5 * F ^ 2 - 4 := by nlinarith
  have hsq : √(5 * F ^ 2 - 4) ^ 2 = 5 * F ^ 2 - 4 := Real.sq_sqrt hdisc.le
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < √(5 * F ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
  have hsqrt_lt_F : √(5 * F ^ 2 - 4) < √5 * F := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √5 * F)]
    exact Real.sqrt_lt_sqrt hdisc.le (by linear_combination -(F ^ 2) * hs5)
  have hnorm : L ^ 2 = 5 * F ^ 2 + 4 := by
    have hr : L ^ 2 - 5 * F ^ 2 = 4 * (-1 : ℝ) ^ (2 * m) := by
      dsimp [L, F]; exact_mod_cast Nat.lucas_sq_sub_five_mul_fib_sq (2 * m)
    rw [pow_mul] at hr; norm_num at hr; linarith
  have hsqrt_lt_L : √(5 * F ^ 2 - 4) < L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L), hnorm]
    exact Real.sqrt_lt_sqrt hdisc.le (by linarith)
  have htwo_phi : 2 * Real.goldenRatio ^ (2 * m) = √5 * F + L := by
    have hL_eq : L = Real.goldenRatio ^ (2 * m) + Real.goldenRatio⁻¹ ^ (2 * m) :=
      coe_lucas_eq_goldenRatio_even m
    have hF_eq : √5 * F = Real.goldenRatio ^ (2 * m) - Real.goldenRatio⁻¹ ^ (2 * m) := by
      have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
      have heven : (-Real.goldenRatio⁻¹) ^ (2 * m) = Real.goldenRatio⁻¹ ^ (2 * m) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      dsimp [F]; rw [Real.coe_fib_eq, hpsi, heven]
      have hs5_ne : √5 ≠ 0 := by positivity
      field_simp
    linarith
  refine ⟨by dsimp [z₁]; linear_combination (hsq - F ^ 2 * hs5) / 4,
    by dsimp [z₂]; linear_combination (hsq - F ^ 2 * hs5) / 4,
    by dsimp [z₂]; linarith, by dsimp [z₁, z₂]; linarith, by dsimp [z₁]; linarith⟩

/-- For all `m : ℕ`, the roots of `z ^ 2 - L_{2m} * z - 1 = 0` satisfy
`z₂ < 0 < φ ^ (2m) < z₁`. -/
theorem roots_lucas_even_arctan_one (m : ℕ) :
    let z₁ := ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4)) / 2
    let z₂ := ((Nat.lucas (2 * m) : ℝ) - √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4)) / 2
    z₁ ^ 2 - (Nat.lucas (2 * m) : ℝ) * z₁ - 1 = 0 ∧
      z₂ ^ 2 - (Nat.lucas (2 * m) : ℝ) * z₂ - 1 = 0 ∧
      z₂ < 0 ∧ 0 < Real.goldenRatio ^ (2 * m) ∧ Real.goldenRatio ^ (2 * m) < z₁ := by
  intro z₁ z₂
  set L : ℝ := ↑(Nat.lucas (2 * m))
  have hsq : √(L ^ 2 + 4) ^ 2 = L ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hL_lt : L < √(L ^ 2 + 4) := by
    conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ L)]
    exact Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith)
  have hphi_lt_L : Real.goldenRatio ^ (2 * m) < L := goldenRatio_pow_lt_lucas_even m
  refine ⟨by dsimp [z₁]; linear_combination hsq / 4, by dsimp [z₂]; linear_combination hsq / 4,
    by dsimp [z₂]; linarith, pow_pos Real.goldenRatio_pos _, by dsimp [z₁]; linarith⟩

private lemma lucas_even_series_of_eq {t w θ : ℝ} (m : ℕ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hw : w = 2 * t / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * t ^ 2)))
    (hθ : Real.arctan t = θ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) * w ^ (2 * n + 1))
      θ := by
  set L : ℝ := ↑(Nat.lucas (2 * m))
  set z : ℝ := (L + √(L ^ 2 + 4 * t ^ 2)) / (2 * t)
  have hL_pos : 0 < L := by dsimp [L]; exact_mod_cast Nat.lucas_pos (2 * m)
  have hL_lt_sqrt : L < √(L ^ 2 + 4 * t ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hL_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg L) (by nlinarith)
  have hgz : Real.goldenRatio ^ (2 * m) < z :=
    (goldenRatio_pow_lt_lucas_even m).trans <|
      lt_of_lt_of_le (by linarith : L < (L + √(L ^ 2 + 4 * t ^ 2)) / 2) <|
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hz2m1 : z ^ 2 - 1 ≠ 0 := by
    have hz1 : 1 < z := (one_le_pow₀ Real.one_lt_goldenRatio.le).trans_lt hgz; nlinarith
  have hquad : t * z ^ 2 - L * z - t = 0 := by
    have hz_eq : 2 * t * z - L = √(L ^ 2 + 4 * t ^ 2) := by dsimp [z]; field_simp [ht0.ne']; ring
    have hsq_z : (2 * t * z - L) ^ 2 = L ^ 2 + 4 * t ^ 2 := by
      rw [hz_eq, Real.sq_sqrt (by positivity)]
    exact (mul_eq_zero.mp (by linear_combination hsq_z :
      4 * t * (t * z ^ 2 - L * z - t) = 0)).resolve_left (by positivity)
  have harg : L * z / (z ^ 2 - 1) = t := by rw [div_eq_iff hz2m1]; linarith
  have hw_eq : w = z⁻¹ := by rw [hw]; dsimp [z]; rw [inv_div]
  have hbase := hasSum_lucas_even_mul_odd_div_pow_real m hgz
  rw [harg, hθ] at hbase
  exact hbase.congr_fun fun n ↦ by rw [hw_eq, inv_pow]; ring

/-- Series for `π / 4` with even-indexed Lucas coefficients `L_{2m(2n + 1)}` (`m : ℕ`). -/
theorem hasSum_pi_div_four_lucas_even (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
          (2 / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (2 * n + 1))
      (π / 4) :=
  lucas_even_series_of_eq m zero_lt_one le_rfl (by norm_num) Real.arctan_one

/-- `tsum` form of `hasSum_pi_div_four_lucas_even`. -/
theorem tsum_pi_div_four_lucas_even (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
        (2 / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (2 * n + 1) =
      π / 4 :=
  (hasSum_pi_div_four_lucas_even m).tsum_eq

/-- Specialization `m = 0` of `hasSum_pi_div_four_lucas_even`, yielding the Machin-type series
for `π / 8` at `1 / (1 + √2)`. -/
theorem hasSum_pi_div_eight_inv_one_add_sqrt_two :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ↑(2 * n + 1) * (1 / (1 + √2)) ^ (2 * n + 1)) (π / 8) := by
  have h := (hasSum_pi_div_four_lucas_even 0).mul_left (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (π / 4) = π / 8 by ring] at h
  have hr : (2 : ℝ) / (2 + √(2 ^ 2 + 4)) = 1 / (1 + √2) := by
    have h8 : √((2 : ℝ) ^ 2 + 4) = 2 * √2 := by
      rw [show (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]; have h12 : 1 + √2 ≠ 0 := by positivity
    field_simp [h12]
  refine h.congr_fun fun n ↦ ?_
  rw [show 2 * 0 * (2 * n + 1) = 0 by ring, show 2 * 0 = 0 by rfl, Nat.lucas_zero,
    Nat.cast_ofNat, hr]; ring

/-- `tsum` form of `hasSum_pi_div_eight_inv_one_add_sqrt_two`. -/
theorem tsum_pi_div_eight_inv_one_add_sqrt_two :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (1 / (1 + √2)) ^ (2 * n + 1) = π / 8 :=
  hasSum_pi_div_eight_inv_one_add_sqrt_two.tsum_eq

/-- Specialization `m = 1` of `hasSum_pi_div_four_lucas_even`:
`∑ (-1) ^ n / (2n + 1) * L_{4n + 2} * (2 / (3 + √13)) ^ (2n + 1) = π / 4`. -/
theorem hasSum_pi_div_four_lucas_four_add_two :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (4 * n + 2) : ℝ) * (2 / (3 + √13)) ^ (2 * n + 1))
      (π / 4) := by
  refine (hasSum_pi_div_four_lucas_even 1).congr_fun fun n ↦ ?_
  rw [show 2 * 1 * (2 * n + 1) = 4 * n + 2 by ring, show 2 * 1 = 2 by rfl, Nat.lucas_two]
  norm_num

/-- `tsum` form of `hasSum_pi_div_four_lucas_four_add_two`. -/
theorem tsum_pi_div_four_lucas_four_add_two :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (4 * n + 2) : ℝ) *
        (2 / (3 + √13)) ^ (2 * n + 1) =
      π / 4 :=
  hasSum_pi_div_four_lucas_four_add_two.tsum_eq

/-- Series for `π / 6` with even-indexed Lucas coefficients `L_{2m(2n + 1)}`. -/
theorem hasSum_pi_div_six_lucas_even (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
          (2 / (√3 * (Nat.lucas (2 * m) : ℝ) + √(3 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^
            (2 * n + 1))
      (π / 6) := by
  set L : ℝ := ↑(Nat.lucas (2 * m))
  refine lucas_even_series_of_eq m (by positivity)
    (inv_le_one_of_one_le₀ sqrt_three_bounds.1.le) ?_ Real.arctan_inv_sqrt_three
  have hmul : √3 * (L + √(L ^ 2 + 4 * (√3)⁻¹ ^ 2)) = √3 * L + √(3 * L ^ 2 + 4) := by
    have hsq : √3 * √(L ^ 2 + 4 * (√3)⁻¹ ^ 2) = √(3 * L ^ 2 + 4) := by
      rw [← Real.sqrt_mul (by norm_num), inv_pow, Real.sq_sqrt (by norm_num)]; congr 1; ring
    linarith
  have hs3 : √3 ≠ 0 := by positivity
  change 2 / (√3 * L + √(3 * L ^ 2 + 4)) = 2 * (√3)⁻¹ / (L + √(L ^ 2 + 4 * (√3)⁻¹ ^ 2))
  rw [div_eq_div_iff (by positivity) (by positivity), ← hmul]
  calc
    2 * (L + √(L ^ 2 + 4 * (√3)⁻¹ ^ 2))
      = 2 * ((√3)⁻¹ * (√3 * (L + √(L ^ 2 + 4 * (√3)⁻¹ ^ 2)))) := by
          rw [← mul_assoc (√3)⁻¹, inv_mul_cancel₀ hs3, one_mul]
    _ = 2 * (√3)⁻¹ * (√3 * (L + √(L ^ 2 + 4 * (√3)⁻¹ ^ 2))) := by ring

/-- `tsum` form of `hasSum_pi_div_six_lucas_even`. -/
theorem tsum_pi_div_six_lucas_even (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
        (2 / (√3 * (Nat.lucas (2 * m) : ℝ) + √(3 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^
          (2 * n + 1) =
      π / 6 :=
  (hasSum_pi_div_six_lucas_even m).tsum_eq

/-- Series for `π / 12` with even-indexed Lucas coefficients `L_{2m(2n + 1)}`. -/
theorem hasSum_pi_div_twelve_lucas_even (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
          (2 * (2 - √3) /
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^
            (2 * n + 1))
      (π / 12) :=
  lucas_even_series_of_eq m (by linarith [sqrt_three_bounds.2])
    (by linarith [sqrt_three_bounds.1]) rfl real_arctan_two_sub_sqrt_three

/-- `tsum` form of `hasSum_pi_div_twelve_lucas_even`. -/
theorem tsum_pi_div_twelve_lucas_even (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
        (2 * (2 - √3) /
          ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^
          (2 * n + 1) =
      π / 12 :=
  (hasSum_pi_div_twelve_lucas_even m).tsum_eq

/-- Series for `π / 5` with even-indexed Lucas coefficients `L_{2m(2n + 1)}`. -/
theorem hasSum_pi_div_five_lucas_even (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
          (2 * √(5 - 2 * √5) /
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * (5 - 2 * √5)))) ^
            (2 * n + 1))
      (π / 5) := by
  obtain ⟨h5_pos, h5_le⟩ := five_sub_two_sqrt_five_bounds
  refine lucas_even_series_of_eq m (Real.sqrt_pos.mpr h5_pos) (Real.sqrt_le_one.mpr h5_le) ?_
    real_arctan_sqrt_five_sub_two_sqrt_five
  rw [Real.sq_sqrt h5_pos.le]

/-- `tsum` form of `hasSum_pi_div_five_lucas_even`. -/
theorem tsum_pi_div_five_lucas_even (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas (2 * m * (2 * n + 1)) : ℝ) *
        (2 * √(5 - 2 * √5) /
          ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * (5 - 2 * √5)))) ^
          (2 * n + 1) =
      π / 5 :=
  (hasSum_pi_div_five_lucas_even m).tsum_eq

end EvenFibLucas

end Papers.arxiv_2207_09451

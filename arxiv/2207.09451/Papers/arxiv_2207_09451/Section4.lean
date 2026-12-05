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
# Section 4: Modulo-4 Subseries Identities for $\pi$

This module formalizes the modulo-4 subseries identities for balancing and Lucas-balancing
polynomials derived from Chen's subseries summation formula, their real specializations (including
the degenerate boundary `x = 1 / 3`), the four exotic `x = 1` representations of `\pi / 3` and
`\pi / 6` with balancing and Lucas-balancing numbers, and the general Fibonacci and Lucas modulo-4
subseries identities for `\pi`.

## Main declarations

* `hasSum_balancingPoly_subseries`, `tsum_balancingPoly_subseries`,
  `hasSum_lucasBalancingPoly_subseries`, `tsum_lucasBalancingPoly_subseries`: complex modulo-4
  subseries identities for `B_{4n+3}(x)` and `C_{4n+3}(x)` on `1 / 3 < x` and `|λ₁(x)| < ‖z‖`.
* `hasSum_balancingPoly_subseries_real`, `tsum_balancingPoly_subseries_real`,
  `hasSum_lucasBalancingPoly_subseries_real`, `tsum_lucasBalancingPoly_subseries_real`,
  `hasSum_lucasBalancingPoly_subseries_real_one_third`,
  `hasSum_lucasBalancingPoly_subseries_real_of_le`: real specializations for `λ₁(x) < z`, including
  the boundary case `x = 1 / 3`.
* `hasSum_pi_div_three_balancingNum`, `tsum_pi_div_three_balancingNum`,
  `hasSum_pi_div_three_lucasBalancingNum`, `tsum_pi_div_three_lucasBalancingNum`,
  `hasSum_pi_div_six_balancingPoly_one`, `tsum_pi_div_six_balancingPoly_one`,
  `hasSum_pi_div_six_lucasBalancingNum`, `tsum_pi_div_six_lucasBalancingNum`: the four `x = 1`
  series identities for `\pi / 3` and `\pi / 6`.
* `hasSum_pi_div_two_fib_odd_subseries`, `tsum_pi_div_two_fib_odd_subseries`,
  `hasSum_pi_div_two_fib_subseries_zero`, `pi_div_two_fib_subseries_zero`,
  `hasSum_pi_div_eight_fib_subseries_zero_goldenRatio`,
  `pi_div_eight_fib_subseries_zero_goldenRatio`: odd-index Fibonacci modulo-4 subseries for
  `\pi / 2` and their `m = 0` golden-ratio simplifications.
* `hasSum_pi_div_two_lucas_even_subseries`, `tsum_pi_div_two_lucas_even_subseries`: even-index
  Lucas modulo-4 subseries for `\pi / 2`.
* `hasSum_pi_div_six_lucas_even_subseries`, `tsum_pi_div_six_lucas_even_subseries`: even-index
  Lucas modulo-4 subseries for `\pi / 6`.
* `hasSum_pi_div_six_fib_odd_subseries`, `tsum_pi_div_six_fib_odd_subseries`: odd-index
  Fibonacci modulo-4 subseries for `\pi / 6`.

## Source correspondence

* `main.tex` (Section 4, lines 523--625):
  * `\label{thm1_sub}` —
    `hasSum_balancingPoly_subseries` and `hasSum_lucasBalancingPoly_subseries`.
  * `\label{bm0}`, `\label{cm1}` —
    `hasSum_pi_div_three_balancingNum`, `hasSum_pi_div_three_lucasBalancingNum`,
    `hasSum_pi_div_six_balancingPoly_one`, and `hasSum_pi_div_six_lucasBalancingNum` together with
    their `tsum` equations.
  * `\label{thm2_sub}` and `m = 0` specializations —
    `hasSum_pi_div_two_fib_odd_subseries`, `tsum_pi_div_two_fib_odd_subseries`,
    `pi_div_two_fib_subseries_zero`, and `pi_div_eight_fib_subseries_zero_goldenRatio`.
  * `\label{thm3_sub}` — `hasSum_pi_div_two_lucas_even_subseries` and
    `tsum_pi_div_two_lucas_even_subseries`.
  * `\label{thm4_sub}` — `hasSum_pi_div_six_lucas_even_subseries` and
    `tsum_pi_div_six_lucas_even_subseries`.
  * `\label{thm5_sub}` — `hasSum_pi_div_six_fib_odd_subseries` and
    `tsum_pi_div_six_fib_odd_subseries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

/-! ### General complex and real modulo-4 subseries -/

private lemma norm_root_div_lt_one {x : ℝ} (hx : 1 / 3 < x) {z : ℂ} (hz : |lambda1 x| < ‖z‖) :
    ‖(lambda1 x : ℂ) / z‖ < 1 ∧ ‖(lambda2 x : ℂ) / z‖ < 1 ∧ z ≠ 0 := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (abs_nonneg _) hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have h1pos : 0 < lambda1 x := lambda1_pos hx.le
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have h1_lt : ‖(lambda1 x : ℂ) / z‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one hz_pos]
    exact hz
  have h2_lt : ‖(lambda2 x : ℂ) / z‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one hz_pos]
    have habs : |lambda2 x| < |lambda1 x| := by
      rw [abs_of_pos h2pos, abs_of_pos h1pos]
      exact lambda2_lt_lambda1 hx
    exact habs.trans hz
  exact ⟨h1_lt, h2_lt, hz_ne⟩

/-- Complex modulo-4 subseries identity for balancing polynomials `B_{4n + 3}(x)` when `1 / 3 < x`
and `|λ₁(x)| < ‖z‖`. -/
theorem hasSum_balancingPoly_subseries {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((balancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3)))
      (1 / (8 * ↑√(9 * x ^ 2 - 1)) *
          Complex.log
            ((z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) /
              (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1)) -
        1 / (4 * ↑√(9 * x ^ 2 - 1)) *
          Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1))) := by
  obtain ⟨hw1, hw2, hz_ne⟩ := norm_root_div_lt_one hx hz
  set w1 : ℂ := (lambda1 x : ℂ) / z
  set w2 : ℂ := (lambda2 x : ℂ) / z
  have hsub := ((hasSum_chen_subseries hw1).sub (hasSum_chen_subseries hw2)).mul_left
    (1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)))
  have hrad_pos : 0 < √(9 * x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hrad_ne : (√(9 * x ^ 2 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrad_pos.ne'
  have hdiff_c : 2 * (√(9 * x ^ 2 - 1) : ℂ) = (lambda1 x : ℂ) - (lambda2 x : ℂ) := by
    exact_mod_cast (lambda1_sub_lambda2 x).symm
  have hmul_c : (1 : ℂ) = (lambda1 x : ℂ) * (lambda2 x : ℂ) := by
    exact_mod_cast (lambda1_mul_lambda2 hx.le).symm
  have hterm : (fun n : ℕ ↦
      1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) *
        (w1 ^ (4 * n + 3) / ↑(4 * n + 3) - w2 ^ (4 * n + 3) / ↑(4 * n + 3))) =
      (fun n : ℕ ↦
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((balancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3))) := by
    ext n
    rw [eval_balancingPoly_eq_binet hx (4 * n + 3), lambda1_sub_lambda2 x]
    push_cast
    rw [div_pow, div_pow]
    field_simp [hz_ne, hrad_ne]
  have hlog_arg :
      ((1 + w1) * (1 - w2)) / ((1 - w1) * (1 + w2)) =
        (z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) /
          (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1) := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
    have hnum : (1 + w1) * (1 - w2) =
        (z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) / z ^ 2 := by
      calc
        (1 + w1) * (1 - w2) = ((z + lambda1 x) * (z - lambda2 x)) / z ^ 2 := by
          dsimp [w1, w2]
          field_simp [hz_ne]
        _ = (z ^ 2 + ((lambda1 x : ℂ) - lambda2 x) * z - lambda1 x * lambda2 x) / z ^ 2 := by ring
        _ = (z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) / z ^ 2 := by rw [← hdiff_c, ← hmul_c]
    have hden : (1 - w1) * (1 + w2) =
        (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1) / z ^ 2 := by
      calc
        (1 - w1) * (1 + w2) = ((z - lambda1 x) * (z + lambda2 x)) / z ^ 2 := by
          dsimp [w1, w2]
          field_simp [hz_ne]
        _ = (z ^ 2 - ((lambda1 x : ℂ) - lambda2 x) * z - lambda1 x * lambda2 x) / z ^ 2 := by ring
        _ = (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1) / z ^ 2 := by rw [← hdiff_c, ← hmul_c]
    rw [hnum, hden, div_div_div_cancel_right₀ hz2]
  have harc_arg : (w1 - w2) / (1 + w1 * w2) = 2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1) := by
    dsimp [w1, w2]
    have h1 : (lambda1 x : ℂ) / z - (lambda2 x : ℂ) / z =
        (2 * ↑√(9 * x ^ 2 - 1) * z) / z ^ 2 := by
      calc
        (lambda1 x : ℂ) / z - (lambda2 x : ℂ) / z =
            (((lambda1 x : ℂ) - lambda2 x) * z) / z ^ 2 := by
          field_simp [hz_ne]
        _ = (2 * ↑√(9 * x ^ 2 - 1) * z) / z ^ 2 := by rw [← hdiff_c]
    have h2 : 1 + ((lambda1 x : ℂ) / z) * ((lambda2 x : ℂ) / z) = (z ^ 2 + 1) / z ^ 2 := by
      calc
        1 + ((lambda1 x : ℂ) / z) * ((lambda2 x : ℂ) / z) =
            (z ^ 2 + (lambda1 x : ℂ) * lambda2 x) / z ^ 2 := by
          field_simp [hz_ne]
        _ = (z ^ 2 + 1) / z ^ 2 := by rw [← hmul_c]
    rw [h1, h2, div_div_div_cancel_right₀ (pow_ne_zero 2 hz_ne)]
  have hlog := complex_log_one_add_div_one_sub_sub hw1 hw2
  have harc := complex_arctan_sub_of_norm_lt_one hw1 hw2
  have hlim :
      1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) *
          ((1 / 4 * Complex.log ((1 + w1) / (1 - w1)) - 1 / 2 * Complex.arctan w1) -
            (1 / 4 * Complex.log ((1 + w2) / (1 - w2)) - 1 / 2 * Complex.arctan w2)) =
        1 / (8 * ↑√(9 * x ^ 2 - 1)) *
            Complex.log
              ((z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) /
                (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1)) -
          1 / (4 * ↑√(9 * x ^ 2 - 1)) *
            Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) := by
    have h1 : 1 / 4 * Complex.log ((1 + w1) / (1 - w1)) -
        1 / 4 * Complex.log ((1 + w2) / (1 - w2)) =
        1 / 4 * Complex.log ((z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) /
          (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1)) := by
      rw [← mul_sub, hlog, hlog_arg]
    have h2 : 1 / 2 * Complex.arctan w1 - 1 / 2 * Complex.arctan w2 =
        1 / 2 * Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) := by
      rw [← mul_sub, harc, harc_arg]
    linear_combination 1 / (2 * (√(9 * x ^ 2 - 1) : ℂ)) * (h1 - h2)
  rwa [hterm, hlim] at hsub

/-- Complex `tsum` identity for balancing polynomial modulo-4 subseries. -/
theorem tsum_balancingPoly_subseries {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    (∑' n : ℕ,
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((balancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3))) =
      1 / (8 * ↑√(9 * x ^ 2 - 1)) *
          Complex.log
            ((z ^ 2 + 2 * ↑√(9 * x ^ 2 - 1) * z - 1) /
              (z ^ 2 - 2 * ↑√(9 * x ^ 2 - 1) * z - 1)) -
        1 / (4 * ↑√(9 * x ^ 2 - 1)) *
          Complex.arctan (2 * ↑√(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) :=
  (hasSum_balancingPoly_subseries hx hz).tsum_eq

/-- Complex modulo-4 subseries identity for Lucas-balancing polynomials `C_{4n + 3}(x)` when
`1 / 3 < x` and `|λ₁(x)| < ‖z‖`. -/
theorem hasSum_lucasBalancingPoly_subseries {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((lucasBalancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3)))
      ((1 / 8 : ℂ) * Complex.log ((z ^ 2 + 6 * ↑x * z + 1) / (z ^ 2 - 6 * ↑x * z + 1)) -
        (1 / 4 : ℂ) * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1))) := by
  obtain ⟨hw1, hw2, hz_ne⟩ := norm_root_div_lt_one hx hz
  set w1 : ℂ := (lambda1 x : ℂ) / z
  set w2 : ℂ := (lambda2 x : ℂ) / z
  have hadd := ((hasSum_chen_subseries hw1).add (hasSum_chen_subseries hw2)).mul_left (1 / 2 : ℂ)
  have hadd_c : 6 * (x : ℂ) = (lambda1 x : ℂ) + (lambda2 x : ℂ) := by
    exact_mod_cast (lambda1_add_lambda2 x).symm
  have hmul_c : (1 : ℂ) = (lambda1 x : ℂ) * (lambda2 x : ℂ) := by
    exact_mod_cast (lambda1_mul_lambda2 hx.le).symm
  have hterm : (fun n : ℕ ↦
      (1 / 2 : ℂ) * (w1 ^ (4 * n + 3) / ↑(4 * n + 3) + w2 ^ (4 * n + 3) / ↑(4 * n + 3))) =
      (fun n : ℕ ↦
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((lucasBalancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3))) := by
    ext n
    rw [eval_lucasBalancingPoly_eq_binet hx.le (4 * n + 3)]
    push_cast
    rw [div_pow, div_pow]
    field_simp [hz_ne]
  have hlog_arg :
      ((1 + w1) * (1 + w2)) / ((1 - w1) * (1 - w2)) =
        (z ^ 2 + 6 * ↑x * z + 1) / (z ^ 2 - 6 * ↑x * z + 1) := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
    have hnum : (1 + w1) * (1 + w2) = (z ^ 2 + 6 * ↑x * z + 1) / z ^ 2 := by
      calc
        (1 + w1) * (1 + w2) = ((z + lambda1 x) * (z + lambda2 x)) / z ^ 2 := by
          dsimp [w1, w2]
          field_simp [hz_ne]
        _ = (z ^ 2 + ((lambda1 x : ℂ) + lambda2 x) * z + lambda1 x * lambda2 x) / z ^ 2 := by ring
        _ = (z ^ 2 + 6 * ↑x * z + 1) / z ^ 2 := by rw [← hadd_c, ← hmul_c]
    have hden : (1 - w1) * (1 - w2) = (z ^ 2 - 6 * ↑x * z + 1) / z ^ 2 := by
      calc
        (1 - w1) * (1 - w2) = ((z - lambda1 x) * (z - lambda2 x)) / z ^ 2 := by
          dsimp [w1, w2]
          field_simp [hz_ne]
        _ = (z ^ 2 - ((lambda1 x : ℂ) + lambda2 x) * z + lambda1 x * lambda2 x) / z ^ 2 := by ring
        _ = (z ^ 2 - 6 * ↑x * z + 1) / z ^ 2 := by rw [← hadd_c, ← hmul_c]
    rw [hnum, hden, div_div_div_cancel_right₀ hz2]
  have harc_arg : (w1 + w2) / (1 - w1 * w2) = 6 * ↑x * z / (z ^ 2 - 1) := by
    dsimp [w1, w2]
    have h1 : (lambda1 x : ℂ) / z + (lambda2 x : ℂ) / z = (6 * ↑x * z) / z ^ 2 := by
      calc
        (lambda1 x : ℂ) / z + (lambda2 x : ℂ) / z =
            (((lambda1 x : ℂ) + lambda2 x) * z) / z ^ 2 := by
          field_simp [hz_ne]
        _ = (6 * ↑x * z) / z ^ 2 := by rw [← hadd_c]
    have h2 : 1 - ((lambda1 x : ℂ) / z) * ((lambda2 x : ℂ) / z) = (z ^ 2 - 1) / z ^ 2 := by
      calc
        1 - ((lambda1 x : ℂ) / z) * ((lambda2 x : ℂ) / z) =
            (z ^ 2 - (lambda1 x : ℂ) * lambda2 x) / z ^ 2 := by
          field_simp [hz_ne]
        _ = (z ^ 2 - 1) / z ^ 2 := by rw [← hmul_c]
    rw [h1, h2, div_div_div_cancel_right₀ (pow_ne_zero 2 hz_ne)]
  have hlog := complex_log_one_add_div_one_sub_add hw1 hw2
  have harc := complex_arctan_add_of_norm_lt_one hw1 hw2
  have hlim :
      (1 / 2 : ℂ) *
          ((1 / 4 * Complex.log ((1 + w1) / (1 - w1)) - 1 / 2 * Complex.arctan w1) +
            (1 / 4 * Complex.log ((1 + w2) / (1 - w2)) - 1 / 2 * Complex.arctan w2)) =
        (1 / 8 : ℂ) * Complex.log ((z ^ 2 + 6 * ↑x * z + 1) / (z ^ 2 - 6 * ↑x * z + 1)) -
          (1 / 4 : ℂ) * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1)) := by
    have h1 : 1 / 4 * Complex.log ((1 + w1) / (1 - w1)) +
        1 / 4 * Complex.log ((1 + w2) / (1 - w2)) =
        1 / 4 * Complex.log ((z ^ 2 + 6 * ↑x * z + 1) / (z ^ 2 - 6 * ↑x * z + 1)) := by
      rw [← mul_add, hlog, hlog_arg]
    have h2 : 1 / 2 * Complex.arctan w1 + 1 / 2 * Complex.arctan w2 =
        1 / 2 * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1)) := by
      rw [← mul_add, harc, harc_arg]
    linear_combination (1 / 2 : ℂ) * (h1 - h2)
  rwa [hterm, hlim] at hadd

/-- Complex `tsum` identity for Lucas-balancing polynomial modulo-4 subseries. -/
theorem tsum_lucasBalancingPoly_subseries {x : ℝ} (hx : 1 / 3 < x) {z : ℂ}
    (hz : |lambda1 x| < ‖z‖) :
    (∑' n : ℕ,
        (1 : ℂ) / ↑(4 * n + 3) *
          ((((lucasBalancingPoly ℝ (4 * n + 3)).eval x : ℝ) : ℂ) / z ^ (4 * n + 3))) =
      (1 / 8 : ℂ) * Complex.log ((z ^ 2 + 6 * ↑x * z + 1) / (z ^ 2 - 6 * ↑x * z + 1)) -
        (1 / 4 : ℂ) * Complex.arctan (6 * ↑x * z / (z ^ 2 - 1)) :=
  (hasSum_lucasBalancingPoly_subseries hx hz).tsum_eq

/-- Real modulo-4 subseries identity for balancing polynomials `B_{4n + 3}(x)` when `1 / 3 < x`
and `λ₁(x) < z`. -/
theorem hasSum_balancingPoly_subseries_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * ((balancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3)))
      (1 / (8 * √(9 * x ^ 2 - 1)) *
          Real.log
            ((z ^ 2 + 2 * √(9 * x ^ 2 - 1) * z - 1) /
              (z ^ 2 - 2 * √(9 * x ^ 2 - 1) * z - 1)) -
        1 / (4 * √(9 * x ^ 2 - 1)) * Real.arctan (2 * √(9 * x ^ 2 - 1) * z / (z ^ 2 + 1))) := by
  have h1pos : 0 < lambda1 x := lambda1_pos hx.le
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have hz_norm : |lambda1 x| < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pos, abs_of_pos (h1pos.trans hz)]
    exact hz
  have hnum : 0 < z ^ 2 + 2 * √(9 * x ^ 2 - 1) * z - 1 := by
    have hfac : z ^ 2 + 2 * √(9 * x ^ 2 - 1) * z - 1 = (z + lambda1 x) * (z - lambda2 x) := by
      rw [← lambda1_sub_lambda2 x, ← lambda1_mul_lambda2 hx.le]
      ring
    rw [hfac]
    exact mul_pos (by linarith) (sub_pos.mpr ((lambda2_lt_lambda1 hx).trans hz))
  have hden : 0 < z ^ 2 - 2 * √(9 * x ^ 2 - 1) * z - 1 := by
    have hfac : z ^ 2 - 2 * √(9 * x ^ 2 - 1) * z - 1 = (z - lambda1 x) * (z + lambda2 x) := by
      rw [← lambda1_sub_lambda2 x, ← lambda1_mul_lambda2 hx.le]
      ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hz) (by linarith)
  have hratio : 0 ≤ (z ^ 2 + 2 * √(9 * x ^ 2 - 1) * z - 1) /
      (z ^ 2 - 2 * √(9 * x ^ 2 - 1) * z - 1) := (div_pos hnum hden).le
  refine real_hasSum_of_complex ?_
  have hc := hasSum_balancingPoly_subseries hx hz_norm
  convert hc using 1
  · ext n
    push_cast
    rfl
  · push_cast
    rw [Complex.ofReal_log hratio]
    push_cast
    rfl

/-- Real `tsum` identity for balancing polynomial modulo-4 subseries. -/
theorem tsum_balancingPoly_subseries_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    (∑' n : ℕ,
        (1 : ℝ) / ↑(4 * n + 3) * ((balancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3))) =
      1 / (8 * √(9 * x ^ 2 - 1)) *
          Real.log
            ((z ^ 2 + 2 * √(9 * x ^ 2 - 1) * z - 1) /
              (z ^ 2 - 2 * √(9 * x ^ 2 - 1) * z - 1)) -
        1 / (4 * √(9 * x ^ 2 - 1)) * Real.arctan (2 * √(9 * x ^ 2 - 1) * z / (z ^ 2 + 1)) :=
  (hasSum_balancingPoly_subseries_real hx hz).tsum_eq

/-- Real modulo-4 subseries identity for Lucas-balancing polynomials `C_{4n + 3}(x)` when
`1 / 3 < x` and `λ₁(x) < z`. -/
theorem hasSum_lucasBalancingPoly_subseries_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * ((lucasBalancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3)))
      ((1 / 8 : ℝ) * Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) -
        (1 / 4 : ℝ) * Real.arctan (6 * x * z / (z ^ 2 - 1))) := by
  have h1pos : 0 < lambda1 x := lambda1_pos hx.le
  have h2pos : 0 < lambda2 x := lambda2_pos hx.le
  have hz_norm : |lambda1 x| < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pos, abs_of_pos (h1pos.trans hz)]
    exact hz
  have hnum : 0 < z ^ 2 + 6 * x * z + 1 := by
    have hzpos : 0 < z := h1pos.trans hz
    have hxpos : 0 < x := by linarith
    positivity
  have hden : 0 < z ^ 2 - 6 * x * z + 1 := by
    have hfac : z ^ 2 - 6 * x * z + 1 = (z - lambda1 x) * (z - lambda2 x) := by
      rw [← lambda1_add_lambda2 x, ← lambda1_mul_lambda2 hx.le]
      ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hz) (sub_pos.mpr ((lambda2_lt_lambda1 hx).trans hz))
  have hratio : 0 ≤ (z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1) := (div_pos hnum hden).le
  refine real_hasSum_of_complex ?_
  have hc := hasSum_lucasBalancingPoly_subseries hx hz_norm
  convert hc using 1
  · ext n
    push_cast
    rfl
  · push_cast
    rw [Complex.ofReal_log hratio]
    push_cast
    rfl

/-- Real `tsum` identity for Lucas-balancing polynomial modulo-4 subseries. -/
theorem tsum_lucasBalancingPoly_subseries_real {x z : ℝ} (hx : 1 / 3 < x) (hz : lambda1 x < z) :
    (∑' n : ℕ,
        (1 : ℝ) / ↑(4 * n + 3) * ((lucasBalancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3))) =
      (1 / 8 : ℝ) * Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) -
        (1 / 4 : ℝ) * Real.arctan (6 * x * z / (z ^ 2 - 1)) :=
  (hasSum_lucasBalancingPoly_subseries_real hx hz).tsum_eq

/-- Degenerate `x = 1 / 3` real modulo-4 subseries identity for Lucas-balancing polynomials when
`1 < z`. -/
theorem hasSum_lucasBalancingPoly_subseries_real_one_third {z : ℝ} (hz : 1 < z) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) *
          ((lucasBalancingPoly ℝ (4 * n + 3)).eval (1 / 3 : ℝ) / z ^ (4 * n + 3)))
      ((1 / 8 : ℝ) *
          Real.log ((z ^ 2 + 6 * (1 / 3 : ℝ) * z + 1) / (z ^ 2 - 6 * (1 / 3 : ℝ) * z + 1)) -
        (1 / 4 : ℝ) * Real.arctan (6 * (1 / 3 : ℝ) * z / (z ^ 2 - 1))) := by
  have hzpos : 0 < z := by linarith
  have hw : ‖(1 / z : ℂ)‖ < 1 := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos]
    exact inv_lt_one_of_one_lt₀ hz
  have hc := hasSum_chen_subseries hw
  have hr :
      HasSum
        (fun n : ℕ ↦
          (1 : ℝ) / ↑(4 * n + 3) *
            ((lucasBalancingPoly ℝ (4 * n + 3)).eval (1 / 3 : ℝ) / z ^ (4 * n + 3)))
        ((1 / 4 : ℝ) * Real.log ((z + 1) / (z - 1)) - (1 / 2 : ℝ) * Real.arctan (1 / z)) := by
    refine real_hasSum_of_complex ?_
    convert hc using 1
    · ext n
      rw [eval_lucasBalancingPoly_one_third]
      push_cast
      rw [div_pow, one_pow]
      ring
    · have harg : (1 + (1 / z : ℂ)) / (1 - (1 / z : ℂ)) = (((z + 1) / (z - 1) : ℝ) : ℂ) := by
        have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
        push_cast
        field_simp [hzc]
      have hpos : 0 ≤ (z + 1) / (z - 1) := div_nonneg (by linarith) (by linarith)
      push_cast
      rw [Complex.ofReal_log hpos, ← harg]
  have hlog_eq :
      (1 / 8 : ℝ) *
          Real.log ((z ^ 2 + 6 * (1 / 3 : ℝ) * z + 1) / (z ^ 2 - 6 * (1 / 3 : ℝ) * z + 1)) =
        (1 / 4 : ℝ) * Real.log ((z + 1) / (z - 1)) := by
    have hsq :
        (z ^ 2 + 6 * (1 / 3 : ℝ) * z + 1) / (z ^ 2 - 6 * (1 / 3 : ℝ) * z + 1) =
          ((z + 1) / (z - 1)) ^ 2 := by
      have h63 : (6 : ℝ) * (1 / 3 : ℝ) = 2 := by norm_num
      have hnum : z ^ 2 + 2 * z + 1 = (z + 1) ^ 2 := by ring
      have hden : z ^ 2 - 2 * z + 1 = (z - 1) ^ 2 := by ring
      rw [h63, hnum, hden, div_pow]
    rw [hsq, Real.log_pow]
    ring
  have harc_eq :
      (1 / 4 : ℝ) * Real.arctan (6 * (1 / 3 : ℝ) * z / (z ^ 2 - 1)) =
        (1 / 2 : ℝ) * Real.arctan (1 / z) := by
    have hinv_lo : -1 < 1 / z := by
      have h1 : 0 < 1 / z := by positivity
      linarith
    have hinv_hi : 1 / z < 1 := by
      rw [one_div]
      exact inv_lt_one_of_one_lt₀ hz
    have htwo := Real.two_mul_arctan hinv_lo hinv_hi
    have harg : 2 * (1 / z) / (1 - (1 / z) ^ 2) = 6 * (1 / 3 : ℝ) * z / (z ^ 2 - 1) := by
      have hz2 : z ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hzpos.ne', hz2]
      ring
    rw [harg] at htwo
    linarith
  rwa [hlog_eq, harc_eq]

/-- Unified real modulo-4 subseries identity for Lucas-balancing polynomials `C_{4n + 3}(x)` when
`1 / 3 ≤ x` and `λ₁(x) < z`. -/
theorem hasSum_lucasBalancingPoly_subseries_real_of_le {x z : ℝ} (hx : 1 / 3 ≤ x)
    (hz : lambda1 x < z) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * ((lucasBalancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3)))
      ((1 / 8 : ℝ) * Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) -
        (1 / 4 : ℝ) * Real.arctan (6 * x * z / (z ^ 2 - 1))) := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · have hlam : lambda1 (1 / 3 : ℝ) = 1 := by
      rw [lambda1_def]
      norm_num
    rw [hlam] at hz
    exact hasSum_lucasBalancingPoly_subseries_real_one_third hz
  · exact hasSum_lucasBalancingPoly_subseries_real hx_lt hz

/-! ### Exotic `x = 1` identities -/

private lemma tsum_eq_sub_div {f : ℕ → ℝ} {L θ c : ℝ} (hc : c ≠ 0)
    (h : HasSum f ((L - θ) / c)) :
    L - c * ∑' n : ℕ, f n = θ := by
  rw [h.tsum_eq]
  field_simp [hc]
  ring

private lemma two_sub_sqrt_three_props :
    0 < 2 - √3 ∧ 2 - √3 < 1 / 2 ∧ (2 - √3) ^ 2 = 7 - 4 * √3 ∧ (2 - √3)⁻¹ = 2 + √3 ∧
      (1 + (2 - √3)) / (2 - √3) ^ 2 = 9 + 5 * √3 ∧
      (1 - (2 - √3)) / (2 - √3) ^ 2 = 5 + 3 * √3 := by
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (3 / 2 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √3 < 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
  have hsq : (2 - √3) ^ 2 = 7 - 4 * √3 := by linear_combination hs3
  have hinv : (2 - √3)⁻¹ = 2 + √3 := by
    rw [inv_eq_of_mul_eq_one_right]
    linear_combination -hs3
  have hinv2 : (2 + √3) ^ 2 = 7 + 4 * √3 := by linear_combination hs3
  have hnum : (1 + (2 - √3)) / (2 - √3) ^ 2 = 9 + 5 * √3 := by
    rw [div_eq_mul_inv, ← inv_pow, hinv, hinv2]
    linear_combination -4 * hs3
  have hden : (1 - (2 - √3)) / (2 - √3) ^ 2 = 5 + 3 * √3 := by
    rw [div_eq_mul_inv, ← inv_pow, hinv, hinv2]
    linear_combination 4 * hs3
  exact ⟨by linarith, by linarith, hsq, hinv, hnum, hden⟩

private lemma hasSum_balancingNum_subseries_of_arctan {z c θ : ℝ} (hz : lambda1 1 < z)
    (harc : 4 * √2 * z / (z ^ 2 + 1) = c) (htheta : 2 * Real.arctan c = θ) :
    HasSum
      (fun n : ℕ ↦ (1 : ℝ) / ↑(4 * n + 3) * ((balancingNum (4 * n + 3) : ℝ) / z ^ (4 * n + 3)))
      ((Real.log ((z ^ 2 + 4 * √2 * z - 1) / (z ^ 2 - 4 * √2 * z - 1)) - θ) / (16 * √2)) := by
  have hx : (1 / 3 : ℝ) < 1 := by norm_num
  have hrad : √(9 * (1 : ℝ) ^ 2 - 1) = 2 * √2 := by
    rw [show 9 * (1 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsum := hasSum_balancingPoly_subseries_real hx hz
  rw [hrad] at hsum
  simp only [eval_one_balancingPoly, show 2 * (2 * √2) = 4 * √2 by ring,
    show 8 * (2 * √2) = 16 * √2 by ring, show 4 * (2 * √2) = 8 * √2 by ring] at hsum
  rw [harc] at hsum
  have hval :
      1 / (16 * √2) * Real.log ((z ^ 2 + 4 * √2 * z - 1) / (z ^ 2 - 4 * √2 * z - 1)) -
          1 / (8 * √2) * Real.arctan c =
        (Real.log ((z ^ 2 + 4 * √2 * z - 1) / (z ^ 2 - 4 * √2 * z - 1)) - θ) / (16 * √2) := by
    have hs2 : √2 ≠ 0 := by positivity
    rw [← htheta]
    field_simp [hs2]
    ring
  rwa [hval] at hsum

private lemma hasSum_lucasBalancingPoly_subseries_real_of_arctan {x z c θ : ℝ} (hx : 1 / 3 ≤ x)
    (hz : lambda1 x < z) (harc : 6 * x * z / (z ^ 2 - 1) = c) (htheta : 2 * Real.arctan c = θ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * ((lucasBalancingPoly ℝ (4 * n + 3)).eval x / z ^ (4 * n + 3)))
      ((Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) - θ) / 8) := by
  have hsum := hasSum_lucasBalancingPoly_subseries_real_of_le hx hz
  rw [harc] at hsum
  have hval :
      (1 / 8 : ℝ) * Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) -
          (1 / 4 : ℝ) * Real.arctan c =
        (Real.log ((z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1)) - θ) / 8 := by
    rw [← htheta]
    ring
  rwa [hval] at hsum

/-- First exotic `x = 1` balancing subseries identity for `\pi / 3`. -/
theorem hasSum_pi_div_three_balancingNum :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) *
          (balancingNum (4 * n + 3) : ℝ) / (2 * √6 + √23) ^ (4 * n + 3))
      ((Real.log
          ((46 + 4 * √138 + 8 * √12 + 4 * √46) / (46 + 4 * √138 - 8 * √12 - 4 * √46)) -
        Real.pi / 3) / (16 * √2)) := by
  set z : ℝ := 2 * √6 + √23
  have hz_lt : lambda1 1 < z := by
    have hlam : lambda1 1 < 6 := by
      rw [lambda1_def]
      have hs8 : √(9 * (1 : ℝ) ^ 2 - 1) < 3 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
      linarith
    have h6 : (2 : ℝ) < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h23 : (4 : ℝ) < √23 := Real.lt_sqrt_of_sq_lt (by norm_num)
    dsimp [z]
    linarith
  have hz_sq : z ^ 2 = 47 + 4 * √138 := by
    dsimp [z]
    have hs6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs23 : √23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
    have h138 : √6 * √23 = √138 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    linear_combination 4 * hs6 + hs23 + 4 * h138
  have h4z : 4 * √2 * z = 8 * √12 + 4 * √46 := by
    dsimp [z]
    have h12 : √2 * √6 = √12 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h46 : √2 * √23 = √46 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    linear_combination 8 * h12 + 4 * h46
  have harc : 4 * √2 * z / (z ^ 2 + 1) = (√3)⁻¹ := by
    have hz1 : z ^ 2 + 1 ≠ 0 := by positivity
    have hs3 : √3 ≠ 0 := by positivity
    have h12' : √12 = 2 * √3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h46' : √3 * √46 = √138 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hs3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h48 : (48 : ℝ) = 16 * (√3 * √3) := by linear_combination -16 * hs3_sq
    have h1 : (√3)⁻¹ * (√3 * √3) = √3 := inv_mul_cancel_left₀ hs3 √3
    have h2 : (√3)⁻¹ * (√3 * √46) = √46 := inv_mul_cancel_left₀ hs3 √46
    rw [div_eq_iff hz1, eq_comm]
    calc
      (√3)⁻¹ * (z ^ 2 + 1) = (√3)⁻¹ * (16 * (√3 * √3) + 4 * (√3 * √46)) := by
        rw [hz_sq, ← h46']
        linear_combination (√3)⁻¹ * h48
      _ = 16 * √3 + 4 * √46 := by
        rw [mul_add, mul_left_comm (√3)⁻¹ 16, h1, mul_left_comm (√3)⁻¹ 4, h2]
      _ = 8 * √12 + 4 * √46 := by rw [h12']; ring
      _ = 4 * √2 * z := h4z.symm
  have htheta : 2 * Real.arctan (√3)⁻¹ = Real.pi / 3 := by
    rw [Real.arctan_inv_sqrt_three]
    ring
  have hlog_arg :
      (z ^ 2 + 4 * √2 * z - 1) / (z ^ 2 - 4 * √2 * z - 1) =
        (46 + 4 * √138 + 8 * √12 + 4 * √46) / (46 + 4 * √138 - 8 * √12 - 4 * √46) := by
    rw [hz_sq, h4z]
    ring_nf
  have hsum := hasSum_balancingNum_subseries_of_arctan hz_lt harc htheta
  rw [hlog_arg] at hsum
  simpa only [mul_div_assoc] using hsum

/-- `tsum` form of `hasSum_pi_div_three_balancingNum`. -/
theorem tsum_pi_div_three_balancingNum :
    Real.log ((46 + 4 * √138 + 8 * √12 + 4 * √46) / (46 + 4 * √138 - 8 * √12 - 4 * √46)) -
        16 * √2 *
          ∑' n : ℕ,
            (1 : ℝ) / ↑(4 * n + 3) *
              (balancingNum (4 * n + 3) : ℝ) / (2 * √6 + √23) ^ (4 * n + 3) =
      Real.pi / 3 :=
  tsum_eq_sub_div (by positivity) hasSum_pi_div_three_balancingNum

/-- First exotic `x = 1` Lucas-balancing subseries identity for `\pi / 3`. -/
theorem hasSum_pi_div_three_lucasBalancingNum :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) *
          (lucasBalancingNum (4 * n + 3) : ℝ) / (3 * √3 + 2 * √7) ^ (4 * n + 3))
      ((Real.log
          ((56 + 12 * √21 + 18 * √3 + 12 * √7) / (56 + 12 * √21 - 18 * √3 - 12 * √7)) -
        Real.pi / 3) / 8) := by
  set z : ℝ := 3 * √3 + 2 * √7
  have hz_lt : lambda1 1 < z := by
    have hlam : lambda1 1 < 6 := by
      rw [lambda1_def]
      have hs8 : √(9 * (1 : ℝ) ^ 2 - 1) < 3 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
      linarith
    have h3 : (3 / 2 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h7 : (2 : ℝ) < √7 := Real.lt_sqrt_of_sq_lt (by norm_num)
    dsimp [z]
    linarith
  have hz_sq : z ^ 2 = 55 + 12 * √21 := by
    dsimp [z]
    have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h21 : √3 * √7 = √21 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    linear_combination 9 * hs3 + 4 * hs7 + 12 * h21
  have harc : 6 * (1 : ℝ) * z / (z ^ 2 - 1) = (√3)⁻¹ := by
    have hz1 : z ^ 2 - 1 ≠ 0 := by
      have hz_gt : 1 < z := (one_lt_lambda1 (by norm_num)).trans hz_lt
      nlinarith
    have hs3 : √3 ≠ 0 := by positivity
    have h3_2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h21 : √3 * √7 = √21 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [div_eq_iff hz1]
    calc
      6 * 1 * z = (√3)⁻¹ * (6 * √3 * (3 * √3 + 2 * √7)) := by
        dsimp [z]
        field_simp [hs3]
      _ = (√3)⁻¹ * (54 + 12 * √21) := by
        linear_combination (√3)⁻¹ * (18 * h3_2 + 12 * h21)
      _ = (√3)⁻¹ * (z ^ 2 - 1) := by rw [hz_sq]; ring_nf
  have htheta : 2 * Real.arctan (√3)⁻¹ = Real.pi / 3 := by
    rw [Real.arctan_inv_sqrt_three]
    ring
  have hlog_arg :
      (z ^ 2 + 6 * (1 : ℝ) * z + 1) / (z ^ 2 - 6 * (1 : ℝ) * z + 1) =
        (56 + 12 * √21 + 18 * √3 + 12 * √7) / (56 + 12 * √21 - 18 * √3 - 12 * √7) := by
    rw [hz_sq]
    dsimp [z]
    ring_nf
  have hsum := hasSum_lucasBalancingPoly_subseries_real_of_arctan (by norm_num) hz_lt harc htheta
  rw [hlog_arg] at hsum
  simpa only [eval_one_lucasBalancingPoly, mul_div_assoc] using hsum

/-- `tsum` form of `hasSum_pi_div_three_lucasBalancingNum`. -/
theorem tsum_pi_div_three_lucasBalancingNum :
    Real.log ((56 + 12 * √21 + 18 * √3 + 12 * √7) / (56 + 12 * √21 - 18 * √3 - 12 * √7)) -
        8 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) *
            (lucasBalancingNum (4 * n + 3) : ℝ) / (3 * √3 + 2 * √7) ^ (4 * n + 3) =
      Real.pi / 3 :=
  tsum_eq_sub_div (by norm_num) hasSum_pi_div_three_lucasBalancingNum

/-- Second exotic `x = 1` balancing subseries identity for `\pi / 6`. -/
theorem hasSum_pi_div_six_balancingPoly_one :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (balancingNum (4 * n + 3) : ℝ) *
          ((2 - √3) / (2 * √2 + √(1 + 4 * √3))) ^ (4 * n + 3))
      ((Real.log
          ((2 + 8 * √3 + 4 * √(2 + 8 * √3) + 4 * (2 - √3) * (4 + √(2 + 8 * √3))) /
            (2 + 8 * √3 + 4 * √(2 + 8 * √3) - 4 * (2 - √3) * (4 + √(2 + 8 * √3)))) -
        Real.pi / 6) / (16 * √2)) := by
  obtain ⟨hc_pos, hc_lt, hc_sq, _, _, _⟩ := two_sub_sqrt_three_props
  set c : ℝ := 2 - √3
  set u : ℝ := 2 * √2 + √(1 + 4 * √3)
  set z : ℝ := u / c
  have hu_gt : 3 < u := by
    dsimp [u]
    have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs3 : (0 : ℝ) < √3 := by positivity
    have h14 : (1 : ℝ) < √(1 + 4 * √3) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have hz_lt : lambda1 1 < z := by
    have hlam : lambda1 1 < 6 := by
      rw [lambda1_def]
      have hs8 : √(9 * (1 : ℝ) ^ 2 - 1) < 3 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
      linarith
    have h6z : 6 < z := by
      dsimp [z]
      rw [lt_div_iff₀ hc_pos]
      nlinarith
    exact hlam.trans h6z
  have h28 : √2 * √(1 + 4 * √3) = √(2 + 8 * √3) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu_sq : u ^ 2 = 9 + 4 * √3 + 4 * √(2 + 8 * √3) := by
    dsimp [u]
    have h14 : √(1 + 4 * √3) ^ 2 = 1 + 4 * √3 := Real.sq_sqrt (by positivity)
    linear_combination 4 * hs2 + h14 + 4 * h28
  have harc : 4 * √2 * z / (z ^ 2 + 1) = c := by
    have hz1 : z ^ 2 + 1 ≠ 0 := by positivity
    have hu : 4 * √2 * u = 16 + 4 * √(2 + 8 * √3) := by
      dsimp [u]
      linear_combination 8 * hs2 + 4 * h28
    rw [div_eq_iff hz1]
    dsimp [z]
    field_simp [hc_pos.ne']
    rw [hu, hu_sq, hc_sq]
    ring
  have htheta : 2 * Real.arctan c = Real.pi / 6 := by
    dsimp [c]
    rw [real_arctan_two_sub_sqrt_three]
    ring
  have hlog_arg :
      (z ^ 2 + 4 * √2 * z - 1) / (z ^ 2 - 4 * √2 * z - 1) =
        (2 + 8 * √3 + 4 * √(2 + 8 * √3) + 4 * (2 - √3) * (4 + √(2 + 8 * √3))) /
          (2 + 8 * √3 + 4 * √(2 + 8 * √3) - 4 * (2 - √3) * (4 + √(2 + 8 * √3))) := by
    have h4z : 4 * √2 * u * c = 4 * (2 - √3) * (4 + √(2 + 8 * √3)) := by
      dsimp [u, c]
      linear_combination 4 * (2 - √3) * (2 * hs2 + h28)
    have huc : u ^ 2 - c ^ 2 = 2 + 8 * √3 + 4 * √(2 + 8 * √3) := by
      rw [hu_sq, hc_sq]
      ring
    dsimp [z]
    rw [div_pow, ← mul_div_mul_right _ _ (pow_ne_zero 2 hc_pos.ne')]
    have hn : (u ^ 2 / c ^ 2 + 4 * √2 * (u / c) - 1) * c ^ 2 = u ^ 2 - c ^ 2 + 4 * √2 * u * c := by
      field_simp [hc_pos.ne']
      ring
    have hd : (u ^ 2 / c ^ 2 - 4 * √2 * (u / c) - 1) * c ^ 2 = u ^ 2 - c ^ 2 - 4 * √2 * u * c := by
      field_simp [hc_pos.ne']
      ring
    rw [hn, hd, huc, h4z]
  have hsum := hasSum_balancingNum_subseries_of_arctan hz_lt harc htheta
  rw [hlog_arg] at hsum
  convert hsum using 1
  ext n
  have hinv : (2 - √3) / (2 * √2 + √(1 + 4 * √3)) = z⁻¹ := by
    dsimp [z, u, c]
    rw [inv_div]
  rw [hinv, inv_pow, ← div_eq_mul_inv]
  ring

/-- `tsum` form of `hasSum_pi_div_six_balancingPoly_one`. -/
theorem tsum_pi_div_six_balancingPoly_one :
    Real.log
          ((2 + 8 * √3 + 4 * √(2 + 8 * √3) + 4 * (2 - √3) * (4 + √(2 + 8 * √3))) /
            (2 + 8 * √3 + 4 * √(2 + 8 * √3) - 4 * (2 - √3) * (4 + √(2 + 8 * √3)))) -
        16 * √2 *
          ∑' n : ℕ,
            (1 : ℝ) / ↑(4 * n + 3) * (balancingNum (4 * n + 3) : ℝ) *
              ((2 - √3) / (2 * √2 + √(1 + 4 * √3))) ^ (4 * n + 3) =
      Real.pi / 6 :=
  tsum_eq_sub_div (by positivity) hasSum_pi_div_six_balancingPoly_one

/-- Second exotic `x = 1` Lucas-balancing subseries identity for `\pi / 6`. -/
theorem hasSum_pi_div_six_lucasBalancingNum :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (lucasBalancingNum (4 * n + 3) : ℝ) *
          ((2 - √3) / (3 + 2 * √(4 - √3))) ^ (4 * n + 3))
      ((Real.log
          ((32 - 8 * √3 + 12 * √(4 - √3) + 6 * (2 - √3) * (3 + 2 * √(4 - √3))) /
            (32 - 8 * √3 + 12 * √(4 - √3) - 6 * (2 - √3) * (3 + 2 * √(4 - √3)))) -
        Real.pi / 6) / 8) := by
  obtain ⟨hc_pos, hc_lt, hc_sq, _, _, _⟩ := two_sub_sqrt_three_props
  set c : ℝ := 2 - √3
  set u : ℝ := 3 + 2 * √(4 - √3)
  set z : ℝ := u / c
  have hu_gt : 3 < u := by
    dsimp [u]
    have h3 : √3 < 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h43 : 0 < √(4 - √3) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hz_lt : lambda1 1 < z := by
    have hlam : lambda1 1 < 6 := by
      rw [lambda1_def]
      have hs8 : √(9 * (1 : ℝ) ^ 2 - 1) < 3 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
      linarith
    have h6z : 6 < z := by
      dsimp [z]
      rw [lt_div_iff₀ hc_pos]
      nlinarith
    exact hlam.trans h6z
  have hu_sq : u ^ 2 = 25 - 4 * √3 + 12 * √(4 - √3) := by
    dsimp [u]
    have h3 : √3 < 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h43 : √(4 - √3) ^ 2 = 4 - √3 := Real.sq_sqrt (by linarith)
    linear_combination 4 * h43
  have harc : 6 * (1 : ℝ) * z / (z ^ 2 - 1) = c := by
    have hz1 : z ^ 2 - 1 ≠ 0 := by
      have hz_gt : 1 < z := (one_lt_lambda1 (by norm_num)).trans hz_lt
      nlinarith
    rw [div_eq_iff hz1]
    dsimp [z]
    field_simp [hc_pos.ne']
    rw [hu_sq, hc_sq]
    dsimp [u]
    ring
  have htheta : 2 * Real.arctan c = Real.pi / 6 := by
    dsimp [c]
    rw [real_arctan_two_sub_sqrt_three]
    ring
  have hlog_arg :
      (z ^ 2 + 6 * (1 : ℝ) * z + 1) / (z ^ 2 - 6 * (1 : ℝ) * z + 1) =
        (32 - 8 * √3 + 12 * √(4 - √3) + 6 * (2 - √3) * (3 + 2 * √(4 - √3))) /
          (32 - 8 * √3 + 12 * √(4 - √3) - 6 * (2 - √3) * (3 + 2 * √(4 - √3))) := by
    have huc : u ^ 2 + c ^ 2 = 32 - 8 * √3 + 12 * √(4 - √3) := by
      rw [hu_sq, hc_sq]
      ring
    dsimp [z]
    rw [div_pow, ← mul_div_mul_right _ _ (pow_ne_zero 2 hc_pos.ne')]
    have hn : (u ^ 2 / c ^ 2 + 6 * 1 * (u / c) + 1) * c ^ 2 = u ^ 2 + c ^ 2 + 6 * c * u := by
      field_simp [hc_pos.ne']
      ring
    have hd : (u ^ 2 / c ^ 2 - 6 * 1 * (u / c) + 1) * c ^ 2 = u ^ 2 + c ^ 2 - 6 * c * u := by
      field_simp [hc_pos.ne']
      ring
    rw [hn, hd, huc]
  have hsum := hasSum_lucasBalancingPoly_subseries_real_of_arctan (by norm_num) hz_lt harc htheta
  rw [hlog_arg] at hsum
  convert hsum using 1
  ext n
  have hinv : (2 - √3) / (3 + 2 * √(4 - √3)) = z⁻¹ := by
    dsimp [z, u, c]
    rw [inv_div]
  rw [hinv, inv_pow, ← div_eq_mul_inv]
  simp only [eval_one_lucasBalancingPoly]
  ring

/-- `tsum` form of `hasSum_pi_div_six_lucasBalancingNum`. -/
theorem tsum_pi_div_six_lucasBalancingNum :
    Real.log
          ((32 - 8 * √3 + 12 * √(4 - √3) + 6 * (2 - √3) * (3 + 2 * √(4 - √3))) /
            (32 - 8 * √3 + 12 * √(4 - √3) - 6 * (2 - √3) * (3 + 2 * √(4 - √3)))) -
        8 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) * (lucasBalancingNum (4 * n + 3) : ℝ) *
            ((2 - √3) / (3 + 2 * √(4 - √3))) ^ (4 * n + 3) =
      Real.pi / 6 :=
  tsum_eq_sub_div (by norm_num) hasSum_pi_div_six_lucasBalancingNum

/-! ### Fibonacci and Lucas modulo-4 subseries for `\pi` -/

private lemma param_root_props {x c : ℝ} (hx : 1 / 3 ≤ x) (hc : 0 < c) (hc1 : c ≤ 1) :
    let z := (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) / (2 * c)
    lambda1 x < z ∧ 6 * x * z / (z ^ 2 - 1) = c ∧
      (z ^ 2 + 6 * x * z + 1) / (z ^ 2 - 6 * x * z + 1) =
        ((1 + c) / c ^ 2 * (6 * x) * (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) + 4) /
          ((1 - c) / c ^ 2 * (6 * x) * (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) + 4) := by
  intro z
  set A : ℝ := 6 * x
  set s : ℝ := √(A ^ 2 + 4 * c ^ 2)
  have hA : 2 ≤ A := by dsimp [A]; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = A ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hz_lt : lambda1 x < z := by
    have hlam : lambda1 x = (A + √(A ^ 2 - 4)) / 2 := by
      rw [lambda1_def]
      have h9 : 9 * x ^ 2 - 1 = (A ^ 2 - 4) / 4 := by dsimp [A]; ring
      rw [h9, Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      dsimp [A]
      ring
    have hsqrt_lt : √(A ^ 2 - 4) < s := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith [sq_pos_of_pos hc]
    have h1 : (A + √(A ^ 2 - 4)) / 2 < (A + s) / 2 := by linarith
    have h2 : (A + s) / 2 ≤ z := by
      dsimp [z]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact hlam ▸ h1.trans_le h2
  have hz_gt_one : 1 < z := (one_le_lambda1 hx).trans_lt hz_lt
  have harc : A * z / (z ^ 2 - 1) = c := by
    have hz1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have hmul : c * (z ^ 2 - 1) = A * z := by
      have hrel : 2 * c * z - A = s := by
        dsimp [z, A, s]
        field_simp [hc.ne']
        ring
      have hsq : (2 * c * z - A) ^ 2 = A ^ 2 + 4 * c ^ 2 := by rw [hrel, hs_sq]
      have hc4 : 4 * c * (c * (z ^ 2 - 1) - A * z) = 0 := by linear_combination hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc4).resolve_left (by positivity))
    rw [div_eq_iff hz1, ← hmul, mul_comm]
  have hlog :
      (z ^ 2 + A * z + 1) / (z ^ 2 - A * z + 1) =
        ((1 + c) / c ^ 2 * A * (A + s) + 4) / ((1 - c) / c ^ 2 * A * (A + s) + 4) := by
    have hz1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have hz_quad : z ^ 2 - 1 = A * z / c := by
      rw [eq_div_iff hc.ne', ← harc]
      field_simp [hz1]
    have h2z : 2 * z = (A + s) / c := by
      dsimp [z, A, s]
      field_simp [hc.ne']
    rw [← mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    have hn : 2 * (z ^ 2 + A * z + 1) = (1 + c) / c ^ 2 * A * (A + s) + 4 := by
      calc
        2 * (z ^ 2 + A * z + 1) = 2 * ((z ^ 2 - 1) + A * z + 2) := by ring
        _ = (1 + c) / c * A * (2 * z) + 4 := by rw [hz_quad]; field_simp [hc.ne']; ring
        _ = (1 + c) / c ^ 2 * A * (A + s) + 4 := by rw [h2z]; ring
    have hd : 2 * (z ^ 2 - A * z + 1) = (1 - c) / c ^ 2 * A * (A + s) + 4 := by
      calc
        2 * (z ^ 2 - A * z + 1) = 2 * ((z ^ 2 - 1) - A * z + 2) := by ring
        _ = (1 - c) / c * A * (2 * z) + 4 := by rw [hz_quad]; field_simp [hc.ne']; ring
        _ = (1 - c) / c ^ 2 * A * (A + s) + 4 := by rw [h2z]; ring
    rw [hn, hd]
  exact ⟨hz_lt, harc, hlog⟩

private lemma hasSum_lucasBalancingPoly_param {x c θ : ℝ} (hx : 1 / 3 ≤ x) (hc : 0 < c)
    (hc1 : c ≤ 1) (htheta : 2 * Real.arctan c = θ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (lucasBalancingPoly ℝ (4 * n + 3)).eval x *
          ((2 * c) / (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2))) ^ (4 * n + 3))
      ((Real.log
          (((1 + c) / c ^ 2 * (6 * x) * (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) + 4) /
            ((1 - c) / c ^ 2 * (6 * x) * (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) + 4)) - θ) / 8) := by
  set z : ℝ := (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) / (2 * c)
  obtain ⟨hz_lt, harc, hlog⟩ := param_root_props hx hc hc1
  have hsum := hasSum_lucasBalancingPoly_subseries_real_of_arctan hx hz_lt harc htheta
  rw [hlog] at hsum
  convert hsum using 1
  ext n
  have hinv : (2 * c) / (6 * x + √((6 * x) ^ 2 + 4 * c ^ 2)) = z⁻¹ := by
    dsimp [z]
    rw [inv_div]
  rw [hinv, inv_pow, ← div_eq_mul_inv]
  dsimp [z]
  ring

/-- Odd-index Fibonacci modulo-4 subseries identity for `\pi / 2`. -/
theorem hasSum_pi_div_two_fib_odd_subseries (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) *
          (2 / (√5 * (Nat.fib (2 * m + 1) : ℝ) +
            √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4))) ^ (4 * n + 3))
      ((Real.log (1 / 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
          √5 * (Nat.fib (2 * m + 1) : ℝ) * √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4) + 2)) -
        Real.pi / 2) / (4 * √5)) := by
  set x : ℝ := √5 / 6 * (Nat.fib (2 * m + 1) : ℝ)
  have hx : 1 / 3 ≤ x := (one_third_lt_sqrt_five_mul_fib_odd_div_six m).le
  have htheta : 2 * Real.arctan 1 = Real.pi / 2 := by rw [Real.arctan_one]; ring
  have hsum := hasSum_lucasBalancingPoly_param hx zero_lt_one le_rfl htheta
  have h6x : 6 * x = √5 * (Nat.fib (2 * m + 1) : ℝ) := by dsimp [x]; ring
  have h6x_sq : (6 * x) ^ 2 = 5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 := by
    rw [h6x, mul_pow, Real.sq_sqrt (by norm_num)]
  have hs5 : √5 ≠ 0 := by positivity
  have hmul := hsum.mul_left (2 / √5)
  convert hmul using 1
  · ext n
    have hev : (lucasBalancingPoly ℝ (4 * n + 3)).eval x =
        √5 / 2 * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) := by
      simpa [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring] using
        eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly m (2 * n + 1)
    rw [hev, h6x_sq, h6x]
    field_simp [hs5]
  · rw [h6x_sq, h6x]
    simp only [one_pow, mul_one]
    have hlog_eq :
        ((1 + (1 : ℝ)) / 1 * (√5 * (Nat.fib (2 * m + 1) : ℝ)) *
              (√5 * (Nat.fib (2 * m + 1) : ℝ) + √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4)) + 4) /
            ((1 - (1 : ℝ)) / 1 * (√5 * (Nat.fib (2 * m + 1) : ℝ)) *
              (√5 * (Nat.fib (2 * m + 1) : ℝ) + √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4)) + 4) =
          1 / 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
            √5 * (Nat.fib (2 * m + 1) : ℝ) * √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4) + 2) := by
      have hs5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hden : (1 - (1 : ℝ)) / 1 * (√5 * (Nat.fib (2 * m + 1) : ℝ)) *
          (√5 * (Nat.fib (2 * m + 1) : ℝ) + √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4)) + 4 = 4 := by
        ring
      rw [hden]
      linear_combination (1 / 2 : ℝ) * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * hs5_sq
    rw [hlog_eq]
    field_simp [hs5]
    ring

/-- `tsum` form of `hasSum_pi_div_two_fib_odd_subseries`. -/
theorem tsum_pi_div_two_fib_odd_subseries (m : ℕ) :
    Real.log (1 / 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
        √5 * (Nat.fib (2 * m + 1) : ℝ) * √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4) + 2)) -
      4 * √5 * ∑' n : ℕ,
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) *
          (2 / (√5 * (Nat.fib (2 * m + 1) : ℝ) +
            √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4))) ^ (4 * n + 3) =
      Real.pi / 2 :=
  tsum_eq_sub_div (by positivity) (hasSum_pi_div_two_fib_odd_subseries m)

/-- The `m = 0` specialization of `hasSum_pi_div_two_fib_odd_subseries`. -/
theorem hasSum_pi_div_two_fib_subseries_zero :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib (4 * n + 3) : ℝ) * (2 / (3 + √5)) ^ (4 * n + 3))
      ((Real.log ((7 + 3 * √5) / 2) - Real.pi / 2) / (4 * √5)) := by
  have h := hasSum_pi_div_two_fib_odd_subseries 0
  simp only [Nat.mul_zero, zero_add, one_mul, Nat.fib_one, Nat.cast_one, one_pow, mul_one] at h
  have h9 : √(5 + 4 : ℝ) = 3 := by
    rw [show (5 + 4 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9] at h
  convert h using 1
  · ext n
    ring_nf
  · ring_nf

/-- The `m = 0` specialization of `tsum_pi_div_two_fib_odd_subseries`. -/
theorem pi_div_two_fib_subseries_zero :
    Real.log ((7 + 3 * √5) / 2) -
        4 * √5 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib (4 * n + 3) : ℝ) * (2 / (3 + √5)) ^ (4 * n + 3) =
      Real.pi / 2 :=
  tsum_eq_sub_div (by positivity) hasSum_pi_div_two_fib_subseries_zero

/-- Golden-ratio form of the `m = 0` Fibonacci modulo-4 subseries for `\pi / 8`. -/
theorem hasSum_pi_div_eight_fib_subseries_zero_goldenRatio :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * ((Nat.fib (4 * n + 3) : ℝ) / Real.goldenRatio ^ (8 * n + 6)))
      ((Real.log Real.goldenRatio - Real.pi / 8) / √5) := by
  have hphi2 : Real.goldenRatio ^ 2 = (3 + √5) / 2 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]
    ring
  have hphi4 : Real.goldenRatio ^ 4 = (7 + 3 * √5) / 2 := by
    have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h4 : Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
    rw [h4, hphi2]
    linear_combination (1 / 4 : ℝ) * hs5
  have hlog : Real.log ((7 + 3 * √5) / 2) = 4 * Real.log Real.goldenRatio := by
    rw [← hphi4, Real.log_pow]
    norm_num
  have hbase : 2 / (3 + √5) = (Real.goldenRatio ^ 2)⁻¹ := by
    rw [hphi2, inv_div]
  convert hasSum_pi_div_two_fib_subseries_zero using 1
  · ext n
    rw [hbase, inv_pow, ← pow_mul, show 2 * (4 * n + 3) = 8 * n + 6 by ring, div_eq_mul_inv]
    ring
  · rw [hlog]
    have hs5 : √5 ≠ 0 := by positivity
    field_simp [hs5]
    ring

/-- Golden-ratio `tsum` identity for the `m = 0` Fibonacci modulo-4 subseries. -/
theorem pi_div_eight_fib_subseries_zero_goldenRatio :
    Real.log Real.goldenRatio -
        √5 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) * ((Nat.fib (4 * n + 3) : ℝ) / Real.goldenRatio ^ (8 * n + 6)) =
      Real.pi / 8 :=
  tsum_eq_sub_div (by positivity) hasSum_pi_div_eight_fib_subseries_zero_goldenRatio

/-- Even-index Lucas modulo-4 subseries identity for `\pi / 2`. -/
theorem hasSum_pi_div_two_lucas_even_subseries (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.lucas (2 * m * (4 * n + 3)) : ℝ) *
          (2 / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (4 * n + 3))
      ((Real.log (1 / 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 +
          (Nat.lucas (2 * m) : ℝ) * √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 2)) -
        Real.pi / 2) / 4) := by
  set x : ℝ := (Nat.lucas (2 * m) : ℝ) / 6
  have hx : 1 / 3 ≤ x := one_third_le_lucas_even_div_six m
  have htheta : 2 * Real.arctan 1 = Real.pi / 2 := by rw [Real.arctan_one]; ring
  have hsum := hasSum_lucasBalancingPoly_param hx zero_lt_one le_rfl htheta
  have h6x : 6 * x = (Nat.lucas (2 * m) : ℝ) := by dsimp [x]; ring
  have hmul := hsum.mul_left (2 : ℝ)
  convert hmul using 1
  · ext n
    rw [eval_lucas_div_six_lucasBalancingPoly m (4 * n + 3), h6x]
    simp only [one_pow, mul_one]
    ring
  · rw [h6x]
    simp only [one_pow, mul_one, sub_self, zero_div, zero_mul, zero_add]
    ring_nf

/-- `tsum` form of `hasSum_pi_div_two_lucas_even_subseries`. -/
theorem tsum_pi_div_two_lucas_even_subseries (m : ℕ) :
    Real.log (1 / 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 +
        (Nat.lucas (2 * m) : ℝ) * √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 2)) -
      4 * ∑' n : ℕ,
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.lucas (2 * m * (4 * n + 3)) : ℝ) *
          (2 / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (4 * n + 3) =
      Real.pi / 2 :=
  tsum_eq_sub_div (by norm_num) (hasSum_pi_div_two_lucas_even_subseries m)

/-- Even-index Lucas modulo-4 subseries identity for `\pi / 6`. -/
theorem hasSum_pi_div_six_lucas_even_subseries (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.lucas (2 * m * (4 * n + 3)) : ℝ) *
          (2 / ((2 + √3) * (Nat.lucas (2 * m) : ℝ) +
            √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (4 * n + 3))
      ((Real.log
          (((9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (3 + √3) * (Nat.lucas (2 * m) : ℝ) *
                √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4) /
            ((5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (1 + √3) * (Nat.lucas (2 * m) : ℝ) *
                √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4)) -
        Real.pi / 6) / 4) := by
  obtain ⟨hc_pos, hc_lt, _, _, hc_num, hc_den⟩ := two_sub_sqrt_three_props
  set x : ℝ := (Nat.lucas (2 * m) : ℝ) / 6
  set c : ℝ := 2 - √3
  have hx : 1 / 3 ≤ x := one_third_le_lucas_even_div_six m
  have hc_le : c ≤ 1 := by linarith
  have htheta : 2 * Real.arctan c = Real.pi / 6 := by
    dsimp [c]
    rw [real_arctan_two_sub_sqrt_three]
    ring
  have hsum := hasSum_lucasBalancingPoly_param hx hc_pos hc_le htheta
  have h6x : 6 * x = (Nat.lucas (2 * m) : ℝ) := by dsimp [x]; ring
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc_prod : (2 + √3) * c = 1 := by dsimp [c]; linear_combination -hs3
  have hrad_eq :
      (2 + √3) * √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2) =
        √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) := by
    conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 + √3), ← Real.sqrt_mul (by positivity)]
    have harg : (2 + √3) ^ 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2) =
        (2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4 := by
      linear_combination 4 * ((2 + √3) * c + 1) * hc_prod
    rw [harg]
  have hmul := hsum.mul_left (2 : ℝ)
  convert hmul using 1
  · ext n
    rw [eval_lucas_div_six_lucasBalancingPoly m (4 * n + 3), h6x]
    have hbase : 2 * c / ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) =
        2 / ((2 + √3) * (Nat.lucas (2 * m) : ℝ) +
          √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4)) := by
      rw [← mul_div_mul_left _ _ (by positivity : (2 + √3) ≠ 0)]
      have htop : (2 + √3) * (2 * c) = 2 := by linear_combination 2 * hc_prod
      rw [htop, mul_add, hrad_eq]
    rw [hbase]
    ring
  · rw [h6x, hc_num, hc_den]
    have hp1 : (9 + 5 * √3) = (3 + √3) * (2 + √3) := by linear_combination -hs3
    have hp2 : (5 + 3 * √3) = (1 + √3) * (2 + √3) := by linear_combination -hs3
    have hn :
        (9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) *
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4 =
          (9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
            (3 + √3) * (Nat.lucas (2 * m) : ℝ) *
              √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4 := by
      calc
        (9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) *
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4
          = (9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (3 + √3) * (Nat.lucas (2 * m) : ℝ) *
                ((2 + √3) * √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4 := by
            rw [hp1]; ring
        _ = _ := by rw [hrad_eq]
    have hd :
        (5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) *
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4 =
          (5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
            (1 + √3) * (Nat.lucas (2 * m) : ℝ) *
              √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4 := by
      calc
        (5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) *
            ((Nat.lucas (2 * m) : ℝ) + √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4
          = (5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (1 + √3) * (Nat.lucas (2 * m) : ℝ) *
                ((2 + √3) * √((Nat.lucas (2 * m) : ℝ) ^ 2 + 4 * c ^ 2)) + 4 := by
            rw [hp2]; ring
        _ = _ := by rw [hrad_eq]
    rw [hn, hd]
    ring

/-- `tsum` form of `hasSum_pi_div_six_lucas_even_subseries`. -/
theorem tsum_pi_div_six_lucas_even_subseries (m : ℕ) :
    Real.log
          (((9 + 5 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (3 + √3) * (Nat.lucas (2 * m) : ℝ) *
                √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4) /
            ((5 + 3 * √3) * (Nat.lucas (2 * m) : ℝ) ^ 2 +
              (1 + √3) * (Nat.lucas (2 * m) : ℝ) *
                √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4) + 4)) -
        4 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) * (Nat.lucas (2 * m * (4 * n + 3)) : ℝ) *
            (2 / ((2 + √3) * (Nat.lucas (2 * m) : ℝ) +
              √((2 + √3) ^ 2 * (Nat.lucas (2 * m) : ℝ) ^ 2 + 4))) ^ (4 * n + 3) =
      Real.pi / 6 :=
  tsum_eq_sub_div (by norm_num) (hasSum_pi_div_six_lucas_even_subseries m)

/-- Odd-index Fibonacci modulo-4 subseries identity for `\pi / 6`. -/
theorem hasSum_pi_div_six_fib_odd_subseries (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) *
          (2 * (2 - √3) / (√5 * (Nat.fib (2 * m + 1) : ℝ) +
            √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^ (4 * n + 3))
      ((Real.log
          (((9 + 5 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
              (Nat.fib (2 * m + 1) : ℝ) *
                √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4) /
            ((5 + 3 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
              (Nat.fib (2 * m + 1) : ℝ) *
                √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4)) -
        Real.pi / 6) / (4 * √5)) := by
  obtain ⟨hc_pos, hc_lt, _, _, hc_num, hc_den⟩ := two_sub_sqrt_three_props
  set x : ℝ := √5 / 6 * (Nat.fib (2 * m + 1) : ℝ)
  set c : ℝ := 2 - √3
  have hx : 1 / 3 ≤ x := (one_third_lt_sqrt_five_mul_fib_odd_div_six m).le
  have hc_le : c ≤ 1 := by linarith
  have htheta : 2 * Real.arctan c = Real.pi / 6 := by
    dsimp [c]
    rw [real_arctan_two_sub_sqrt_three]
    ring
  have hsum := hasSum_lucasBalancingPoly_param hx hc_pos hc_le htheta
  have h6x : 6 * x = √5 * (Nat.fib (2 * m + 1) : ℝ) := by dsimp [x]; ring
  have h6x_sq : (6 * x) ^ 2 = 5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 := by
    rw [h6x, mul_pow, Real.sq_sqrt (by norm_num)]
  have hs5 : √5 ≠ 0 := by positivity
  have hmul := hsum.mul_left (2 / √5)
  convert hmul using 1
  · ext n
    have hev : (lucasBalancingPoly ℝ (4 * n + 3)).eval x =
        √5 / 2 * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) := by
      simpa [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring] using
        eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly m (2 * n + 1)
    rw [hev, h6x_sq, h6x]
    dsimp [c]
    field_simp [hs5]
  · rw [h6x_sq, h6x, hc_num, hc_den]
    dsimp [c]
    have hn :
        (9 + 5 * √3) * (√5 * (Nat.fib (2 * m + 1) : ℝ)) *
            (√5 * (Nat.fib (2 * m + 1) : ℝ) +
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4 =
          (9 + 5 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
            (Nat.fib (2 * m + 1) : ℝ) *
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4 := by
      ring
    have hd :
        (5 + 3 * √3) * (√5 * (Nat.fib (2 * m + 1) : ℝ)) *
            (√5 * (Nat.fib (2 * m + 1) : ℝ) +
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4 =
          (5 + 3 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
            (Nat.fib (2 * m + 1) : ℝ) *
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4 := by
      ring
    rw [hn, hd]
    field_simp [hs5]
    ring

/-- `tsum` form of `hasSum_pi_div_six_fib_odd_subseries`. -/
theorem tsum_pi_div_six_fib_odd_subseries (m : ℕ) :
    Real.log
          (((9 + 5 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
              (Nat.fib (2 * m + 1) : ℝ) *
                √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4) /
            ((5 + 3 * √3) * √5 * (√5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
              (Nat.fib (2 * m + 1) : ℝ) *
                √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2)) + 4)) -
        4 * √5 * ∑' n : ℕ,
          (1 : ℝ) / ↑(4 * n + 3) * (Nat.fib ((2 * m + 1) * (4 * n + 3)) : ℝ) *
            (2 * (2 - √3) / (√5 * (Nat.fib (2 * m + 1) : ℝ) +
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^ (4 * n + 3) =
      Real.pi / 6 :=
  tsum_eq_sub_div (by positivity) (hasSum_pi_div_six_fib_odd_subseries m)

end Papers.arxiv_2207_09451

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk Hyun Sung, Robert Hovden, "On Infinite
   Series of Bessel functions of the First Kind: $\sum_\nu J_{N\nu+p}(x), \sum_\nu (-1)^\nu
   J_{N\nu+p}(x)$", arXiv:2211.01148 (v1), https://arxiv.org/abs/2211.01148. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01148.GeneralSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Formalization Notes Counterexamples and Concrete Evaluations

Machine-checked counterexamples on `Complex.besselJ` and `Real.besselJ` (satisfying all standing
assumptions of `arXiv:2211.01148v1`) for the three formula discrepancies in
`main.tex`, together with their sharp repaired identities and
concrete nonzero evaluations at real and complex arguments.

## Main declarations

* `besselJ_six_mul_add_one_zero`, `tsum_besselJ_six_mul_add_one_repaired`,
  `tsum_real_besselJ_six_mul_add_one_repaired`,
  `not_tsum_besselJ_six_mul_add_one_eq_missing_x`,
  `not_tsum_real_besselJ_six_mul_add_one_eq_missing_x`: counterexample at `x = 0` and sharp
  repaired closed form `(√3)⁻¹ sin(x √3 / 2)` for the step-`6`, offset-`1` series.
* `besselJ_six_mul_add_five_zero`, `tsum_besselJ_six_mul_add_five_repaired`,
  `tsum_real_besselJ_six_mul_add_five_repaired`,
  `not_tsum_besselJ_six_mul_add_five_eq_missing_x`,
  `not_tsum_real_besselJ_six_mul_add_five_eq_missing_x`: counterexample at `x = 0` and sharp
  repaired closed form `-(√3)⁻¹ sin(x √3 / 2)` for the step-`6`, offset-`5` series.
* `two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`,
  `two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat`,
  `tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_pi_div_two`,
  `tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero`,
  `tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero`,
  `not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin`,
  `not_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_eq_sin`: sharp factor-of-`2`
  identity `2 ∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x) = sin x` and counterexamples at `x = π / 2` and
  whenever `sin x ≠ 0`.
* `tsum_neg_one_pow_mul_real_besselJ_two_zero_pi`,
  `tsum_neg_one_pow_mul_real_besselJ_two_one_pi_div_two`,
  `tsum_real_besselJ_four_one_pi_div_two`, `tsum_besselJ_two_zero_I`,
  `tsum_real_besselJ_six_one_pi_div_sqrt_three`: concrete nontrivial evaluations at nonzero real
  and complex arguments (`x = π`, `x = π / 2`, `x = i`, `x = π / √3`).

## Source correspondence

* `main.tex` (`arXiv:2211.01148v1`):
  - Section 1, Corollary 1, row `N = 6, p = 1` (line 164):
    `not_tsum_besselJ_six_mul_add_one_eq_missing_x`,
    `not_tsum_real_besselJ_six_mul_add_one_eq_missing_x`,
    `tsum_besselJ_six_mul_add_one_repaired`.
  - Section 1, Corollary 1, row `N = 6, p = 5` (line 168):
    `not_tsum_besselJ_six_mul_add_five_eq_missing_x`,
    `not_tsum_real_besselJ_six_mul_add_five_eq_missing_x`,
    `tsum_besselJ_six_mul_add_five_repaired`.
  - Section 2, post-Corollary 2 remark (line 281):
    `two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`,
    `tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_pi_div_two`,
    `not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin`,
    `not_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_eq_sin`.

## Formalization Notes

1. In Corollary 1 (`N = 6, p = 1`, line 164), the table prints `(1 / √3) sin(√3 / 2)` with the
   argument `x` omitted; the true sum is `(1 / √3) sin(x √3 / 2)`. At `x = 0`, the series equals
   `0` whereas `(1 / √3) sin(√3 / 2) > 0`.
2. In Corollary 1 (`N = 6, p = 5`, line 168), the table prints `-(1 / √3) sin(√3 / 2)` with `x`
   omitted; the true sum is `-(1 / √3) sin(x √3 / 2)`. At `x = 0`, the series equals `0` whereas
   `-(1 / √3) sin(√3 / 2) < 0`.
3. In the remark following Corollary 2 (line 281), the one-sided sum
   `∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x)` is equated to `sin x`, omitting a factor of `2`. Pairing `ν`
   with `-(ν + 1)` via `J_{-(2ν+1)}(x) = -J_{2ν+1}(x)` gives
   `2 ∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x) = sin x`, so at `x = π / 2` the one-sided sum equals `1 / 2`
   rather than `1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_01148

/-! ### Private trigonometric and root-of-unity helpers -/

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

private lemma cexp_ofReal_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma cexp_neg_ofReal_mul_I (θ : ℝ) :
    Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -((θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma inv_sqrt_three_mul_sin_sqrt_three_div_two_pos :
    0 < (Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt_two : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have harg_pos : 0 < Real.sqrt 3 / 2 := half_pos hsqrt_pos
  have harg_lt_pi : Real.sqrt 3 / 2 < Real.pi := by linarith [Real.pi_gt_three]
  exact mul_pos (inv_pos.mpr hsqrt_pos) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi)

/-! ### Counterexample 1: step `6`, offset `1` -/

/-- Vanishing of the step-`6`, offset-`1` complex Bessel series at `0`:
`∑' ν : ℤ, Complex.besselJ (6 * ν + 1) 0 = 0`. -/
theorem besselJ_six_mul_add_one_zero :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 1) 0) = 0 := by
  have hterm : ∀ ν : ℤ, Complex.besselJ (6 * ν + 1) 0 = 0 := fun ν ↦ by
    have hne : (6 : ℂ) * (ν : ℂ) + 1 ≠ 0 := by
      rw [show (6 : ℂ) * (ν : ℂ) + 1 = ((6 * ν + 1 : ℤ) : ℂ) by push_cast; rfl]
      exact Int.cast_ne_zero.mpr (by omega)
    rw [Complex.besselJ_zero, ite_eq_right hne]
  simp_rw [hterm, tsum_zero]

private lemma hasSum_besselJ_six_mul_add_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 1) x)
      ((Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 6) 1 x
  set z : ℂ := x * Real.sqrt 3 / 2
  have ht0 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((0 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((0 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) = 1 := by
    simp
  have ht1 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z) := by
    rw [show (2 : ℂ) * Real.pi * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_three,
      show (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) : ℂ) =
        -((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1
    · push_cast; rfl
    · congr 1; dsimp [z]; push_cast; ring
  have ht2 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z) := by
    rw [show (2 : ℂ) * Real.pi * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_two_pi_div_three,
      show (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) : ℂ) =
        -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, cos_two_pi_div_three, sin_two_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have ht3 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) = -1 := by
    rw [show (2 : ℂ) * Real.pi * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = (Real.pi : ℂ) by
        push_cast; ring,
      Complex.sin_pi, mul_zero, Complex.exp_zero, mul_one,
      show (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) : ℂ) =
        -((Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, Real.cos_pi, Real.sin_pi]
    simp
  have ht4 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z) := by
    rw [show (2 : ℂ) * Real.pi * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_four_pi_div_three,
      show (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) : ℂ) =
        -((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, cos_four_pi_div_three, sin_four_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have ht5 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z) := by
    rw [show (2 : ℂ) * Real.pi * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((5 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_five_pi_div_three,
      show (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) : ℂ) =
        -((5 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, cos_five_pi_div_three, sin_five_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrhs :
      (((6 : ℕ) : ℂ)⁻¹ * ∑ q ∈ Finset.range 6,
        Complex.exp (-Complex.I * 2 * Real.pi * ((1 : ℤ) : ℂ) * q / ((6 : ℕ) : ℂ)) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / ((6 : ℕ) : ℂ)))) =
        (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin z := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, ht0, ht1, ht2, ht3, ht4, ht5]
    have hcomb :
        (((((1 +
          ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z)) +
          (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z)) + -1) +
          (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z)) +
          ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z)) =
        -((Real.sqrt 3 : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) := by ring
    rw [hcomb, exp_mul_I_sub_exp_neg_mul_I z]
    calc (((6 : ℕ) : ℂ)⁻¹ * (-((Real.sqrt 3 : ℂ) * Complex.I) * (2 * Complex.I * Complex.sin z)))
        = (Real.sqrt 3 : ℂ) / 3 * Complex.sin z := by
          push_cast
          linear_combination -(Real.sqrt 3 : ℂ) * Complex.sin z / 3 * Complex.I_sq
      _ = (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin z := by
          rw [← hsq]
          field_simp [hsqrt0]
  rw [hrhs] at h
  refine h.congr_fun fun ν ↦ ?_
  push_cast
  rfl

/-- Sharp repaired closed form for the step-`6`, offset-`1` complex Bessel series:
`∑' ν : ℤ, Complex.besselJ (6 * ν + 1) x = (Real.sqrt 3)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)`. -/
theorem tsum_besselJ_six_mul_add_one_repaired (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_besselJ_six_mul_add_one x).tsum_eq

/-- Sharp repaired closed form for the step-`6`, offset-`1` real Bessel series:
`∑' ν : ℤ, Real.besselJ (6 * ν + 1) x = (Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2)`. -/
theorem tsum_real_besselJ_six_mul_add_one_repaired (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) := by
  have h := hasSum_besselJ_six_mul_add_one (x : ℂ)
  have hcast :
      (((Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) : ℝ) : ℂ) =
        (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin ((x : ℂ) * Real.sqrt 3 / 2) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sin]
    push_cast
    rfl
  have hsum : HasSum (fun ν : ℤ ↦ Complex.besselJ ((6 * ν + 1 : ℤ) : ℂ) (x : ℂ))
      (((Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [hcast]
    refine h.congr_fun fun ν ↦ ?_
    push_cast
    rfl
  have hr := (hasSum_real_of_complex_besselJ hsum).tsum_eq
  refine Eq.trans ?_ hr
  refine tsum_congr fun ν ↦ ?_
  push_cast
  rfl

/-- Disproof of the missing-`x` complex formula for `N = 6, p = 1` at `x = 0`. -/
theorem not_tsum_besselJ_six_mul_add_one_eq_missing_x :
    ¬ ∀ x : ℂ, (∑' ν : ℤ, Complex.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (Real.sqrt 3 / 2) := by
  intro h
  have h0 := h 0
  have hrhs : (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (Real.sqrt 3 / 2) =
      (((Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [show (Real.sqrt 3 / 2 : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin]
    push_cast
    rfl
  rw [besselJ_six_mul_add_one_zero, hrhs] at h0
  exact Complex.ofReal_ne_zero.mpr inv_sqrt_three_mul_sin_sqrt_three_div_two_pos.ne' h0.symm

/-- Disproof of the missing-`x` real formula for `N = 6, p = 1` at `x = 0`. -/
theorem not_tsum_real_besselJ_six_mul_add_one_eq_missing_x :
    ¬ ∀ x : ℝ, (∑' ν : ℤ, Real.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) := by
  intro h
  have h0 := h 0
  rw [tsum_real_besselJ_six_mul_add_one_repaired 0, zero_mul, zero_div, Real.sin_zero,
    mul_zero] at h0
  exact inv_sqrt_three_mul_sin_sqrt_three_div_two_pos.ne' h0.symm

/-! ### Counterexample 2: step `6`, offset `5` -/

/-- Vanishing of the step-`6`, offset-`5` complex Bessel series at `0`:
`∑' ν : ℤ, Complex.besselJ (6 * ν + 5) 0 = 0`. -/
theorem besselJ_six_mul_add_five_zero :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 5) 0) = 0 := by
  have hterm : ∀ ν : ℤ, Complex.besselJ (6 * ν + 5) 0 = 0 := fun ν ↦ by
    have hne : (6 : ℂ) * (ν : ℂ) + 5 ≠ 0 := by
      rw [show (6 : ℂ) * (ν : ℂ) + 5 = ((6 * ν + 5 : ℤ) : ℂ) by push_cast; rfl]
      exact Int.cast_ne_zero.mpr (by omega)
    rw [Complex.besselJ_zero, ite_eq_right hne]
  simp_rw [hterm, tsum_zero]

private lemma hasSum_besselJ_six_mul_add_five (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 5) x)
      (-(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 6) 5 x
  set z : ℂ := x * Real.sqrt 3 / 2
  have hζ_eq (q : ℕ) :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * q / ((6 : ℕ) : ℂ)) =
        Complex.exp (((2 * Real.pi * q / 6 : ℝ) : ℂ) * Complex.I) := by
    have harg : (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * q / ((6 : ℕ) : ℂ) : ℂ) =
        ((2 * Real.pi * q / 6 : ℝ) : ℂ) * Complex.I +
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have ht0 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((0 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((0 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) = 1 := by
    simp
  have ht1 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z) := by
    rw [hζ_eq 1,
      show (2 : ℂ) * Real.pi * ((1 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_three,
      show (2 * Real.pi * ((1 : ℕ) : ℝ) / 6 : ℝ) = Real.pi / 3 by push_cast; ring,
      cexp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1
    · push_cast; rfl
    · congr 1; dsimp [z]; push_cast; ring
  have ht2 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z) := by
    rw [hζ_eq 2,
      show (2 : ℂ) * Real.pi * ((2 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_two_pi_div_three,
      show (2 * Real.pi * ((2 : ℕ) : ℝ) / 6 : ℝ) = 2 * Real.pi / 3 by push_cast; ring,
      cexp_ofReal_mul_I, cos_two_pi_div_three, sin_two_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have ht3 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) = -1 := by
    rw [hζ_eq 3,
      show (2 : ℂ) * Real.pi * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = (Real.pi : ℂ) by
        push_cast; ring,
      Complex.sin_pi, mul_zero, Complex.exp_zero, mul_one,
      show (2 * Real.pi * ((3 : ℕ) : ℝ) / 6 : ℝ) = Real.pi by push_cast; ring,
      cexp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]
    simp
  have ht4 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z) := by
    rw [hζ_eq 4,
      show (2 : ℂ) * Real.pi * ((4 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_four_pi_div_three,
      show (2 * Real.pi * ((4 : ℕ) : ℝ) / 6 : ℝ) = 4 * Real.pi / 3 by push_cast; ring,
      cexp_ofReal_mul_I, cos_four_pi_div_three, sin_four_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have ht5 :
      Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * x *
          Complex.sin (2 * Real.pi * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ))) =
      ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z) := by
    rw [hζ_eq 5,
      show (2 : ℂ) * Real.pi * ((5 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) = ((5 * Real.pi / 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin, sin_five_pi_div_three,
      show (2 * Real.pi * ((5 : ℕ) : ℝ) / 6 : ℝ) = 5 * Real.pi / 3 by push_cast; ring,
      cexp_ofReal_mul_I, cos_five_pi_div_three, sin_five_pi_div_three]
    congr 1
    · push_cast; ring
    · congr 1; dsimp [z]; push_cast; ring
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrhs :
      (((6 : ℕ) : ℂ)⁻¹ * ∑ q ∈ Finset.range 6,
        Complex.exp (-Complex.I * 2 * Real.pi * ((5 : ℤ) : ℂ) * q / ((6 : ℕ) : ℂ)) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / ((6 : ℕ) : ℂ)))) =
        -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin z := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, ht0, ht1, ht2, ht3, ht4, ht5]
    have hcomb :
        (((((1 +
          ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z)) +
          (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (Complex.I * z)) + -1) +
          (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z)) +
          ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * Complex.exp (-Complex.I * z)) =
        ((Real.sqrt 3 : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) := by ring
    rw [hcomb, exp_mul_I_sub_exp_neg_mul_I z]
    calc (((6 : ℕ) : ℂ)⁻¹ * (((Real.sqrt 3 : ℂ) * Complex.I) * (2 * Complex.I * Complex.sin z)))
        = -(Real.sqrt 3 : ℂ) / 3 * Complex.sin z := by
          push_cast
          linear_combination (Real.sqrt 3 : ℂ) * Complex.sin z / 3 * Complex.I_sq
      _ = -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin z := by
          rw [← hsq]
          field_simp [hsqrt0]
  rw [hrhs] at h
  refine h.congr_fun fun ν ↦ ?_
  push_cast
  rfl

/-- Sharp repaired closed form for the step-`6`, offset-`5` complex Bessel series:
`∑' ν : ℤ, Complex.besselJ (6 * ν + 5) x = -(Real.sqrt 3)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)`. -/
theorem tsum_besselJ_six_mul_add_five_repaired (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_besselJ_six_mul_add_five x).tsum_eq

/-- Sharp repaired closed form for the step-`6`, offset-`5` real Bessel series:
`∑' ν : ℤ, Real.besselJ (6 * ν + 5) x = -(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2)`. -/
theorem tsum_real_besselJ_six_mul_add_five_repaired (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) := by
  have h := hasSum_besselJ_six_mul_add_five (x : ℂ)
  have hcast :
      ((-(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) : ℝ) : ℂ) =
        -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin ((x : ℂ) * Real.sqrt 3 / 2) := by
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sin]
    push_cast
    rfl
  have hsum : HasSum (fun ν : ℤ ↦ Complex.besselJ ((6 * ν + 5 : ℤ) : ℂ) (x : ℂ))
      ((-(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [hcast]
    refine h.congr_fun fun ν ↦ ?_
    push_cast
    rfl
  have hr := (hasSum_real_of_complex_besselJ hsum).tsum_eq
  refine Eq.trans ?_ hr
  refine tsum_congr fun ν ↦ ?_
  push_cast
  rfl

/-- Disproof of the missing-`x` complex formula for `N = 6, p = 5` at `x = 0`. -/
theorem not_tsum_besselJ_six_mul_add_five_eq_missing_x :
    ¬ ∀ x : ℂ, (∑' ν : ℤ, Complex.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (Real.sqrt 3 / 2) := by
  intro h
  have h0 := h 0
  have hrhs : -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (Real.sqrt 3 / 2) =
      ((-(Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [show (Real.sqrt 3 / 2 : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin]
    push_cast
    rfl
  rw [besselJ_six_mul_add_five_zero, hrhs] at h0
  have hneg : -(Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) ≠ 0 := by
    rw [neg_mul, neg_ne_zero]
    exact inv_sqrt_three_mul_sin_sqrt_three_div_two_pos.ne'
  exact Complex.ofReal_ne_zero.mpr hneg h0.symm

/-- Disproof of the missing-`x` real formula for `N = 6, p = 5` at `x = 0`. -/
theorem not_tsum_real_besselJ_six_mul_add_five_eq_missing_x :
    ¬ ∀ x : ℝ, (∑' ν : ℤ, Real.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) := by
  intro h
  have h0 := h 0
  rw [tsum_real_besselJ_six_mul_add_five_repaired 0, zero_mul, zero_div, Real.sin_zero,
    mul_zero] at h0
  have hneg : -(Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2) ≠ 0 := by
    rw [neg_mul, neg_ne_zero]
    exact inv_sqrt_three_mul_sin_sqrt_three_div_two_pos.ne'
  exact hneg h0.symm

/-! ### Counterexample 3: one-sided alternating odd-order Bessel series -/

private lemma tsum_neg_one_pow_mul_besselJ_two_mul_add_one_int (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = Complex.sin x := by
  have h := tsum_neg_one_pow_mul_besselJ_mul_add (by decide : 0 < 2) 1 x
  push_cast at h
  have hsin0 : Complex.sin ((2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / 2) = 1 := by
    rw [show (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / 2 = ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hsin1 : Complex.sin ((2 * ((1 : ℕ) : ℂ) + 1) * Real.pi / 2) = -1 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * Real.pi / 2 = ((3 * Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, sin_three_pi_div_two]
    push_cast
    rfl
  have hζ0 : Complex.exp (-Complex.I * ((2 * ((0 : ℕ) : ℂ) + 1) * Real.pi * 1 / 2)) =
      -Complex.I := by
    rw [show (-Complex.I * ((2 * ((0 : ℕ) : ℂ) + 1) * Real.pi * 1 / 2) : ℂ) =
      -((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hζ1 : Complex.exp (-Complex.I * ((2 * ((1 : ℕ) : ℂ) + 1) * Real.pi * 1 / 2)) =
      Complex.I := by
    rw [show (-Complex.I * ((2 * ((1 : ℕ) : ℂ) + 1) * Real.pi * 1 / 2) : ℂ) =
      -((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_neg_ofReal_mul_I, cos_three_pi_div_two, sin_three_pi_div_two]
    simp
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, hsin0, hsin1, hζ0, hζ1]
  have hexp :
      Complex.exp (Complex.I * x * 1) * -Complex.I +
        Complex.exp (Complex.I * x * -1) * Complex.I =
      -Complex.I * (Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x)) := by
    rw [show Complex.I * x * (1 : ℂ) = Complex.I * x by ring,
      show Complex.I * x * (-1 : ℂ) = -Complex.I * x by ring]
    ring
  rw [hexp, exp_mul_I_sub_exp_neg_mul_I x]
  linear_combination -Complex.sin x * Complex.I_sq

/-- Sharp factor-of-`2` identity for the one-sided alternating odd-order complex Bessel series:
`2 * ∑' ν : ℕ, (-1)^ν * Complex.besselJ (2 * ν + 1) x = Complex.sin x`. -/
theorem two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat (x : ℂ) :
    2 * (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = Complex.sin x := by
  let f : ℤ → ℂ := fun ν ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x
  have hf : Summable f := by
    simpa [f] using summable_neg_one_pow_mul_besselJ_mul_add (by decide : 0 < 2) 1 x
  have hsplit := tsum_nat_add_neg_add_one hf
  have hpair : ∀ n : ℕ,
      f n + f (-((n : ℤ) + 1)) =
        2 * ((-1 : ℂ) ^ n * Complex.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℂ) x) := by
    intro n
    have hpos : f n = (-1 : ℂ) ^ n * Complex.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℂ) x := by
      dsimp [f]
      rw [zpow_natCast]
      push_cast
      rfl
    have hsign : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -((-1 : ℂ) ^ n) := by
      rw [show -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, inv_neg, inv_one, pow_succ]
      ring
    have hbes : Complex.besselJ ((2 * (-(n + 1 : ℤ)) + 1 : ℤ) : ℂ) x =
        -Complex.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℂ) x := by
      rw [show (2 * (-(n + 1 : ℤ)) + 1 : ℤ) = -(2 * (n : ℤ) + 1) by ring,
        Int.cast_neg, Complex.besselJ_neg_int]
      have hpow : (-1 : ℂ) ^ (2 * (n : ℤ) + 1) = -1 := by
        rw [show (2 * (n : ℤ) + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [hpow]
      ring
    have hneg : f (-((n : ℤ) + 1)) =
        (-1 : ℂ) ^ n * Complex.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℂ) x := by
      dsimp [f]
      rw [show (2 : ℂ) * ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 =
        ((2 * (-(n + 1 : ℤ)) + 1 : ℤ) : ℂ) by push_cast; ring, hsign, hbes]
      ring
    rw [hpos, hneg]
    ring
  simp_rw [hpair, tsum_mul_left] at hsplit
  have hcast :
      (∑' n : ℕ, (-1 : ℂ) ^ n * Complex.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℂ) x) =
        ∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x := by
    refine tsum_congr fun ν ↦ ?_
    push_cast
    rfl
  rw [← hcast, hsplit]
  exact tsum_neg_one_pow_mul_besselJ_two_mul_add_one_int x

/-- Sharp factor-of-`2` identity for the one-sided alternating odd-order real Bessel series:
`2 * ∑' ν : ℕ, (-1)^ν * Real.besselJ (2 * ν + 1) x = Real.sin x`. -/
theorem two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat (x : ℝ) :
    2 * (∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) = Real.sin x := by
  have hterm (ν : ℕ) :
      (-1 : ℂ) ^ ν * Complex.besselJ (2 * ((ν : ℤ) : ℂ) + 1) (x : ℂ) =
        ((((-1 : ℝ) ^ ν * Real.besselJ (2 * ((ν : ℤ) : ℝ) + 1) x : ℝ) : ℂ)) := by
    rw [show (2 : ℂ) * ((ν : ℤ) : ℂ) + 1 = ((2 * (ν : ℤ) + 1 : ℤ) : ℂ) by push_cast; rfl,
      show (2 : ℝ) * ((ν : ℤ) : ℝ) + 1 = ((2 * (ν : ℤ) + 1 : ℤ) : ℝ) by push_cast; rfl,
      ← Real.ofReal_besselJ_intCast]
    push_cast
    rfl
  have hsum_int : Summable (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) (x : ℂ)) := by
    simpa using summable_neg_one_pow_mul_besselJ_mul_add (by decide : 0 < 2) 1 (x : ℂ)
  have hsum_nat : Summable (fun ν : ℕ ↦
      ((((-1 : ℝ) ^ ν * Real.besselJ (2 * ((ν : ℤ) : ℝ) + 1) x : ℝ) : ℂ))) := by
    refine (hsum_int.comp_injective Nat.cast_injective).congr fun ν ↦ ?_
    dsimp [Function.comp_def]
    rw [zpow_natCast]
    exact hterm ν
  have hr := (Complex.hasSum_re hsum_nat.hasSum).tsum_eq
  have hre :
      (∑' ν : ℕ, (((-1 : ℝ) ^ ν * Real.besselJ (2 * ((ν : ℤ) : ℝ) + 1) x : ℝ) : ℂ)).re =
        ∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x := by
    refine hr.symm.trans (tsum_congr fun ν ↦ ?_)
    rw [Complex.ofReal_re]
    push_cast
    rfl
  have hc := congrArg Complex.re
    (two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat (x : ℂ))
  have hcast :
      (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) (x : ℂ)) =
        ∑' ν : ℕ, ((((-1 : ℝ) ^ ν * Real.besselJ (2 * ((ν : ℤ) : ℝ) + 1) x : ℝ) : ℂ)) := by
    refine tsum_congr fun ν ↦ ?_
    exact hterm ν
  rw [hcast, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, hre,
    ← Complex.ofReal_sin, Complex.ofReal_re] at hc
  exact hc

/-- Evaluation of the one-sided alternating odd-order complex Bessel series at `x = π / 2`:
`∑' ν : ℕ, (-1)^ν * Complex.besselJ (2 * ν + 1) (Real.pi / 2) = 1 / 2`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_pi_div_two :
    (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) (Real.pi / 2)) = 1 / 2 := by
  have h := two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat ((Real.pi / 2 : ℝ) : ℂ)
  rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one] at h
  push_cast at h ⊢
  linear_combination h / 2

/-- Whenever `Complex.sin x ≠ 0`, the one-sided alternating odd-order complex Bessel series
differs from `Complex.sin x`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero {x : ℂ}
    (hx : Complex.sin x ≠ 0) :
    (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) ≠ Complex.sin x := by
  intro heq
  have h2 := two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat x
  rw [heq] at h2
  exact hx (by linear_combination h2)

/-- Whenever `Real.sin x ≠ 0`, the one-sided alternating odd-order real Bessel series differs from
`Real.sin x`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero {x : ℝ}
    (hx : Real.sin x ≠ 0) :
    (∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) ≠ Real.sin x := by
  intro heq
  have h2 := two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat x
  rw [heq] at h2
  exact hx (by linear_combination h2)

/-- Disproof of the unscaled one-sided alternating odd-order complex formula at `x = π / 2`. -/
theorem not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin :
    ¬ ∀ x : ℂ, (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = Complex.sin x := by
  intro h
  have hsin : Complex.sin (Real.pi / 2) ≠ 0 := by
    rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    exact one_ne_zero
  exact tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero hsin
    (h (Real.pi / 2))

/-- Disproof of the unscaled one-sided alternating odd-order real formula at `x = π / 2`. -/
theorem not_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_eq_sin :
    ¬ ∀ x : ℝ, (∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) = Real.sin x := by
  intro h
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  exact tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero hsin
    (h (Real.pi / 2))

/-! ### Concrete nonzero evaluations at real and complex arguments -/

/-- Concrete evaluation at `x = π`: `∑' ν : ℤ, (-1)^ν * Real.besselJ (2 * ν) Real.pi = -1`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_zero_pi :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν) Real.pi) = -1 := by
  have h := tsum_neg_one_pow_mul_real_besselJ_mul_add (by decide : 0 < 2) 0 Real.pi
  push_cast at h
  simp only [add_zero] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  rw [sin_three_pi_div_two, mul_neg_one, Real.cos_neg, Real.cos_pi]
  norm_num

/-- Concrete evaluation at `x = π / 2`:
`∑' ν : ℤ, (-1)^ν * Real.besselJ (2 * ν + 1) (Real.pi / 2) = 1`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_one_pi_div_two :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) (Real.pi / 2)) = 1 := by
  have h := tsum_neg_one_pow_mul_real_besselJ_mul_add (by decide : 0 < 2) 1 (Real.pi / 2)
  push_cast at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  rw [sin_three_pi_div_two,
    show Real.pi / 2 * (-1 : ℝ) - 3 * Real.pi / 2 = -(2 * Real.pi) by ring, Real.cos_neg,
    Real.cos_two_pi]
  norm_num

/-- Concrete evaluation at `x = π / 2`:
`∑' ν : ℤ, Real.besselJ (4 * ν + 1) (Real.pi / 2) = 1 / 2`. -/
theorem tsum_real_besselJ_four_one_pi_div_two :
    (∑' ν : ℤ, Real.besselJ (4 * ν + 1) (Real.pi / 2)) = 1 / 2 := by
  have h := tsum_real_besselJ_mul_add (by decide : 0 < 4) 1 (Real.pi / 2)
  push_cast at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, sub_self, Real.cos_zero,
    Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring,
    show 2 * Real.pi * 2 / 4 = Real.pi by ring,
    show 2 * Real.pi * 3 / 4 = 3 * Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.sin_pi, sin_three_pi_div_two]
  simp only [mul_one, sub_self, Real.cos_zero, mul_zero, zero_sub, Real.cos_neg, Real.cos_pi,
    mul_neg]
  rw [show -(Real.pi / 2) - 3 * Real.pi / 2 = -(2 * Real.pi) by ring, Real.cos_neg,
    Real.cos_two_pi]
  norm_num

/-- Concrete evaluation at `x = Complex.I`:
`∑' ν : ℤ, Complex.besselJ (2 * ν) Complex.I = 1`. -/
theorem tsum_besselJ_two_zero_I :
    (∑' ν : ℤ, Complex.besselJ (2 * ν) Complex.I) = 1 := by
  have h := tsum_besselJ_mul_add (by decide : 0 < 2) 0 Complex.I
  push_cast at h
  simp only [add_zero] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Concrete nonzero evaluation at `x = π / √3`:
`∑' ν : ℤ, Real.besselJ (6 * ν + 1) (Real.pi / Real.sqrt 3) = (Real.sqrt 3)⁻¹`. -/
theorem tsum_real_besselJ_six_one_pi_div_sqrt_three :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 1) (Real.pi / Real.sqrt 3)) = (Real.sqrt 3)⁻¹ := by
  rw [tsum_real_besselJ_six_mul_add_one_repaired]
  have hsqrt0 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show Real.pi / Real.sqrt 3 * Real.sqrt 3 / 2 = Real.pi / 2 by field_simp [hsqrt0],
    Real.sin_pi_div_two, mul_one]

end Papers.arxiv_2211_01148

end

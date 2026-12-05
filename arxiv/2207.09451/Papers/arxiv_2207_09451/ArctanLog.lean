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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# Complex Arctangent, Logarithm Identities, and Chen's Subseries

Complex logarithm and arctangent addition/subtraction identities on the open unit disc,
Chen's subseries identity for odd-indexed terms modulo 4, special real arctangent values,
and a real-part transfer lemma for convergent complex series.

## Main declarations

* `one_sub_ne_zero_of_norm_lt_one`, `one_add_ne_zero_of_norm_lt_one`: nonvanishing of
  `1 - w` and `1 + w` on the open unit disc `‖w‖ < 1`.
* `re_one_add_div_one_sub_pos_of_norm_lt_one`: positivity of the real part of the Cayley
  transform `(1 + w) / (1 - w)` on the open unit disc.
* `one_sub_mul_ne_zero_of_norm_lt_one`, `one_add_mul_ne_zero_of_norm_lt_one`: nonvanishing
  of `1 - w₁ * w₂` and `1 + w₁ * w₂` for `‖w₁‖ < 1` and `‖w₂‖ < 1`.
* `complex_log_one_add_sub_log_one_sub`: identity
  `Complex.log (1 + w) - Complex.log (1 - w) = Complex.log ((1 + w) / (1 - w))` for `‖w‖ < 1`.
* `complex_log_one_add_div_one_sub_add`, `complex_log_one_add_div_one_sub_sub`: addition and
  subtraction laws for `Complex.log ((1 + w) / (1 - w))` on the open unit disc.
* `complex_arctan_add_of_norm_lt_one`, `complex_arctan_sub_of_norm_lt_one`: complex arctangent
  addition and subtraction formulas on the open unit disc.
* `hasSum_odd_pow_div_of_norm_lt_one`: series expansion
  `∑ z ^ (2n + 1) / (2n + 1) = (1 / 2) * Complex.log ((1 + z) / (1 - z))` for `‖z‖ < 1`.
* `hasSum_chen_subseries`: Chen's subseries identity
  `∑ z ^ (4n + 3) / (4n + 3) = (1 / 4) * Complex.log ((1 + z) / (1 - z)) - (1 / 2) * arctan z`.
* `real_arctan_two_sub_sqrt_three`, `real_arctan_inv_one_add_sqrt_two`,
  `real_arctan_sqrt_five_sub_two_sqrt_five`: exact evaluations of `Real.arctan` at `2 - √3`,
  `1 / (1 + √2)`, and `√(5 - 2 * √5)`.
* `real_hasSum_of_complex`: extraction of a real `HasSum` from a complex `HasSum`.

## Source correspondence

* Complex arctangent addition/subtraction identities and real special arctangent evaluations
  support Section 2 of Frontczak and Prasad (arXiv:2207.09451).
* Chen's subseries identity (`hasSum_chen_subseries`) corresponds to the subseries summation
  formula cited in Section 4 of Frontczak and Prasad (arXiv:2207.09451).
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

/-- On the open unit disc `‖w‖ < 1`, the difference `1 - w` is nonzero. -/
theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have h1 : w = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hw
  linarith

/-- On the open unit disc `‖w‖ < 1`, the sum `1 + w` is nonzero. -/
theorem one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  have h1 : w = -1 := (add_eq_zero_iff_neg_eq.mp h).symm
  rw [h1, norm_neg, norm_one] at hw
  linarith

/-- For `‖w‖ < 1`, the Cayley transform `(1 + w) / (1 - w)` lies in the open right half-plane. -/
theorem re_one_add_div_one_sub_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hne : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have hden : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have hnum : 0 < 1 - ‖w‖ ^ 2 := by
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  rw [Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im,
    Complex.sub_im, Complex.one_im, zero_add, zero_sub, ← add_div]
  have hsq : (1 + w.re) * (1 - w.re) + w.im * -w.im = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  exact div_pos hnum hden

/-- For `‖w₁‖ < 1` and `‖w₂‖ < 1`, the quantity `1 - w₁ * w₂` is nonzero. -/
theorem one_sub_mul_ne_zero_of_norm_lt_one {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    1 - w₁ * w₂ ≠ 0 := by
  have hprod : ‖w₁ * w₂‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  exact one_sub_ne_zero_of_norm_lt_one hprod

/-- For `‖w₁‖ < 1` and `‖w₂‖ < 1`, the quantity `1 + w₁ * w₂` is nonzero. -/
theorem one_add_mul_ne_zero_of_norm_lt_one {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    1 + w₁ * w₂ ≠ 0 := by
  have hprod : ‖w₁ * w₂‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  exact one_add_ne_zero_of_norm_lt_one hprod

private lemma complex_ne_zero_of_re_pos {q : ℂ} (hq : 0 < q.re) : q ≠ 0 := by
  intro h
  rw [h, Complex.zero_re] at hq
  exact lt_irrefl 0 hq

private lemma abs_arg_lt_pi_div_two_of_re_pos {q : ℂ} (hq : 0 < q.re) : |q.arg| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq)

private lemma complex_log_add_of_re_pos {q₁ q₂ : ℂ} (h₁ : 0 < q₁.re) (h₂ : 0 < q₂.re) :
    Complex.log q₁ + Complex.log q₂ = Complex.log (q₁ * q₂) := by
  have hq₁ : q₁ ≠ 0 := complex_ne_zero_of_re_pos h₁
  have hq₂ : q₂ ≠ 0 := complex_ne_zero_of_re_pos h₂
  have ha₁ : |q₁.arg| < π / 2 := abs_arg_lt_pi_div_two_of_re_pos h₁
  have ha₂ : |q₂.arg| < π / 2 := abs_arg_lt_pi_div_two_of_re_pos h₂
  have hmem : q₁.arg + q₂.arg ∈ Set.Ioc (-π) π := by
    rcases abs_lt.mp ha₁ with ⟨l₁, r₁⟩
    rcases abs_lt.mp ha₂ with ⟨l₂, r₂⟩
    exact ⟨by linarith, by linarith⟩
  exact ((Complex.log_mul_eq_add_log_iff hq₁ hq₂).mpr hmem).symm

private lemma complex_log_sub_of_re_pos {q₁ q₂ : ℂ} (h₁ : 0 < q₁.re) (h₂ : 0 < q₂.re) :
    Complex.log q₁ - Complex.log q₂ = Complex.log (q₁ / q₂) := by
  have hq₂ : q₂ ≠ 0 := complex_ne_zero_of_re_pos h₂
  have ha₂ : |q₂.arg| < π / 2 := abs_arg_lt_pi_div_two_of_re_pos h₂
  have harg : q₂.arg ≠ π := by
    have hlt := (abs_lt.mp ha₂).2
    linarith [Real.pi_pos]
  have hinv_re : 0 < q₂⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos h₂ (Complex.normSq_pos.mpr hq₂)
  rw [sub_eq_add_neg, ← Complex.log_inv q₂ harg, div_eq_mul_inv]
  exact complex_log_add_of_re_pos h₁ hinv_re

/-- For `‖w‖ < 1`, `log (1 + w) - log (1 - w) = log ((1 + w) / (1 - w))`. -/
theorem complex_log_one_add_sub_log_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 + w) - Complex.log (1 - w) = Complex.log ((1 + w) / (1 - w)) := by
  have hbw : |w.re| < 1 := (Complex.abs_re_le_norm w).trans_lt hw
  rcases abs_lt.mp hbw with ⟨hl, hr⟩
  have h₁ : 0 < (1 + w).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have h₂ : 0 < (1 - w).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  exact complex_log_sub_of_re_pos h₁ h₂

/-- Logarithm addition formula for Cayley transforms on the open unit disc. -/
theorem complex_log_one_add_div_one_sub_add {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    Complex.log ((1 + w₁) / (1 - w₁)) + Complex.log ((1 + w₂) / (1 - w₂)) =
      Complex.log (((1 + w₁) * (1 + w₂)) / ((1 - w₁) * (1 - w₂))) := by
  have h₁ := re_one_add_div_one_sub_pos_of_norm_lt_one hw₁
  have h₂ := re_one_add_div_one_sub_pos_of_norm_lt_one hw₂
  rw [complex_log_add_of_re_pos h₁ h₂, div_mul_div_comm]

/-- Logarithm subtraction formula for Cayley transforms on the open unit disc. -/
theorem complex_log_one_add_div_one_sub_sub {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    Complex.log ((1 + w₁) / (1 - w₁)) - Complex.log ((1 + w₂) / (1 - w₂)) =
      Complex.log (((1 + w₁) * (1 - w₂)) / ((1 - w₁) * (1 + w₂))) := by
  have h₁ := re_one_add_div_one_sub_pos_of_norm_lt_one hw₁
  have h₂ := re_one_add_div_one_sub_pos_of_norm_lt_one hw₂
  rw [complex_log_sub_of_re_pos h₁ h₂, div_div_div_eq, mul_comm (1 + w₁) (1 - w₂),
    mul_comm (1 - w₂) (1 + w₁)]

/-- Complex arctangent addition formula on the open unit disc. -/
theorem complex_arctan_add_of_norm_lt_one {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    Complex.arctan w₁ + Complex.arctan w₂ = Complex.arctan ((w₁ + w₂) / (1 - w₁ * w₂)) := by
  have hi₁ : ‖w₁ * Complex.I‖ < 1 := by simpa [Complex.norm_I] using hw₁
  have hi₂ : ‖w₂ * Complex.I‖ < 1 := by simpa [Complex.norm_I] using hw₂
  have hden : 1 - w₁ * w₂ ≠ 0 := one_sub_mul_ne_zero_of_norm_lt_one hw₁ hw₂
  have hlog := complex_log_one_add_div_one_sub_add hi₁ hi₂
  have hnum : (1 + w₁ * Complex.I) * (1 + w₂ * Complex.I) =
      (1 - w₁ * w₂) + (w₁ + w₂) * Complex.I := by
    linear_combination w₁ * w₂ * Complex.I_sq
  have hden' : (1 - w₁ * Complex.I) * (1 - w₂ * Complex.I) =
      (1 - w₁ * w₂) - (w₁ + w₂) * Complex.I := by
    linear_combination w₁ * w₂ * Complex.I_sq
  have hrat :
      ((1 + w₁ * Complex.I) * (1 + w₂ * Complex.I)) /
          ((1 - w₁ * Complex.I) * (1 - w₂ * Complex.I)) =
        (1 + (w₁ + w₂) / (1 - w₁ * w₂) * Complex.I) /
          (1 - (w₁ + w₂) / (1 - w₁ * w₂) * Complex.I) := by
    symm
    rw [← mul_div_mul_right _ _ hden, add_mul, sub_mul, one_mul,
      mul_right_comm _ Complex.I, div_mul_cancel₀ _ hden, ← hnum, ← hden']
  rw [Complex.arctan, Complex.arctan, Complex.arctan, ← mul_add, hlog, hrat]

/-- Complex arctangent subtraction formula on the open unit disc. -/
theorem complex_arctan_sub_of_norm_lt_one {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    Complex.arctan w₁ - Complex.arctan w₂ = Complex.arctan ((w₁ - w₂) / (1 + w₁ * w₂)) := by
  have hi₁ : ‖w₁ * Complex.I‖ < 1 := by simpa [Complex.norm_I] using hw₁
  have hi₂ : ‖w₂ * Complex.I‖ < 1 := by simpa [Complex.norm_I] using hw₂
  have hden : 1 + w₁ * w₂ ≠ 0 := one_add_mul_ne_zero_of_norm_lt_one hw₁ hw₂
  have hlog := complex_log_one_add_div_one_sub_sub hi₁ hi₂
  have hnum : (1 + w₁ * Complex.I) * (1 - w₂ * Complex.I) =
      (1 + w₁ * w₂) + (w₁ - w₂) * Complex.I := by
    linear_combination -(w₁ * w₂) * Complex.I_sq
  have hden' : (1 - w₁ * Complex.I) * (1 + w₂ * Complex.I) =
      (1 + w₁ * w₂) - (w₁ - w₂) * Complex.I := by
    linear_combination -(w₁ * w₂) * Complex.I_sq
  have hrat :
      ((1 + w₁ * Complex.I) * (1 - w₂ * Complex.I)) /
          ((1 - w₁ * Complex.I) * (1 + w₂ * Complex.I)) =
        (1 + (w₁ - w₂) / (1 + w₁ * w₂) * Complex.I) /
          (1 - (w₁ - w₂) / (1 + w₁ * w₂) * Complex.I) := by
    symm
    rw [← mul_div_mul_right _ _ hden, add_mul, sub_mul, one_mul,
      mul_right_comm _ Complex.I, div_mul_cancel₀ _ hden, ← hnum, ← hden']
  rw [Complex.arctan, Complex.arctan, Complex.arctan, ← mul_sub, hlog, hrat]

/-- Odd-power Taylor series for `(1 / 2) * Complex.log ((1 + z) / (1 - z))` when `‖z‖ < 1`. -/
theorem hasSum_odd_pow_div_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ↑(2 * n + 1))
      ((1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log hz
  have h2 := Complex.hasSum_taylorSeries_neg_log (z := -z) (by simpa using hz)
  have hsub := ((h1.sub h2).mul_left (1 / 2 : ℂ))
  have hlim : (1 / 2 : ℂ) * (-Complex.log (1 - z) - -Complex.log (1 - -z)) =
      (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by
    rw [sub_neg_eq_add, sub_neg_eq_add, neg_add_eq_sub, complex_log_one_add_sub_log_one_sub hz]
  rw [hlim] at hsub
  have hprod : HasSum (fun p : ℕ × Fin 2 ↦ (1 / 2 : ℂ) *
      (z ^ (p.1 * 2 + p.2.val) / ↑(p.1 * 2 + p.2.val) -
        (-z) ^ (p.1 * 2 + p.2.val) / ↑(p.1 * 2 + p.2.val)))
      ((1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) := by
    simpa [Nat.divModEquiv, Function.comp_def] using
      (Nat.divModEquiv 2).symm.hasSum_iff.mpr hsub
  refine hprod.prod_fiberwise fun k ↦ ?_
  have hf := hasSum_fintype fun r : Fin 2 ↦ (1 / 2 : ℂ) *
    (z ^ (k * 2 + r.val) / ↑(k * 2 + r.val) -
      (-z) ^ (k * 2 + r.val) / ↑(k * 2 + r.val))
  have hsum_eq : ∑ r : Fin 2, (1 / 2 : ℂ) *
      (z ^ (k * 2 + r.val) / ↑(k * 2 + r.val) -
        (-z) ^ (k * 2 + r.val) / ↑(k * 2 + r.val)) =
      z ^ (2 * k + 1) / ↑(2 * k + 1) := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
    have heven : (-z) ^ (k * 2) = z ^ (k * 2) := by
      rw [mul_comm k 2, pow_mul, pow_mul, neg_sq]
    have hodd : (-z) ^ (k * 2 + 1) = -(z ^ (k * 2 + 1)) := by
      rw [pow_succ, heven, mul_neg, ← pow_succ]
    rw [heven, hodd, sub_self, mul_zero, zero_add, neg_div, sub_neg_eq_add,
      mul_comm k 2, ← two_mul, ← mul_assoc]
    norm_num
  rwa [hsum_eq] at hf

/-- Chen's subseries identity for `‖z‖ < 1`:
`∑ z ^ (4n + 3) / (4n + 3) = (1 / 4) * log ((1 + z) / (1 - z)) - (1 / 2) * arctan z`. -/
theorem hasSum_chen_subseries {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (4 * n + 3) / ↑(4 * n + 3))
      ((1 / 4 : ℂ) * Complex.log ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * Complex.arctan z) := by
  have hodd := (hasSum_odd_pow_div_of_norm_lt_one hz).mul_left (1 / 2 : ℂ)
  have harc := (Complex.hasSum_arctan hz).mul_left (1 / 2 : ℂ)
  have hsub := hodd.sub harc
  have hlim : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) -
      (1 / 2 : ℂ) * Complex.arctan z =
      (1 / 4 : ℂ) * Complex.log ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * Complex.arctan z := by
    ring
  rw [hlim] at hsub
  have hprod : HasSum (fun p : ℕ × Fin 2 ↦
      (1 / 2 : ℂ) * (z ^ (2 * (p.1 * 2 + p.2.val) + 1) / ↑(2 * (p.1 * 2 + p.2.val) + 1)) -
      (1 / 2 : ℂ) * ((-1) ^ (p.1 * 2 + p.2.val) * z ^ (2 * (p.1 * 2 + p.2.val) + 1) /
        ↑(2 * (p.1 * 2 + p.2.val) + 1)))
      ((1 / 4 : ℂ) * Complex.log ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * Complex.arctan z) := by
    simpa [Nat.divModEquiv, Function.comp_def] using
      (Nat.divModEquiv 2).symm.hasSum_iff.mpr hsub
  refine hprod.prod_fiberwise fun k ↦ ?_
  have hf := hasSum_fintype fun r : Fin 2 ↦
    (1 / 2 : ℂ) * (z ^ (2 * (k * 2 + r.val) + 1) / ↑(2 * (k * 2 + r.val) + 1)) -
    (1 / 2 : ℂ) * ((-1) ^ (k * 2 + r.val) * z ^ (2 * (k * 2 + r.val) + 1) /
      ↑(2 * (k * 2 + r.val) + 1))
  have hsum_eq : ∑ r : Fin 2,
      ((1 / 2 : ℂ) * (z ^ (2 * (k * 2 + r.val) + 1) / ↑(2 * (k * 2 + r.val) + 1)) -
      (1 / 2 : ℂ) * ((-1) ^ (k * 2 + r.val) * z ^ (2 * (k * 2 + r.val) + 1) /
        ↑(2 * (k * 2 + r.val) + 1))) =
      z ^ (4 * k + 3) / ↑(4 * k + 3) := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
    have heven : (-1 : ℂ) ^ (k * 2) = 1 := by
      rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    have hodd' : (-1 : ℂ) ^ (k * 2 + 1) = -1 := by
      rw [pow_succ, heven, one_mul]
    rw [heven, hodd', one_mul, sub_self, zero_add, neg_mul, neg_div, mul_neg, sub_neg_eq_add]
    have hidx : 2 * (k * 2 + 1) + 1 = 4 * k + 3 := by ring
    rw [hidx]
    ring
  rwa [hsum_eq] at hf

/-- Evaluation `Real.arctan (2 - √3) = π / 12`. -/
theorem real_arctan_two_sub_sqrt_three : Real.arctan (2 - √3) = Real.pi / 12 := by
  have hmul : (1 : ℝ) * -(√3)⁻¹ < 1 := by
    have h3 : 0 ≤ (√3)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 3)
    linarith
  have hadd := Real.arctan_add hmul
  rw [Real.arctan_one, Real.arctan_neg, Real.arctan_inv_sqrt_three] at hadd
  have harg : (1 + -(√3)⁻¹) / (1 - 1 * -(√3)⁻¹) = 2 - √3 := by
    have hs3 : √3 ≠ 0 := by positivity
    have hs3p1 : √3 + 1 ≠ 0 := by positivity
    have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3, hs3p1]
    ring_nf
    rw [hsq]
    ring
  rw [harg] at hadd
  linarith

/-- Evaluation `Real.arctan (1 / (1 + √2)) = π / 8`. -/
theorem real_arctan_inv_one_add_sqrt_two : Real.arctan (1 / (1 + √2)) = Real.pi / 8 := by
  have hpos : 0 < √2 := by positivity
  have hx_pos : 0 < 1 / (1 + √2) := by positivity
  have hx_lt : 1 / (1 + √2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have htwo := Real.two_mul_arctan (by linarith) hx_lt
  have harg : 2 * (1 / (1 + √2)) / (1 - (1 / (1 + √2)) ^ 2) = 1 := by
    have h12 : 1 + √2 ≠ 0 := by positivity
    have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : (1 + √2) ^ 2 - 1 ≠ 0 := by
      have : (1 + √2) ^ 2 - 1 = 2 + 2 * √2 := by linear_combination hsq
      rw [this]
      positivity
    field_simp [h12, hden]
    linear_combination -hsq
  rw [harg, Real.arctan_one] at htwo
  linarith

/-- Evaluation `Real.arctan √(5 - 2 * √5) = π / 5`. -/
theorem real_arctan_sqrt_five_sub_two_sqrt_five : Real.arctan √(5 - 2 * √5) = Real.pi / 5 := by
  have hnonneg : 0 ≤ Real.tan (π / 5) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.tan (π / 5) ^ 2 = 5 - 2 * √5 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq, Real.cos_pi_div_five]
    have hc : (1 + √5) / 4 ≠ 0 := by positivity
    have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [hc]
    ring_nf
    rw [show (√5 : ℝ) ^ 3 = √5 * √5 ^ 2 by ring, hs5]
    ring
  have htan : √(5 - 2 * √5) = Real.tan (π / 5) := by
    rw [← hsq, Real.sqrt_sq hnonneg]
  rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- A convergent complex series with real terms and real sum converges in `ℝ`. -/
theorem real_hasSum_of_complex {f : ℕ → ℝ} {a : ℝ} (h : HasSum (fun n ↦ (f n : ℂ)) (a : ℂ)) :
    HasSum f a := by
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.hasSum h

end Papers.arxiv_2207_09451

module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.Defs
public import Papers.arxiv_2206_02201.GaussianMoments

/-!
# Gaussian-Moment Specializations and Fibonacci–Lucas Identities (Remarks 1–5 and Corollary 1)

This module formalizes Remarks 1–5 and Corollary 1 from Section 2 of Paweł J. Szabłowski,
*Polynomial identities that involve binomial coefficients, double and rising factorials and their
probabilistic interpretations and proofs* (`arXiv:2206.02201`), under standard Lean axioms.

## Main declarations

- **Remark 1 (rational specializations of `\label{G1}` at `2/3`, `1/3`, `4/3`)**:
  `remark1_i`, `remark1_ii`, `remark1_iii`.
- **Remark 2 (Fibonacci and Lucas identities from `\label{G1}` at `√5`)**:
  `remark2_lucas`, `remark2_fib`.
- **Remark 3 (imaginary-unit specializations of `\label{G1}` at `k = 4n` and `k = 4n + 1`)**:
  `remark3_four_mul`, `remark3_four_mul_add_one_re`, `remark3_four_mul_add_one_im`.
- **Remark 4 (alternating binomial identity from `\label{G2}` at `-1/2` and `1/2` witness)**:
  `remark4`, `remark4_literal_half_ne_one`.
- **Remark 5 (imaginary-unit specializations of `\label{G2}` at `k = 4n`)**:
  `remark5_re`, `remark5_im`.
- **Corollary 1 (golden-ratio Fibonacci–Lucas convolution identities)**:
  `corollary1_lucas`, `corollary1_fib`.

## Source correspondence

- `main.tex`:
  - Remark 1 (lines 171–183): `remark1_i`, `remark1_ii`, `remark1_iii`.
  - Remark 2 (lines 185–198): `remark2_lucas`, `remark2_fib`.
  - Remark 3 (lines 200–216): `remark3_four_mul`, `remark3_four_mul_add_one_re`,
    `remark3_four_mul_add_one_im`.
  - Remark 4 (lines 218–225): `remark4`, `remark4_literal_half_ne_one`.
  - Remark 5 (lines 227–239): `remark5_re`, `remark5_im`.
  - Corollary 1 (lines 384–418): `corollary1_lucas`, `corollary1_fib`.

## Formalization notes

- Section 2, Remark 4 (lines 218–225): the prose states "Taking `ρ = 1/2` in (2.2)", whereas
  the displayed alternating sum arises from `ρ = -1/2` (`remark4`). At `k = 1` and literal
  `ρ = 1/2`, (2.2) evaluates to `3 / 2 ≠ 1` (`remark4_literal_half_ne_one`).
- Section 2, Corollary 1 (lines 384–418): the proof text sets `ρ = -ϕ` for `ϕ = (√5 - 1) / 2`
  and writes `1 - ρ = 1 + ϕ`, whereas substituting `ρ = ϕ` in (2.1) yields `1 + ρ = 1 + ϕ` and
  `1 - ρ^2 = ϕ`, proving both displayed identities (`corollary1_lucas`, `corollary1_fib`).
-/

@[expose] public section

namespace Papers.arxiv_2206_02201

open scoped Nat

/-! ### 0. Shared rational, complex, and parity-splitting helpers -/

private lemma factorial_two_mul_div_mul_one_add_pow_rat (k : ℕ) (ρ : ℚ) :
    ((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (1 + ρ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℚ) * (1 + ρ) ^ (2 * k - 2 * j) * (1 - ρ ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by
  have h := factorial_two_mul_div_mul_one_add_pow k (ρ : ℂ)
  exact Rat.cast_injective (α := ℂ) (by push_cast; exact h)

private lemma one_add_pow_eq_sum_choose_mul_choose_rat (k : ℕ) (ρ : ℚ) :
    (1 + ρ) ^ k =
      (1 / (2 : ℚ) ^ k) *
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * ρ) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℚ) *
              ((k + 2 * m - j).choose m : ℚ) := by
  have h := one_add_pow_eq_sum_choose_mul_choose k (ρ : ℂ)
  exact Rat.cast_injective (α := ℂ) (by push_cast; exact h)

private lemma choose_two_mul_sub {k j : ℕ} (hjk : j ≤ k) :
    (2 * k).choose (2 * (k - j)) = (2 * k).choose (2 * j) := by
  rw [show 2 * (k - j) = 2 * k - 2 * j by omega]
  exact Nat.choose_symm (by omega : 2 * j ≤ 2 * k)

private lemma one_add_I_pow_two_mul (m : ℕ) :
    (1 + Complex.I) ^ (2 * m) = (2 : ℂ) ^ m * Complex.I ^ m := by
  have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc
      (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  rw [pow_mul, hsq, mul_pow]

private lemma one_add_I_pow_four_mul (n : ℕ) :
    (1 + Complex.I) ^ (4 * n) = (-4 : ℂ) ^ n := by
  rw [show 4 * n = 2 * (2 * n) by omega, one_add_I_pow_two_mul, pow_mul (2 : ℂ),
    pow_mul Complex.I, Complex.I_sq, ← mul_pow]
  norm_num

private lemma I_pow_two_mul (m : ℕ) : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, Complex.I_sq]

private lemma sum_range_two_mul_add_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 2), f r =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) + ∑ j ∈ Finset.range (m + 1), f (2 * j + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ _ (m + 1),
      show 2 * (m + 1) = 2 * m + 2 by omega]
    abel

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), f r =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ,
      sum_range_two_mul_add_two, Finset.sum_range_succ _ (m + 1),
      show 2 * (m + 1) = 2 * m + 2 by omega]
    abel

/-! ### 1. Remark 1: Rational specializations of `\label{G1}` -/

private lemma remark1_general (k : ℕ) {ρ c : ℚ} (h1ρ : 1 + ρ ≠ 0) (hc : c * (1 - ρ) = 1 + ρ) :
    ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℚ) * c ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) =
      ((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (c / (1 + ρ)) ^ k := by
  have h := factorial_two_mul_div_mul_one_add_pow_rat k ρ
  rw [← Finset.sum_range_reflect] at h
  simp only [Nat.add_sub_cancel] at h
  have hscale := congrArg (fun x : ℚ ↦ x * (c / (1 + ρ) ^ 2) ^ k) h
  rw [Finset.sum_mul] at hscale
  have h1ρ2 : (1 + ρ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) h1ρ
  have hterm :
      (∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * (k - j)) : ℚ) * (1 + ρ) ^ (2 * k - 2 * (k - j)) *
            (1 - ρ ^ 2) ^ (k - j) *
            ((2 * ((k - j : ℕ) : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * ((k - j : ℕ) : ℤ) - 1).doubleFactorial : ℚ) *
            (c / (1 + ρ) ^ 2) ^ k) =
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℚ) * c ^ j *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : (1 - ρ ^ 2) ^ (k - j) = (1 - ρ) ^ (k - j) * (1 + ρ) ^ (k - j) := by
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring, mul_pow]
    have h2 :
        (1 + ρ) ^ (2 * k - 2 * (k - j)) * (1 + ρ) ^ (k - j) * (1 + ρ) ^ (k - j) =
          (1 + ρ) ^ (2 * k) := by
      rw [← pow_add, ← pow_add]
      exact congrArg ((1 + ρ) ^ ·) (by omega)
    have h3 : (1 - ρ) ^ (k - j) * c ^ k = c ^ j * (1 + ρ) ^ (k - j) := by
      have hck : c ^ k = c ^ j * c ^ (k - j) := by
        rw [← pow_add]
        exact congrArg (c ^ ·) (Nat.add_sub_of_le hjk).symm
      rw [hck, ← mul_assoc, mul_comm ((1 - ρ) ^ (k - j)), mul_assoc, ← mul_pow,
        mul_comm (1 - ρ), hc]
    rw [choose_two_mul_sub hjk,
      show 2 * ((k - j : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 2 * (j : ℤ) - 1 by omega,
      show 2 * (k : ℤ) - 2 * ((k - j : ℕ) : ℤ) - 1 = 2 * (j : ℤ) - 1 by omega,
      h1, div_pow, ← pow_mul]
    calc
      ((2 * k).choose (2 * j) : ℚ) * (1 + ρ) ^ (2 * k - 2 * (k - j)) *
          ((1 - ρ) ^ (k - j) * (1 + ρ) ^ (k - j)) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          (c ^ k / (1 + ρ) ^ (2 * k))
        = ((2 * k).choose (2 * j) : ℚ) * ((1 - ρ) ^ (k - j) * c ^ k) *
            ((1 + ρ) ^ (2 * k - 2 * (k - j)) * (1 + ρ) ^ (k - j)) / (1 + ρ) ^ (2 * k) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by ring
      _ = ((2 * k).choose (2 * j) : ℚ) * c ^ j *
            ((1 + ρ) ^ (2 * k - 2 * (k - j)) * (1 + ρ) ^ (k - j) * (1 + ρ) ^ (k - j) /
              (1 + ρ) ^ (2 * k)) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by rw [h3]; ring
      _ = ((2 * k).choose (2 * j) : ℚ) * c ^ j *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by
          rw [h2, div_self h1ρ2, mul_one]
  rw [hterm] at hscale
  rw [← hscale, div_pow, ← pow_mul]
  have h1ρk : (1 + ρ) ^ k ≠ 0 := pow_ne_zero k h1ρ
  have h2k_eq : (1 + ρ) ^ (2 * k) = (1 + ρ) ^ k * (1 + ρ) ^ k := by rw [← pow_add, two_mul]
  rw [h2k_eq]
  field_simp [h1ρk]
  rw [div_pow, mul_div_cancel₀ _ h1ρk]

/-- **Remark 1(i):** specialization of `\label{G1}` at `ρ = 2 / 3` over `ℚ`:
`∑ j ∈ range (k + 1), (2k).choose (2j) * 5^j * (2j - 1)!! * (2k - 2j - 1)!! = (2k)! * 3^k / k!`.
-/
theorem remark1_i (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℚ) * (5 : ℚ) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) =
      ((2 * k).factorial : ℚ) * (3 : ℚ) ^ k / (k.factorial : ℚ) := by
  rw [remark1_general k (ρ := 2 / 3) (c := 5) (by norm_num) (by norm_num),
    show (5 : ℚ) / (1 + 2 / 3) = 3 by norm_num]
  ring

/-- **Remark 1(ii):** specialization of `\label{G1}` at `ρ = 1 / 3` over `ℚ`:
`∑ j ∈ range (k + 1), (2k).choose (2j) * 2^j * (2j - 1)!! * (2k - 2j - 1)!!` equals
`(2k)! * 3^k / (k! * 2^k)`. -/
theorem remark1_ii (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℚ) * (2 : ℚ) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) =
      ((2 * k).factorial : ℚ) * (3 : ℚ) ^ k / ((k.factorial : ℚ) * (2 : ℚ) ^ k) := by
  rw [remark1_general k (ρ := 1 / 3) (c := 2) (by norm_num) (by norm_num),
    show (2 : ℚ) / (1 + 1 / 3) = 3 / 2 by norm_num, div_pow]
  ring

/-- **Remark 1(iii):** specialization of `\label{G1}` at `ρ = 4 / 3` over `ℚ`:
`∑ j ∈ range (k + 1), (2k).choose (2j) * (-7)^j * (2j - 1)!! * (2k - 2j - 1)!!` equals
`(-1)^k * ((2k)! * 3^k / k!)`. -/
theorem remark1_iii (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℚ) * (-7 : ℚ) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) =
      (-1 : ℚ) ^ k * (((2 * k).factorial : ℚ) * (3 : ℚ) ^ k / (k.factorial : ℚ)) := by
  rw [remark1_general k (ρ := 4 / 3) (c := -7) (by norm_num) (by norm_num),
    show (-7 : ℚ) / (1 + 4 / 3) = (-1 : ℚ) * 3 by norm_num, mul_pow]
  ring

/-! ### 2. Remark 2: Lucas and Fibonacci specializations of `\label{G1}` at `√5` -/

private lemma remark2_lucas_and_fib (k : ℕ) :
    (((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.lucas k : ℚ) =
      (2 : ℚ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.lucas (2 * k - 2 * j) : ℚ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ)) ∧
    (((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.fib k : ℚ) =
      (2 : ℚ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.fib (2 * k - 2 * j) : ℚ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ)) := by
  have hC := factorial_two_mul_div_mul_one_add_pow k (Real.sqrt 5 : ℂ)
  have hR : ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + Real.sqrt 5) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℝ) * (1 + Real.sqrt 5) ^ (2 * k - 2 * j) *
          (1 - Real.sqrt 5 ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) := by
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h5sq : 1 - Real.sqrt 5 ^ 2 = -((2 : ℝ) ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hscale := congrArg (fun x : ℝ ↦ x * (2 / (2 : ℝ) ^ k)) hR
  rw [one_add_sqrt_five_pow k, Finset.sum_mul] at hscale
  have hlhs :
      (((2 * k).factorial : ℝ) / (k.factorial : ℝ) *
          ((2 : ℝ) ^ k * (((Nat.lucas k : ℝ) + (Nat.fib k : ℝ) * Real.sqrt 5) / 2))) *
          (2 / (2 : ℝ) ^ k) =
        (((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.lucas k : ℚ) : ℚ) +
          (((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.fib k : ℚ) : ℚ) * Real.sqrt 5 := by
    push_cast
    calc
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) *
          ((2 : ℝ) ^ k * (((Nat.lucas k : ℝ) + (Nat.fib k : ℝ) * Real.sqrt 5) / 2)) *
          (2 / (2 : ℝ) ^ k)
        = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) *
            ((Nat.lucas k : ℝ) + (Nat.fib k : ℝ) * Real.sqrt 5) *
            ((2 : ℝ) ^ k / (2 : ℝ) ^ k) := by ring
      _ = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (Nat.lucas k : ℝ) +
            ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (Nat.fib k : ℝ) * Real.sqrt 5 := by
          rw [div_self h2k_ne]; ring
  have hrhs :
      (∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℝ) * (1 + Real.sqrt 5) ^ (2 * k - 2 * j) *
            (1 - Real.sqrt 5 ^ 2) ^ j *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) * (2 / (2 : ℝ) ^ k)) =
        (((2 : ℚ) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.lucas (2 * k - 2 * j) : ℚ) *
                ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
                ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) : ℚ) : ℝ) +
          (((2 : ℚ) ^ k *
              ∑ j ∈ Finset.range (k + 1),
                ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.fib (2 * k - 2 * j) : ℚ) *
                  ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
                  ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) : ℚ) : ℝ) *
            Real.sqrt 5 := by
    push_cast
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h2pow : (2 : ℝ) ^ (2 * k - 2 * j) * (2 : ℝ) ^ (2 * j) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← pow_add, ← pow_add]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    rw [one_add_sqrt_five_pow (2 * k - 2 * j), h5sq, neg_pow, ← pow_mul]
    calc
      ((2 * k).choose (2 * j) : ℝ) *
          ((2 : ℝ) ^ (2 * k - 2 * j) *
            (((Nat.lucas (2 * k - 2 * j) : ℝ) + (Nat.fib (2 * k - 2 * j) : ℝ) * Real.sqrt 5) / 2)) *
          ((-1 : ℝ) ^ j * (2 : ℝ) ^ (2 * j)) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) * (2 / (2 : ℝ) ^ k)
        = ((2 * k).choose (2 * j) : ℝ) * (-1 : ℝ) ^ j *
            (((2 : ℝ) ^ (2 * k - 2 * j) * (2 : ℝ) ^ (2 * j)) / (2 : ℝ) ^ k) *
            ((Nat.lucas (2 * k - 2 * j) : ℝ) + (Nat.fib (2 * k - 2 * j) : ℝ) * Real.sqrt 5) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) := by ring
      _ = (2 : ℝ) ^ k * (((2 * k).choose (2 * j) : ℝ) * (-1 : ℝ) ^ j *
            (Nat.lucas (2 * k - 2 * j) : ℝ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ)) +
          (2 : ℝ) ^ k * (((2 * k).choose (2 * j) : ℝ) * (-1 : ℝ) ^ j *
            (Nat.fib (2 * k - 2 * j) : ℝ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ)) * Real.sqrt 5 := by
          rw [h2pow, mul_div_cancel_right₀ _ h2k_ne]; ring
  rw [hlhs, hrhs] at hscale
  exact eq_and_eq_of_add_mul_sqrt_five_eq hscale

/-- **Remark 2 (Lucas identity):** specialization of `\label{G1}` at `ρ = √5` over `ℚ`:
`((2k)! / k!) * L_k = 2^k * ∑ j ∈ range (k + 1), (2k).choose (2j) * (-1)^j * L_{2k - 2j} *
(2j - 1)!! * (2k - 2j - 1)!!`. -/
theorem remark2_lucas (k : ℕ) :
    ((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.lucas k : ℚ) =
      (2 : ℚ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.lucas (2 * k - 2 * j) : ℚ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) :=
  (remark2_lucas_and_fib k).1

/-- **Remark 2 (Fibonacci identity):** specialization of `\label{G1}` at `ρ = √5` over `ℚ`:
`((2k)! / k!) * F_k = 2^k * ∑ j ∈ range (k + 1), (2k).choose (2j) * (-1)^j * F_{2k - 2j} *
(2j - 1)!! * (2k - 2j - 1)!!`. -/
theorem remark2_fib (k : ℕ) :
    ((2 * k).factorial : ℚ) / (k.factorial : ℚ) * (Nat.fib k : ℚ) =
      (2 : ℚ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℚ) * (-1 : ℚ) ^ j * (Nat.fib (2 * k - 2 * j) : ℚ) *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) :=
  (remark2_lucas_and_fib k).2

/-! ### 3. Remark 3: `k = 4n` and `k = 4n + 1` imaginary-unit specializations of `\label{G1}` -/

/-- **Remark 3 (`k = 4n` identity):** for every `n : ℕ`,
`(8n)! / (4n)! = ∑ j ∈ range (4n + 1), (8n).choose (2j) * (2j - 1)!! * (8n - 2j - 1)!!`. -/
theorem remark3_four_mul (n : ℕ) :
    ((8 * n).factorial : ℚ) / ((4 * n).factorial : ℚ) =
      ∑ j ∈ Finset.range (4 * n + 1),
        ((8 * n).choose (2 * j) : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((8 * (n : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) := by
  have h := factorial_two_mul_div_mul_one_add_pow_rat (4 * n) 0
  simp only [add_zero, one_pow, mul_one, zero_pow two_ne_zero, sub_zero,
    show 2 * (4 * n) = 8 * n by omega,
    show 2 * ((4 * n : ℕ) : ℤ) = 8 * (n : ℤ) by push_cast; ring] at h
  exact h

private lemma remark3_four_mul_add_one_complex (n : ℕ) :
    (((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n : ℚ) +
        (((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n : ℚ) *
          Complex.I =
      (((2 : ℚ) ^ (4 * n + 1) *
          ∑ m ∈ Finset.range (2 * n + 1),
            (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m + 2) : ℚ) *
              ((4 * (m : ℤ) + 1).doubleFactorial : ℚ) *
              ((8 * (n : ℤ) - 4 * (m : ℤ) - 1).doubleFactorial : ℚ) : ℚ) : ℂ) +
        (((2 : ℚ) ^ (4 * n + 1) *
            ∑ m ∈ Finset.range (2 * n + 1),
              (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m) : ℚ) *
                ((4 * (m : ℤ) - 1).doubleFactorial : ℚ) *
                ((8 * (n : ℤ) - 4 * (m : ℤ) + 1).doubleFactorial : ℚ) : ℚ) : ℂ) *
          Complex.I := by
  have h := factorial_two_mul_div_mul_one_add_pow (4 * n + 1) Complex.I
  have h1I2 : 1 - Complex.I ^ 2 = (2 : ℂ) := by rw [Complex.I_sq]; norm_num
  have hlhs :
      ((2 * (4 * n + 1)).factorial : ℂ) / ((4 * n + 1).factorial : ℂ) *
          (1 + Complex.I) ^ (4 * n + 1) =
        (((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n : ℚ) +
          (((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n : ℚ) *
            Complex.I := by
    rw [show 2 * (4 * n + 1) = 8 * n + 2 by omega, pow_succ, one_add_I_pow_four_mul]
    push_cast; ring
  have hrhs :
      (∑ j ∈ Finset.range (4 * n + 1 + 1),
          ((2 * (4 * n + 1)).choose (2 * j) : ℂ) *
            (1 + Complex.I) ^ (2 * (4 * n + 1) - 2 * j) * (1 - Complex.I ^ 2) ^ j *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℂ) *
            ((2 * ((4 * n + 1 : ℕ) : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℂ)) =
        (((2 : ℚ) ^ (4 * n + 1) *
            ∑ m ∈ Finset.range (2 * n + 1),
              (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m + 2) : ℚ) *
                ((4 * (m : ℤ) + 1).doubleFactorial : ℚ) *
                ((8 * (n : ℤ) - 4 * (m : ℤ) - 1).doubleFactorial : ℚ) : ℚ) : ℂ) +
          (((2 : ℚ) ^ (4 * n + 1) *
              ∑ m ∈ Finset.range (2 * n + 1),
                (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m) : ℚ) *
                  ((4 * (m : ℤ) - 1).doubleFactorial : ℚ) *
                  ((8 * (n : ℤ) - 4 * (m : ℤ) + 1).doubleFactorial : ℚ) : ℚ) : ℂ) *
            Complex.I := by
    rw [show 4 * n + 1 + 1 = 2 * (2 * n) + 2 by omega, sum_range_two_mul_add_two]
    have heven :
        (∑ m ∈ Finset.range (2 * n + 1),
            ((2 * (4 * n + 1)).choose (2 * (2 * m)) : ℂ) *
              (1 + Complex.I) ^ (2 * (4 * n + 1) - 2 * (2 * m)) * (1 - Complex.I ^ 2) ^ (2 * m) *
              ((2 * ((2 * m : ℕ) : ℤ) - 1).doubleFactorial : ℂ) *
              ((2 * ((4 * n + 1 : ℕ) : ℤ) - 2 * ((2 * m : ℕ) : ℤ) - 1).doubleFactorial : ℂ)) =
          (((2 : ℚ) ^ (4 * n + 1) *
              ∑ m ∈ Finset.range (2 * n + 1),
                (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m) : ℚ) *
                  ((4 * (m : ℤ) - 1).doubleFactorial : ℚ) *
                  ((8 * (n : ℤ) - 4 * (m : ℤ) + 1).doubleFactorial : ℚ) : ℚ) : ℂ) *
            Complex.I := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hexp : 8 * n + 2 - 4 * m = 2 * (4 * n - 2 * m + 1) := by omega
      have h2pow : (2 : ℂ) ^ (4 * n - 2 * m + 1) * (2 : ℂ) ^ (2 * m) = (2 : ℂ) ^ (4 * n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hIpow : Complex.I ^ (4 * n - 2 * m + 1) = (-1 : ℂ) ^ m * Complex.I := by
        rw [show 4 * n - 2 * m + 1 = 2 * (2 * n - m) + 1 by omega, pow_succ, I_pow_two_mul]
        have h1 : (-1 : ℂ) ^ (2 * n) = (-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmn]
        rw [Even.neg_one_pow (even_two_mul n)] at h1
        have h2 : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m) = (-1 : ℂ) ^ m * 1 :=
          congrArg ((-1 : ℂ) ^ m * ·) h1.symm
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ m), mul_assoc, ← pow_add, ← two_mul, pow_mul,
          neg_one_sq, one_pow, mul_one, mul_one] at h2
        rw [h2]
      rw [h1I2, show 2 * (4 * n + 1) = 8 * n + 2 by omega, show 2 * (2 * m) = 4 * m by omega,
        show 2 * (2 * (m : ℤ)) - 1 = 4 * (m : ℤ) - 1 by ring,
        show 2 * (4 * (n : ℤ) + 1) - 2 * (2 * (m : ℤ)) - 1 =
          8 * (n : ℤ) - 4 * (m : ℤ) + 1 by ring, hexp, one_add_I_pow_two_mul, hIpow]
      linear_combination (-1 : ℂ) ^ m * ((8 * n + 2).choose (4 * m) : ℂ) *
        ((4 * (m : ℤ) - 1).doubleFactorial : ℂ) *
        ((8 * (n : ℤ) - 4 * (m : ℤ) + 1).doubleFactorial : ℂ) * Complex.I * h2pow
    have hodd :
        (∑ m ∈ Finset.range (2 * n + 1),
            ((2 * (4 * n + 1)).choose (2 * (2 * m + 1)) : ℂ) *
              (1 + Complex.I) ^ (2 * (4 * n + 1) - 2 * (2 * m + 1)) *
              (1 - Complex.I ^ 2) ^ (2 * m + 1) *
              ((2 * ((2 * m + 1 : ℕ) : ℤ) - 1).doubleFactorial : ℂ) *
              ((2 * ((4 * n + 1 : ℕ) : ℤ) - 2 * ((2 * m + 1 : ℕ) : ℤ) - 1).doubleFactorial : ℂ)) =
          (((2 : ℚ) ^ (4 * n + 1) *
              ∑ m ∈ Finset.range (2 * n + 1),
                (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m + 2) : ℚ) *
                  ((4 * (m : ℤ) + 1).doubleFactorial : ℚ) *
                  ((8 * (n : ℤ) - 4 * (m : ℤ) - 1).doubleFactorial : ℚ) : ℚ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hexp : 8 * n + 2 - (4 * m + 2) = 2 * (4 * n - 2 * m) := by omega
      have h2pow : (2 : ℂ) ^ (4 * n - 2 * m) * (2 : ℂ) ^ (2 * m + 1) = (2 : ℂ) ^ (4 * n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hIpow : Complex.I ^ (4 * n - 2 * m) = (-1 : ℂ) ^ m := by
        rw [show 4 * n - 2 * m = 2 * (2 * n - m) by omega, I_pow_two_mul]
        have h1 : (-1 : ℂ) ^ (2 * n) = (-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmn]
        rw [Even.neg_one_pow (even_two_mul n)] at h1
        have h2 : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m) = (-1 : ℂ) ^ m * 1 :=
          congrArg ((-1 : ℂ) ^ m * ·) h1.symm
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ m), mul_assoc, ← pow_add, ← two_mul, pow_mul,
          neg_one_sq, one_pow, mul_one, mul_one] at h2
        exact h2
      rw [h1I2, show 2 * (4 * n + 1) = 8 * n + 2 by omega,
        show 2 * (2 * m + 1) = 4 * m + 2 by omega,
        show 2 * (2 * (m : ℤ) + 1) - 1 = 4 * (m : ℤ) + 1 by ring,
        show 2 * (4 * (n : ℤ) + 1) - 2 * (2 * (m : ℤ) + 1) - 1 =
          8 * (n : ℤ) - 4 * (m : ℤ) - 1 by ring, hexp, one_add_I_pow_two_mul, hIpow]
      linear_combination (-1 : ℂ) ^ m * ((8 * n + 2).choose (4 * m + 2) : ℂ) *
        ((4 * (m : ℤ) + 1).doubleFactorial : ℂ) *
        ((8 * (n : ℤ) - 4 * (m : ℤ) - 1).doubleFactorial : ℂ) * h2pow
    rw [heven, hodd, add_comm]
  rw [hlhs, hrhs] at h
  exact h

/-- **Remark 3 (`k = 4n + 1`, real part):** equating real parts in `\label{G1}` at `ρ = i` and
`k = 4n + 1` gives `((8n + 2)! / (4n + 1)!) * (-4)^n` equal to `2^(4n + 1) * ∑ m ∈ range (2n + 1),
(-1)^m * (8n + 2).choose (4m + 2) * (4m + 1)!! * (8n - 4m - 1)!!`. -/
theorem remark3_four_mul_add_one_re (n : ℕ) :
    ((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n =
      (2 : ℚ) ^ (4 * n + 1) *
        ∑ m ∈ Finset.range (2 * n + 1),
          (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m + 2) : ℚ) *
            ((4 * (m : ℤ) + 1).doubleFactorial : ℚ) *
            ((8 * (n : ℤ) - 4 * (m : ℤ) - 1).doubleFactorial : ℚ) := by
  have h := congrArg Complex.re (remark3_four_mul_add_one_complex n)
  simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ratCast_im, mul_zero, mul_one, sub_zero, add_zero] at h
  exact Rat.cast_injective (α := ℝ) h

/-- **Remark 3 (`k = 4n + 1`, imaginary part):** equating imaginary parts in `\label{G1}` at
`ρ = i` and `k = 4n + 1` gives `((8n + 2)! / (4n + 1)!) * (-4)^n` equal to
`2^(4n + 1) * ∑ m ∈ range (2n + 1), (-1)^m * (8n + 2).choose (4m) * (4m - 1)!! * (8n - 4m + 1)!!`.
-/
theorem remark3_four_mul_add_one_im (n : ℕ) :
    ((8 * n + 2).factorial : ℚ) / ((4 * n + 1).factorial : ℚ) * (-4 : ℚ) ^ n =
      (2 : ℚ) ^ (4 * n + 1) *
        ∑ m ∈ Finset.range (2 * n + 1),
          (-1 : ℚ) ^ m * ((8 * n + 2).choose (4 * m) : ℚ) *
            ((4 * (m : ℤ) - 1).doubleFactorial : ℚ) *
            ((8 * (n : ℤ) - 4 * (m : ℤ) + 1).doubleFactorial : ℚ) := by
  have h := congrArg Complex.im (remark3_four_mul_add_one_complex n)
  simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ratCast_re, mul_one, mul_zero, add_zero, zero_add] at h
  exact Rat.cast_injective (α := ℝ) h

/-! ### 4. Remark 4: Alternating binomial identity from `\label{G2}` at `ρ = -1/2` -/

/-- **Remark 4:** evaluating `\label{G2}` at `ρ = -1 / 2` over `ℚ` yields
`1 = ∑ j ∈ range (2k + 1), (-1)^j * ∑ m ∈ range (j / 2 + 1), k.choose (j - 2m) *
(k + 2m - j).choose m`. -/
theorem remark4 (k : ℕ) :
    (1 : ℚ) =
      ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℚ) ^ j *
          ∑ m ∈ Finset.range (j / 2 + 1),
            (k.choose (j - 2 * m) : ℚ) * ((k + 2 * m - j).choose m : ℚ) := by
  have h := one_add_pow_eq_sum_choose_mul_choose_rat k (-1 / 2)
  have h2ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hscale := congrArg (fun x : ℚ ↦ (2 : ℚ) ^ k * x) h
  rw [show 1 + (-1 / 2 : ℚ) = (2 : ℚ)⁻¹ by norm_num, inv_pow, mul_inv_cancel₀ h2ne, ← mul_assoc,
    one_div, mul_inv_cancel₀ h2ne, one_mul] at hscale
  refine hscale.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h2m : 2 * m ≤ j := by
    have hlt := Finset.mem_range.mp hm
    omega
  have hpow : (2 * (-1 / 2 : ℚ)) ^ (j - 2 * m) = (-1 : ℚ) ^ j := by
    rw [show 2 * (-1 / 2 : ℚ) = -1 by norm_num]
    have hj : (-1 : ℚ) ^ j = (-1 : ℚ) ^ (j - 2 * m) * (-1 : ℚ) ^ (2 * m) := by
      rw [← pow_add, Nat.sub_add_cancel h2m]
    rw [hj, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hpow]
  ring

/-- **Witness for Remark 4:** at `k = 1`, evaluating the right-hand side of `\label{G2}` at
literal `ρ = 1 / 2` yields `3 / 2 ≠ 1` (confirming that the alternating identity in `remark4`
arises from `ρ = -1 / 2`). -/
theorem remark4_literal_half_ne_one :
    (1 / (2 : ℚ) ^ (1 : ℕ)) *
        ∑ j ∈ Finset.range (2 * 1 + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * (1 / 2 : ℚ)) ^ (j - 2 * m) * ((1 : ℕ).choose (j - 2 * m) : ℚ) *
              ((1 + 2 * m - j).choose m : ℚ) = 3 / 2 ∧
      (1 / (2 : ℚ) ^ (1 : ℕ)) *
        ∑ j ∈ Finset.range (2 * 1 + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * (1 / 2 : ℚ)) ^ (j - 2 * m) * ((1 : ℕ).choose (j - 2 * m) : ℚ) *
              ((1 + 2 * m - j).choose m : ℚ) ≠ 1 := by
  have h := (one_add_pow_eq_sum_choose_mul_choose_rat 1 (1 / 2)).symm
  rw [show (1 + (1 / 2 : ℚ)) ^ (1 : ℕ) = 3 / 2 by norm_num] at h
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### 5. Remark 5: Imaginary-unit specializations of `\label{G2}` at `k = 4n` -/

private lemma remark5_complex (n : ℕ) :
    (((-4 : ℚ) ^ n : ℚ) : ℂ) =
      (((1 / (16 : ℚ) ^ n) *
          ∑ j ∈ Finset.range (4 * n + 1),
            (-1 : ℚ) ^ j *
              ∑ m ∈ Finset.range (j + 1),
                (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
                  ((4 * n).choose (2 * j - 2 * m) : ℚ) *
                  ((4 * n + 2 * m - 2 * j).choose m : ℚ) : ℚ) : ℂ) +
        (((2 / (16 : ℚ) ^ n) *
            ∑ j ∈ Finset.range (4 * n + 1),
              (-1 : ℚ) ^ j *
                ∑ m ∈ Finset.range (j + 1),
                  (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
                    ((4 * n).choose (2 * j - 2 * m + 1) : ℚ) *
                    ((4 * n + 2 * m - 2 * j - 1).choose m : ℚ) : ℚ) : ℂ) *
          Complex.I := by
  have h := one_add_pow_eq_sum_choose_mul_choose (4 * n) Complex.I
  have hlhs : (1 + Complex.I) ^ (4 * n) = (((-4 : ℚ) ^ n : ℚ) : ℂ) := by
    rw [one_add_I_pow_four_mul]; push_cast; rfl
  have h16 : (1 / (2 : ℂ) ^ (4 * n)) = (((1 / (16 : ℚ) ^ n : ℚ) : ℂ)) := by
    rw [show 4 * n = 4 * n from rfl, pow_mul]
    norm_num
  have htwo_I_pow (r : ℕ) : (2 * Complex.I) ^ (2 * r) = (-4 : ℂ) ^ r := by
    rw [pow_mul, mul_pow, Complex.I_sq]
    norm_num
  have hsplit_sum :
      (∑ r ∈ Finset.range (2 * (4 * n) + 1),
          ∑ m ∈ Finset.range (r / 2 + 1),
            (2 * Complex.I) ^ (r - 2 * m) * ((4 * n).choose (r - 2 * m) : ℂ) *
              ((4 * n + 2 * m - r).choose m : ℂ)) =
        (∑ j ∈ Finset.range (4 * n + 1),
            ∑ m ∈ Finset.range (j + 1),
              (-4 : ℂ) ^ (j - m) * ((4 * n).choose (2 * j - 2 * m) : ℂ) *
                ((4 * n + 2 * m - 2 * j).choose m : ℂ)) +
          (∑ j ∈ Finset.range (4 * n + 1),
              ∑ m ∈ Finset.range (j + 1),
                (-4 : ℂ) ^ (j - m) * ((4 * n).choose (2 * j - 2 * m + 1) : ℂ) *
                  ((4 * n + 2 * m - 2 * j - 1).choose m : ℂ)) * (2 * Complex.I) := by
    rw [sum_range_two_mul_add_one]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * j / 2 = j by omega]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show 2 * j - 2 * m = 2 * (j - m) by omega, htwo_I_pow,
        show 2 * (j - m) = 2 * j - 2 * m by omega]
    · have htop_zero :
          (∑ m ∈ Finset.range (4 * n + 1),
              (-4 : ℂ) ^ (4 * n - m) * ((4 * n).choose (2 * (4 * n) - 2 * m + 1) : ℂ) *
                ((4 * n + 2 * m - 2 * (4 * n) - 1).choose m : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_le : m ≤ 4 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        by_cases hbig : 4 * n < 2 * (4 * n) - 2 * m + 1
        · rw [Nat.choose_eq_zero_of_lt hbig, Nat.cast_zero, mul_zero, zero_mul]
        · have hlt : 4 * n + 2 * m - 2 * (4 * n) - 1 < m := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [Finset.sum_range_succ _ (4 * n), htop_zero, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 * j + 1) / 2 = j by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [show 2 * j + 1 - 2 * m = 2 * (j - m) + 1 by omega, pow_succ, htwo_I_pow,
        show 2 * (j - m) + 1 = 2 * j - 2 * m + 1 by omega,
        show 4 * n + 2 * m - (2 * j + 1) = 4 * n + 2 * m - 2 * j - 1 by omega]
      ring
  have hneg4 {j m : ℕ} (hmj : m ≤ j) :
      (-4 : ℂ) ^ (j - m) = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ m * (4 : ℂ) ^ (j - m)) := by
    rw [show (-4 : ℂ) = (-1 : ℂ) * 4 by ring, mul_pow]
    have hpow : (-1 : ℂ) ^ (j - m) = (-1 : ℂ) ^ j * (-1 : ℂ) ^ m := by
      have hj : (-1 : ℂ) ^ j = (-1 : ℂ) ^ (j - m) * (-1 : ℂ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmj]
      rw [hj, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow]; ring
  rw [hlhs, h16, hsplit_sum, mul_add] at h
  rw [h]
  push_cast
  congr 1
  · conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [hneg4 hmj]; ring
  · conv_lhs => rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [hneg4 hmj]; ring

/-- **Remark 5 (real part):** equating real parts in `\label{G2}` at `ρ = i` and `k = 4n` over `ℚ`
gives `4^n = ((-1)^n / 16^n) * ∑ j ∈ range (4n + 1), (-1)^j * ∑ m ∈ range (j + 1), (-1)^m *
4^(j - m) * (4n).choose (2j - 2m) * (4n + 2m - 2j).choose m`. -/
theorem remark5_re (n : ℕ) :
    (4 : ℚ) ^ n =
      ((-1 : ℚ) ^ n / (16 : ℚ) ^ n) *
        ∑ j ∈ Finset.range (4 * n + 1),
          (-1 : ℚ) ^ j *
            ∑ m ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
                ((4 * n).choose (2 * j - 2 * m) : ℚ) *
                ((4 * n + 2 * m - 2 * j).choose m : ℚ) := by
  have h := congrArg Complex.re (remark5_complex n)
  simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ratCast_im, mul_zero, mul_one, sub_zero, add_zero] at h
  have hq : (-4 : ℚ) ^ n =
      (1 / (16 : ℚ) ^ n) *
        ∑ j ∈ Finset.range (4 * n + 1),
          (-1 : ℚ) ^ j *
            ∑ m ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
                ((4 * n).choose (2 * j - 2 * m) : ℚ) *
                ((4 * n + 2 * m - 2 * j).choose m : ℚ) :=
    Rat.cast_injective (α := ℝ) h
  have hscale := congrArg (fun x : ℚ ↦ (-1 : ℚ) ^ n * x) hq
  have hlhs : (-1 : ℚ) ^ n * (-4 : ℚ) ^ n = (4 : ℚ) ^ n := by
    rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by ring, mul_pow, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hlhs] at hscale
  rw [hscale]
  ring

/-- **Remark 5 (imaginary part):** equating imaginary parts in `\label{G2}` at `ρ = i` and `k = 4n`
over `ℚ` gives `0 = ∑ j ∈ range (4n + 1), (-1)^j * ∑ m ∈ range (j + 1), (-1)^m * 4^(j - m) *
(4n).choose (2j - 2m + 1) * (4n + 2m - 2j - 1).choose m`. -/
theorem remark5_im (n : ℕ) :
    (0 : ℚ) =
      ∑ j ∈ Finset.range (4 * n + 1),
        (-1 : ℚ) ^ j *
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
              ((4 * n).choose (2 * j - 2 * m + 1) : ℚ) *
              ((4 * n + 2 * m - 2 * j - 1).choose m : ℚ) := by
  have h := congrArg Complex.im (remark5_complex n)
  simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ratCast_re, mul_one, mul_zero, add_zero, zero_add] at h
  have hq : (0 : ℚ) =
      (2 / (16 : ℚ) ^ n) *
        ∑ j ∈ Finset.range (4 * n + 1),
          (-1 : ℚ) ^ j *
            ∑ m ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ m * (4 : ℚ) ^ (j - m) *
                ((4 * n).choose (2 * j - 2 * m + 1) : ℚ) *
                ((4 * n + 2 * m - 2 * j - 1).choose m : ℚ) :=
    Rat.cast_injective (α := ℝ) (by simpa using h)
  have hne : (2 / (16 : ℚ) ^ n) ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero n (by norm_num))
  exact ((mul_eq_zero.mp hq.symm).resolve_left hne).symm

/-! ### 6. Corollary 1: Golden-ratio Fibonacci–Lucas convolution identities -/

private lemma corollary1_lucas_and_fib (k : ℕ) :
    (2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.lucas k : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
            5 * (Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ))) ∧
    (2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.fib k : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
            (Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ))) := by
  set phi : ℝ := (Real.sqrt 5 - 1) / 2
  have h1φ : 1 + phi = (1 + Real.sqrt 5) / 2 := by dsimp only [phi]; ring
  have h1φ2 : 1 - phi ^ 2 = phi := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      1 - phi ^ 2 = (3 + 2 * Real.sqrt 5 - Real.sqrt 5 ^ 2) / 4 := by dsimp only [phi]; ring
      _ = phi := by rw [hsq]; dsimp only [phi]; ring
  have hC := factorial_two_mul_div_mul_one_add_pow k (phi : ℂ)
  have hR : ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + phi) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℝ) * (1 + phi) ^ (2 * k - 2 * j) * (1 - phi ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) :=
    Complex.ofReal_injective (by push_cast; exact hC)
  have hscale := congrArg (fun z : ℝ ↦ 4 * z) hR
  rw [h1φ, h1φ2, one_add_sqrt_five_div_two_pow k, Finset.mul_sum] at hscale
  have h5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlhs :
      4 * (((2 * k).factorial : ℝ) / (k.factorial : ℝ) *
          (((Nat.lucas k : ℝ) + (Nat.fib k : ℝ) * Real.sqrt 5) / 2)) =
        ((2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.lucas k : ℚ) : ℚ) : ℝ) +
          ((2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.fib k : ℚ) : ℚ) : ℝ) *
            Real.sqrt 5 := by push_cast; ring
  have hrhs :
      (∑ j ∈ Finset.range (k + 1),
          4 * (((2 * k).choose (2 * j) : ℝ) * ((1 + Real.sqrt 5) / 2) ^ (2 * k - 2 * j) *
            phi ^ j *
            ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
            ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ))) =
        ((∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
              ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
              ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
              ((Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
                5 * (Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ)) : ℚ) : ℝ) +
          ((∑ j ∈ Finset.range (k + 1),
              (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
                ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
                ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
                ((Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
                  (Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ)) : ℚ) : ℝ) *
            Real.sqrt 5 := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_add_sqrt_five_div_two_pow (2 * k - 2 * j),
      show phi ^ j = ((Real.sqrt 5 - 1) / 2) ^ j from rfl, sqrt_five_sub_one_div_two_pow j]
    set L1 : ℝ := (Nat.lucas (2 * k - 2 * j) : ℝ)
    set F1 : ℝ := (Nat.fib (2 * k - 2 * j) : ℝ)
    set L2 : ℝ := (Nat.lucas j : ℝ)
    set F2 : ℝ := (Nat.fib j : ℝ)
    have hprod :
        4 * (((L1 + F1 * Real.sqrt 5) / 2) * ((-1 : ℝ) ^ j * ((L2 - F2 * Real.sqrt 5) / 2))) =
          (-1 : ℝ) ^ j * ((L1 * L2 - 5 * F1 * F2) + (F1 * L2 - L1 * F2) * Real.sqrt 5) := by
      calc
        4 * (((L1 + F1 * Real.sqrt 5) / 2) * ((-1 : ℝ) ^ j * ((L2 - F2 * Real.sqrt 5) / 2)))
          = (-1 : ℝ) ^ j * (L1 * L2 - F1 * F2 * (Real.sqrt 5 * Real.sqrt 5) +
              (F1 * L2 - L1 * F2) * Real.sqrt 5) := by ring
        _ = (-1 : ℝ) ^ j * ((L1 * L2 - 5 * F1 * F2) + (F1 * L2 - L1 * F2) * Real.sqrt 5) := by
              rw [h5sq]; ring
    linear_combination ((2 * k).choose (2 * j) : ℝ) *
      ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
      ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) * hprod
  rw [hlhs, hrhs] at hscale
  exact eq_and_eq_of_add_mul_sqrt_five_eq hscale

/-- **Corollary 1 (Lucas identity):** for every `k : ℕ`,
`2 * ((2k)! / k!) * L_k = ∑ j ∈ range (k + 1), (-1)^j * (2k).choose (2j) * (2j - 1)!! *
(2k - 2j - 1)!! * (L_{2k - 2j} * L_j - 5 * F_{2k - 2j} * F_j)`. -/
theorem corollary1_lucas (k : ℕ) :
    2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.lucas k : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
            5 * (Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ)) :=
  (corollary1_lucas_and_fib k).1

/-- **Corollary 1 (Fibonacci identity):** for every `k : ℕ`,
`2 * ((2k)! / k!) * F_k = ∑ j ∈ range (k + 1), (-1)^j * (2k).choose (2j) * (2j - 1)!! *
(2k - 2j - 1)!! * (F_{2k - 2j} * L_j - L_{2k - 2j} * F_j)`. -/
theorem corollary1_fib (k : ℕ) :
    2 * (((2 * k).factorial : ℚ) / (k.factorial : ℚ)) * (Nat.fib k : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * ((2 * k).choose (2 * j) : ℚ) *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℚ) *
          ((Nat.fib (2 * k - 2 * j) : ℚ) * (Nat.lucas j : ℚ) -
            (Nat.lucas (2 * k - 2 * j) : ℚ) * (Nat.fib j : ℚ)) :=
  (corollary1_lucas_and_fib k).2

end Papers.arxiv_2206_02201

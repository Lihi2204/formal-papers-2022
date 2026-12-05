module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_09278.PolynomialTransfer

import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality

/-!
# Bivariate Poly-Bernoulli Product and Shift Identities

This module formalizes the second part of Section 3 of Claudio Pita-Ruiz, *On bi-variate
poly-Bernoulli polynomials* (`arXiv:2211.09278v1`), applying two-variable umbral transfer to
bivariate poly-Bernoulli expansions to establish Stirling-number product chains, triple-product
identities for poly-Bernoulli and classical Bernoulli polynomials, odd-degree vanishing for
alternating Bernoulli-number sums, factorial-Stirling chains, the integer-shift difference formula
for $B_{p_1, p_2}^{(1)}$, and the six-way shifted product identity over arbitrary commutative
$\mathbb{Q}$-algebras $R$.

## Main declarations

- `Papers.arxiv_2211_09278.sum_choose_pow_stirlingSecond_chain`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_stirlingSecond_chain`,
  `Papers.arxiv_2211_09278.sum_choose_pow_stirlingSecond_factorial_chain`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_stirlingSecond_factorial_chain`:
  Stirling-number and factorial product chains via bivariate umbral transfer.
- `Papers.arxiv_2211_09278.sum_choose_pow_mul_polyBernoulliUni_eq`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_triple_eq`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliNum_mul_uni_eq`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliNum_mul_uni_param_chain`,
  `Papers.arxiv_2211_09278.sum_choose_bernoulli_triple_chain`,
  `Papers.arxiv_2211_09278.sum_choose_neg_one_pow_mul_bernoulli_eq_zero`: triple-product
  identities and odd-degree vanishing for Bernoulli numbers.
- `Papers.arxiv_2211_09278.polyBernoulliBivar_add_natCast_sub_one_left`,
  `Papers.arxiv_2211_09278.sum_choose_sub_pow_mul_polyBernoulliNum_eq`,
  `Papers.arxiv_2211_09278.sum_choose_sub_pow_mul_bernoulli_chain`,
  `Papers.arxiv_2211_09278.sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain`,
  `Papers.arxiv_2211_09278.sum_choose_sub_polyBernoulliUni_mul_bernoulli_six_chain`:
  integer-shift difference formula for $B_{p_1, p_2}^{(1)}$ and six-way shifted product chain.

## Source correspondence

Source: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v1`, Sec. 3,
lines 472--613):
- `\eqref{3.81}`--`\eqref{3.82}`: `sum_choose_pow_stirlingSecond_chain`,
  `sum_choose_polyBernoulliUni_stirlingSecond_chain`.
- `\eqref{2.1601}`--`\eqref{2.165}`: `sum_choose_pow_mul_polyBernoulliUni_eq`,
  `sum_choose_polyBernoulliUni_triple_eq`, `sum_choose_polyBernoulliNum_mul_uni_eq`,
  `sum_choose_polyBernoulliNum_mul_uni_param_chain`, `sum_choose_bernoulli_triple_chain`,
  `sum_choose_neg_one_pow_mul_bernoulli_eq_zero`.
- `\eqref{1.13}`--`\eqref{1.14}`: `sum_choose_pow_stirlingSecond_factorial_chain`,
  `sum_choose_polyBernoulliUni_stirlingSecond_factorial_chain`.
- `\eqref{2.3}`--`\eqref{2.4}`, `\eqref{2.401}`--`\eqref{2.403}`, `\eqref{1.11}`:
  `polyBernoulliBivar_add_natCast_sub_one_left`, `sum_choose_sub_pow_mul_polyBernoulliNum_eq`,
  `sum_choose_sub_pow_mul_bernoulli_chain`, `sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain`,
  `sum_choose_sub_polyBernoulliUni_mul_bernoulli_six_chain`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

/-! ### Stirling Chains, Triple Product Identities, and Factorial Identities -/

section StirlingAndProductChains

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma sum_bivar_trunc_stirling (p₁ p₂ : ℕ) (u₁ u₂ : R) (G : ℕ → ℕ → ℕ → R)
    (hG : ∀ j₁ j₂ l, j₁ ≤ p₁ → j₂ ≤ p₂ → j₁ + j₂ < l → G j₁ j₂ l = 0) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * u₁ ^ (p₁ - j₁) * u₂ ^ (p₂ - j₂) * G j₁ j₂ l) =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            u₁ ^ (p₁ - j₁) * u₂ ^ (p₂ - j₂) * G j₁ j₂ l := by
  symm; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hj₁p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  have hj₂p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
  rw [hG j₁ j₂ l hj₁p hj₂p (by simp only [Finset.mem_range, not_lt] at hlj; omega), mul_zero]

omit [Algebra ℚ R] in
private lemma sum_bivar_pull_stirling (p₁ p₂ : ℕ) (g : ℕ → ℕ → ℕ → R) (u₁ u₂ : ℕ → R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ((p₁.choose j₁ : R) * (p₂.choose j₂ : R) * ∑ l ∈ Finset.range (j₁ + j₂ + 1), g j₁ j₂ l) *
          u₁ j₁ * u₂ j₂ =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * u₁ j₁ * u₂ j₂ * g j₁ j₂ l :=
  Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Three-way Stirling-number expansion chain for bivariate polynomial shifts at integers
$m \ge 0$ and $n > 0$. -/
theorem sum_choose_pow_stirlingSecond_chain
    (k₀ : ℤ) (p₁ p₂ m : ℕ) {n : ℕ} (hn : 0 < n) (x₁ x₂ : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                (-1 : R) ^ l * ((l + i).factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                (-1 : R) ^ l * ((l + i).factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (n : R)) ^ (p₁ - j₁) * (x₂ - (n : R)) ^ (p₂ - j₂) *
            ∑ i ∈ Finset.range n,
              (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
                (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) *
                (-1 : R) ^ l * (l.factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) := by
  have h1 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
              (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) =
        polyBernoulliBivar k₀ p₁ p₂ x₁ x₂ := by
    have hs := sum_bivar_trunc_stirling p₁ p₂ x₁ x₂
      (fun j₁ j₂ l ↦ (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
        algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)))
      fun j₁ j₂ l _ _ hlt ↦ by rw [Nat.stirlingSecond_eq_zero_of_lt hlt]; ring
    rw [polyBernoulliBivar_eq_sum_stirlingSecond_zero]
    simp_rw [mul_assoc] at hs ⊢
    exact hs
  have h2 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
              (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
              ∑ i ∈ Finset.range (m + 1),
                (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                  (-1 : R) ^ l * ((l + i).factorial : R) *
                  algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) =
        polyBernoulliBivar k₀ p₁ p₂ x₁ x₂ := by
    have hs := sum_bivar_trunc_stirling p₁ p₂ (x₁ - (m : R)) (x₂ - (m : R))
      (fun j₁ j₂ l ↦ ∑ i ∈ Finset.range (m + 1),
        (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) * (-1 : R) ^ l *
          ((l + i).factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)))
      fun j₁ j₂ l _ _ hlt ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : j₁ + j₂ < l + i)]; ring
    rw [hs, ← polyBernoulliBivar_eq_sum_stirlingSecond k₀ p₁ p₂ m x₁ x₂]
  have h3 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
              (x₁ - (n : R)) ^ (p₁ - j₁) * (x₂ - (n : R)) ^ (p₂ - j₂) *
              ∑ i ∈ Finset.range n,
                (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
                  (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) *
                  (-1 : R) ^ l * (l.factorial : R) *
                  algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) =
        polyBernoulliBivar k₀ p₁ p₂ x₁ x₂ := by
    have hs := sum_bivar_trunc_stirling p₁ p₂ (x₁ - (n : R)) (x₂ - (n : R))
      (fun j₁ j₂ l ↦ ∑ i ∈ Finset.range n,
        (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
          (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)))
      fun j₁ j₂ l _ _ hlt ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : j₁ + j₂ + n - i < l + n)]; ring
    rw [hs, ← polyBernoulliBivar_eq_sum_stirlingFirst_stirlingSecond k₀ p₁ p₂ hn x₁ x₂]
  exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩

/-- Three-way Stirling-number product chain for poly-Bernoulli polynomials evaluated at
$m + n$, $n$, and $m$, obtained via bivariate umbral transfer. -/
theorem sum_choose_polyBernoulliUni_stirlingSecond_chain
    (k₀ k₁ k₂ : ℤ) (p₁ p₂ m : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) ((m : R) + (n : R)) *
            polyBernoulliUni k₂ (p₂ - j₂) ((m : R) + (n : R)) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) (n : R) *
            polyBernoulliUni k₂ (p₂ - j₂) (n : R) *
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                (-1 : R) ^ l * ((l + i).factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) (n : R) *
            polyBernoulliUni k₂ (p₂ - j₂) (n : R) *
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                (-1 : R) ^ l * ((l + i).factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) (m : R) *
            polyBernoulliUni k₂ (p₂ - j₂) (m : R) *
            ∑ i ∈ Finset.range n,
              (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
                (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) *
                (-1 : R) ^ l * (l.factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))) := by
  let a : ℕ → ℕ → R := fun j₁ j₂ ↦ (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
    ∑ l ∈ Finset.range (j₁ + j₂ + 1), (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l *
      (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))
  let b : ℕ → ℕ → R := fun j₁ j₂ ↦ (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
    ∑ l ∈ Finset.range (j₁ + j₂ + 1), ∑ i ∈ Finset.range (m + 1),
      (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) * (-1 : R) ^ l *
        ((l + i).factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))
  let c : ℕ → ℕ → R := fun j₁ j₂ ↦ (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
    ∑ l ∈ Finset.range (j₁ + j₂ + 1), ∑ i ∈ Finset.range n,
      (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
        (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) * (-1 : R) ^ l * (l.factorial : R) *
        algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k₀))
  have ht12 := bivarPolyBernoulli_transfer_sub_range p₁ p₂ a b 0 0 (-(m : R)) (-(m : R))
    (fun x₁ x₂ ↦ by
      simp only [a, b, add_zero, ← sub_eq_add_neg, sum_bivar_pull_stirling]
      simpa only [mul_assoc] using (sum_choose_pow_stirlingSecond_chain k₀ p₁ p₂ m hn x₁ x₂).1)
    k₁ k₂ ((m : R) + (n : R)) ((m : R) + (n : R))
  have ht23 := bivarPolyBernoulli_transfer_sub_range p₁ p₂ b c (-(m : R)) (-(m : R))
    (-(n : R)) (-(n : R)) (fun x₁ x₂ ↦ by
      simp only [b, c, ← sub_eq_add_neg, sum_bivar_pull_stirling]
      exact (sum_choose_pow_stirlingSecond_chain k₀ p₁ p₂ m hn x₁ x₂).2)
    k₁ k₂ ((m : R) + (n : R)) ((m : R) + (n : R))
  simp only [add_zero, show (m : R) + (n : R) + -(m : R) = (n : R) by ring,
    show (m : R) + (n : R) + -(n : R) = (m : R) by ring, a, b, c,
    sum_bivar_pull_stirling] at ht12 ht23
  simpa only [mul_assoc] using And.intro ht12 ht23

/-- Polynomial identity equating two shifted binomial expansions of
$B_{p_1, p_2}^{(k_0)}(x_1, x_2)$ in terms of univariate poly-Bernoulli polynomials. -/
theorem sum_choose_pow_mul_polyBernoulliUni_eq (k₀ : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ y z : R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - y) ^ (p₁ - j₁) * (x₂ - y) ^ (p₂ - j₂) * polyBernoulliUni k₀ (j₁ + j₂) y =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ - j₂) * polyBernoulliUni k₀ (j₁ + j₂) z := by
  rw [← polyBernoulliBivar_eq_sum_uni, ← polyBernoulliBivar_eq_sum_uni]

/-- Triple-product shift identity for univariate poly-Bernoulli polynomials of orders
$k_1, k_2, k_0$, obtained by two-variable umbral transfer from
`sum_choose_pow_mul_polyBernoulliUni_eq`. -/
theorem sum_choose_polyBernoulliUni_triple_eq (k₀ k₁ k₂ : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ y z : R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ - y) * polyBernoulliUni k₂ (p₂ - j₂) (x₂ - y) *
          polyBernoulliUni k₀ (j₁ + j₂) y =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ - z) * polyBernoulliUni k₂ (p₂ - j₂) (x₂ - z) *
          polyBernoulliUni k₀ (j₁ + j₂) z := by
  let a : ℕ → ℕ → R := fun j₁ j₂ ↦
    (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * polyBernoulliUni k₀ (j₁ + j₂) y
  let b : ℕ → ℕ → R := fun j₁ j₂ ↦
    (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * polyBernoulliUni k₀ (j₁ + j₂) z
  have htr := bivarPolyBernoulli_transfer_sub_range p₁ p₂ a b (-y) (-y) (-z) (-z) (fun u₁ u₂ ↦ by
    have h := sum_choose_pow_mul_polyBernoulliUni_eq k₀ p₁ p₂ u₁ u₂ y z
    simp only [a, b, ← sub_eq_add_neg]
    convert h using 2 with j₁ _ <;> refine Finset.sum_congr rfl fun j₂ _ ↦ by ring) k₁ k₂ x₁ x₂
  simp only [a, b, ← sub_eq_add_neg] at htr
  convert htr using 2 with j₁ _ <;> refine Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Specialization of `sum_choose_polyBernoulliUni_triple_eq` at $x_1 = x_2 = y = x$. -/
theorem sum_choose_polyBernoulliNum_mul_uni_eq (k₀ k₁ k₂ : ℤ) (p₁ p₂ : ℕ) (x z : R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          algebraMap ℚ R (polyBernoulliNum k₁ (p₁ - j₁)) *
          algebraMap ℚ R (polyBernoulliNum k₂ (p₂ - j₂)) * polyBernoulliUni k₀ (j₁ + j₂) x =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x - z) * polyBernoulliUni k₂ (p₂ - j₂) (x - z) *
          polyBernoulliUni k₀ (j₁ + j₂) z := by
  simpa only [sub_self, polyBernoulliUni_zero] using
    sum_choose_polyBernoulliUni_triple_eq k₀ k₁ k₂ p₁ p₂ x x x z

/-- Four-way parametric triple-product chain for univariate poly-Bernoulli polynomials with
arbitrary parameter $q \in R$. -/
theorem sum_choose_polyBernoulliNum_mul_uni_param_chain (k₀ k₁ k₂ : ℤ) (p₁ p₂ : ℕ) (x q : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          algebraMap ℚ R (polyBernoulliNum k₁ (p₁ - j₁)) *
          algebraMap ℚ R (polyBernoulliNum k₂ (p₂ - j₂)) * polyBernoulliUni k₀ (j₁ + j₂) x =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) x * polyBernoulliUni k₂ (p₂ - j₂) x *
          algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) x * polyBernoulliUni k₂ (p₂ - j₂) x *
          algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (q * x - 1) *
          polyBernoulliUni k₂ (p₂ - j₂) (q * x - 1) *
          polyBernoulliUni k₀ (j₁ + j₂) (1 - (q - 1) * x)) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (q * x - 1) *
          polyBernoulliUni k₂ (p₂ - j₂) (q * x - 1) *
          polyBernoulliUni k₀ (j₁ + j₂) (1 - (q - 1) * x) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (1 - (q - 1) * x) *
          polyBernoulliUni k₂ (p₂ - j₂) (1 - (q - 1) * x) *
          polyBernoulliUni k₀ (j₁ + j₂) (q * x - 1)) := by
  have hz0 := sum_choose_polyBernoulliNum_mul_uni_eq k₀ k₁ k₂ p₁ p₂ x 0
  simp only [sub_zero, polyBernoulliUni_zero] at hz0
  have hz1 := sum_choose_polyBernoulliNum_mul_uni_eq k₀ k₁ k₂ p₁ p₂ x (1 - (q - 1) * x)
  rw [(by ring : x - (1 - (q - 1) * x) = q * x - 1)] at hz1
  have hz2 := sum_choose_polyBernoulliNum_mul_uni_eq k₀ k₁ k₂ p₁ p₂ x (q * x - 1)
  rw [(by ring : x - (q * x - 1) = 1 - (q - 1) * x)] at hz2
  exact ⟨hz0, hz0.symm.trans hz1, hz1.symm.trans hz2⟩

omit [Algebra ℚ R] in
private lemma neg_one_pow_sub_add_sub {p₁ p₂ j₁ j₂ : ℕ} (hj₁ : j₁ ≤ p₁) (hj₂ : j₂ ≤ p₂) :
    (-1 : R) ^ (p₁ - j₁) * (-1 : R) ^ (p₂ - j₂) = (-1 : R) ^ (p₁ + p₂) * (-1 : R) ^ (j₁ + j₂) := by
  have hsq : (-1 : R) ^ (j₁ + j₂) * (-1 : R) ^ (j₁ + j₂) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← pow_add, show (-1 : R) ^ ((p₁ - j₁) + (p₂ - j₂)) =
      (-1 : R) ^ ((p₁ - j₁) + (p₂ - j₂)) * ((-1 : R) ^ (j₁ + j₂) * (-1 : R) ^ (j₁ + j₂))
    by rw [hsq, mul_one], ← mul_assoc, ← pow_add]
  congr 2; omega

/-- Four-way classical Bernoulli triple-product chain obtained at $k_0 = k_1 = k_2 = 1$ and
$q = 2$ using the reflection symmetry $B_r(1 - x) = (-1)^r B_r(x)$. -/
theorem sum_choose_bernoulli_triple_chain (p₁ p₂ : ℕ) (x : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          algebraMap ℚ R (_root_.bernoulli (p₁ - j₁)) *
          algebraMap ℚ R (_root_.bernoulli (p₂ - j₂)) *
          Polynomial.aeval x (Polynomial.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          Polynomial.aeval x (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval x (Polynomial.bernoulli (p₂ - j₂)) *
          algebraMap ℚ R (_root_.bernoulli (j₁ + j₂))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          Polynomial.aeval x (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval x (Polynomial.bernoulli (p₂ - j₂)) *
          algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₂ - j₂)) *
          Polynomial.aeval x (Polynomial.bernoulli (j₁ + j₂))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₂ - j₂)) *
          Polynomial.aeval x (Polynomial.bernoulli (j₁ + j₂)) =
      (-1 : R) ^ (p₁ + p₂) *
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
            Polynomial.aeval x (Polynomial.bernoulli (p₁ - j₁)) *
            Polynomial.aeval x (Polynomial.bernoulli (p₂ - j₂)) *
            Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (j₁ + j₂))) := by
  obtain ⟨h12, h23, h34⟩ := sum_choose_polyBernoulliNum_mul_uni_param_chain 1 1 1 p₁ p₂ x (2 : R)
  simp only [polyBernoulliNum_one_left, polyBernoulliUni_one_left,
    show (2 : R) - 1 = 1 by ring, one_mul] at h12 h23 h34
  have h3_rew : ∀ j₁ j₂ : ℕ,
      (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₂ - j₂)) *
          Polynomial.aeval (1 - x) (Polynomial.bernoulli (j₁ + j₂)) =
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₁ - j₁)) *
          Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (p₂ - j₂)) *
          Polynomial.aeval x (Polynomial.bernoulli (j₁ + j₂)) := fun j₁ j₂ ↦ by
    rw [Polynomial.aeval_bernoulli_one_sub]; ring
  have h4_rew :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            Polynomial.aeval (1 - x) (Polynomial.bernoulli (p₁ - j₁)) *
            Polynomial.aeval (1 - x) (Polynomial.bernoulli (p₂ - j₂)) *
            Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (j₁ + j₂))) =
        (-1 : R) ^ (p₁ + p₂) *
          ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
              Polynomial.aeval x (Polynomial.bernoulli (p₁ - j₁)) *
              Polynomial.aeval x (Polynomial.bernoulli (p₂ - j₂)) *
              Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (j₁ + j₂)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [Polynomial.aeval_bernoulli_one_sub, Polynomial.aeval_bernoulli_one_sub]
    have hpow := neg_one_pow_sub_add_sub (R := R) hj₁p hj₂p
    linear_combination
      (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
        Polynomial.aeval x (Polynomial.bernoulli (p₁ - j₁)) *
        Polynomial.aeval x (Polynomial.bernoulli (p₂ - j₂)) *
        Polynomial.aeval (2 * x - 1) (Polynomial.bernoulli (j₁ + j₂)) * hpow
  simp_rw [h3_rew] at h23 h34
  rw [h4_rew] at h34
  exact ⟨h12, h23, h34⟩

/-- Odd-degree vanishing identity for the alternating binomial triple product of Bernoulli numbers.
-/
theorem sum_choose_neg_one_pow_mul_bernoulli_eq_zero {p₁ p₂ : ℕ} (hodd : Odd (p₁ + p₂)) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
          algebraMap ℚ R (_root_.bernoulli (p₁ - j₁)) *
          algebraMap ℚ R (_root_.bernoulli (p₂ - j₂)) *
          algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) = 0 := by
  obtain ⟨h12, _, _⟩ := sum_choose_bernoulli_triple_chain (R := R) p₁ p₂ 1
  have hb1 : ∀ n : ℕ, Polynomial.aeval (1 : R) (Polynomial.bernoulli n) =
      (-1 : R) ^ n * algebraMap ℚ R (_root_.bernoulli n) := fun n ↦ by
    have h := Polynomial.aeval_bernoulli_one_sub n (0 : R); rw [sub_zero] at h
    rw [h, ← polyBernoulliUni_one_left, polyBernoulliUni_zero, polyBernoulliNum_one_left]
  let S : R := ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
    (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (-1 : R) ^ (j₁ + j₂) *
      algebraMap ℚ R (_root_.bernoulli (p₁ - j₁)) *
      algebraMap ℚ R (_root_.bernoulli (p₂ - j₂)) * algebraMap ℚ R (_root_.bernoulli (j₁ + j₂))
  have hlhs :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            algebraMap ℚ R (_root_.bernoulli (p₁ - j₁)) *
            algebraMap ℚ R (_root_.bernoulli (p₂ - j₂)) *
            Polynomial.aeval (1 : R) (Polynomial.bernoulli (j₁ + j₂))) = S :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hb1]; ring
  have hrhs :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            Polynomial.aeval (1 : R) (Polynomial.bernoulli (p₁ - j₁)) *
            Polynomial.aeval (1 : R) (Polynomial.bernoulli (p₂ - j₂)) *
            algebraMap ℚ R (_root_.bernoulli (j₁ + j₂))) =
        (-1 : R) ^ (p₁ + p₂) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [hb1 (p₁ - j₁), hb1 (p₂ - j₂)]
    have hpow := neg_one_pow_sub_add_sub (R := R) hj₁p hj₂p
    linear_combination
      (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
        algebraMap ℚ R (_root_.bernoulli (p₁ - j₁)) *
        algebraMap ℚ R (_root_.bernoulli (p₂ - j₂)) *
        algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) * hpow
  rw [hlhs, hrhs, hodd.neg_one_pow, neg_one_mul] at h12
  have h2S : (2 : R) * S = 0 := by
    calc (2 : R) * S = S - (-S) := by ring
      _ = 0 := sub_eq_zero.mpr h12
  calc S = algebraMap ℚ R (1 / 2 : ℚ) * ((2 : R) * S) := by
        rw [← mul_assoc, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    _ = 0 := by rw [h2S, mul_zero]

/-- Three-way polynomial factorial-Stirling identity for arbitrary $r \in \mathbb{N}$. -/
theorem sum_choose_pow_stirlingSecond_factorial_chain (p₁ p₂ r : ℕ) (x₁ x₂ : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (x₁ - 1) ^ (p₁ - j₁) * (x₂ - 1) ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l *
            ((l + r).factorial : R)) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (x₁ - 1) ^ (p₁ - j₁) * (x₂ - 1) ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l *
            ((l + r).factorial : R) =
      (r.factorial : R) * (x₁ - (r : R) - 1) ^ p₁ * (x₂ - (r : R) - 1) ^ p₂) := by
  have hbase := sum_genStirlingSecond_mul_factorial_add p₁ p₂ r x₁ x₂
  have h1 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
              (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R)) =
        (r.factorial : R) * (x₁ - (r : R) - 1) ^ p₁ * (x₂ - (r : R) - 1) ^ p₂ := by
    have hs := sum_bivar_trunc_stirling p₁ p₂ x₁ x₂
      (fun j₁ j₂ l ↦
        (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R))
      fun j₁ j₂ l _ _ hlt ↦ by rw [Nat.stirlingSecond_eq_zero_of_lt hlt]; ring
    rw [← hbase]
    simp_rw [mul_assoc] at hs ⊢
    rw [hs]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [genStirlingSecond_eq_sum_stirlingSecond]; simp_rw [Finset.sum_mul, mul_assoc]
  have h2 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (x₁ - 1) ^ (p₁ - j₁) *
              (x₂ - 1) ^ (p₂ - j₂) * (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) *
              (-1 : R) ^ l * ((l + r).factorial : R)) =
        (r.factorial : R) * (x₁ - (r : R) - 1) ^ p₁ * (x₂ - (r : R) - 1) ^ p₂ := by
    have hs := sum_bivar_trunc_stirling p₁ p₂ (x₁ - 1) (x₂ - 1)
      (fun j₁ j₂ l ↦ (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l *
        ((l + r).factorial : R))
      fun j₁ j₂ l _ _ hlt ↦ by rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; ring
    rw [← hbase]
    simp_rw [mul_assoc] at hs ⊢
    rw [hs]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hst := genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond x₁ x₂ p₂ p₁ l Nat.one_pos
    simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      tsub_zero, Nat.stirlingFirst_self] at hst
    rw [hst]; simp_rw [Finset.sum_mul, mul_assoc]
  exact ⟨h1.trans h2.symm, h2⟩

/-- Three-way poly-Bernoulli factorial-Stirling identity obtained via two-variable umbral transfer
from `sum_choose_pow_stirlingSecond_factorial_chain`. -/
theorem sum_choose_polyBernoulliUni_stirlingSecond_factorial_chain
    (k₁ k₂ : ℤ) (p₁ p₂ r : ℕ) (x₁ x₂ : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂ *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - 1) * polyBernoulliUni k₂ (p₂ - j₂) (x₂ - 1) *
            (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l *
            ((l + r).factorial : R)) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - 1) * polyBernoulliUni k₂ (p₂ - j₂) (x₂ - 1) *
            (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l *
            ((l + r).factorial : R) =
      (r.factorial : R) * polyBernoulliUni k₁ p₁ (x₁ - (r : R) - 1) *
        polyBernoulliUni k₂ p₂ (x₂ - (r : R) - 1)) := by
  let a : ℕ → ℕ → R := fun j₁ j₂ ↦ (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
    ∑ l ∈ Finset.range (j₁ + j₂ + 1),
      (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R)
  let b : ℕ → ℕ → R := fun j₁ j₂ ↦ (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
    ∑ l ∈ Finset.range (j₁ + j₂ + 1),
      (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l * ((l + r).factorial : R)
  let c : ℕ → ℕ → R := fun j₁ j₂ ↦ if j₁ = 0 ∧ j₂ = 0 then (r.factorial : R) else 0
  have hsumc : ∀ v₁ v₂ : ℕ → R,
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1), c j₁ j₂ * v₁ j₁ * v₂ j₂ =
        (r.factorial : R) * v₁ 0 * v₂ 0 := fun v₁ v₂ ↦ by
    simp only [c, ite_mul, zero_mul]; rw [Finset.sum_range_succ']; simp
  have ht12 := bivarPolyBernoulli_transfer_sub_range p₁ p₂ a b 0 0 (-1) (-1) (fun u₁ u₂ ↦ by
    simp only [a, b, add_zero, ← sub_eq_add_neg, sum_bivar_pull_stirling]
    simpa only [mul_assoc] using (sum_choose_pow_stirlingSecond_factorial_chain p₁ p₂ r u₁ u₂).1)
    k₁ k₂ x₁ x₂
  have ht23 := bivarPolyBernoulli_transfer_sub_range p₁ p₂ b c (-1) (-1)
    (-((r : R) + 1)) (-((r : R) + 1)) (fun u₁ u₂ ↦ by
      rw [hsumc]
      simp only [b, ← sub_eq_add_neg, sum_bivar_pull_stirling, Nat.sub_zero,
        show u₁ - ((r : R) + 1) = u₁ - (r : R) - 1 by ring,
        show u₂ - ((r : R) + 1) = u₂ - (r : R) - 1 by ring]
      simpa only [mul_assoc] using (sum_choose_pow_stirlingSecond_factorial_chain p₁ p₂ r u₁ u₂).2)
    k₁ k₂ x₁ x₂
  rw [hsumc] at ht23
  simp only [add_zero, ← sub_eq_add_neg, a, b, sum_bivar_pull_stirling, Nat.sub_zero,
    show x₁ - ((r : R) + 1) = x₁ - (r : R) - 1 by ring,
    show x₂ - ((r : R) + 1) = x₂ - (r : R) - 1 by ring] at ht12 ht23
  simpa only [mul_assoc] using And.intro ht12 ht23

end StirlingAndProductChains

/-! ### Shifted Differences and the Six-Way Product Identity -/

section ShiftedDifferenceAndSixChain

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma aeval_bernoulli_C (n : ℕ) (y : R) :
    Polynomial.aeval (MvPolynomial.C y : MvPolynomial (Fin 2) R) (Polynomial.bernoulli n) =
      MvPolynomial.C (Polynomial.aeval y (Polynomial.bernoulli n)) := by
  rw [← polyBernoulliUni_one_left, ← polyBernoulliUni_one_left]
  exact (map_polyBernoulliUni (IsScalarTower.toAlgHom ℚ R (MvPolynomial (Fin 2) R)) 1 n y).symm

private lemma mvC_algebraMap_rat (q : ℚ) :
    algebraMap ℚ (MvPolynomial (Fin 2) R) q = MvPolynomial.C (algebraMap ℚ R q) := by
  rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Fin 2) R), MvPolynomial.C_eq_algebraMap]

private lemma polyBernoulliBivar_add_one_sub_one_left (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar 1 p₁ p₂ (x₁ + 1) (x₂ + 1) - polyBernoulliBivar 1 p₁ p₂ x₁ x₂ =
      (p₁ : R) * x₂ ^ p₂ * x₁ ^ (p₁ - 1) + (p₂ : R) * x₁ ^ p₁ * x₂ ^ (p₂ - 1) := by
  let P : R[X] := (X + C x₁) ^ p₁ * (X + C x₂) ^ p₂
  have hsum : ∀ u₁ u₂ : R,
      Polynomial.bernoulliUmbralEval ((X + C u₁ : R[X]) ^ p₁ * (X + C u₂) ^ p₂) =
        polyBernoulliBivar 1 p₁ p₂ u₁ u₂ := fun u₁ u₂ ↦ by
    have hexp : (X + C u₁ : R[X]) ^ p₁ * (X + C u₂) ^ p₂ =
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          ((p₁.choose j₁ : R) * (p₂.choose j₂ : R) * u₁ ^ (p₁ - j₁) * u₂ ^ (p₂ - j₂)) •
            (X : R[X]) ^ (j₁ + j₂) := by
      rw [add_pow (X : R[X]) (C u₁) p₁, add_pow (X : R[X]) (C u₂) p₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_eq_C_mul, pow_add]; simp only [C_mul, C_pow, C_eq_natCast]; ring
    rw [hexp, map_sum]
    simp_rw [map_sum, LinearMap.map_smul, Polynomial.bernoulliUmbralEval_X_pow, smul_eq_mul]
    rw [polyBernoulliBivar_eq_sum_num]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [polyBernoulliNum_one_left]
  have hcomp : P.comp (C 0 + 1 + X) = (X + C (x₁ + 1)) ^ p₁ * (X + C (x₂ + 1)) ^ p₂ := by
    dsimp only [P]
    rw [mul_comp, pow_comp, pow_comp, add_comp, add_comp, X_comp, C_comp, C_comp, C_0, zero_add,
      ← C_1]
    simp only [map_add]; ring
  have hderiv : P.derivative.eval 0 =
      (p₁ : R) * x₂ ^ p₂ * x₁ ^ (p₁ - 1) + (p₂ : R) * x₁ ^ p₁ * x₂ ^ (p₂ - 1) := by
    dsimp only [P]
    rw [derivative_mul, derivative_pow, derivative_pow, derivative_add, derivative_add,
      derivative_X, derivative_C, derivative_C, add_zero, mul_one, mul_one]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_add]
    ring
  have hges := Polynomial.bernoulliUmbralEval_comp_C_add_one_add_X P 0
  rw [show C (0 : R) + X = X from by rw [C_0, zero_add], comp_X, hsum x₁ x₂, hcomp,
    hsum (x₁ + 1) (x₂ + 1), hderiv] at hges
  exact sub_eq_of_eq_add' hges

/-- Integer-shift difference formula for bi-variate Bernoulli polynomials $B_{p_1, p_2}^{(1)}$. -/
theorem polyBernoulliBivar_add_natCast_sub_one_left (p₁ p₂ r : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar 1 p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R)) -
        polyBernoulliBivar 1 p₁ p₂ x₁ x₂ =
      (p₁ : R) * ∑ t ∈ Finset.range r, (x₂ + (t : R)) ^ p₂ * (x₁ + (t : R)) ^ (p₁ - 1) +
        (p₂ : R) * ∑ t ∈ Finset.range r, (x₁ + (t : R)) ^ p₁ * (x₂ + (t : R)) ^ (p₂ - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := polyBernoulliBivar_add_one_sub_one_left p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R))
    rw [show x₁ + ((r + 1 : ℕ) : R) = x₁ + (r : R) + 1 by push_cast; ring,
      show x₂ + ((r + 1 : ℕ) : R) = x₂ + (r : R) + 1 by push_cast; ring]
    calc
      polyBernoulliBivar 1 p₁ p₂ (x₁ + (r : R) + 1) (x₂ + (r : R) + 1) -
          polyBernoulliBivar 1 p₁ p₂ x₁ x₂
          = (polyBernoulliBivar 1 p₁ p₂ (x₁ + (r : R) + 1) (x₂ + (r : R) + 1) -
              polyBernoulliBivar 1 p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R))) +
            (polyBernoulliBivar 1 p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R)) -
              polyBernoulliBivar 1 p₁ p₂ x₁ x₂) := by ring
      _ = (p₁ : R) * ∑ t ∈ Finset.range (r + 1), (x₂ + (t : R)) ^ p₂ * (x₁ + (t : R)) ^ (p₁ - 1) +
            (p₂ : R) *
              ∑ t ∈ Finset.range (r + 1), (x₁ + (t : R)) ^ p₁ * (x₂ + (t : R)) ^ (p₂ - 1) := by
        rw [hstep, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- Shifted difference identity for `B_{p₁, p₂}^{(k₀)}` in terms of poly-Bernoulli numbers and
univariate poly-Bernoulli polynomials with arbitrary shifts $y, z \in R$. -/
theorem sum_choose_sub_pow_mul_polyBernoulliNum_eq (k₀ : ℤ) (p₁ p₂ r : ℕ) (x₁ x₂ y z : R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          ((x₁ + (r : R)) ^ (p₁ - j₁) * (x₂ + (r : R)) ^ (p₂ - j₂) *
              algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂)) -
            x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) * algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂))) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          ((x₁ + (r : R) - y) ^ (p₁ - j₁) * (x₂ + (r : R) - y) ^ (p₂ - j₂) *
              polyBernoulliUni k₀ (j₁ + j₂) y -
            (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ - j₂) * polyBernoulliUni k₀ (j₁ + j₂) z) := by
  have h1 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            ((x₁ + (r : R)) ^ (p₁ - j₁) * (x₂ + (r : R)) ^ (p₂ - j₂) *
                algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂)) -
              x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
                algebraMap ℚ R (polyBernoulliNum k₀ (j₁ + j₂)))) =
        polyBernoulliBivar k₀ p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R)) -
          polyBernoulliBivar k₀ p₁ p₂ x₁ x₂ := by
    rw [polyBernoulliBivar_eq_sum_num, polyBernoulliBivar_eq_sum_num, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            ((x₁ + (r : R) - y) ^ (p₁ - j₁) * (x₂ + (r : R) - y) ^ (p₂ - j₂) *
                polyBernoulliUni k₀ (j₁ + j₂) y -
              (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ - j₂) * polyBernoulliUni k₀ (j₁ + j₂) z)) =
        polyBernoulliBivar k₀ p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R)) -
          polyBernoulliBivar k₀ p₁ p₂ x₁ x₂ := by
    rw [polyBernoulliBivar_eq_sum_uni k₀ p₁ p₂ (x₁ + (r : R)) (x₂ + (r : R)) y,
      polyBernoulliBivar_eq_sum_uni k₀ p₁ p₂ x₁ x₂ z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact h1.trans h2.symm

/-- Three-way polynomial identity for the shifted difference of $B_{p_1, p_2}^{(1)}$ in terms of
Bernoulli numbers, shifted Bernoulli polynomials, and power sums. -/
theorem sum_choose_sub_pow_mul_bernoulli_chain (p₁ p₂ r : ℕ) (x₁ x₂ y z : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          ((x₁ + (r : R)) ^ (p₁ - j₁) * (x₂ + (r : R)) ^ (p₂ - j₂) -
            x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂)) * algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          ((x₁ + (r : R) - y) ^ (p₁ - j₁) * (x₂ + (r : R) - y) ^ (p₂ - j₂) *
              Polynomial.aeval y (Polynomial.bernoulli (j₁ + j₂)) -
            (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ - j₂) *
              Polynomial.aeval z (Polynomial.bernoulli (j₁ + j₂)))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          ((x₁ + (r : R) - y) ^ (p₁ - j₁) * (x₂ + (r : R) - y) ^ (p₂ - j₂) *
              Polynomial.aeval y (Polynomial.bernoulli (j₁ + j₂)) -
            (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ - j₂) *
              Polynomial.aeval z (Polynomial.bernoulli (j₁ + j₂))) =
      (p₁ : R) * ∑ t ∈ Finset.range r, (x₂ + (t : R)) ^ p₂ * (x₁ + (t : R)) ^ (p₁ - 1) +
        (p₂ : R) * ∑ t ∈ Finset.range r, (x₁ + (t : R)) ^ p₁ * (x₂ + (t : R)) ^ (p₂ - 1)) := by
  have h12 := sum_choose_sub_pow_mul_polyBernoulliNum_eq 1 p₁ p₂ r x₁ x₂ y z
  simp only [polyBernoulliNum_one_left, polyBernoulliUni_one_left] at h12
  refine ⟨?_, ?_⟩
  · rw [← h12]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← h12, ← polyBernoulliBivar_add_natCast_sub_one_left p₁ p₂ r x₁ x₂,
      polyBernoulliBivar_eq_sum_num, polyBernoulliBivar_eq_sum_num, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [polyBernoulliNum_one_left]; ring

private lemma bivarUmbral_diff_poly_term (k₁ k₂ : ℤ) (c a₁ a₂ b₁ b₂ q₁ q₂ : R) (d₁ d₂ : ℕ) :
    polyBernoulliBivarUmbral k₁ k₂
        (MvPolynomial.C c *
          (((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C a₁) ^ d₁ *
              (MvPolynomial.X 1 + MvPolynomial.C a₂) ^ d₂ * MvPolynomial.C q₁ -
            (MvPolynomial.X 0 + MvPolynomial.C b₁) ^ d₁ *
              (MvPolynomial.X 1 + MvPolynomial.C b₂) ^ d₂ * MvPolynomial.C q₂)) =
      c * (polyBernoulliUni k₁ d₁ a₁ * polyBernoulliUni k₂ d₂ a₂ * q₁ -
        polyBernoulliUni k₁ d₁ b₁ * polyBernoulliUni k₂ d₂ b₂ * q₂) := by
  rw [show (MvPolynomial.C c *
      (((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C a₁) ^ d₁ *
          (MvPolynomial.X 1 + MvPolynomial.C a₂) ^ d₂ * MvPolynomial.C q₁ -
        (MvPolynomial.X 0 + MvPolynomial.C b₁) ^ d₁ *
          (MvPolynomial.X 1 + MvPolynomial.C b₂) ^ d₂ * MvPolynomial.C q₂)) =
      MvPolynomial.C (c * q₁) *
          ((MvPolynomial.X 0 + MvPolynomial.C a₁) ^ d₁ *
            (MvPolynomial.X 1 + MvPolynomial.C a₂) ^ d₂) -
        MvPolynomial.C (c * q₂) *
          ((MvPolynomial.X 0 + MvPolynomial.C b₁) ^ d₁ *
            (MvPolynomial.X 1 + MvPolynomial.C b₂) ^ d₂) from by simp only [map_mul]; ring,
    map_sub, polyBernoulliBivarUmbral_C_mul, polyBernoulliBivarUmbral_C_mul,
    polyBernoulliBivarUmbral_X_zero_add_C_pow_mul, polyBernoulliBivarUmbral_X_zero_add_C_pow_mul]
  ring

/-- Three-way shifted product chain for univariate poly-Bernoulli polynomials and classical
Bernoulli numbers/polynomials, obtained via two-variable umbral transfer from
`sum_choose_sub_pow_mul_bernoulli_chain`. -/
theorem sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain
    (k₁ k₂ : ℤ) (p₁ p₂ r : ℕ) (x₁ x₂ y z : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R)) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R)) -
            polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂) *
          algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R) - y) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R) - y) *
              Polynomial.aeval y (Polynomial.bernoulli (j₁ + j₂)) -
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - z) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ - z) *
              Polynomial.aeval z (Polynomial.bernoulli (j₁ + j₂)))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R) - y) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R) - y) *
              Polynomial.aeval y (Polynomial.bernoulli (j₁ + j₂)) -
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - z) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ - z) *
              Polynomial.aeval z (Polynomial.bernoulli (j₁ + j₂))) =
      (p₁ : R) * ∑ t ∈ Finset.range r,
          polyBernoulliUni k₁ (p₁ - 1) (x₁ + (t : R)) * polyBernoulliUni k₂ p₂ (x₂ + (t : R)) +
        (p₂ : R) * ∑ t ∈ Finset.range r,
          polyBernoulliUni k₁ p₁ (x₁ + (t : R)) * polyBernoulliUni k₂ (p₂ - 1) (x₂ + (t : R))) := by
  let X₁ : MvPolynomial (Fin 2) R := MvPolynomial.X 0 + MvPolynomial.C x₁
  let X₂ : MvPolynomial (Fin 2) R := MvPolynomial.X 1 + MvPolynomial.C x₂
  obtain ⟨h12, h23⟩ :=
    sum_choose_sub_pow_mul_bernoulli_chain p₁ p₂ r X₁ X₂ (MvPolynomial.C y) (MvPolynomial.C z)
  have hf12 := congrArg (polyBernoulliBivarUmbral k₁ k₂) h12
  have hf23 := congrArg (polyBernoulliBivarUmbral k₁ k₂) h23
  have hs1 : ∀ a : R, X₁ + MvPolynomial.C a =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₁ + a) := fun a ↦ by
    dsimp only [X₁]; rw [map_add, add_assoc]
  have hs2 : ∀ a : R, X₂ + MvPolynomial.C a =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₂ + a) := fun a ↦ by
    dsimp only [X₂]; rw [map_add, add_assoc]
  have hsub1 : ∀ a : R, X₁ + MvPolynomial.C (r : R) - MvPolynomial.C a =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₁ + (r : R) - a) := fun a ↦ by
    rw [hs1, add_sub_assoc, ← map_sub]
  have hsub2 : ∀ a : R, X₂ + MvPolynomial.C (r : R) - MvPolynomial.C a =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₂ + (r : R) - a) := fun a ↦ by
    rw [hs2, add_sub_assoc, ← map_sub]
  have hsub1_0 : ∀ a : R, X₁ - MvPolynomial.C a =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₁ - a) := fun a ↦ by
    dsimp only [X₁]; rw [add_sub_assoc, ← map_sub]
  have hsub2_0 : ∀ a : R, X₂ - MvPolynomial.C a =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) + MvPolynomial.C (x₂ - a) := fun a ↦ by
    dsimp only [X₂]; rw [add_sub_assoc, ← map_sub]
  have hdist : ∀ (c u v w : MvPolynomial (Fin 2) R), c * (u - v) * w = c * (u * w - v * w) :=
    fun _ _ _ _ ↦ by ring
  simp only [← map_natCast MvPolynomial.C] at hf12 hf23
  rw [map_add] at hf23
  have hrhs :
      polyBernoulliBivarUmbral k₁ k₂
          (MvPolynomial.C (p₁ : R) * ∑ t ∈ Finset.range r,
            (X₂ + MvPolynomial.C (t : R)) ^ p₂ * (X₁ + MvPolynomial.C (t : R)) ^ (p₁ - 1)) +
        polyBernoulliBivarUmbral k₁ k₂
          (MvPolynomial.C (p₂ : R) * ∑ t ∈ Finset.range r,
            (X₁ + MvPolynomial.C (t : R)) ^ p₁ * (X₂ + MvPolynomial.C (t : R)) ^ (p₂ - 1)) =
        (p₁ : R) * ∑ t ∈ Finset.range r,
            polyBernoulliUni k₁ (p₁ - 1) (x₁ + (t : R)) * polyBernoulliUni k₂ p₂ (x₂ + (t : R)) +
            (p₂ : R) * ∑ t ∈ Finset.range r,
              polyBernoulliUni k₁ p₁ (x₁ + (t : R)) *
                polyBernoulliUni k₂ (p₂ - 1) (x₂ + (t : R)) := by
    rw [polyBernoulliBivarUmbral_C_mul, polyBernoulliBivarUmbral_C_mul, map_sum, map_sum]
    congr 2
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hs1, hs2, mul_comm ((MvPolynomial.X 1 + MvPolynomial.C (x₂ + (t : R))) ^ p₂),
        polyBernoulliBivarUmbral_X_zero_add_C_pow_mul]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hs1, hs2, polyBernoulliBivarUmbral_X_zero_add_C_pow_mul]
  rw [hrhs] at hf23
  simp_rw [hsub1 y, hsub2 y, hsub1_0 z, hsub2_0 z] at hf12 hf23
  simp_rw [hs1 (r : R), hs2 (r : R)] at hf12
  simp only [map_sum, aeval_bernoulli_C, mvC_algebraMap_rat, ← map_mul MvPolynomial.C]
    at hf12 hf23
  dsimp only [X₁, X₂] at hf12
  simp only [hdist, bivarUmbral_diff_poly_term] at hf12 hf23
  refine ⟨?_, hf23⟩
  rw [← hf12]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Algebra ℚ R] in
private lemma sum_binom_mul_sub_mul_factor (p₁ p₂ : ℕ) (a b d : ℕ → ℕ → R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (a j₁ j₂ * d j₁ j₂ - b j₁ j₂ * d j₁ j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (a j₁ j₂ - b j₁ j₂) * d j₁ j₂ :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Algebra ℚ R] in
private lemma sum_binom_mul_mul_sub_factor (p₁ p₂ : ℕ) (a b c : ℕ → ℕ → R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (a j₁ j₂ * b j₁ j₂ - a j₁ j₂ * c j₁ j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * a j₁ j₂ * (b j₁ j₂ - c j₁ j₂) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Six-way shifted product identity for univariate poly-Bernoulli polynomials, classical
Bernoulli numbers, and classical Bernoulli polynomials evaluated at $r$, $-r$, and $2r$. -/
theorem sum_choose_sub_polyBernoulliUni_mul_bernoulli_six_chain
    (k₁ k₂ : ℤ) (p₁ p₂ r : ℕ) (x₁ x₂ : R) :
    (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R)) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R)) -
            polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂) *
          algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂ -
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - (r : R)) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ - (r : R))) *
          Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂ -
            polyBernoulliUni k₁ (p₁ - j₁) (x₁ - (r : R)) *
              polyBernoulliUni k₂ (p₂ - j₂) (x₂ - (r : R))) *
          Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂ *
          (Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂)) -
            algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) x₁ * polyBernoulliUni k₂ (p₂ - j₂) x₂ *
          (Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂)) -
            algebraMap ℚ R (_root_.bernoulli (j₁ + j₂))) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R)) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R)) *
          (algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) -
            Polynomial.aeval (-(r : R)) (Polynomial.bernoulli (j₁ + j₂)))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ + (r : R)) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ + (r : R)) *
          (algebraMap ℚ R (_root_.bernoulli (j₁ + j₂)) -
            Polynomial.aeval (-(r : R)) (Polynomial.bernoulli (j₁ + j₂))) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ - (r : R)) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ - (r : R)) *
          (Polynomial.aeval ((2 : R) * (r : R)) (Polynomial.bernoulli (j₁ + j₂)) -
            Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂)))) ∧
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          polyBernoulliUni k₁ (p₁ - j₁) (x₁ - (r : R)) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ - (r : R)) *
          (Polynomial.aeval ((2 : R) * (r : R)) (Polynomial.bernoulli (j₁ + j₂)) -
            Polynomial.aeval (r : R) (Polynomial.bernoulli (j₁ + j₂))) =
      (p₁ : R) * ∑ t ∈ Finset.range r,
          polyBernoulliUni k₁ (p₁ - 1) (x₁ + (t : R)) * polyBernoulliUni k₂ p₂ (x₂ + (t : R)) +
        (p₂ : R) * ∑ t ∈ Finset.range r,
          polyBernoulliUni k₁ p₁ (x₁ + (t : R)) * polyBernoulliUni k₂ (p₂ - 1) (x₂ + (t : R))) := by
  obtain ⟨ha1, ha2⟩ :=
    sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain k₁ k₂ p₁ p₂ r x₁ x₂ (r : R) (r : R)
  obtain ⟨_, hb2⟩ :=
    sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain k₁ k₂ p₁ p₂ r x₁ x₂ (r : R) 0
  obtain ⟨_, hc2⟩ :=
    sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain k₁ k₂ p₁ p₂ r x₁ x₂ 0 (-(r : R))
  obtain ⟨_, hd2⟩ := sum_choose_sub_polyBernoulliUni_mul_bernoulli_chain
    k₁ k₂ p₁ p₂ r x₁ x₂ ((2 : R) * (r : R)) (r : R)
  have hb0 : ∀ n : ℕ, Polynomial.aeval (0 : R) (Polynomial.bernoulli n) =
      algebraMap ℚ R (_root_.bernoulli n) := fun n ↦ by
    rw [← polyBernoulliUni_one_left, polyBernoulliUni_zero, polyBernoulliNum_one_left]
  simp only [add_sub_cancel_right, sub_zero, sub_neg_eq_add, hb0,
    show x₁ + (r : R) - (2 : R) * (r : R) = x₁ - (r : R) by ring,
    show x₂ + (r : R) - (2 : R) * (r : R) = x₂ - (r : R) by ring] at ha1 ha2 hb2 hc2 hd2
  rw [sum_binom_mul_sub_mul_factor p₁ p₂ _ _] at ha1 ha2
  rw [sum_binom_mul_mul_sub_factor p₁ p₂] at hb2 hc2 hd2
  simpa only [mul_assoc] using
    And.intro ha1 (And.intro (ha2.trans hb2.symm)
      (And.intro (hb2.trans hc2.symm) (And.intro (hc2.trans hd2.symm) hd2)))

end ShiftedDifferenceAndSixChain

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational evaluations confirming non-vacuity and joint consistency of the
factorial-Stirling product chain, the triple Bernoulli product chain, odd-degree vanishing for
alternating Bernoulli-number sums, and the six-way shifted product identity. -/
theorem exists_productIdentities_nonvacuous_witness :
    (∑ j₁ ∈ Finset.range 2, ∑ j₂ ∈ Finset.range 2,
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          ((1 : ℕ).choose j₁ : ℚ) * ((1 : ℕ).choose j₂ : ℚ) *
            polyBernoulliUni (0 : ℤ) (1 - j₁) (3 : ℚ) *
            polyBernoulliUni (-1 : ℤ) (1 - j₂) (4 : ℚ) *
            (Nat.stirlingSecond (j₁ + j₂) l : ℚ) * (-1 : ℚ) ^ l * ((l + 1).factorial : ℚ) =
      (1 : ℚ) * polyBernoulliUni (0 : ℤ) 1 (1 : ℚ) * polyBernoulliUni (-1 : ℤ) 1 (2 : ℚ)) ∧
      (∑ j₁ ∈ Finset.range 2, ∑ j₂ ∈ Finset.range 3,
          ((1 : ℕ).choose j₁ : ℚ) * ((2 : ℕ).choose j₂ : ℚ) *
            _root_.bernoulli (1 - j₁) * _root_.bernoulli (2 - j₂) *
            (Polynomial.bernoulli (j₁ + j₂)).eval (1 / 3 : ℚ) =
        (-1 : ℚ) ^ (1 + 2 : ℕ) *
          ∑ j₁ ∈ Finset.range 2, ∑ j₂ ∈ Finset.range 3,
            ((1 : ℕ).choose j₁ : ℚ) * ((2 : ℕ).choose j₂ : ℚ) * (-1 : ℚ) ^ (j₁ + j₂) *
              (Polynomial.bernoulli (1 - j₁)).eval (1 / 3 : ℚ) *
              (Polynomial.bernoulli (2 - j₂)).eval (1 / 3 : ℚ) *
              (Polynomial.bernoulli (j₁ + j₂)).eval (2 * (1 / 3 : ℚ) - 1)) ∧
      (∑ j₁ ∈ Finset.range 3, ∑ j₂ ∈ Finset.range 2,
          ((2 : ℕ).choose j₁ : ℚ) * ((1 : ℕ).choose j₂ : ℚ) * (-1 : ℚ) ^ (j₁ + j₂) *
            _root_.bernoulli (2 - j₁) * _root_.bernoulli (1 - j₂) *
            _root_.bernoulli (j₁ + j₂) = 0) ∧
      (∑ j₁ ∈ Finset.range 2, ∑ j₂ ∈ Finset.range 2,
          ((1 : ℕ).choose j₁ : ℚ) * ((1 : ℕ).choose j₂ : ℚ) *
            (polyBernoulliUni (0 : ℤ) (1 - j₁) ((1 / 2 : ℚ) + 2) *
                polyBernoulliUni (-1 : ℤ) (1 - j₂) ((3 : ℚ) + 2) -
              polyBernoulliUni (0 : ℤ) (1 - j₁) (1 / 2 : ℚ) *
                polyBernoulliUni (-1 : ℤ) (1 - j₂) (3 : ℚ)) *
            _root_.bernoulli (j₁ + j₂) = 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h12, h23⟩ :=
      sum_choose_polyBernoulliUni_stirlingSecond_factorial_chain (R := ℚ) 0 (-1) 1 1 1 3 4
    have hall := h12.trans h23
    norm_num at hall ⊢
    simpa using hall
  · obtain ⟨h12, h23, h34⟩ := sum_choose_bernoulli_triple_chain (R := ℚ) 1 2 (1 / 3 : ℚ)
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_aeval_eq_eval] using
      h12.trans (h23.trans h34)
  · simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_choose_neg_one_pow_mul_bernoulli_eq_zero (R := ℚ) (by decide : Odd (2 + 1))
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      sum_choose_sub_polyBernoulliUni_mul_bernoulli_six_chain (R := ℚ) 0 (-1) 1 1 2 (1 / 2 : ℚ) 3
    have hall := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat] at hall
    rw [hall]; simp [Finset.sum_range_succ]; norm_num

end Witnesses

end Papers.arxiv_2211_09278

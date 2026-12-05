module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "New binomial Fibonacci sums", arXiv:2210.12159 (arXiv:2210.12159v1),
   https://arxiv.org/abs/2210.12159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2210_12159.PartThree

/-!
# Binomial Summation Identities, Part 3: Reflection Laws and Parity-Split Sums

This module formalizes Section 5, Lemma 10 (`main.tex` lines 659–667) and Theorem 24
(`\label{eq.vfsdrta}`, `main.tex` lines 677–693), together with the fifth introductory preview
identity (`main.tex` lines 117–123), of Kunle Adegoke, Robert Frontczak, and Taras Goy,
*New binomial Fibonacci sums* (`arXiv:2210.12159v1`), verified under standard Lean axioms.

Building on the two-variable alternating cosine identities in
`Papers.arxiv_2210_12159.PartThree`, we establish:
- four reflection identities relating `Real.cos` and `Real.sin` at integer multiples `(2 * n)` and
  `(2 * n - 1)` of `Real.arctan (φ ^ r)` and `Real.arctan (ψ ^ r)`;
- parity-split closed forms for the alternating even-binomial sums
  `∑ k ∈ Finset.Icc 0 n, (-1) ^ k * (2 * n).choose (2 * k) * F_{j(2rk + s)}` and
  `∑ k ∈ Finset.Icc 0 n, (-1) ^ k * (2 * n).choose (2 * k) * L_{j(2rk + s)}`.

## Main declarations

* `Papers.arxiv_2210_12159.cos_two_mul_arctan_goldenRatio_zpow`,
  `Papers.arxiv_2210_12159.cos_two_mul_sub_one_arctan_goldenRatio_zpow`,
  `Papers.arxiv_2210_12159.sin_two_mul_arctan_goldenRatio_zpow`,
  `Papers.arxiv_2210_12159.sin_two_mul_sub_one_arctan_goldenRatio_zpow`: trigonometric
  reflection identities between `Real.arctan (φ ^ r)` and `Real.arctan (ψ ^ r)`.
* `Papers.arxiv_2210_12159.sum_alt_choose_even_intFib`,
  `Papers.arxiv_2210_12159.sum_alt_choose_even_intLucas`: parity-split evaluations of
  alternating even-binomial Fibonacci and Lucas sums.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 1, fifth preview identity** (lines 117–123): `sum_alt_choose_even_intLucas`.
* **Section 5, Lemma 10** (lines 659–667): `cos_two_mul_arctan_goldenRatio_zpow`,
  `cos_two_mul_sub_one_arctan_goldenRatio_zpow`, `sin_two_mul_arctan_goldenRatio_zpow`,
  `sin_two_mul_sub_one_arctan_goldenRatio_zpow`.
* **Section 5, Theorem 24** (`\label{eq.vfsdrta}`, lines 677–693): `sum_alt_choose_even_intFib`,
  `sum_alt_choose_even_intLucas`.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

noncomputable section

/-! ### Section 5, Lemma 10: Golden-ratio arctangent reflection identities -/

private lemma arctan_goldenRatio_zpow (r : ℤ) :
    arctan (φ ^ r) = π / 2 - (-1 : ℝ) ^ r * arctan (ψ ^ r) := by
  have hpos : 0 < φ ^ r := zpow_pos goldenRatio_pos r
  have hinv : (φ ^ r)⁻¹ = (-1 : ℝ) ^ r * ψ ^ r := by
    have hprod : φ ^ r * ψ ^ r = (-1 : ℝ) ^ r := by
      rw [← mul_zpow, goldenRatio_mul_goldenConj]
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← mul_zpow]
      norm_num
    have hne : φ ^ r ≠ 0 := hpos.ne'
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    calc
      1 = (-1 : ℝ) ^ r * (-1 : ℝ) ^ r := hsq.symm
      _ = (-1 : ℝ) ^ r * (φ ^ r * ψ ^ r) := by rw [hprod]
      _ = φ ^ r * ((-1 : ℝ) ^ r * ψ ^ r) := by ring
  have harc : arctan ((-1 : ℝ) ^ r * ψ ^ r) = (-1 : ℝ) ^ r * arctan (ψ ^ r) := by
    rcases Int.even_or_odd r with hr | hr
    · rw [hr.neg_one_zpow, one_mul, one_mul]
    · rw [hr.neg_one_zpow, neg_one_mul, neg_one_mul, arctan_neg]
  have h := arctan_inv_of_pos hpos
  rw [hinv, harc] at h
  linarith

private lemma cos_neg_one_zpow_mul (r : ℤ) (θ : ℝ) :
    cos ((-1 : ℝ) ^ r * θ) = cos θ := by
  rcases Int.even_or_odd r with hr | hr
  · rw [hr.neg_one_zpow, one_mul]
  · rw [hr.neg_one_zpow, neg_one_mul, cos_neg]

private lemma sin_neg_one_zpow_mul (r : ℤ) (θ : ℝ) :
    sin ((-1 : ℝ) ^ r * θ) = (-1 : ℝ) ^ r * sin θ := by
  rcases Int.even_or_odd r with hr | hr
  · rw [hr.neg_one_zpow, one_mul, one_mul]
  · rw [hr.neg_one_zpow, neg_one_mul, neg_one_mul, sin_neg]

/-- For all integers `r` and `n`,
`cos (2 * n * arctan (φ ^ r)) = (-1) ^ n * cos (2 * n * arctan (ψ ^ r))`. -/
theorem cos_two_mul_arctan_goldenRatio_zpow (r n : ℤ) :
    cos (2 * (n : ℝ) * arctan (φ ^ r)) = (-1 : ℝ) ^ n * cos (2 * (n : ℝ) * arctan (ψ ^ r)) := by
  rw [arctan_goldenRatio_zpow,
    show 2 * (n : ℝ) * (π / 2 - (-1 : ℝ) ^ r * arctan (ψ ^ r)) =
      (n : ℝ) * π - (-1 : ℝ) ^ r * (2 * (n : ℝ) * arctan (ψ ^ r)) by ring,
    cos_int_mul_pi_sub, cos_neg_one_zpow_mul]

/-- For all integers `r` and `n`,
`cos ((2 * n - 1) * arctan (φ ^ r)) = (-1) ^ (n + r + 1) * sin ((2 * n - 1) * arctan (ψ ^ r))`.
-/
theorem cos_two_mul_sub_one_arctan_goldenRatio_zpow (r n : ℤ) :
    cos ((2 * (n : ℝ) - 1) * arctan (φ ^ r)) =
      (-1 : ℝ) ^ (n + r + 1) * sin ((2 * (n : ℝ) - 1) * arctan (ψ ^ r)) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (n + r + 1) := by
    rw [← zpow_add₀ hne, show n - 1 + r = (n + r + 1) + (-2) by ring, zpow_add₀ hne]
    norm_num
  rw [arctan_goldenRatio_zpow,
    show (2 * (n : ℝ) - 1) * (π / 2 - (-1 : ℝ) ^ r * arctan (ψ ^ r)) =
      (π / 2 - (-1 : ℝ) ^ r * ((2 * (n : ℝ) - 1) * arctan (ψ ^ r))) +
        ((n - 1 : ℤ) : ℝ) * π by push_cast; ring,
    cos_add_int_mul_pi, cos_pi_div_two_sub, sin_neg_one_zpow_mul, ← mul_assoc, hsign]

/-- For all integers `r` and `n`,
`sin (2 * n * arctan (φ ^ r)) = (-1) ^ (n + r + 1) * sin (2 * n * arctan (ψ ^ r))`. -/
theorem sin_two_mul_arctan_goldenRatio_zpow (r n : ℤ) :
    sin (2 * (n : ℝ) * arctan (φ ^ r)) =
      (-1 : ℝ) ^ (n + r + 1) * sin (2 * (n : ℝ) * arctan (ψ ^ r)) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hsign : -((-1 : ℝ) ^ n * ((-1 : ℝ) ^ r * sin (2 * (n : ℝ) * arctan (ψ ^ r)))) =
      (-1 : ℝ) ^ (n + r + 1) * sin (2 * (n : ℝ) * arctan (ψ ^ r)) := by
    rw [zpow_add₀ hne, zpow_add₀ hne, zpow_one]
    ring
  rw [arctan_goldenRatio_zpow,
    show 2 * (n : ℝ) * (π / 2 - (-1 : ℝ) ^ r * arctan (ψ ^ r)) =
      (n : ℝ) * π - (-1 : ℝ) ^ r * (2 * (n : ℝ) * arctan (ψ ^ r)) by ring,
    sin_int_mul_pi_sub, sin_neg_one_zpow_mul, hsign]

/-- For all integers `r` and `n`,
`sin ((2 * n - 1) * arctan (φ ^ r)) = (-1) ^ (n - 1) * cos ((2 * n - 1) * arctan (ψ ^ r))`. -/
theorem sin_two_mul_sub_one_arctan_goldenRatio_zpow (r n : ℤ) :
    sin ((2 * (n : ℝ) - 1) * arctan (φ ^ r)) =
      (-1 : ℝ) ^ (n - 1) * cos ((2 * (n : ℝ) - 1) * arctan (ψ ^ r)) := by
  rw [arctan_goldenRatio_zpow,
    show (2 * (n : ℝ) - 1) * (π / 2 - (-1 : ℝ) ^ r * arctan (ψ ^ r)) =
      (π / 2 - (-1 : ℝ) ^ r * ((2 * (n : ℝ) - 1) * arctan (ψ ^ r))) +
        ((n - 1 : ℤ) : ℝ) * π by push_cast; ring,
    sin_add_int_mul_pi, sin_pi_div_two_sub, cos_neg_one_zpow_mul]

/-! ### Section 5, Theorem 24 and Preview 5: Parity-split alternating even-binomial sums -/

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul (pow_nonneg ha n), ih, pow_succ]

private lemma sqrt_one_add_zpow_two_mul_pow_two_mul (u : ℝ) (q : ℤ) (n : ℕ) :
    √((1 + u ^ (2 * q)) ^ (2 * n)) = (1 + u ^ (2 * q)) ^ n := by
  have hnonneg : 0 ≤ 1 + u ^ (2 * q) := by
    have hsq : u ^ (2 * q) = (u ^ q) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, show q * ((2 : ℕ) : ℤ) = 2 * q by push_cast; ring]
    rw [hsq]
    positivity
  rw [pow_mul', sqrt_sq (pow_nonneg hnonneg n)]

private lemma cos_two_mul_nat_arctan_goldenConj_zpow (q : ℤ) (n : ℕ) :
    cos (2 * (n : ℝ) * arctan (ψ ^ q)) = (-1 : ℝ) ^ n * cos (2 * (n : ℝ) * arctan (φ ^ q)) := by
  have h := cos_two_mul_arctan_goldenRatio_zpow q (n : ℤ)
  rw [Int.cast_natCast, zpow_natCast] at h
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [h, ← mul_assoc, hsq, one_mul]

private lemma one_add_goldenRatio_two_mul_of_odd {q : ℤ} (hq : Odd q) :
    1 + φ ^ (2 * q) = √5 * φ ^ q * (Int.fib q : ℝ) := by
  have h := neg_one_zpow_sub_goldenRatio_two_mul q
  rw [hq.neg_one_zpow] at h
  linarith

private lemma one_add_goldenConj_two_mul_of_odd {q : ℤ} (hq : Odd q) :
    1 + ψ ^ (2 * q) = -√5 * ψ ^ q * (Int.fib q : ℝ) := by
  have h := neg_one_zpow_sub_goldenConj_two_mul q
  rw [hq.neg_one_zpow] at h
  linarith

private lemma one_add_goldenRatio_two_mul_of_even {q : ℤ} (hq : Even q) :
    1 + φ ^ (2 * q) = φ ^ q * (Int.lucas q : ℝ) := by
  have h := neg_one_zpow_add_goldenRatio_two_mul q
  rw [hq.neg_one_zpow] at h
  linarith

private lemma one_add_goldenConj_two_mul_of_even {q : ℤ} (hq : Even q) :
    1 + ψ ^ (2 * q) = ψ ^ q * (Int.lucas q : ℝ) := by
  have h := neg_one_zpow_add_goldenConj_two_mul q
  rw [hq.neg_one_zpow] at h
  linarith

/-- Parity-split closed form for the alternating even-binomial Fibonacci sum
`∑ k ∈ Finset.Icc 0 n, (-1) ^ k * (2 * n).choose (2 * k) * Int.fib (j * (2 * r * k + s))`
in terms of `Int.fib`, `Int.lucas`, and `cos (2 * n * arctan (φ ^ (j * r)))`. -/
theorem sum_alt_choose_even_intFib (n : ℕ) (j r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      if Odd (j * r) then
        √((5 : ℝ) ^ n) * (Int.fib (j * r) : ℝ) ^ n * (Int.fib (j * r * (n : ℤ) + j * s) : ℝ) *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
      else if Even n then
        (Int.lucas (j * r) : ℝ) ^ n * (Int.fib (j * r * (n : ℤ) + j * s) : ℝ) *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
      else
        (1 / √5) * (Int.lucas (j * r) : ℝ) ^ n * (Int.lucas (j * r * (n : ℤ) + j * s) : ℝ) *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hbase := sqrt_five_mul_sum_alt_choose_two_mul_intFib j r s (2 * n) zero_lt_one 1
  simp only [Nat.mul_div_right _ two_pos, one_pow, mul_one, div_one, Nat.cast_mul,
    Nat.cast_ofNat, show 2 * j * r = 2 * (j * r) by ring] at hbase
  rw [sqrt_one_add_zpow_two_mul_pow_two_mul φ (j * r) n,
    sqrt_one_add_zpow_two_mul_pow_two_mul ψ (j * r) n,
    cos_two_mul_nat_arctan_goldenConj_zpow (j * r) n] at hbase
  have hφpow : φ ^ (j * s) * (φ ^ (j * r)) ^ n = φ ^ (j * r * (n : ℤ) + j * s) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenRatio_ne_zero, add_comm]
  have hψpow : ψ ^ (j * s) * (ψ ^ (j * r)) ^ n = ψ ^ (j * r * (n : ℤ) + j * s) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenConj_ne_zero, add_comm]
  apply mul_left_cancel₀ h5
  rw [hbase]
  by_cases ho : Odd (j * r)
  · rw [ite_eq_left ho, one_add_goldenRatio_two_mul_of_odd ho,
      one_add_goldenConj_two_mul_of_odd ho,
      sqrt_pow_eq (by positivity) n, coe_intFib_eq (j * r * (n : ℤ) + j * s)]
    have hneg5 : (-√5 : ℝ) ^ n = (-1 : ℝ) ^ n * (√5 : ℝ) ^ n := by
      rw [show (-√5 : ℝ) = (-1 : ℝ) * √5 by ring, mul_pow]
    have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      φ ^ (j * s) * (√5 * φ ^ (j * r) * (Int.fib (j * r) : ℝ)) ^ n *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) -
        ψ ^ (j * s) * (-√5 * ψ ^ (j * r) * (Int.fib (j * r) : ℝ)) ^ n *
          ((-1 : ℝ) ^ n * cos (2 * (n : ℝ) * arctan (φ ^ (j * r))))
        = (√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) -
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hneg5]
          ring
      _ = (√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
          rw [hsq, one_mul, hφpow, hψpow]
      _ = √5 * ((√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            ((φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) / √5) *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) := by
          have hdiv := mul_div_cancel₀
            (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) h5
          linear_combination -((√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) * hdiv
  · have he : Even (j * r) := Int.not_odd_iff_even.mp ho
    rw [ite_eq_right ho, one_add_goldenRatio_two_mul_of_even he,
      one_add_goldenConj_two_mul_of_even he]
    by_cases hen : Even n
    · rw [ite_eq_left hen, hen.neg_one_pow, one_mul, coe_intFib_eq (j * r * (n : ℤ) + j * s)]
      have hdiv := mul_div_cancel₀
        (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) h5
      calc
        φ ^ (j * s) * (φ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) -
          ψ ^ (j * s) * (ψ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
          = (Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) - (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [mul_pow, mul_pow]
            ring
        _ = (Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [hφpow, hψpow]
        _ = √5 * ((Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) / √5) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) := by
            linear_combination -((Int.lucas (j * r) : ℝ) ^ n *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) * hdiv
    · have hon : Odd n := Nat.not_even_iff_odd.mp hen
      rw [ite_eq_right hen, hon.neg_one_pow, neg_one_mul,
        coe_intLucas_eq' (j * r * (n : ℤ) + j * s)]
      calc
        φ ^ (j * s) * (φ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) -
          ψ ^ (j * s) * (ψ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            -cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
          = (Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) + (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [mul_pow, mul_pow]
            ring
        _ = (Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) + ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [hφpow, hψpow]
        _ = √5 * (1 / √5 * (Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) + ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) := by
            have h1 : √5 * (1 / √5) = 1 := mul_one_div_cancel h5
            linear_combination -((Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) + ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) * h1

/-- Parity-split closed form for the alternating even-binomial Lucas sum
`∑ k ∈ Finset.Icc 0 n, (-1) ^ k * (2 * n).choose (2 * k) * Int.lucas (j * (2 * r * k + s))`
in terms of `Int.fib`, `Int.lucas`, and `cos (2 * n * arctan (φ ^ (j * r)))`. -/
theorem sum_alt_choose_even_intLucas (n : ℕ) (j r s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      if Odd (j * r) then
        √((5 : ℝ) ^ n) * (Int.fib (j * r) : ℝ) ^ n *
          (Int.lucas (j * r * (n : ℤ) + j * s) : ℝ) * cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
      else if Even n then
        (Int.lucas (j * r) : ℝ) ^ n * (Int.lucas (j * r * (n : ℤ) + j * s) : ℝ) *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
      else
        √5 * (Int.lucas (j * r) : ℝ) ^ n * (Int.fib (j * r * (n : ℤ) + j * s) : ℝ) *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hbase := sum_alt_choose_two_mul_intLucas j r s (2 * n) zero_lt_one 1
  simp only [Nat.mul_div_right _ two_pos, one_pow, mul_one, div_one, Nat.cast_mul,
    Nat.cast_ofNat, show 2 * j * r = 2 * (j * r) by ring] at hbase
  rw [sqrt_one_add_zpow_two_mul_pow_two_mul φ (j * r) n,
    sqrt_one_add_zpow_two_mul_pow_two_mul ψ (j * r) n,
    cos_two_mul_nat_arctan_goldenConj_zpow (j * r) n] at hbase
  have hφpow : φ ^ (j * s) * (φ ^ (j * r)) ^ n = φ ^ (j * r * (n : ℤ) + j * s) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenRatio_ne_zero, add_comm]
  have hψpow : ψ ^ (j * s) * (ψ ^ (j * r)) ^ n = ψ ^ (j * r * (n : ℤ) + j * s) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ goldenConj_ne_zero, add_comm]
  rw [hbase]
  by_cases ho : Odd (j * r)
  · rw [ite_eq_left ho, one_add_goldenRatio_two_mul_of_odd ho,
      one_add_goldenConj_two_mul_of_odd ho,
      sqrt_pow_eq (by positivity) n, coe_intLucas_eq' (j * r * (n : ℤ) + j * s)]
    have hneg5 : (-√5 : ℝ) ^ n = (-1 : ℝ) ^ n * (√5 : ℝ) ^ n := by
      rw [show (-√5 : ℝ) = (-1 : ℝ) * √5 by ring, mul_pow]
    have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      φ ^ (j * s) * (√5 * φ ^ (j * r) * (Int.fib (j * r) : ℝ)) ^ n *
          cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) +
        ψ ^ (j * s) * (-√5 * ψ ^ (j * r) * (Int.fib (j * r) : ℝ)) ^ n *
          ((-1 : ℝ) ^ n * cos (2 * (n : ℝ) * arctan (φ ^ (j * r))))
        = (√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) +
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hneg5]
          ring
      _ = (√5 : ℝ) ^ n * (Int.fib (j * r) : ℝ) ^ n *
            (φ ^ (j * r * (n : ℤ) + j * s) + ψ ^ (j * r * (n : ℤ) + j * s)) *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
          rw [hsq, one_mul, hφpow, hψpow]
  · have he : Even (j * r) := Int.not_odd_iff_even.mp ho
    rw [ite_eq_right ho, one_add_goldenRatio_two_mul_of_even he,
      one_add_goldenConj_two_mul_of_even he]
    by_cases hen : Even n
    · rw [ite_eq_left hen, hen.neg_one_pow, one_mul, coe_intLucas_eq' (j * r * (n : ℤ) + j * s)]
      calc
        φ ^ (j * s) * (φ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) +
          ψ ^ (j * s) * (ψ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
          = (Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) + (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [mul_pow, mul_pow]
            ring
        _ = (Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) + ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [hφpow, hψpow]
    · have hon : Odd n := Nat.not_even_iff_odd.mp hen
      rw [ite_eq_right hen, hon.neg_one_pow, neg_one_mul, coe_intFib_eq (j * r * (n : ℤ) + j * s)]
      have hdiv := mul_div_cancel₀
        (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) h5
      calc
        φ ^ (j * s) * (φ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) +
          ψ ^ (j * s) * (ψ ^ (j * r) * (Int.lucas (j * r) : ℝ)) ^ n *
            -cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))
          = (Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * s) * (φ ^ (j * r)) ^ n) - (ψ ^ (j * s) * (ψ ^ (j * r)) ^ n)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [mul_pow, mul_pow]
            ring
        _ = (Int.lucas (j * r) : ℝ) ^ n *
              (φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            rw [hφpow, hψpow]
        _ = √5 * (Int.lucas (j * r) : ℝ) ^ n *
              ((φ ^ (j * r * (n : ℤ) + j * s) - ψ ^ (j * r * (n : ℤ) + j * s)) / √5) *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r))) := by
            linear_combination -((Int.lucas (j * r) : ℝ) ^ n *
              cos (2 * (n : ℝ) * arctan (φ ^ (j * r)))) * hdiv

end

end Papers.arxiv_2210_12159

end

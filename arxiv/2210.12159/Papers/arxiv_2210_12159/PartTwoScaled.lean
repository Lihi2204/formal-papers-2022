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
public import Papers.arxiv_2210_12159.PartTwo

/-!
# Binomial Summation Identities, Part 2: Scaled Odd-Index Sums

This module formalizes the remaining four theorems of Section 4 (`main.tex` lines 550–602) of
Kunle Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums*
(`arXiv:2210.12159v1`), verified under standard Lean axioms. Using Lemma 8 from `PartTwo` and the
low-degree `φ`, `ψ`, `√5` identities from `Preliminaries`, we derive parity-split closed forms for
odd-index binomial Fibonacci and Lucas sums weighted by `4 ^ k`, `4 ^ (-k)`, `9 ^ (-k)`, and
`9 ^ k`.

## Main declarations

In `namespace Papers.arxiv_2210_12159`:
* `sum_choose_two_mul_sub_one_four_pow_mul_intFib_two_mul_add`,
  `sum_choose_two_mul_sub_one_four_pow_mul_intLucas_two_mul_add`: integer `4 ^ k` sums.
* `sum_choose_two_mul_sub_one_intFib_two_mul_add_div_four_pow`,
  `sum_choose_two_mul_sub_one_intLucas_two_mul_add_div_four_pow`: real `4 ^ (-k)` sums.
* `six_mul_sum_choose_two_mul_sub_one_intFib_six_mul_add_div_nine_pow`,
  `six_mul_sum_choose_two_mul_sub_one_intLucas_six_mul_add_div_nine_pow`: real `6 * ∑ ... / 9^k`.
* `sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add`,
  `sum_choose_two_mul_sub_one_nine_pow_mul_intLucas_six_mul_add`: repaired real `9 ^ k` sums.
* `sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add_printed_counterexample`,
  `sum_choose_two_mul_sub_one_nine_pow_intLucas_six_mul_add_printed_counterexample`: witnesses at
  `n = 1, s = 0` (`72 ≠ 24` and `162 ≠ 54`) refuting the unedited displays.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 4, third Theorem** (lines 550–563):
  `sum_choose_two_mul_sub_one_four_pow_mul_intFib_two_mul_add`,
  `sum_choose_two_mul_sub_one_four_pow_mul_intLucas_two_mul_add`.
* **Section 4, fourth Theorem** (lines 564–576):
  `sum_choose_two_mul_sub_one_intFib_two_mul_add_div_four_pow`,
  `sum_choose_two_mul_sub_one_intLucas_two_mul_add_div_four_pow`.
* **Section 4, fifth Theorem** (lines 577–589):
  `six_mul_sum_choose_two_mul_sub_one_intFib_six_mul_add_div_nine_pow`,
  `six_mul_sum_choose_two_mul_sub_one_intLucas_six_mul_add_div_nine_pow`.
* **Section 4, sixth Theorem** (lines 590–602):
  `sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add`,
  `sum_choose_two_mul_sub_one_nine_pow_mul_intLucas_six_mul_add` (repaired), and the two printed
  counterexamples at `n = 1, s = 0`.

## Formalization Notes

* **Section 4, sixth Theorem** (`main.tex`, lines 590–602, `arXiv:2210.12159v1`): Substituting
  `x = j = 1` and `z = r = 3` into Lemma 8 gives
  `z ^ (2 * k - 1) = 3 ^ (2 * k - 1) = 9 ^ k / 3`, so the printed right-hand prefactor
  `2 ^ (n - 1)` is missing a factor of `3` (equivalently `9 ^ k` on the left-hand side would be
  `3 ^ (2 * k - 1) = 9 ^ k / 3`). Preserving `9 ^ k` gives `3 * 2 ^ (n - 1)` on the right; at
  `n = 1, s = 0` the unedited equations fail as `72 ≠ 24` and `162 ≠ 54`.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Shared parity-split `√5 ^ n` and golden-conjugate power helpers -/

private lemma sqrt_five_pow_even {n : ℕ} (hn : Even n) : (√5 : ℝ) ^ n = (5 : ℝ) ^ (n / 2) := by
  rcases hn with ⟨m, rfl⟩
  rw [show (m + m) / 2 = m by omega, ← two_mul, pow_mul, sq_sqrt (by norm_num)]

private lemma sqrt_five_pow_odd {n : ℕ} (hn : Odd n) :
    (√5 : ℝ) ^ n = (5 : ℝ) ^ ((n - 1) / 2) * √5 := by
  rcases hn with ⟨m, rfl⟩
  rw [show (2 * m + 1 - 1) / 2 = m by omega, pow_succ, pow_mul, sq_sqrt (by norm_num)]

private lemma sqrt_five_mul_intFib_eq (m : ℤ) : √5 * (Int.fib m : ℝ) = φ ^ m - ψ ^ m := by
  rw [coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]

private lemma sqrt_five_pow_mul_neg_one_pow_sub (n : ℕ) (m : ℤ) :
    (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * φ ^ m - ψ ^ m) =
      √5 * if Even n then (5 : ℝ) ^ (n / 2) * (Int.fib m : ℝ)
        else -((5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas m : ℝ)) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, hn.neg_one_pow, one_mul, sqrt_five_pow_even hn]
    rw [← sqrt_five_mul_intFib_eq]; ring
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp only [hn, ↓reduceIte, ho.neg_one_pow, neg_one_mul, sqrt_five_pow_odd ho, coe_intLucas_eq']
    ring

private lemma sqrt_five_pow_mul_neg_one_pow_add (n : ℕ) (m : ℤ) :
    (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * φ ^ m + ψ ^ m) =
      if Even n then (5 : ℝ) ^ (n / 2) * (Int.lucas m : ℝ)
      else -((5 : ℝ) ^ ((n + 1) / 2) * (Int.fib m : ℝ)) := by
  have hsq : √5 * √5 = (5 : ℝ) := mul_self_sqrt (by norm_num)
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, hn.neg_one_pow, one_mul, sqrt_five_pow_even hn, coe_intLucas_eq']
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    have hexp : (n + 1) / 2 = (n - 1) / 2 + 1 := by rcases ho with ⟨k, rfl⟩; omega
    simp only [hn, ↓reduceIte, ho.neg_one_pow, neg_one_mul, sqrt_five_pow_odd ho, hexp, pow_succ]
    have hsub : -φ ^ m + ψ ^ m = -(√5 * (Int.fib m : ℝ)) := by rw [sqrt_five_mul_intFib_eq]; ring
    rw [hsub]; linear_combination -((5 : ℝ) ^ ((n - 1) / 2) * (Int.fib m : ℝ)) * hsq

private lemma sqrt_five_pow_mul_sub_neg_one_pow (n : ℕ) (m : ℤ) :
    (√5 : ℝ) ^ n * (φ ^ m - (-1 : ℝ) ^ n * ψ ^ m) =
      √5 * if Even n then (5 : ℝ) ^ (n / 2) * (Int.fib m : ℝ)
        else (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas m : ℝ) := by
  have h := congrArg ((-1 : ℝ) ^ n * ·) (sqrt_five_pow_mul_neg_one_pow_sub n m)
  rcases n.even_or_odd with hn | ho
  · simp only [hn, hn.neg_one_pow, ↓reduceIte] at h ⊢; linear_combination h
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ho.neg_one_pow, ↓reduceIte] at h ⊢; linear_combination h

private lemma sqrt_five_pow_mul_add_neg_one_pow (n : ℕ) (m : ℤ) :
    (√5 : ℝ) ^ n * (φ ^ m + (-1 : ℝ) ^ n * ψ ^ m) =
      if Even n then (5 : ℝ) ^ (n / 2) * (Int.lucas m : ℝ)
      else (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib m : ℝ) := by
  have h := congrArg ((-1 : ℝ) ^ n * ·) (sqrt_five_pow_mul_neg_one_pow_add n m)
  rcases n.even_or_odd with hn | ho
  · simp only [hn, hn.neg_one_pow, ↓reduceIte] at h ⊢; linear_combination h
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ho.neg_one_pow, ↓reduceIte] at h ⊢; linear_combination h

private lemma goldenRatio_zpow_mul_goldenConj_pow (a : ℤ) (b : ℕ) :
    φ ^ a * ψ ^ b = (-1 : ℝ) ^ a * ψ ^ ((b : ℤ) - a) := by
  calc φ ^ a * ψ ^ b = φ ^ a * ψ ^ (a + ((b : ℤ) - a)) := by
        rw [← zpow_natCast, show a + ((b : ℤ) - a) = (b : ℤ) by ring]
    _ = (φ * ψ) ^ a * ψ ^ ((b : ℤ) - a) := by rw [zpow_add₀ goldenConj_ne_zero, mul_zpow]; ring
    _ = (-1 : ℝ) ^ a * ψ ^ ((b : ℤ) - a) := by rw [goldenRatio_mul_goldenConj]

private lemma goldenConj_zpow_mul_goldenRatio_pow (a : ℤ) (b : ℕ) :
    ψ ^ a * φ ^ b = (-1 : ℝ) ^ a * φ ^ ((b : ℤ) - a) := by
  calc ψ ^ a * φ ^ b = ψ ^ a * φ ^ (a + ((b : ℤ) - a)) := by
        rw [← zpow_natCast, show a + ((b : ℤ) - a) = (b : ℤ) by ring]
    _ = (φ * ψ) ^ a * φ ^ ((b : ℤ) - a) := by rw [zpow_add₀ goldenRatio_ne_zero, mul_zpow]; ring
    _ = (-1 : ℝ) ^ a * φ ^ ((b : ℤ) - a) := by rw [goldenRatio_mul_goldenConj]

private lemma neg_one_zpow_add_three (s : ℤ) : (-1 : ℝ) ^ (s + 3) = (-1 : ℝ) ^ (s + 1) := by
  rw [show s + 3 = (s + 1) + 2 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

private lemma neg_one_zpow_add_one (a : ℤ) : (-1 : ℝ) ^ (a + 1) = -(-1 : ℝ) ^ a := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

private lemma mul_sum_one_pow_eq (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    a * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * 1 ^ (n + 1 - 2 * k) * a ^ (2 * k - 1) * f k =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n.choose (2 * k - 1) : ℝ) * (a ^ 2) ^ k * f k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have ha : a * ((1 : ℝ) ^ (n + 1 - 2 * k) * a ^ (2 * k - 1)) = (a ^ 2) ^ k := by
    rw [one_pow, one_mul, mul_comm a, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
  linear_combination f k * (n.choose (2 * k - 1) : ℝ) * ha

private lemma two_mul_sum_neg_one_eq (n : ℕ) {b : ℝ} (hb : b ≠ 0) (f : ℕ → ℝ) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * b ^ (n + 1 - 2 * k) * (-1 : ℝ) ^ (2 * k - 1) * f k =
      -(2 * b ^ (n + 1) * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (f k / (b ^ 2) ^ k)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_le : 2 * k ≤ n + 1 := by omega
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hpow : (2 : ℝ) * (b ^ (n + 1 - 2 * k) * (-1 : ℝ) ^ (2 * k - 1)) =
      -(2 * b ^ (n + 1)) / (b ^ 2) ^ k := by
    rw [hodd.neg_one_pow]; apply eq_div_of_mul_eq (pow_ne_zero k (pow_ne_zero 2 hb))
    rw [show 2 * (b ^ (n + 1 - 2 * k) * (-1 : ℝ)) * (b ^ 2) ^ k =
        -(2 * (b ^ (n + 1 - 2 * k) * (b ^ 2) ^ k)) by ring,
      ← pow_mul, ← pow_add, show n + 1 - 2 * k + 2 * k = n + 1 by omega]
  linear_combination f k * (n.choose (2 * k - 1) : ℝ) * hpow

/-! ### Section 4, lines 550–563: `4 ^ k`-weighted odd-index sums over `ℤ` -/

private lemma goldenRatio_pow_four_scale (n : ℕ) (s : ℤ) :
    φ ^ (1 + s) * ((1 + φ * 2) ^ n - (1 - φ * 2) ^ n) =
      φ ^ (3 * (n : ℤ) + 1 + s) - (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * φ ^ (s + 1) := by
  rw [show 1 + φ * 2 = 1 + 2 * φ by ring, show 1 - φ * 2 = 1 - 2 * φ by ring,
    one_add_two_mul_goldenRatio, one_sub_two_mul_goldenRatio, ← pow_mul, ← zpow_natCast,
    show (-√5 : ℝ) = (-1 : ℝ) * √5 by ring, mul_pow, mul_sub, ← zpow_add₀ goldenRatio_ne_zero,
    show 1 + s + ((3 * n : ℕ) : ℤ) = 3 * (n : ℤ) + 1 + s by push_cast; ring,
    show 1 + s = s + 1 by ring]; ring

private lemma goldenConj_pow_four_scale (n : ℕ) (s : ℤ) :
    ψ ^ (1 + s) * ((1 + ψ * 2) ^ n - (1 - ψ * 2) ^ n) =
      ψ ^ (3 * (n : ℤ) + 1 + s) - (√5 : ℝ) ^ n * ψ ^ (s + 1) := by
  rw [show 1 + ψ * 2 = 1 + 2 * ψ by ring, show 1 - ψ * 2 = 1 - 2 * ψ by ring,
    one_add_two_mul_goldenConj, one_sub_two_mul_goldenConj, ← pow_mul, ← zpow_natCast, mul_sub,
    ← zpow_add₀ goldenConj_ne_zero, show 1 + s = s + 1 by ring,
    show s + 1 + ((3 * n : ℕ) : ℤ) = 3 * (n : ℤ) + 1 + s by push_cast; ring]; ring

/-- Odd-index `4 ^ k`-weighted binomial Fibonacci sum over `ℤ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * 4 ^ k * F_{2k + s}` equals
`F_{3n + 1 + s} - 5 ^ (n / 2) * F_{s + 1}` when `n` is even and
`F_{3n + 1 + s} + 5 ^ ((n - 1) / 2) * L_{s + 1}` when `n` is odd. -/
theorem sum_choose_two_mul_sub_one_four_pow_mul_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℤ) * 4 ^ k * Int.fib (2 * (k : ℤ) + s) =
      if Even n then Int.fib (3 * (n : ℤ) + 1 + s) - 5 ^ (n / 2) * Int.fib (s + 1)
      else Int.fib (3 * (n : ℤ) + 1 + s) + 5 ^ ((n - 1) / 2) * Int.lucas (s + 1) := by
  have hbase := sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 1 s n 1 2
  simp only [one_mul, mul_one, zpow_one] at hbase
  rw [mul_assoc, mul_left_comm 2 √5, mul_sum_one_pow_eq n 2, goldenRatio_pow_four_scale,
    goldenConj_pow_four_scale] at hbase
  norm_num at hbase
  have h1 := sqrt_five_mul_intFib_eq (3 * (n : ℤ) + 1 + s)
  have h2 := sqrt_five_pow_mul_neg_one_pow_sub n (s + 1)
  apply Int.cast_injective (α := ℝ)
  apply mul_left_cancel₀ (by positivity : (√5 : ℝ) ≠ 0)
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;> push_cast <;>
    linear_combination hbase - h1 - h2

/-- Odd-index `4 ^ k`-weighted binomial Lucas sum over `ℤ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * 4 ^ k * L_{2k + s}` equals
`L_{3n + 1 + s} - 5 ^ (n / 2) * L_{s + 1}` when `n` is even and
`L_{3n + 1 + s} + 5 ^ ((n + 1) / 2) * F_{s + 1}` when `n` is odd. -/
theorem sum_choose_two_mul_sub_one_four_pow_mul_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℤ) * 4 ^ k * Int.lucas (2 * (k : ℤ) + s) =
      if Even n then Int.lucas (3 * (n : ℤ) + 1 + s) - 5 ^ (n / 2) * Int.lucas (s + 1)
      else Int.lucas (3 * (n : ℤ) + 1 + s) + 5 ^ ((n + 1) / 2) * Int.fib (s + 1) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas 1 1 s n 1 2
  simp only [one_mul, mul_one, zpow_one] at hbase
  rw [mul_sum_one_pow_eq n 2, goldenRatio_pow_four_scale, goldenConj_pow_four_scale] at hbase
  norm_num at hbase
  have h1 : φ ^ (3 * (n : ℤ) + 1 + s) + ψ ^ (3 * (n : ℤ) + 1 + s) =
      (Int.lucas (3 * (n : ℤ) + 1 + s) : ℝ) := (coe_intLucas_eq' _).symm
  have h2 := sqrt_five_pow_mul_neg_one_pow_add n (s + 1)
  apply Int.cast_injective (α := ℝ)
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;> push_cast <;>
    linear_combination hbase + h1 - h2

/-! ### Section 4, lines 564–576: `4 ^ (-k)`-weighted odd-index sums over `ℝ` -/

private lemma goldenRatio_pow_div_four_scale (n : ℕ) (s : ℤ) :
    φ ^ (1 + s) * ((2 + φ * (-1)) ^ n - (2 - φ * (-1)) ^ n) =
      (-1 : ℝ) ^ (s + 1) * ψ ^ (2 * (n : ℤ) - 1 - s) -
        (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s + 1) := by
  rw [show 2 + φ * (-1) = 2 - φ by ring, show 2 - φ * (-1) = 2 + φ by ring,
    two_sub_goldenRatio, two_add_goldenRatio, ← pow_mul, mul_pow, show 1 + s = s + 1 by ring]
  have ha := goldenRatio_zpow_mul_goldenConj_pow (s + 1) (2 * n)
  have hb : φ ^ (s + 1) * φ ^ n = φ ^ ((n : ℤ) + s + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero]; ring_nf
  rw [show ((2 * n : ℕ) : ℤ) - (s + 1) = 2 * (n : ℤ) - 1 - s by push_cast; ring] at ha
  linear_combination ha - (√5 : ℝ) ^ n * hb

private lemma goldenConj_pow_div_four_scale (n : ℕ) (s : ℤ) :
    ψ ^ (1 + s) * ((2 + ψ * (-1)) ^ n - (2 - ψ * (-1)) ^ n) =
      (-1 : ℝ) ^ (s + 1) * φ ^ (2 * (n : ℤ) - 1 - s) -
        (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * ψ ^ ((n : ℤ) + s + 1) := by
  rw [show 2 + ψ * (-1) = 2 - ψ by ring, show 2 - ψ * (-1) = 2 + ψ by ring,
    two_sub_goldenConj, two_add_goldenConj, ← pow_mul, show -ψ * √5 = (-1 : ℝ) * √5 * ψ by ring,
    show 1 + s = s + 1 by ring]
  simp only [mul_pow]
  have ha := goldenConj_zpow_mul_goldenRatio_pow (s + 1) (2 * n)
  have hb : ψ ^ (s + 1) * ψ ^ n = ψ ^ ((n : ℤ) + s + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero]; ring_nf
  rw [show ((2 * n : ℕ) : ℤ) - (s + 1) = 2 * (n : ℤ) - 1 - s by push_cast; ring] at ha
  linear_combination ha - (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * hb

/-- Odd-index `4 ^ (-k)`-weighted binomial Fibonacci sum over `ℝ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * (F_{2k + s} / 4 ^ k)` equals
`1 / 2 ^ (n + 2)` times `(-1) ^ (s + 1) * F_{2n - 1 - s} + 5 ^ (n / 2) * F_{n + s + 1}` when
`n` is even and `(-1) ^ (s + 1) * F_{2n - 1 - s} + 5 ^ ((n - 1) / 2) * L_{n + s + 1}` when `n`
is odd. -/
theorem sum_choose_two_mul_sub_one_intFib_two_mul_add_div_four_pow (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * ((Int.fib (2 * (k : ℤ) + s) : ℝ) / (4 : ℝ) ^ k) =
      (1 / (2 : ℝ) ^ (n + 2)) *
        (if Even n then
          (-1 : ℝ) ^ (s + 1) * (Int.fib (2 * (n : ℤ) - 1 - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.fib ((n : ℤ) + s + 1) : ℝ)
        else
          (-1 : ℝ) ^ (s + 1) * (Int.fib (2 * (n : ℤ) - 1 - s) : ℝ) +
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas ((n : ℤ) + s + 1) : ℝ)) := by
  have hbase := sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 1 s n 2 (-1)
  simp only [one_mul, mul_one, zpow_one] at hbase
  rw [mul_assoc, mul_left_comm 2 √5, two_mul_sum_neg_one_eq n (by norm_num : (2 : ℝ) ≠ 0),
    goldenRatio_pow_div_four_scale, goldenConj_pow_div_four_scale] at hbase
  norm_num [← pow_succ'] at hbase
  have h1 := sqrt_five_mul_intFib_eq (2 * (n : ℤ) - 1 - s)
  have h2 := sqrt_five_pow_mul_sub_neg_one_pow n ((n : ℤ) + s + 1)
  apply mul_left_cancel₀ (by positivity : √5 * (2 : ℝ) ^ (n + 2) ≠ 0)
  conv_rhs =>
    rw [mul_assoc √5, ← mul_assoc ((2 : ℝ) ^ (n + 2)),
      mul_one_div_cancel (by positivity), one_mul]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;>
    linear_combination -hbase - (-1 : ℝ) ^ (s + 1) * h1 + h2

/-- Odd-index `4 ^ (-k)`-weighted binomial Lucas sum over `ℝ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * (L_{2k + s} / 4 ^ k)` equals
`1 / 2 ^ (n + 2)` times `(-1) ^ s * L_{2n - 1 - s} + 5 ^ (n / 2) * L_{n + s + 1}` when `n` is
even and `(-1) ^ s * L_{2n - 1 - s} + 5 ^ ((n + 1) / 2) * F_{n + s + 1}` when `n` is odd. -/
theorem sum_choose_two_mul_sub_one_intLucas_two_mul_add_div_four_pow (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * ((Int.lucas (2 * (k : ℤ) + s) : ℝ) / (4 : ℝ) ^ k) =
      (1 / (2 : ℝ) ^ (n + 2)) *
        (if Even n then
          (-1 : ℝ) ^ s * (Int.lucas (2 * (n : ℤ) - 1 - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas ((n : ℤ) + s + 1) : ℝ)
        else
          (-1 : ℝ) ^ s * (Int.lucas (2 * (n : ℤ) - 1 - s) : ℝ) +
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib ((n : ℤ) + s + 1) : ℝ)) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas 1 1 s n 2 (-1)
  simp only [one_mul, mul_one, zpow_one] at hbase
  rw [two_mul_sum_neg_one_eq n (by norm_num : (2 : ℝ) ≠ 0),
    goldenRatio_pow_div_four_scale, goldenConj_pow_div_four_scale] at hbase
  norm_num [← pow_succ'] at hbase
  have h1 : φ ^ (2 * (n : ℤ) - 1 - s) + ψ ^ (2 * (n : ℤ) - 1 - s) =
      (Int.lucas (2 * (n : ℤ) - 1 - s) : ℝ) := (coe_intLucas_eq' _).symm
  have h2 := sqrt_five_pow_mul_add_neg_one_pow n ((n : ℤ) + s + 1)
  have hneg := neg_one_zpow_add_one s
  apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (n + 2) ≠ 0)
  conv_rhs => rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;>
    linear_combination -hbase - (-1 : ℝ) ^ (s + 1) * h1 + h2 -
      (Int.lucas (2 * (n : ℤ) - 1 - s) : ℝ) * hneg

/-! ### Section 4, lines 577–589: `9 ^ (-k)`-weighted odd-index sums over `ℝ` -/

private lemma goldenRatio_pow_div_nine_scale (n : ℕ) (s : ℤ) :
    φ ^ (3 + s) * ((3 + φ ^ 3 * (-1)) ^ n - (3 - φ ^ 3 * (-1)) ^ n) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ (s + 1) * ψ ^ ((n : ℤ) - 3 - s) -
        (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s + 3)) := by
  rw [show 3 + φ ^ 3 * (-1) = 3 - φ ^ 3 by ring, show 3 - φ ^ 3 * (-1) = 3 + φ ^ 3 by ring,
    three_sub_goldenRatio_cubed, three_add_goldenRatio_cubed, show 3 + s = s + 3 by ring]
  simp only [mul_pow]
  have ha := goldenRatio_zpow_mul_goldenConj_pow (s + 3) n
  have hb : φ ^ (s + 3) * φ ^ n = φ ^ ((n : ℤ) + s + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero]; ring_nf
  rw [neg_one_zpow_add_three, show (n : ℤ) - (s + 3) = (n : ℤ) - 3 - s by ring] at ha
  linear_combination (2 : ℝ) ^ n * ha - (2 : ℝ) ^ n * (√5 : ℝ) ^ n * hb

private lemma goldenConj_pow_div_nine_scale (n : ℕ) (s : ℤ) :
    ψ ^ (3 + s) * ((3 + ψ ^ 3 * (-1)) ^ n - (3 - ψ ^ 3 * (-1)) ^ n) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ (s + 1) * φ ^ ((n : ℤ) - 3 - s) -
        (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * ψ ^ ((n : ℤ) + s + 3)) := by
  rw [show 3 + ψ ^ 3 * (-1) = 3 - ψ ^ 3 by ring, show 3 - ψ ^ 3 * (-1) = 3 + ψ ^ 3 by ring,
    three_sub_goldenConj_cubed, three_add_goldenConj_cubed, show 3 + s = s + 3 by ring,
    show -2 * ψ * √5 = 2 * ((-1 : ℝ) * √5 * ψ) by ring]
  simp only [mul_pow]
  have ha := goldenConj_zpow_mul_goldenRatio_pow (s + 3) n
  have hb : ψ ^ (s + 3) * ψ ^ n = ψ ^ ((n : ℤ) + s + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero]; ring_nf
  rw [neg_one_zpow_add_three, show (n : ℤ) - (s + 3) = (n : ℤ) - 3 - s by ring] at ha
  linear_combination (2 : ℝ) ^ n * ha - (2 : ℝ) ^ n * (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * hb

/-- Odd-index `9 ^ (-k)`-weighted binomial Fibonacci sum with step `6` over `ℝ`:
`6 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * (F_{6k + s} / 9 ^ k)` equals
`(2 / 3) ^ n` times `(-1) ^ (s + 1) * F_{n - 3 - s} + 5 ^ (n / 2) * F_{n + s + 3}` when `n` is
even and `(-1) ^ (s + 1) * F_{n - 3 - s} + 5 ^ ((n - 1) / 2) * L_{n + s + 3}` when `n` is odd. -/
theorem six_mul_sum_choose_two_mul_sub_one_intFib_six_mul_add_div_nine_pow (n : ℕ) (s : ℤ) :
    6 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k) =
      (2 / 3 : ℝ) ^ n *
        (if Even n then
          (-1 : ℝ) ^ (s + 1) * (Int.fib ((n : ℤ) - 3 - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.fib ((n : ℤ) + s + 3) : ℝ)
        else
          (-1 : ℝ) ^ (s + 1) * (Int.fib ((n : ℤ) - 3 - s) : ℝ) +
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas ((n : ℤ) + s + 3) : ℝ)) := by
  have hbase := sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 3 s n 3 (-1)
  simp only [one_mul, show ∀ k : ℕ, 2 * 3 * (k : ℤ) + s = 6 * (k : ℤ) + s by intro; ring] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    mul_assoc, mul_left_comm 2 √5, two_mul_sum_neg_one_eq n (by norm_num : (3 : ℝ) ≠ 0),
    goldenRatio_pow_div_nine_scale, goldenConj_pow_div_nine_scale] at hbase
  norm_num [pow_succ'] at hbase
  have h1 := sqrt_five_mul_intFib_eq ((n : ℤ) - 3 - s)
  have h2 := sqrt_five_pow_mul_sub_neg_one_pow n ((n : ℤ) + s + 3)
  have h3n : (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  apply mul_left_cancel₀ (by positivity : √5 * (3 : ℝ) ^ n ≠ 0)
  conv_rhs => rw [mul_assoc √5, ← mul_assoc ((3 : ℝ) ^ n), h3n]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;>
    linear_combination -hbase + (2 : ℝ) ^ n * (-(-1 : ℝ) ^ (s + 1) * h1 + h2)

/-- Odd-index `9 ^ (-k)`-weighted binomial Lucas sum with step `6` over `ℝ`:
`6 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * (L_{6k + s} / 9 ^ k)` equals
`(2 / 3) ^ n` times `(-1) ^ s * L_{n - 3 - s} + 5 ^ (n / 2) * L_{n + s + 3}` when `n` is even
and `(-1) ^ s * L_{n - 3 - s} + 5 ^ ((n + 1) / 2) * F_{n + s + 3}` when `n` is odd. -/
theorem six_mul_sum_choose_two_mul_sub_one_intLucas_six_mul_add_div_nine_pow (n : ℕ) (s : ℤ) :
    6 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k) =
      (2 / 3 : ℝ) ^ n *
        (if Even n then
          (-1 : ℝ) ^ s * (Int.lucas ((n : ℤ) - 3 - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas ((n : ℤ) + s + 3) : ℝ)
        else
          (-1 : ℝ) ^ s * (Int.lucas ((n : ℤ) - 3 - s) : ℝ) +
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib ((n : ℤ) + s + 3) : ℝ)) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas 1 3 s n 3 (-1)
  simp only [one_mul, show ∀ k : ℕ, 2 * 3 * (k : ℤ) + s = 6 * (k : ℤ) + s by intro; ring] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    two_mul_sum_neg_one_eq n (by norm_num : (3 : ℝ) ≠ 0),
    goldenRatio_pow_div_nine_scale, goldenConj_pow_div_nine_scale] at hbase
  norm_num [pow_succ'] at hbase
  have h1 : φ ^ ((n : ℤ) - 3 - s) + ψ ^ ((n : ℤ) - 3 - s) =
      (Int.lucas ((n : ℤ) - 3 - s) : ℝ) := (coe_intLucas_eq' _).symm
  have h2 := sqrt_five_pow_mul_add_neg_one_pow n ((n : ℤ) + s + 3)
  have hneg := neg_one_zpow_add_one s
  have h3n : (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  apply mul_left_cancel₀ (by positivity : (3 : ℝ) ^ n ≠ 0)
  conv_rhs => rw [← mul_assoc, h3n]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;>
    linear_combination -hbase + (2 : ℝ) ^ n *
      (-(-1 : ℝ) ^ (s + 1) * h1 + h2 - (Int.lucas ((n : ℤ) - 3 - s) : ℝ) * hneg)

/-! ### Section 4, lines 590–602: Repaired `9 ^ k`-weighted odd-index sums and counterexamples -/

private lemma goldenRatio_pow_nine_scale (n : ℕ) (s : ℤ) :
    φ ^ (3 + s) * ((1 + φ ^ 3 * 3) ^ n - (1 - φ ^ 3 * 3) ^ n) =
      (2 : ℝ) ^ n * (φ ^ (4 * (n : ℤ) + 3 + s) -
        (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * φ ^ (2 * (n : ℤ) + s + 3)) := by
  rw [show 1 + φ ^ 3 * 3 = 1 + 3 * φ ^ 3 by ring, show 1 - φ ^ 3 * 3 = 1 - 3 * φ ^ 3 by ring,
    one_add_three_mul_goldenRatio_cubed, one_sub_three_mul_goldenRatio_cubed,
    show -2 * φ ^ 2 * √5 = 2 * ((-1 : ℝ) * √5 * φ ^ 2) by ring]
  simp only [mul_pow, ← pow_mul]
  have ha : φ ^ (3 + s) * φ ^ (4 * n) = φ ^ (4 * (n : ℤ) + 3 + s) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero]; push_cast; ring_nf
  have hb : φ ^ (3 + s) * φ ^ (2 * n) = φ ^ (2 * (n : ℤ) + s + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero]; push_cast; ring_nf
  linear_combination (2 : ℝ) ^ n * ha - (2 : ℝ) ^ n * (-1 : ℝ) ^ n * (√5 : ℝ) ^ n * hb

private lemma goldenConj_pow_nine_scale (n : ℕ) (s : ℤ) :
    ψ ^ (3 + s) * ((1 + ψ ^ 3 * 3) ^ n - (1 - ψ ^ 3 * 3) ^ n) =
      (2 : ℝ) ^ n *
        (ψ ^ (4 * (n : ℤ) + 3 + s) - (√5 : ℝ) ^ n * ψ ^ (2 * (n : ℤ) + s + 3)) := by
  rw [show 1 + ψ ^ 3 * 3 = 1 + 3 * ψ ^ 3 by ring, show 1 - ψ ^ 3 * 3 = 1 - 3 * ψ ^ 3 by ring,
    one_add_three_mul_goldenConj_cubed, one_sub_three_mul_goldenConj_cubed,
    show 2 * ψ ^ 2 * √5 = 2 * (√5 * ψ ^ 2) by ring]
  simp only [mul_pow, ← pow_mul]
  have ha : ψ ^ (3 + s) * ψ ^ (4 * n) = ψ ^ (4 * (n : ℤ) + 3 + s) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero]; push_cast; ring_nf
  have hb : ψ ^ (3 + s) * ψ ^ (2 * n) = ψ ^ (2 * (n : ℤ) + s + 3) := by
    rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero]; push_cast; ring_nf
  linear_combination (2 : ℝ) ^ n * ha - (2 : ℝ) ^ n * (√5 : ℝ) ^ n * hb

private lemma two_mul_two_zpow_sub_one_eq (n : ℕ) :
    (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_natCast]; ring

/-- Repaired odd-index `9 ^ k`-weighted binomial Fibonacci sum with step `6` over `ℝ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * 9 ^ k * F_{6k + s}` equals
`3 * 2 ^ (n - 1)` times `F_{4n + 3 + s} - 5 ^ (n / 2) * F_{2n + s + 3}` when `n` is even and
`F_{4n + 3 + s} + 5 ^ ((n - 1) / 2) * L_{2n + s + 3}` when `n` is odd. -/
theorem sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (9 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      3 * (2 : ℝ) ^ ((n : ℤ) - 1) *
        (if Even n then
          (Int.fib (4 * (n : ℤ) + 3 + s) : ℝ) -
            (5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s + 3) : ℝ)
        else
          (Int.fib (4 * (n : ℤ) + 3 + s) : ℝ) +
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s + 3) : ℝ)) := by
  have hbase := congrArg (3 * ·) (sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 3 s n 1 3)
  simp only [one_mul, show ∀ k : ℕ, 2 * 3 * (k : ℤ) + s = 6 * (k : ℤ) + s by intro; ring] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    show ∀ u : ℝ, 3 * (2 * √5 * u) = 2 * √5 * (3 * u) by intro; ring,
    mul_sum_one_pow_eq n 3, goldenRatio_pow_nine_scale, goldenConj_pow_nine_scale] at hbase
  norm_num at hbase
  have h1 := sqrt_five_mul_intFib_eq (4 * (n : ℤ) + 3 + s)
  have h2 := sqrt_five_pow_mul_neg_one_pow_sub n (2 * (n : ℤ) + s + 3)
  have hpow : (2 : ℝ) * √5 * (3 * (2 : ℝ) ^ ((n : ℤ) - 1)) = 3 * √5 * (2 : ℝ) ^ n := by
    rw [← two_mul_two_zpow_sub_one_eq n]; ring
  apply mul_left_cancel₀ (by positivity : 2 * √5 ≠ 0)
  conv_rhs => rw [← mul_assoc, hpow]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2 ⊢ <;>
    linear_combination hbase - 3 * (2 : ℝ) ^ n * (h1 + h2)

/-- Repaired odd-index `9 ^ k`-weighted binomial Lucas sum with step `6` over `ℝ`:
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * 9 ^ k * L_{6k + s}` equals
`3 * 2 ^ (n - 1)` times `L_{4n + 3 + s} - 5 ^ (n / 2) * L_{2n + s + 3}` when `n` is even and
`L_{4n + 3 + s} + 5 ^ ((n + 1) / 2) * F_{2n + s + 3}` when `n` is odd. -/
theorem sum_choose_two_mul_sub_one_nine_pow_mul_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (9 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      3 * (2 : ℝ) ^ ((n : ℤ) - 1) *
        (if Even n then
          (Int.lucas (4 * (n : ℤ) + 3 + s) : ℝ) -
            (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s + 3) : ℝ)
        else
          (Int.lucas (4 * (n : ℤ) + 3 + s) : ℝ) +
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s + 3) : ℝ)) := by
  have hbase := congrArg (3 * ·) (two_mul_sum_choose_two_mul_sub_one_intLucas 1 3 s n 1 3)
  simp only [one_mul, show ∀ k : ℕ, 2 * 3 * (k : ℤ) + s = 6 * (k : ℤ) + s by intro; ring] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    show ∀ u : ℝ, 3 * (2 * u) = 2 * (3 * u) by intro; ring,
    mul_sum_one_pow_eq n 3, goldenRatio_pow_nine_scale, goldenConj_pow_nine_scale] at hbase
  norm_num at hbase
  have h1 : φ ^ (4 * (n : ℤ) + 3 + s) + ψ ^ (4 * (n : ℤ) + 3 + s) =
      (Int.lucas (4 * (n : ℤ) + 3 + s) : ℝ) := (coe_intLucas_eq' _).symm
  have h2s := sqrt_five_pow_mul_neg_one_pow_add n (2 * (n : ℤ) + s + 3)
  have hpow : (2 : ℝ) * (3 * (2 : ℝ) ^ ((n : ℤ) - 1)) = 3 * (2 : ℝ) ^ n := by
    rw [← two_mul_two_zpow_sub_one_eq n]; ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  conv_rhs => rw [← mul_assoc, hpow]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at h2s ⊢ <;>
    linear_combination hbase + 3 * (2 : ℝ) ^ n * (h1 - h2s)

private lemma intLucas_eval : Int.lucas 5 = 11 ∧ Int.lucas 6 = 18 ∧ Int.lucas 7 = 29 := by
  have h3 : Int.lucas 3 = 4 := by simpa [Int.lucas_one, Int.lucas_two] using Int.lucas_add_two 1
  have h4 : Int.lucas 4 = 7 := by simpa [Int.lucas_two, h3] using Int.lucas_add_two 2
  have h5 : Int.lucas 5 = 11 := by simpa [h3, h4] using Int.lucas_add_two 3
  have h6 : Int.lucas 6 = 18 := by simpa [h4, h5] using Int.lucas_add_two 4
  exact ⟨h5, h6, by simpa [h5, h6] using Int.lucas_add_two 5⟩

/-- Counterexample refuting the unedited `9 ^ k` Fibonacci display at `n = 1, s = 0`, where the
left-hand side equals `72` and the unedited right-hand side equals `24`. -/
theorem sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add_printed_counterexample :
    ∃ (n : ℕ) (s : ℤ),
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (9 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) ≠
        (2 : ℝ) ^ ((n : ℤ) - 1) *
          (if Even n then
            (Int.fib (4 * (n : ℤ) + 3 + s) : ℝ) -
              (5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s + 3) : ℝ)
          else
            (Int.fib (4 * (n : ℤ) + 3 + s) : ℝ) +
              (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s + 3) : ℝ)) := by
  refine ⟨1, 0, ?_⟩
  rw [show Finset.Icc 1 ((1 + 1) / 2) = {1} by decide]
  norm_num [show Int.fib 6 = 8 by decide, show Int.fib 7 = 13 by decide, intLucas_eval.1]

/-- Counterexample refuting the unedited `9 ^ k` Lucas display at `n = 1, s = 0`, where the
left-hand side equals `162` and the unedited right-hand side equals `54`. -/
theorem sum_choose_two_mul_sub_one_nine_pow_intLucas_six_mul_add_printed_counterexample :
    ∃ (n : ℕ) (s : ℤ),
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (9 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) ≠
        (2 : ℝ) ^ ((n : ℤ) - 1) *
          (if Even n then
            (Int.lucas (4 * (n : ℤ) + 3 + s) : ℝ) -
              (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s + 3) : ℝ)
          else
            (Int.lucas (4 * (n : ℤ) + 3 + s) : ℝ) +
              (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s + 3) : ℝ)) := by
  refine ⟨1, 0, ?_⟩
  rw [show Finset.Icc 1 ((1 + 1) / 2) = {1} by decide]
  norm_num [intLucas_eval.2.1, intLucas_eval.2.2, show Int.fib 5 = 5 by decide]

end Papers.arxiv_2210_12159

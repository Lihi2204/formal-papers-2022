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
public import Papers.arxiv_2210_12159.PartOne

/-!
# Binomial Summation Identities, Part 1 (Scaled Sums)

This module formalizes Section 3 (lines 366–458) and Section 1 Preview 4 (lines 114–116) of
Kunle Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums*
(`arXiv:2210.12159v1`), under standard Lean axioms.

## Main declarations

* `sum_choose_two_mul_five_pow_intFib_six_mul_add`,
  `sum_choose_two_mul_five_pow_intLucas_six_mul_add`,
  `sum_two_mul_choose_two_mul_five_pow_intFib_six_mul_add`,
  `sum_two_mul_choose_two_mul_five_pow_intLucas_six_mul_add`: `5 ^ k`-weighted `6 * k + s`
  identities and even-index corollaries.
* `two_mul_sum_two_mul_choose_two_mul_div_five_pow_intFib_six_mul_add`,
  `two_mul_sum_two_mul_choose_two_mul_div_five_pow_intLucas_six_mul_add`,
  `eight_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intFib_six_mul_add`,
  `two_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intLucas_six_mul_add`: `5 ^ (-k)`
  sums,
  with `0 < n` for `2 * n - 1` and `n = 0` counterexamples `...intFib_zero_counterexample` and
  `...intLucas_zero_counterexample`.
* `two_mul_sum_choose_two_mul_four_pow_intFib_two_mul_add`,
  `two_mul_sum_choose_two_mul_four_pow_intLucas_two_mul_add`: `4 ^ k`-weighted `2 * k + s` sums
  over `ℤ`.
* `sum_choose_two_mul_two_pow_mul_intFib_two_mul_add`,
  `sum_choose_two_mul_two_pow_mul_intLucas_two_mul_add`,
  `sum_choose_two_mul_div_four_pow_intFib_two_mul_add`,
  `sum_choose_two_mul_div_four_pow_intLucas_two_mul_add`: `2 ^ (n - 2 * k + 1)` over `ℤ` and
  `4 ^ (-k)` `2 * k + s` identities over `ℝ`.
* `two_mul_sum_choose_two_mul_div_nine_pow_intFib_six_mul_add`,
  `two_mul_sum_choose_two_mul_div_nine_pow_intLucas_six_mul_add`,
  `sum_choose_two_mul_nine_pow_intFib_six_mul_add`,
  `sum_choose_two_mul_nine_pow_intLucas_six_mul_add`: `9 ^ (-k)` and `9 ^ k` `6 * k + s` sums.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`): Section 1 Preview 4
(lines 114–116) and Section 3 (lines 366–458), including `\label{eq.a02pcu8}`,
`\label{eq.d68cj51}`–`\label{eq.x1whoqn}`, and `\label{thm.gybpu6k}`.

## Formalization Notes

* **Theorem `\label{eq.fbeis5t}` and `\label{eq.x1whoqn}`** (`main.tex`, lines 386, 390–391,
  `arXiv:2210.12159v1`): Stated for all non-negative integers `n`, both `2 * n - 1` identities fail
  at `n = 0` (`s = 1` gives `8 ≠ 0` in `\label{eq.fbeis5t}` and `2 ≠ -5 / 2` with
  `(4 / 5) ^ ((n : ℤ) - 1)` in `\label{eq.x1whoqn}`). Both hold for all `0 < n`.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Private golden-ratio and parity helpers -/

private lemma sqrt_five_mul_coe_intFib (m : ℤ) : √5 * (Int.fib m : ℝ) = φ ^ m - ψ ^ m := by
  rw [coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]

private lemma goldenRatio_zpow_mul_pow (s : ℤ) (m : ℕ) : φ ^ s * φ ^ m = φ ^ ((m : ℤ) + s) := by
  rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero, add_comm]

private lemma goldenConj_zpow_mul_pow (s : ℤ) (m : ℕ) : ψ ^ s * ψ ^ m = ψ ^ ((m : ℤ) + s) := by
  rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero, add_comm]

private lemma goldenRatio_sub_goldenConj_swap_zpow (s : ℤ) (m : ℕ) :
    φ ^ s * ψ ^ m - ψ ^ s * φ ^ m =
      (-1 : ℝ) ^ (s + 1) * (√5 * (Int.fib ((m : ℤ) - s) : ℝ)) := by
  have h1 : φ ^ s * ψ ^ m = (-1 : ℝ) ^ s * ψ ^ ((m : ℤ) - s) := by
    rw [← zpow_natCast ψ]; nth_rw 1 [show (m : ℤ) = s + ((m : ℤ) - s) by ring]
    rw [zpow_add₀ goldenConj_ne_zero, ← mul_assoc, ← mul_zpow, goldenRatio_mul_goldenConj]
  have h2 : ψ ^ s * φ ^ m = (-1 : ℝ) ^ s * φ ^ ((m : ℤ) - s) := by
    rw [← zpow_natCast φ]; nth_rw 1 [show (m : ℤ) = s + ((m : ℤ) - s) by ring]
    rw [zpow_add₀ goldenRatio_ne_zero, ← mul_assoc, ← mul_zpow, mul_comm ψ φ,
      goldenRatio_mul_goldenConj]
  rw [h1, h2, sqrt_five_mul_coe_intFib, show (-1 : ℝ) ^ (s + 1) = -(-1 : ℝ) ^ s by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num]
  ring

private lemma goldenRatio_add_goldenConj_swap_zpow (s : ℤ) (m : ℕ) :
    φ ^ s * ψ ^ m + ψ ^ s * φ ^ m = (-1 : ℝ) ^ s * (Int.lucas ((m : ℤ) - s) : ℝ) := by
  have h1 : φ ^ s * ψ ^ m = (-1 : ℝ) ^ s * ψ ^ ((m : ℤ) - s) := by
    rw [← zpow_natCast ψ]; nth_rw 1 [show (m : ℤ) = s + ((m : ℤ) - s) by ring]
    rw [zpow_add₀ goldenConj_ne_zero, ← mul_assoc, ← mul_zpow, goldenRatio_mul_goldenConj]
  have h2 : ψ ^ s * φ ^ m = (-1 : ℝ) ^ s * φ ^ ((m : ℤ) - s) := by
    rw [← zpow_natCast φ]; nth_rw 1 [show (m : ℤ) = s + ((m : ℤ) - s) by ring]
    rw [zpow_add₀ goldenRatio_ne_zero, ← mul_assoc, ← mul_zpow, mul_comm ψ φ,
      goldenRatio_mul_goldenConj]
  rw [h1, h2, coe_intLucas_eq']; ring

private lemma two_zpow_sub_one_mul_two (n : ℕ) : (2 : ℝ) ^ ((n : ℤ) - 1) * 2 = (2 : ℝ) ^ n := by
  rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel, zpow_natCast]

private lemma sqrt_five_pow_two_mul (k : ℕ) : (√5 : ℝ) ^ (2 * k) = (5 : ℝ) ^ k := by
  rw [pow_mul]; norm_num

private lemma mul_sum_choose_two_mul_div_sq_pow {c d : ℝ} (hd : d = c ^ 2) (hc : c ≠ 0)
    (n : ℕ) (f : ℕ → ℝ) :
    c ^ n * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (f k / d ^ k) =
      ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * c ^ (n - 2 * k) * f k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hdk : d ^ k = c ^ (2 * k) := by rw [hd, ← pow_mul]
  have hcn : c ^ n = c ^ (n - 2 * k) * c ^ (2 * k) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hc2k : c ^ (2 * k) ≠ 0 := pow_ne_zero _ hc
  rw [hdk, mul_left_comm, hcn]; field_simp [hc2k]

private lemma sqrt_five_pow_of_even {n : ℕ} (hn : Even n) : (√5 : ℝ) ^ n = (5 : ℝ) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hn; rw [show m + m = 2 * m by omega, show 2 * m / 2 = m by omega, pow_mul]
  norm_num

private lemma neg_sqrt_five_pow_of_even {n : ℕ} (hn : Even n) :
    (-√5 : ℝ) ^ n = (5 : ℝ) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hn; rw [show m + m = 2 * m by omega, show 2 * m / 2 = m by omega, pow_mul]
  norm_num

private lemma sqrt_five_pow_of_odd {n : ℕ} (hn : Odd n) :
    (√5 : ℝ) ^ n = √5 * (5 : ℝ) ^ ((n - 1) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega, pow_succ', pow_mul]
  norm_num

private lemma neg_sqrt_five_pow_of_odd {n : ℕ} (hn : Odd n) :
    (-√5 : ℝ) ^ n = -√5 * (5 : ℝ) ^ ((n - 1) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega, pow_succ', pow_mul]
  norm_num

private lemma sqrt_five_sq_mul_pow_odd {n : ℕ} (ho : Odd n) :
    √5 * √5 * (5 : ℝ) ^ ((n - 1) / 2) = (5 : ℝ) ^ ((n + 1) / 2) := by
  obtain ⟨m, rfl⟩ := ho
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, mul_self_sqrt (by norm_num), pow_succ']

private lemma neg_sqrt_five_pow_sub_sqrt_five_pow_fib (n : ℕ) (a : ℤ) :
    (-√5 : ℝ) ^ n * φ ^ a - (√5 : ℝ) ^ n * ψ ^ a =
      √5 * if Even n then (5 : ℝ) ^ (n / 2) * (Int.fib a : ℝ)
        else -((5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas a : ℝ)) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, neg_sqrt_five_pow_of_even hn, sqrt_five_pow_of_even hn]
    rw [← mul_sub, ← sqrt_five_mul_coe_intFib]; ring
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp only [hn, ↓reduceIte, neg_sqrt_five_pow_of_odd ho, sqrt_five_pow_of_odd ho]
    rw [coe_intLucas_eq']; ring

private lemma neg_sqrt_five_pow_add_sqrt_five_pow_lucas (n : ℕ) (a : ℤ) :
    (-√5 : ℝ) ^ n * φ ^ a + (√5 : ℝ) ^ n * ψ ^ a =
      if Even n then (5 : ℝ) ^ (n / 2) * (Int.lucas a : ℝ)
      else -((5 : ℝ) ^ ((n + 1) / 2) * (Int.fib a : ℝ)) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, neg_sqrt_five_pow_of_even hn, sqrt_five_pow_of_even hn]
    rw [← mul_add, ← coe_intLucas_eq']
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp only [hn, ↓reduceIte, neg_sqrt_five_pow_of_odd ho, sqrt_five_pow_of_odd ho]
    rw [← sqrt_five_sq_mul_pow_odd ho, show √5 * √5 * (5 : ℝ) ^ ((n - 1) / 2) *
      (Int.fib a : ℝ) = √5 * (5 : ℝ) ^ ((n - 1) / 2) * (√5 * (Int.fib a : ℝ)) by ring,
      sqrt_five_mul_coe_intFib]; ring

private lemma sqrt_five_pow_mul_fib_parity (n : ℕ) (a : ℤ) :
    (√5 : ℝ) ^ n * (φ ^ a - (-1 : ℝ) ^ n * ψ ^ a) =
      √5 * if Even n then (5 : ℝ) ^ (n / 2) * (Int.fib a : ℝ)
        else (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas a : ℝ) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, sqrt_five_pow_of_even hn, hn.neg_one_pow, one_mul]
    rw [← sqrt_five_mul_coe_intFib]; ring
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp only [hn, ↓reduceIte, sqrt_five_pow_of_odd ho, ho.neg_one_pow, neg_one_mul,
      sub_neg_eq_add]
    rw [coe_intLucas_eq']; ring

private lemma sqrt_five_pow_mul_lucas_parity (n : ℕ) (a : ℤ) :
    (√5 : ℝ) ^ n * (φ ^ a + (-1 : ℝ) ^ n * ψ ^ a) =
      if Even n then (5 : ℝ) ^ (n / 2) * (Int.lucas a : ℝ)
      else (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib a : ℝ) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, sqrt_five_pow_of_even hn, hn.neg_one_pow, one_mul]
    rw [← coe_intLucas_eq']
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp only [hn, ↓reduceIte, sqrt_five_pow_of_odd ho, ho.neg_one_pow, neg_one_mul,
      ← sub_eq_add_neg]
    rw [← sqrt_five_mul_coe_intFib]
    linear_combination (Int.fib a : ℝ) * sqrt_five_sq_mul_pow_odd ho

/-! ### `5 ^ k`-weighted `6 * k + s` binomial sums and corollaries -/

private lemma five_pow_six_mul_golden_rhs (n : ℕ) (s : ℤ) :
    φ ^ s * ((1 + φ ^ (3 : ℤ) * √5) ^ n + (1 - φ ^ (3 : ℤ) * √5) ^ n) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n * φ ^ (2 * (n : ℤ) + s) +
        (-1 : ℝ) ^ n * φ ^ (3 * (n : ℤ) + s)) ∧
    ψ ^ s * ((1 + ψ ^ (3 : ℤ) * √5) ^ n + (1 - ψ ^ (3 : ℤ) * √5) ^ n) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ψ ^ (2 * (n : ℤ) + s) +
        (-1 : ℝ) ^ n * ψ ^ (3 * (n : ℤ) + s)) := by
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hm2 : (-2 : ℝ) ^ n = (2 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_⟩
  · rw [show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, one_add_goldenRatio_cubed_mul_sqrt_five,
      one_sub_goldenRatio_cubed_mul_sqrt_five, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add,
      mul_left_comm (φ ^ s) _ (φ ^ (2 * n)), mul_left_comm (φ ^ s) _ (φ ^ (3 * n)),
      goldenRatio_zpow_mul_pow, goldenRatio_zpow_mul_pow, h4, hm2]; push_cast; ring
  · rw [show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast, one_add_goldenConj_cubed_mul_sqrt_five,
      one_sub_goldenConj_cubed_mul_sqrt_five, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add,
      mul_left_comm (ψ ^ s) _ (ψ ^ (2 * n)), mul_left_comm (ψ ^ s) _ (ψ ^ (3 * n)),
      goldenConj_zpow_mul_pow, goldenConj_zpow_mul_pow, h4, hm2]; push_cast; ring

/-- Step `6 * k + s` binomial Fibonacci sum with weight `5 ^ k`. -/
theorem sum_choose_two_mul_five_pow_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.fib (3 * (n : ℤ) + s) : ℝ)) := by
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s n 1 √5
  simp only [one_pow, one_mul, mul_one, sqrt_five_pow_two_mul,
    show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := five_pow_six_mul_golden_rhs n s; rw [hφ, hψ] at h
  have hfact : 2 * √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
      (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      2 * √5 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((2 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + s) : ℝ) +
        (-1 : ℝ) ^ n * (Int.fib (3 * (n : ℤ) + s) : ℝ))) := by
    rw [h, show 2 * √5 * ((2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.fib (3 * (n : ℤ) + s) : ℝ))) =
        ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * ((2 : ℝ) ^ n * (√5 * (Int.fib (2 * (n : ℤ) + s) : ℝ)) +
          (-1 : ℝ) ^ n * (√5 * (Int.fib (3 * (n : ℤ) + s) : ℝ))) by ring,
      two_zpow_sub_one_mul_two, sqrt_five_mul_coe_intFib, sqrt_five_mul_coe_intFib]; ring
  exact mul_left_cancel₀ (by positivity : 2 * √5 ≠ 0) hfact

/-- Step `6 * k + s` binomial Lucas sum with weight `5 ^ k`. -/
theorem sum_choose_two_mul_five_pow_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + s) : ℝ)) := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s n 1 √5
  simp only [one_pow, one_mul, mul_one, sqrt_five_pow_two_mul,
    show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := five_pow_six_mul_golden_rhs n s; rw [hφ, hψ] at h
  have hfact : 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      (n.choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      2 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + s) : ℝ) +
        (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + s) : ℝ))) := by
    rw [h, show 2 * ((2 : ℝ) ^ ((n : ℤ) - 1) *
        ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + s) : ℝ))) =
        ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * ((2 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + s) : ℝ) +
          (-1 : ℝ) ^ n * (Int.lucas (3 * (n : ℤ) + s) : ℝ)) by ring,
      two_zpow_sub_one_mul_two, coe_intLucas_eq', coe_intLucas_eq']; ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hfact

/-- Even-index specialization of `sum_choose_two_mul_five_pow_intFib_six_mul_add`. -/
theorem sum_two_mul_choose_two_mul_five_pow_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) *
        ((4 : ℝ) ^ n * (Int.fib (4 * (n : ℤ) + s) : ℝ) + (Int.fib (6 * (n : ℤ) + s) : ℝ)) := by
  have h := sum_choose_two_mul_five_pow_intFib_six_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show 2 * (2 * (n : ℤ)) + s = 4 * (n : ℤ) + s by ring,
    show 3 * (2 * (n : ℤ)) + s = 6 * (n : ℤ) + s by ring,
    show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul] at h
  exact h

/-- Even-index specialization of `sum_choose_two_mul_five_pow_intLucas_six_mul_add`. -/
theorem sum_two_mul_choose_two_mul_five_pow_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) *
        ((4 : ℝ) ^ n * (Int.lucas (4 * (n : ℤ) + s) : ℝ) +
          (Int.lucas (6 * (n : ℤ) + s) : ℝ)) := by
  have h := sum_choose_two_mul_five_pow_intLucas_six_mul_add (2 * n) s
  rw [show (2 * n) / 2 = n by omega, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show 2 * (2 * (n : ℤ)) + s = 4 * (n : ℤ) + s by ring,
    show 3 * (2 * (n : ℤ)) + s = 6 * (n : ℤ) + s by ring,
    show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul] at h
  exact h

/-! ### `5 ^ (-k)`-weighted `6 * k + s` binomial sums (`\label{eq.d68cj51}`–`\label{eq.x1whoqn}`) -/

private lemma sqrt_five_pow_six_mul_golden_rhs (n : ℕ) (s : ℤ) :
    φ ^ s * ((√5 + φ ^ (3 : ℤ)) ^ n + (√5 - φ ^ (3 : ℤ)) ^ n) =
      (4 : ℝ) ^ n * φ ^ ((n : ℤ) + s) + (-2 : ℝ) ^ n * φ ^ s ∧
    ψ ^ s * ((√5 + ψ ^ (3 : ℤ)) ^ n + (√5 - ψ ^ (3 : ℤ)) ^ n) =
      (4 : ℝ) ^ n * (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s) +
        (-2 : ℝ) ^ n * (-1 : ℝ) ^ n * ψ ^ s := by
  refine ⟨?_, ?_⟩
  · rw [show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, sqrt_five_add_goldenRatio_cubed,
      sqrt_five_sub_goldenRatio_cubed, mul_pow, mul_add, mul_left_comm (φ ^ s) _ (φ ^ n),
      goldenRatio_zpow_mul_pow]; ring
  · rw [show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast, sqrt_five_add_goldenConj_cubed,
      sqrt_five_sub_goldenConj_cubed, show (-4 * ψ : ℝ) = (-1) * 4 * ψ by ring,
      show (2 : ℝ) = (-1) * (-2) by norm_num, mul_pow, mul_pow, mul_pow, mul_add,
      mul_left_comm (ψ ^ s) _ (ψ ^ n), goldenConj_zpow_mul_pow]; ring

private lemma sum_Icc_zero_eq_sum_Icc_zero_sub_one {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 0 n, ((2 * n - 1).choose (2 * k) : ℝ) * f k =
      ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℝ) * f k := by
  have hsub : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsub, Finset.sum_insert (by simp; omega),
    Nat.choose_eq_zero_of_lt (by omega : 2 * n - 1 < 2 * n), Nat.cast_zero, zero_mul, zero_add]

/-- Even-index `5 ^ (-k)`-weighted `6 * k + s` Fibonacci sum. -/
theorem two_mul_sum_two_mul_choose_two_mul_div_five_pow_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) =
      (4 / 5 : ℝ) ^ n * ((4 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + s) : ℝ) + (Int.fib s : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h5n : (5 : ℝ) ^ n ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s (2 * n) √5 1
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := sqrt_five_pow_six_mul_golden_rhs (2 * n) s
  rw [hφ, hψ, show (2 * n) / 2 = n by omega,
    show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, mul_one,
    show (4 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * (4 : ℝ) ^ n by rw [two_mul, pow_add],
    show (-2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (5 : ℝ) = √5 ^ 2) h5
    (2 * n) (fun k ↦ (Int.fib (6 * (k : ℤ) + s) : ℝ))
  rw [show (2 * n) / 2 = n by omega, sqrt_five_pow_two_mul] at hlhs
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h5n]; apply mul_left_cancel₀ h5
  rw [show √5 * ((2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) *
      ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) * (5 : ℝ) ^ n) =
      2 * √5 * ((5 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) *
        ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) by ring,
    hlhs, h, show √5 * ((4 : ℝ) ^ n * ((4 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) + s) : ℝ) +
      (Int.fib s : ℝ))) = (4 : ℝ) ^ n * ((4 : ℝ) ^ n * (√5 * (Int.fib (2 * (n : ℤ) + s) : ℝ)) +
      √5 * (Int.fib s : ℝ)) by ring,
    sqrt_five_mul_coe_intFib, sqrt_five_mul_coe_intFib]; ring

/-- Even-index `5 ^ (-k)`-weighted `6 * k + s` Lucas sum. -/
theorem two_mul_sum_two_mul_choose_two_mul_div_five_pow_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) =
      (4 / 5 : ℝ) ^ n * ((4 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) + s) : ℝ) + (Int.lucas s : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h5n : (5 : ℝ) ^ n ≠ 0 := by positivity
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s (2 * n) √5 1
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := sqrt_five_pow_six_mul_golden_rhs (2 * n) s
  rw [hφ, hψ, show (2 * n) / 2 = n by omega,
    show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, mul_one,
    show (4 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * (4 : ℝ) ^ n by rw [two_mul, pow_add],
    show (-2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (5 : ℝ) = √5 ^ 2) h5
    (2 * n) (fun k ↦ (Int.lucas (6 * (k : ℤ) + s) : ℝ))
  rw [show (2 * n) / 2 = n by omega, sqrt_five_pow_two_mul] at hlhs
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h5n]
  rw [show (2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) *
      ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) * (5 : ℝ) ^ n =
      2 * ((5 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) *
        ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) by ring,
    hlhs, h, coe_intLucas_eq' (2 * (n : ℤ) + s), coe_intLucas_eq' s]; ring

/-- Odd-index `5 ^ (-k)`-weighted `6 * k + s` Fibonacci sum for `0 < n`. -/
theorem eight_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intFib_six_mul_add
    {n : ℕ} (hn : 0 < n) (s : ℤ) :
    8 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n - 1).choose (2 * k) : ℝ) * ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) =
      (4 / 5 : ℝ) ^ n *
        ((4 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) - 1 + s) : ℝ) - 2 * (Int.lucas s : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h5n : (5 : ℝ) ^ n ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s (2 * n - 1) √5 1
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := sqrt_five_pow_six_mul_golden_rhs (2 * n - 1) s
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hpow4 : 4 * (4 : ℝ) ^ (2 * n - 1) = (4 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), two_mul, pow_add]
  have hpow2 : 4 * (-2 : ℝ) ^ (2 * n - 1) = -(2 * (4 : ℝ) ^ n) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ', pow_mul]
    have h4n : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    norm_num; linear_combination -2 * h4n
  rw [hφ, hψ, show (2 * n - 1) / 2 = n - 1 by omega,
    show ((2 * n - 1 : ℕ) : ℤ) + s = 2 * (n : ℤ) - 1 + s by omega, hodd.neg_one_pow] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (5 : ℝ) = √5 ^ 2) h5
    (2 * n - 1) (fun k ↦ (Int.fib (6 * (k : ℤ) + s) : ℝ))
  have h5sqrt : (5 : ℝ) ^ n = √5 * (√5 : ℝ) ^ (2 * n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), sqrt_five_pow_two_mul]
  rw [show (2 * n - 1) / 2 = n - 1 by omega] at hlhs
  rw [sum_Icc_zero_eq_sum_Icc_zero_sub_one hn, div_pow, div_mul_eq_mul_div, eq_div_iff h5n]
  rw [show (8 * ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℝ) *
      ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) * (5 : ℝ) ^ n =
      4 * (2 * √5 * ((√5 : ℝ) ^ (2 * n - 1) * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℝ) * ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k))) by
      rw [h5sqrt]; ring,
    hlhs, h, coe_intLucas_eq' (2 * (n : ℤ) - 1 + s), coe_intLucas_eq' s]
  linear_combination (φ ^ (2 * (n : ℤ) - 1 + s) + ψ ^ (2 * (n : ℤ) - 1 + s)) * hpow4 +
    (φ ^ s + ψ ^ s) * hpow2

/-- Odd-index `5 ^ (-k)`-weighted `6 * k + s` Lucas sum for `0 < n`. -/
theorem two_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intLucas_six_mul_add
    {n : ℕ} (hn : 0 < n) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n - 1).choose (2 * k) : ℝ) * ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) =
      (4 / 5 : ℝ) ^ (n - 1) *
        ((4 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) - 1 + s) : ℝ) - 2 * (Int.fib s : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h5n : (5 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s (2 * n - 1) √5 1
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num] at h
  obtain ⟨hφ, hψ⟩ := sqrt_five_pow_six_mul_golden_rhs (2 * n - 1) s
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hpow4 : (4 : ℝ) ^ (2 * n - 1) = (4 : ℝ) ^ (n - 1) * (4 : ℝ) ^ n := by
    rw [← pow_add, show (n - 1) + n = 2 * n - 1 by omega]
  have hpow2 : (-2 : ℝ) ^ (2 * n - 1) = -(2 * (4 : ℝ) ^ (n - 1)) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ', pow_mul]; norm_num
  rw [hφ, hψ, show (2 * n - 1) / 2 = n - 1 by omega,
    show ((2 * n - 1 : ℕ) : ℤ) + s = 2 * (n : ℤ) - 1 + s by omega, hodd.neg_one_pow] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (5 : ℝ) = √5 ^ 2) h5
    (2 * n - 1) (fun k ↦ (Int.lucas (6 * (k : ℤ) + s) : ℝ))
  have h5sqrt : (√5 : ℝ) ^ (2 * n - 1) = √5 * (5 : ℝ) ^ (n - 1) := by
    rw [← sqrt_five_pow_two_mul (n - 1), ← pow_succ', show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  rw [show (2 * n - 1) / 2 = n - 1 by omega] at hlhs
  rw [sum_Icc_zero_eq_sum_Icc_zero_sub_one hn, div_pow, div_mul_eq_mul_div, eq_div_iff h5n]
  apply mul_left_cancel₀ h5
  rw [show √5 * ((2 * ∑ k ∈ Finset.Icc 0 (n - 1), ((2 * n - 1).choose (2 * k) : ℝ) *
      ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) * (5 : ℝ) ^ (n - 1)) =
      2 * ((√5 : ℝ) ^ (2 * n - 1) * ∑ k ∈ Finset.Icc 0 (n - 1),
        ((2 * n - 1).choose (2 * k) : ℝ) * ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k)) by
      rw [h5sqrt]; ring,
    hlhs, h, show √5 * ((4 : ℝ) ^ (n - 1) * ((4 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) - 1 + s) : ℝ) -
      2 * (Int.fib s : ℝ))) = (4 : ℝ) ^ (n - 1) * ((4 : ℝ) ^ n *
      (√5 * (Int.fib (2 * (n : ℤ) - 1 + s) : ℝ)) - 2 * (√5 * (Int.fib s : ℝ))) by ring,
    sqrt_five_mul_coe_intFib, sqrt_five_mul_coe_intFib]
  linear_combination (φ ^ (2 * (n : ℤ) - 1 + s) - ψ ^ (2 * (n : ℤ) - 1 + s)) * hpow4 +
    (φ ^ s - ψ ^ s) * hpow2

/-- Counterexample refuting `\label{eq.fbeis5t}` at `n = 0, s = 1` (`8 ≠ 0`). -/
theorem eight_mul_sum_odd_choose_two_mul_div_five_pow_intFib_zero_counterexample :
    ∃ (n : ℕ) (s : ℤ),
      8 * ∑ k ∈ Finset.Icc 0 n,
          Ring.choose (2 * (n : ℝ) - 1) (2 * k) *
            ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) ≠
        (4 / 5 : ℝ) ^ n *
          ((4 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ) - 1 + s) : ℝ) - 2 * (Int.lucas s : ℝ)) := by
  refine ⟨0, 1, ?_⟩
  norm_num [Ring.choose_zero_right, Int.fib_one, Int.lucas_zero, Int.lucas_one]

/-- Counterexample refuting `\label{eq.x1whoqn}` at `n = 0, s = 1` (`2 ≠ -5 / 2`). -/
theorem two_mul_sum_odd_choose_two_mul_div_five_pow_intLucas_zero_counterexample :
    ∃ (n : ℕ) (s : ℤ),
      2 * ∑ k ∈ Finset.Icc 0 n,
          Ring.choose (2 * (n : ℝ) - 1) (2 * k) *
            ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (5 : ℝ) ^ k) ≠
        (4 / 5 : ℝ) ^ ((n : ℤ) - 1) *
          ((4 : ℝ) ^ n * (Int.fib (2 * (n : ℤ) - 1 + s) : ℝ) - 2 * (Int.fib s : ℝ)) := by
  refine ⟨0, 1, ?_⟩
  norm_num [Ring.choose_zero_right, Int.lucas_one, Int.fib_zero, Int.fib_one]

/-! ### `4 ^ k`-weighted `2 * k + s` binomial sums -/

/-- Binomial Fibonacci sum with weight `4 ^ k` over `ℤ`. -/
theorem two_mul_sum_choose_two_mul_four_pow_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * 4 ^ k * Int.fib (2 * (k : ℤ) + s) =
      if Even n then Int.fib (3 * (n : ℤ) + s) + 5 ^ (n / 2) * Int.fib s
      else Int.fib (3 * (n : ℤ) + s) - 5 ^ ((n - 1) / 2) * Int.lucas s := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 1 s n 1 2
  simp only [one_pow, one_mul, mul_one, zpow_one,
    show ∀ k : ℕ, (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by intro k; rw [pow_mul]; norm_num] at h
  rw [mul_comm φ 2, mul_comm ψ 2, one_add_two_mul_goldenRatio, one_sub_two_mul_goldenRatio,
    one_add_two_mul_goldenConj, one_sub_two_mul_goldenConj, ← pow_mul, ← pow_mul, mul_add, mul_add,
    goldenRatio_zpow_mul_pow, goldenConj_zpow_mul_pow] at h
  have hrhs := neg_sqrt_five_pow_sub_sqrt_five_pow_fib n s
  have hreal : √5 * (2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (4 : ℝ) ^ k * (Int.fib (2 * (k : ℤ) + s) : ℝ)) =
      √5 * ((if Even n then Int.fib (3 * (n : ℤ) + s) + 5 ^ (n / 2) * Int.fib s
        else Int.fib (3 * (n : ℤ) + s) - 5 ^ ((n - 1) / 2) * Int.lucas s : ℤ) : ℝ) := by
    push_cast at h hrhs ⊢; rw [← mul_assoc √5 2, mul_comm √5 2, h]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hrhs ⊢
    · rw [show √5 * ((Int.fib (3 * (n : ℤ) + s) : ℝ) + (5 : ℝ) ^ (n / 2) * (Int.fib s : ℝ)) =
          √5 * (Int.fib (3 * (n : ℤ) + s) : ℝ) +
          √5 * ((5 : ℝ) ^ (n / 2) * (Int.fib s : ℝ)) by ring,
        sqrt_five_mul_coe_intFib, ← hrhs]; ring
    · rw [show √5 * ((Int.fib (3 * (n : ℤ) + s) : ℝ) -
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas s : ℝ)) =
          √5 * (Int.fib (3 * (n : ℤ) + s) : ℝ) +
          √5 * (-((5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas s : ℝ))) by ring,
        sqrt_five_mul_coe_intFib, ← hrhs]; ring
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- Binomial Lucas sum with weight `4 ^ k` over `ℤ`. -/
theorem two_mul_sum_choose_two_mul_four_pow_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * 4 ^ k * Int.lucas (2 * (k : ℤ) + s) =
      if Even n then Int.lucas (3 * (n : ℤ) + s) + 5 ^ (n / 2) * Int.lucas s
      else Int.lucas (3 * (n : ℤ) + s) - 5 ^ ((n + 1) / 2) * Int.fib s := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 1 s n 1 2
  simp only [one_pow, one_mul, mul_one, zpow_one,
    show ∀ k : ℕ, (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by intro k; rw [pow_mul]; norm_num] at h
  rw [mul_comm φ 2, mul_comm ψ 2, one_add_two_mul_goldenRatio, one_sub_two_mul_goldenRatio,
    one_add_two_mul_goldenConj, one_sub_two_mul_goldenConj, ← pow_mul, ← pow_mul, mul_add, mul_add,
    goldenRatio_zpow_mul_pow, goldenConj_zpow_mul_pow] at h
  have hrhs := neg_sqrt_five_pow_add_sqrt_five_pow_lucas n s
  have hreal : 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (4 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ) + s) : ℝ) =
      ((if Even n then Int.lucas (3 * (n : ℤ) + s) + 5 ^ (n / 2) * Int.lucas s
        else Int.lucas (3 * (n : ℤ) + s) - 5 ^ ((n + 1) / 2) * Int.fib s : ℤ) : ℝ) := by
    push_cast at h hrhs ⊢; rw [h]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hrhs ⊢
    · rw [coe_intLucas_eq' (3 * (n : ℤ) + s), ← hrhs]; ring
    · rw [coe_intLucas_eq' (3 * (n : ℤ) + s), sub_eq_add_neg, ← hrhs]; ring
  exact_mod_cast hreal

/-! ### Section 1 Preview 4 (`2 ^ (n - 2 * k + 1)`) and `4 ^ (-k)` `2 * k + s` sums -/

private lemma two_mul_sum_two_pow_eq (n : ℕ) (f : ℕ → ℝ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (2 : ℝ) ^ (n - 2 * k) * f k =
      ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (2 : ℝ) ^ (n - 2 * k + 1) * f k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring

private lemma two_pow_golden_alg (n : ℕ) (s : ℤ) :
    φ ^ s * (ψ ^ (2 * n) + (φ * √5) ^ n) =
      φ ^ s * ψ ^ (2 * n) + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s) ∧
    ψ ^ s * (φ ^ (2 * n) + (-ψ * √5) ^ n) =
      ψ ^ s * φ ^ (2 * n) + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s)) := by
  refine ⟨?_, ?_⟩
  · rw [mul_pow, mul_add, ← mul_assoc (φ ^ s), goldenRatio_zpow_mul_pow]; ring
  · rw [show (-ψ * √5 : ℝ) = (-1) * √5 * ψ by ring, mul_pow, mul_pow]
    linear_combination ((-1 : ℝ) ^ n * (√5 : ℝ) ^ n) * goldenConj_zpow_mul_pow s n

private lemma mul_sum_choose_two_mul_two_pow_div (n : ℕ) (f : ℕ → ℝ) :
    (1 / (2 : ℝ) ^ (n + 1)) * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (2 : ℝ) ^ (n - 2 * k + 1) * f k =
      ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) * (f k / (4 : ℝ) ^ k) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have h2n : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n - 2 * k + 1) * (4 : ℝ) ^ k := by
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_add,
      show n - 2 * k + 1 + 2 * k = n + 1 by omega]
  have ha : (2 : ℝ) ^ (n - 2 * k + 1) ≠ 0 := by positivity
  have hb : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [h2n]; field_simp [ha, hb]

/-- `2 ^ (n - 2 * k + 1)`-weighted `2 * k + s` even-index binomial Fibonacci sum over `ℤ`. -/
theorem sum_choose_two_mul_two_pow_mul_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * 2 ^ (n - 2 * k + 1) * Int.fib (2 * (k : ℤ) + s) =
      if Even n then
        ((s + 1).negOnePow : ℤ) * Int.fib (2 * (n : ℤ) - s) + 5 ^ (n / 2) * Int.fib ((n : ℤ) + s)
      else
        ((s + 1).negOnePow : ℤ) * Int.fib (2 * (n : ℤ) - s) +
          5 ^ ((n - 1) / 2) * Int.lucas ((n : ℤ) + s) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 1 s n 2 (-1)
  simp only [one_mul, mul_one, zpow_one, mul_neg_one,
    show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 by intro k; rw [pow_mul]; norm_num, mul_one] at h
  obtain ⟨hφ, hψ⟩ := two_pow_golden_alg n s
  rw [← sub_eq_add_neg 2 φ, sub_neg_eq_add, ← sub_eq_add_neg 2 ψ, sub_neg_eq_add,
    two_sub_goldenRatio, two_add_goldenRatio, two_sub_goldenConj, two_add_goldenConj,
    ← pow_mul, ← pow_mul, hφ, hψ] at h
  have hlhs := two_mul_sum_two_pow_eq n (fun k ↦ (Int.fib (2 * (k : ℤ) + s) : ℝ))
  have hrhs1 := goldenRatio_sub_goldenConj_swap_zpow s (2 * n)
  have hrhs2 := sqrt_five_pow_mul_fib_parity n ((n : ℤ) + s)
  have hreal : √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (2 : ℝ) ^ (n - 2 * k + 1) *
        (Int.fib (2 * (k : ℤ) + s) : ℝ) =
      √5 * ((if Even n then ((s + 1).negOnePow : ℤ) * Int.fib (2 * (n : ℤ) - s) +
          5 ^ (n / 2) * Int.fib ((n : ℤ) + s)
        else ((s + 1).negOnePow : ℤ) * Int.fib (2 * (n : ℤ) - s) +
          5 ^ ((n - 1) / 2) * Int.lucas ((n : ℤ) + s) : ℤ) : ℝ) := by
    push_cast at hlhs hrhs1 hrhs2 ⊢
    rw [← hlhs, ← mul_assoc √5 2, mul_comm √5 2, h,
      show φ ^ s * ψ ^ (2 * n) + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s) -
          (ψ ^ s * φ ^ (2 * n) + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) =
        (φ ^ s * ψ ^ (2 * n) - ψ ^ s * φ ^ (2 * n)) +
          (√5 : ℝ) ^ n * (φ ^ ((n : ℤ) + s) - (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s)) by ring,
      hrhs1, hrhs2]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte, Int.coe_negOnePow_zpow] at hrhs2 ⊢ <;> ring
  exact_mod_cast mul_left_cancel₀ h5 hreal

/-- `2 ^ (n - 2 * k + 1)`-weighted `2 * k + s` even-index binomial Lucas sum over `ℤ`. -/
theorem sum_choose_two_mul_two_pow_mul_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * 2 ^ (n - 2 * k + 1) * Int.lucas (2 * (k : ℤ) + s) =
      if Even n then
        (s.negOnePow : ℤ) * Int.lucas (2 * (n : ℤ) - s) + 5 ^ (n / 2) * Int.lucas ((n : ℤ) + s)
      else
        (s.negOnePow : ℤ) * Int.lucas (2 * (n : ℤ) - s) +
          5 ^ ((n + 1) / 2) * Int.fib ((n : ℤ) + s) := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 1 s n 2 (-1)
  simp only [one_mul, mul_one, zpow_one, mul_neg_one,
    show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 by intro k; rw [pow_mul]; norm_num, mul_one] at h
  obtain ⟨hφ, hψ⟩ := two_pow_golden_alg n s
  rw [← sub_eq_add_neg 2 φ, sub_neg_eq_add, ← sub_eq_add_neg 2 ψ, sub_neg_eq_add,
    two_sub_goldenRatio, two_add_goldenRatio, two_sub_goldenConj, two_add_goldenConj,
    ← pow_mul, ← pow_mul, hφ, hψ] at h
  have hlhs := two_mul_sum_two_pow_eq n (fun k ↦ (Int.lucas (2 * (k : ℤ) + s) : ℝ))
  have hrhs1 := goldenRatio_add_goldenConj_swap_zpow s (2 * n)
  have hrhs2 := sqrt_five_pow_mul_lucas_parity n ((n : ℤ) + s)
  have hreal : ∑ k ∈ Finset.Icc 0 (n / 2),
      ((n.choose (2 * k) : ℤ) : ℝ) * (2 : ℝ) ^ (n - 2 * k + 1) *
        (Int.lucas (2 * (k : ℤ) + s) : ℝ) =
      ((if Even n then (s.negOnePow : ℤ) * Int.lucas (2 * (n : ℤ) - s) +
          5 ^ (n / 2) * Int.lucas ((n : ℤ) + s)
        else (s.negOnePow : ℤ) * Int.lucas (2 * (n : ℤ) - s) +
          5 ^ ((n + 1) / 2) * Int.fib ((n : ℤ) + s) : ℤ) : ℝ) := by
    push_cast at hlhs hrhs1 hrhs2 ⊢
    rw [← hlhs, h,
      show φ ^ s * ψ ^ (2 * n) + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s) +
          (ψ ^ s * φ ^ (2 * n) + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) =
        (φ ^ s * ψ ^ (2 * n) + ψ ^ s * φ ^ (2 * n)) +
          (√5 : ℝ) ^ n * (φ ^ ((n : ℤ) + s) + (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s)) by ring,
      hrhs1, hrhs2]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte, Int.coe_negOnePow_zpow] at hrhs2 ⊢
  exact_mod_cast hreal

/-- Binomial Fibonacci sum with weight `4 ^ (-k)` over `ℝ`. -/
theorem sum_choose_two_mul_div_four_pow_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * ((Int.fib (2 * (k : ℤ) + s) : ℝ) / (4 : ℝ) ^ k) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        (if Even n then
          (-1 : ℝ) ^ (s + 1) * (Int.fib (2 * (n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.fib ((n : ℤ) + s) : ℝ)
        else
          (-1 : ℝ) ^ (s + 1) * (Int.fib (2 * (n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas ((n : ℤ) + s) : ℝ)) := by
  have h := congrArg (fun x : ℤ ↦ (1 / (2 : ℝ) ^ (n + 1)) * (x : ℝ))
    (sum_choose_two_mul_two_pow_mul_intFib_two_mul_add n s)
  push_cast at h
  rw [mul_sum_choose_two_mul_two_pow_div n (fun k ↦ (Int.fib (2 * (k : ℤ) + s) : ℝ))] at h
  rw [h]; congr 1; by_cases hn : Even n <;> simp only [hn, ↓reduceIte, Int.coe_negOnePow_zpow]

/-- Binomial Lucas sum with weight `4 ^ (-k)` over `ℝ`. -/
theorem sum_choose_two_mul_div_four_pow_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * ((Int.lucas (2 * (k : ℤ) + s) : ℝ) / (4 : ℝ) ^ k) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        (if Even n then
          (-1 : ℝ) ^ s * (Int.lucas (2 * (n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas ((n : ℤ) + s) : ℝ)
        else
          (-1 : ℝ) ^ s * (Int.lucas (2 * (n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib ((n : ℤ) + s) : ℝ)) := by
  have h := congrArg (fun x : ℤ ↦ (1 / (2 : ℝ) ^ (n + 1)) * (x : ℝ))
    (sum_choose_two_mul_two_pow_mul_intLucas_two_mul_add n s)
  push_cast at h
  rw [mul_sum_choose_two_mul_two_pow_div n (fun k ↦ (Int.lucas (2 * (k : ℤ) + s) : ℝ))] at h
  rw [h]; congr 1; by_cases hn : Even n <;> simp only [hn, ↓reduceIte, Int.coe_negOnePow_zpow]

/-! ### `9 ^ (-k)` and `9 ^ k`-weighted `6 * k + s` binomial sums -/

private lemma nine_pow_div_golden_alg (n : ℕ) (s : ℤ) :
    φ ^ s * ((2 * ψ) ^ n + (2 * φ * √5) ^ n) =
      (2 : ℝ) ^ n * (φ ^ s * ψ ^ n + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s)) ∧
    ψ ^ s * ((2 * φ) ^ n + (-2 * ψ * √5) ^ n) =
      (2 : ℝ) ^ n * (ψ ^ s * φ ^ n + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) := by
  refine ⟨?_, ?_⟩
  · rw [mul_pow, mul_pow, mul_pow]
    linear_combination ((2 : ℝ) ^ n * (√5 : ℝ) ^ n) * goldenRatio_zpow_mul_pow s n
  · rw [show (-2 * ψ * √5 : ℝ) = (-1) * (2 * √5 * ψ) by ring, mul_pow, mul_pow, mul_pow]
    linear_combination ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (√5 : ℝ) ^ n) *
      goldenConj_zpow_mul_pow s n

/-- Binomial Fibonacci sum with weight `9 ^ (-k)` over `ℝ`. -/
theorem two_mul_sum_choose_two_mul_div_nine_pow_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k) =
      (2 / 3 : ℝ) ^ n *
        (if Even n then
          (-1 : ℝ) ^ (s + 1) * (Int.fib ((n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.fib ((n : ℤ) + s) : ℝ)
        else
          (-1 : ℝ) ^ (s + 1) * (Int.fib ((n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas ((n : ℤ) + s) : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s n 3 (-1)
  simp only [one_mul, show (2 : ℤ) * 3 = 6 by norm_num, mul_neg_one,
    show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 by intro k; rw [pow_mul]; norm_num, mul_one,
    show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast] at h
  obtain ⟨hφ, hψ⟩ := nine_pow_div_golden_alg n s
  rw [← sub_eq_add_neg 3 (φ ^ 3), sub_neg_eq_add, ← sub_eq_add_neg 3 (ψ ^ 3), sub_neg_eq_add,
    three_sub_goldenRatio_cubed, three_add_goldenRatio_cubed,
    three_sub_goldenConj_cubed, three_add_goldenConj_cubed, hφ, hψ] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (9 : ℝ) = (3 : ℝ) ^ 2)
    (by norm_num) n (fun k ↦ (Int.fib (6 * (k : ℤ) + s) : ℝ))
  have hrhs1 := goldenRatio_sub_goldenConj_swap_zpow s n
  have hrhs2 := sqrt_five_pow_mul_fib_parity n ((n : ℤ) + s)
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h3n]; apply mul_left_cancel₀ h5
  rw [show √5 * ((2 * ∑ k ∈ Finset.Icc 0 (n / 2), ((n.choose (2 * k) : ℝ) *
      ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k))) * (3 : ℝ) ^ n) =
      2 * √5 * ((3 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) *
        ((Int.fib (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k)) by ring,
    hlhs, h, show (2 : ℝ) ^ n * (φ ^ s * ψ ^ n + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s)) -
      (2 : ℝ) ^ n * (ψ ^ s * φ ^ n + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) =
      (2 : ℝ) ^ n * ((φ ^ s * ψ ^ n - ψ ^ s * φ ^ n) +
        (√5 : ℝ) ^ n * (φ ^ ((n : ℤ) + s) - (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) by ring,
    hrhs1, hrhs2]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hrhs2 ⊢ <;> ring

/-- Binomial Lucas sum with weight `9 ^ (-k)` over `ℝ`. -/
theorem two_mul_sum_choose_two_mul_div_nine_pow_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k) =
      (2 / 3 : ℝ) ^ n *
        (if Even n then
          (-1 : ℝ) ^ s * (Int.lucas ((n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas ((n : ℤ) + s) : ℝ)
        else
          (-1 : ℝ) ^ s * (Int.lucas ((n : ℤ) - s) : ℝ) +
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib ((n : ℤ) + s) : ℝ)) := by
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s n 3 (-1)
  simp only [one_mul, show (2 : ℤ) * 3 = 6 by norm_num, mul_neg_one,
    show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 by intro k; rw [pow_mul]; norm_num, mul_one,
    show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast] at h
  obtain ⟨hφ, hψ⟩ := nine_pow_div_golden_alg n s
  rw [← sub_eq_add_neg 3 (φ ^ 3), sub_neg_eq_add, ← sub_eq_add_neg 3 (ψ ^ 3), sub_neg_eq_add,
    three_sub_goldenRatio_cubed, three_add_goldenRatio_cubed,
    three_sub_goldenConj_cubed, three_add_goldenConj_cubed, hφ, hψ] at h
  have hlhs := mul_sum_choose_two_mul_div_sq_pow (by norm_num : (9 : ℝ) = (3 : ℝ) ^ 2)
    (by norm_num) n (fun k ↦ (Int.lucas (6 * (k : ℤ) + s) : ℝ))
  have hrhs1 := goldenRatio_add_goldenConj_swap_zpow s n
  have hrhs2 := sqrt_five_pow_mul_lucas_parity n ((n : ℤ) + s)
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h3n]
  rw [show (2 * ∑ k ∈ Finset.Icc 0 (n / 2), ((n.choose (2 * k) : ℝ) *
      ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k))) * (3 : ℝ) ^ n =
      2 * ((3 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℝ) *
        ((Int.lucas (6 * (k : ℤ) + s) : ℝ) / (9 : ℝ) ^ k)) by ring,
    hlhs, h, show (2 : ℝ) ^ n * (φ ^ s * ψ ^ n + (√5 : ℝ) ^ n * φ ^ ((n : ℤ) + s)) +
      (2 : ℝ) ^ n * (ψ ^ s * φ ^ n + (√5 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) =
      (2 : ℝ) ^ n * ((φ ^ s * ψ ^ n + ψ ^ s * φ ^ n) +
        (√5 : ℝ) ^ n * (φ ^ ((n : ℤ) + s) + (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + s))) by ring,
    hrhs1, hrhs2]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hrhs2 ⊢

private lemma nine_pow_six_mul_golden_alg (n : ℕ) (s : ℤ) :
    φ ^ s * ((2 * φ ^ 4) ^ n + (-2 * φ ^ 2 * √5) ^ n) =
      (2 : ℝ) ^ n * (φ ^ (4 * (n : ℤ) + s) + (-√5 : ℝ) ^ n * φ ^ (2 * (n : ℤ) + s)) ∧
    ψ ^ s * ((2 * ψ ^ 4) ^ n + (2 * ψ ^ 2 * √5) ^ n) =
      (2 : ℝ) ^ n * (ψ ^ (4 * (n : ℤ) + s) + (√5 : ℝ) ^ n * ψ ^ (2 * (n : ℤ) + s)) := by
  have h1 := goldenRatio_zpow_mul_pow s (4 * n)
  have h2 := goldenConj_zpow_mul_pow s (4 * n)
  have h3 := goldenRatio_zpow_mul_pow s (2 * n)
  have h4 := goldenConj_zpow_mul_pow s (2 * n)
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · rw [show (-2 * φ ^ 2 * √5 : ℝ) = 2 * ((-√5) * φ ^ 2) by ring,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    linear_combination (2 : ℝ) ^ n * h1 + (2 : ℝ) ^ n * (-√5 : ℝ) ^ n * h3
  · rw [show (2 * ψ ^ 2 * √5 : ℝ) = 2 * (√5 * ψ ^ 2) by ring,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    linear_combination (2 : ℝ) ^ n * h2 + (2 : ℝ) ^ n * (√5 : ℝ) ^ n * h4

/-- Binomial Fibonacci sum with weight `9 ^ k` over `ℝ`. -/
theorem sum_choose_two_mul_nine_pow_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (9 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        if Even n then
          (Int.fib (4 * (n : ℤ) + s) : ℝ) + (5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ)
        else
          (Int.fib (4 * (n : ℤ) + s) : ℝ) -
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ) := by
  have h := sqrt_five_mul_sum_choose_two_mul_intFib 1 3 s n 1 3
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num,
    show ∀ k : ℕ, (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by intro k; rw [pow_mul]; norm_num,
    show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast] at h
  obtain ⟨hφ, hψ⟩ := nine_pow_six_mul_golden_alg n s
  rw [mul_comm (φ ^ 3) 3, mul_comm (ψ ^ 3) 3, one_add_three_mul_goldenRatio_cubed,
    one_sub_three_mul_goldenRatio_cubed, one_add_three_mul_goldenConj_cubed,
    one_sub_three_mul_goldenConj_cubed, hφ, hψ] at h
  have hrhs := neg_sqrt_five_pow_sub_sqrt_five_pow_fib n (2 * (n : ℤ) + s)
  have hfact : 2 * √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
      (n.choose (2 * k) : ℝ) * (9 : ℝ) ^ k * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      2 * √5 * ((2 : ℝ) ^ ((n : ℤ) - 1) *
        if Even n then
          (Int.fib (4 * (n : ℤ) + s) : ℝ) + (5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ)
        else
          (Int.fib (4 * (n : ℤ) + s) : ℝ) -
            (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ)) := by
    rw [h]; by_cases hn : Even n
    · simp only [hn, ↓reduceIte] at hrhs ⊢
      rw [show 2 * √5 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((Int.fib (4 * (n : ℤ) + s) : ℝ) +
          (5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ))) =
          ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * (√5 * (Int.fib (4 * (n : ℤ) + s) : ℝ) +
            √5 * ((5 : ℝ) ^ (n / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ))) by ring,
        two_zpow_sub_one_mul_two, sqrt_five_mul_coe_intFib, ← hrhs]; ring
    · simp only [hn, ↓reduceIte] at hrhs ⊢
      rw [show 2 * √5 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((Int.fib (4 * (n : ℤ) + s) : ℝ) -
          (5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ))) =
          ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * (√5 * (Int.fib (4 * (n : ℤ) + s) : ℝ) +
            √5 * (-((5 : ℝ) ^ ((n - 1) / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ)))) by ring,
        two_zpow_sub_one_mul_two, sqrt_five_mul_coe_intFib, ← hrhs]; ring
  exact mul_left_cancel₀ (by positivity : 2 * √5 ≠ 0) hfact

/-- Binomial Lucas sum with weight `9 ^ k` over `ℝ`. -/
theorem sum_choose_two_mul_nine_pow_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℝ) * (9 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        if Even n then
          (Int.lucas (4 * (n : ℤ) + s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ)
        else
          (Int.lucas (4 * (n : ℤ) + s) : ℝ) -
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ) := by
  have h := two_mul_sum_choose_two_mul_intLucas 1 3 s n 1 3
  simp only [one_pow, one_mul, mul_one, show (2 : ℤ) * 3 = 6 by norm_num,
    show ∀ k : ℕ, (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by intro k; rw [pow_mul]; norm_num,
    show φ ^ (3 : ℤ) = φ ^ 3 by norm_cast, show ψ ^ (3 : ℤ) = ψ ^ 3 by norm_cast] at h
  obtain ⟨hφ, hψ⟩ := nine_pow_six_mul_golden_alg n s
  rw [mul_comm (φ ^ 3) 3, mul_comm (ψ ^ 3) 3, one_add_three_mul_goldenRatio_cubed,
    one_sub_three_mul_goldenRatio_cubed, one_add_three_mul_goldenConj_cubed,
    one_sub_three_mul_goldenConj_cubed, hφ, hψ] at h
  have hrhs := neg_sqrt_five_pow_add_sqrt_five_pow_lucas n (2 * (n : ℤ) + s)
  have hfact : 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
      (n.choose (2 * k) : ℝ) * (9 : ℝ) ^ k * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      2 * ((2 : ℝ) ^ ((n : ℤ) - 1) *
        if Even n then
          (Int.lucas (4 * (n : ℤ) + s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ)
        else
          (Int.lucas (4 * (n : ℤ) + s) : ℝ) -
            (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ)) := by
    rw [h]; by_cases hn : Even n
    · simp only [hn, ↓reduceIte] at hrhs ⊢
      rw [show 2 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((Int.lucas (4 * (n : ℤ) + s) : ℝ) +
          (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ))) =
          ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * ((Int.lucas (4 * (n : ℤ) + s) : ℝ) +
            (5 : ℝ) ^ (n / 2) * (Int.lucas (2 * (n : ℤ) + s) : ℝ)) by ring,
        two_zpow_sub_one_mul_two, coe_intLucas_eq' (4 * (n : ℤ) + s), ← hrhs]; ring
    · simp only [hn, ↓reduceIte] at hrhs ⊢
      rw [show 2 * ((2 : ℝ) ^ ((n : ℤ) - 1) * ((Int.lucas (4 * (n : ℤ) + s) : ℝ) -
          (5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ))) =
          ((2 : ℝ) ^ ((n : ℤ) - 1) * 2) * ((Int.lucas (4 * (n : ℤ) + s) : ℝ) +
            (-((5 : ℝ) ^ ((n + 1) / 2) * (Int.fib (2 * (n : ℤ) + s) : ℝ)))) by ring,
        two_zpow_sub_one_mul_two, coe_intLucas_eq' (4 * (n : ℤ) + s), ← hrhs]; ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hfact

end Papers.arxiv_2210_12159

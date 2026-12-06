module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kannan Soundararajan, "The work of James
   Maynard", arXiv:2207.03463 (v1), https://arxiv.org/abs/2207.03463. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.RestrictedDigits.Basic
import PaperLib.NumberTheory.RestrictedDigits.Maynard
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primes with Restricted Digits and Circle-Method Exponential-Sum Identities

This module formalizes Maynard's theorem on prime numbers with restricted decimal digits,
combinatorial thin-set bounds for missing digits across bases $b \ge 2$, the base-$2$ reduction to
Mersenne primes, and the Hardy–Littlewood circle-method Fourier orthogonality identities for
binary Goldbach representations and primes in restricted subsets:

* **Maynard's decimal missing-digit theorem**: infinitude of primes $p$ whose canonical decimal
  expansion omits the digit $7$ (`maynard_infinite_primes_no_digit_seven`), general infinitude of
  primes omitting any prescribed decimal digit $d < 10$
  (`maynard_infinite_primes_omitting_decimal_digit`), cofinal lower-bound corollaries
  (`exists_prime_ge_no_digit_seven`, `exists_prime_ge_omitting_decimal_digit`), and explicit small
  prime benchmarks verified under standard Lean axioms. These infinitude results import the
  canonical `PaperLib` pillar `Nat.maynard_infinite_primes_omitting_decimal_digit` (J. Maynard,
  *Invent. Math.* **217** (2019), 127–218).
* **Thin-set combinatorics and base-$2$ Mersenne prime reduction** (under standard Lean axioms):
  the missing-$7$ set $\mathcal{M}$ (`noSevenSet`), exact power-of-$10$ count
  $\#\{0 \le m < 10^k : m \in \mathcal{M}\} = 9^k$ (`card_noSevenSet_lt_ten_pow`), global thin-set
  upper bounds up to $N \ge 1$ (`card_noSevenSet_Iic_le_rpow`, `card_noSevenSet_Icc_le_rpow`),
  two-sided bounds $0.045 < 1 - \log 9 / \log 10 < 0.046$ on the decimal saving exponent $\delta$
  (`noSeven_saving_exponent_bounds`), comparison $0.32 < (\log 9 / \log 10) / 2$ against the
  square-root cancellation threshold (`maynard_l1_exponent_lt_half_noSeven_exponent`), general
  base-$b$ missing-digit bounds (`card_omitsDigit_lt_pow`, `card_omitsDigit_Iic_le_rpow`,
  `omitsDigit_exponent_lt_one`), emptiness of primes omitting $1$ in base $2$
  (`setOf_prime_omits_binary_one_eq_empty`), and characterization of primes omitting $0$ in base $2$
  as Mersenne primes $2^k - 1$ with $k \ge 2$ (`prime_omits_binary_zero_iff_mersenne`).
* **Circle-method Fourier orthogonality and Parseval identities** (under standard Lean axioms):
  prime exponential sum $S(\alpha) = \sum_{p \le N} e^{2\pi i p \alpha}$ (`primeExpSum`), ordered
  binary Goldbach representation count $r(N)$ (`goldbachRepCount`), the exact circle-method integral
  identity $r(N) = \int_0^1 S(\alpha)^2 e^{-2\pi i N \alpha}\,d\alpha$
  (`goldbach_circle_method_identity`), subset exponential sums (`subsetExpSum`, `subsetExpSumIic`),
  Parseval $L^2$-identities on $[0, 1]$ (`integral_norm_sq_subsetExpSum`,
  `integral_norm_sq_primeExpSum`), and the repaired missing-digit Fourier counting identities
  (`prime_subset_circle_method_identity`, `prime_subset_circle_method_identity_Iic`,
  `prime_noSevenSet_circle_method_identity`, `prime_noSevenSet_circle_method_identity_Iic`).

## Main declarations

* `Papers.arxiv_2207_03463.maynard_infinite_primes_no_digit_seven`,
  `Papers.arxiv_2207_03463.maynard_infinite_primes_omitting_decimal_digit`,
  `Papers.arxiv_2207_03463.exists_prime_ge_no_digit_seven`,
  `Papers.arxiv_2207_03463.exists_prime_ge_omitting_decimal_digit`,
  `prime_no_digit_seven_small_examples`, `prime_with_digit_seven_small_examples`,
  `filter_prime_no_digit_seven_Icc_thirty`: Maynard's restricted decimal digits theorem for $7$ and
  general digits $d < 10$, together with small prime benchmarks.
* `Papers.arxiv_2207_03463.noSevenSet`,
  `Papers.arxiv_2207_03463.card_noSevenSet_lt_ten_pow`,
  `Papers.arxiv_2207_03463.card_noSevenSet_Iic_le_rpow`,
  `Papers.arxiv_2207_03463.noSeven_saving_exponent_bounds`,
  `Papers.arxiv_2207_03463.card_omitsDigit_Iic_le_rpow`,
  `Papers.arxiv_2207_03463.setOf_prime_omits_binary_one_eq_empty`,
  `Papers.arxiv_2207_03463.prime_omits_binary_zero_iff_mersenne`,
  `mersenne_prime_binary_examples`: thin-set counting bounds and base-$2$ Mersenne prime
  characterization.
* `Papers.arxiv_2207_03463.primeExpSum`,
  `Papers.arxiv_2207_03463.goldbachRepCount`,
  `Papers.arxiv_2207_03463.goldbach_circle_method_identity`,
  `Papers.arxiv_2207_03463.subsetExpSum`,
  `Papers.arxiv_2207_03463.subsetExpSumIic`,
  `Papers.arxiv_2207_03463.prime_subset_circle_method_identity`,
  `Papers.arxiv_2207_03463.prime_noSevenSet_circle_method_identity`,
  `Papers.arxiv_2207_03463.prime_noSevenSet_circle_method_identity_Iic`: circle-method Fourier
  representations for binary Goldbach and restricted-digit primes.
* `Papers.arxiv_2207_03463.literalUnindexedExpSum`,
  `Papers.arxiv_2207_03463.literalUnindexedExpSumIic`,
  `Papers.arxiv_2207_03463.integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero`,
  `Papers.arxiv_2207_03463.literal_unindexed_noSevenSet_counterexample_two`,
  `Papers.arxiv_2207_03463.literal_unindexed_noSevenSet_counterexample_two_Iic`: vanishing and
  counterexamples for the literal unindexed summand on line 170.

## Source correspondence

* Kannan Soundararajan, *The work of James Maynard*, `arXiv:2207.03463v1` (`Laudatio.tex`):
  * Theorem 2 (lines 103–104) and decimal digit generalization (line 166):
    `maynard_infinite_primes_no_digit_seven`, `maynard_infinite_primes_omitting_decimal_digit`,
    `exists_prime_ge_no_digit_seven`.
  * *The circle method* — binary Goldbach Fourier identity, display `(3)` (lines 152–156):
    `primeExpSum`, `goldbachRepCount`, `goldbach_circle_method_identity`.
  * *The circle method* — missing-digit set $\mathcal{M}$, thin-set growth
    $N^{\log 9 / \log 10} = N^{1 - \delta}$, $L^1$-exponent comparison $0.32 < (1 - \delta)/2$,
    general base-$b$ exponent $\log(b - 1)/\log b$, and base-$2$ Mersenne primes (lines 166–174):
    `noSevenSet`, `card_noSevenSet_lt_ten_pow`, `card_noSevenSet_Iic_le_rpow`,
    `noSeven_saving_exponent_bounds`, `maynard_l1_exponent_lt_half_noSeven_exponent`,
    `card_omitsDigit_Iic_le_rpow`, `setOf_prime_omits_binary_one_eq_empty`,
    `prime_omits_binary_zero_iff_mersenne`.
  * *The circle method* — Fourier identity for primes in $\mathcal{M}$ up to $N$ (lines 167–170):
    `subsetExpSum`, `subsetExpSumIic`, `prime_subset_circle_method_identity`,
    `prime_noSevenSet_circle_method_identity`, `prime_noSevenSet_circle_method_identity_Iic`.

## Formalization notes

* **`Laudatio.tex` line 170 (`arXiv:2207.03463v1`), missing summation variable $m$ in the phase of
  $M(\alpha)$**: After displaying $\sum_{p \le N,\, p \in \mathcal{M}} 1 = \int_0^1 S(\alpha)
  M(-\alpha)\,d\alpha$ on lines 167–169, line 170 defines the subset exponential sum as
  $M(\alpha) = \sum_{m \le N,\, m \in \mathcal{M}} e^{2\pi i \alpha}$, omitting the factor $m$ in
  the exponent (compare $S(\alpha) = \sum_{p \le N} e^{2\pi i p \alpha}$ in display `(3)` on line
  155). Under the literal unindexed definition (`literalUnindexedExpSum` and
  `literalUnindexedExpSumIic`), every prime $p$ satisfies $p \ge 2 \ne 1$, so
  $\int_0^1 S(\alpha) M(-\alpha)\,d\alpha = 0$ for every $N \in \mathbb{N}$
  (`integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero` and
  `integral_primeExpSum_mul_literalUnindexedExpSumIic_eq_zero`), whereas at $N = 2$ (and for every
  $N \ge 2$) the prime $p = 2$ lies in $\mathcal{M}$ so the prime count is at least $1$
  (`literal_unindexed_noSevenSet_counterexample_two`,
  `literal_unindexed_noSevenSet_counterexample_two_Iic`, and
  `literal_unindexed_noSevenSet_ne_of_two_le`). Restoring the phase $e^{2\pi i m \alpha}$ in
  `subsetExpSum` and `subsetExpSumIic` yields the exact counting identity for all $N \in \mathbb{N}$
  (`prime_subset_circle_method_identity`, `prime_noSevenSet_circle_method_identity`, and
  `prime_noSevenSet_circle_method_identity_Iic`).
-/

public section

namespace Papers.arxiv_2207_03463

/-! ### 1. Maynard's Theorem on Primes Omitting Decimal Digits -/

/-- Infinitude of primes missing the digit `7` in base `10`: there are infinitely many prime
numbers `p` whose canonical decimal expansion `Nat.digits 10 p` does not contain `7`. -/
theorem maynard_infinite_primes_no_digit_seven :
    {p : ℕ | p.Prime ∧ 7 ∉ Nat.digits 10 p}.Infinite :=
  Nat.infinite_primes_notMem_digits_ten_seven

/-- General decimal digit omission: for every decimal digit `d < 10`, there are infinitely many
prime numbers `p` whose canonical decimal expansion `Nat.digits 10 p` omits `d`. -/
theorem maynard_infinite_primes_omitting_decimal_digit {d : ℕ} (hd : d < 10) :
    {p : ℕ | p.Prime ∧ d ∉ Nat.digits 10 p}.Infinite :=
  Nat.maynard_infinite_primes_omitting_decimal_digit hd

/-- Cofinal threshold form for omitting `7`: for every `N : ℕ`, there exists a prime `p ≥ N` whose
canonical decimal expansion omits `7`. -/
theorem exists_prime_ge_no_digit_seven (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ 7 ∉ Nat.digits 10 p :=
  Nat.exists_prime_ge_notMem_digits_ten 7 N

/-- Cofinal threshold form for omitting an arbitrary decimal digit `d < 10`: for every `N : ℕ`,
there exists a prime `p ≥ N` whose canonical decimal expansion omits `d`. -/
theorem exists_prime_ge_omitting_decimal_digit {d : ℕ} (hd : d < 10) (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ d ∉ Nat.digits 10 p := by
  obtain ⟨p, ⟨hp_prime, hp_digits⟩, hp_gt⟩ :=
    (maynard_infinite_primes_omitting_decimal_digit hd).exists_gt N
  exact ⟨p, hp_gt.le, hp_prime, hp_digits⟩

/-- Small prime witnesses (`2, 3, 5, 11, 13, 19, 23`) whose decimal expansions omit `7`, proved in
standard Lean axioms. -/
theorem prime_no_digit_seven_small_examples :
    ∀ p ∈ ({2, 3, 5, 11, 13, 19, 23} : Finset ℕ), p.Prime ∧ 7 ∉ Nat.digits 10 p := by
  decide

/-- Small prime witnesses (`7, 17, 37, 71`) whose decimal expansions contain `7`, proved in standard
Lean axioms. -/
theorem prime_with_digit_seven_small_examples :
    ∀ p ∈ ({7, 17, 37, 71} : Finset ℕ), p.Prime ∧ 7 ∈ Nat.digits 10 p := by
  decide

/-- Exact enumeration of all primes `p ≤ 30` whose decimal expansion omits `7`. -/
theorem filter_prime_no_digit_seven_Icc_thirty :
    (Finset.Icc 1 30).filter (fun p : ℕ ↦ p.Prime ∧ 7 ∉ Nat.digits 10 p) =
      {2, 3, 5, 11, 13, 19, 23, 29} := by
  decide

/-! ### 2. Thin-Set Counting for Missing Digits and Base-`2` Mersenne Reduction -/

/-- The set $\mathcal{M}$ of natural numbers with no `7` in their canonical decimal expansion. -/
def noSevenSet : Set ℕ :=
  {m : ℕ | 7 ∉ Nat.digits 10 m}

/-- Definitional unfolding of `noSevenSet`. -/
theorem noSevenSet_def : noSevenSet = {m : ℕ | 7 ∉ Nat.digits 10 m} := by
  rfl

/-- Membership in `noSevenSet` is equivalent to `7 ∉ Nat.digits 10 m`. -/
@[simp, grind =]
theorem mem_noSevenSet_iff {m : ℕ} : m ∈ noSevenSet ↔ 7 ∉ Nat.digits 10 m := by
  rfl

/-- Computable decidability of membership in `noSevenSet`. -/
scoped instance instDecidablePredMemNoSevenSet : DecidablePred (· ∈ noSevenSet) :=
  fun m ↦ inferInstanceAs (Decidable (7 ∉ Nat.digits 10 m))

/-- `0` belongs to `noSevenSet` since `Nat.digits 10 0 = []`. -/
theorem zero_mem_noSevenSet : 0 ∈ noSevenSet := by
  decide

/-- Infinitude of primes belonging to `noSevenSet`. -/
theorem infinite_primes_in_noSevenSet :
    {p : ℕ | p.Prime ∧ p ∈ noSevenSet}.Infinite :=
  maynard_infinite_primes_no_digit_seven

/-- Exact power-of-`10` count for `noSevenSet`: for every `k : ℕ`, exactly `9 ^ k` natural numbers
`m < 10 ^ k` omit `7` in their decimal expansion. -/
theorem card_noSevenSet_lt_ten_pow (k : ℕ) :
    ((Finset.range (10 ^ k)).filter (· ∈ noSevenSet)).card = 9 ^ k := by
  have hcongr :
      (Finset.range (10 ^ k)).filter (· ∈ noSevenSet) =
        (Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 7) := by
    refine Finset.filter_congr fun m _ ↦ ?_
    rw [mem_noSevenSet_iff, Nat.omitsDigit_iff]
  rw [hcongr]
  exact Nat.card_filter_omitsDigit_ten_range_pow (by decide) (by decide) k

/-- Thin-set upper bound for `noSevenSet` on `[0, N]`: for every `N ≥ 1`, the number of integers in
`[0, N]` belonging to `noSevenSet` is at most `9 * N ^ (Real.log 9 / Real.log 10)`. -/
theorem card_noSevenSet_Iic_le_rpow {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Iic N).filter (· ∈ noSevenSet)).card : ℝ) ≤
      9 * (N : ℝ) ^ (Real.log 9 / Real.log 10) := by
  have hcongr :
      (Finset.Iic N).filter (· ∈ noSevenSet) =
        (Finset.Iic N).filter (Nat.OmitsDigit 10 7) := by
    refine Finset.filter_congr fun m _ ↦ ?_
    rw [mem_noSevenSet_iff, Nat.omitsDigit_iff]
  rw [hcongr]
  exact Nat.card_filter_omitsDigit_ten_Iic_le_rpow (by decide) (by decide) hN

/-- Thin-set upper bound for positive elements of `noSevenSet` in `[1, N]`: for every `N ≥ 1`, at
most `9 * N ^ (Real.log 9 / Real.log 10)` positive integers `1 ≤ m ≤ N` omit `7` in base `10`. -/
theorem card_noSevenSet_Icc_le_rpow {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (· ∈ noSevenSet)).card : ℝ) ≤
      9 * (N : ℝ) ^ (Real.log 9 / Real.log 10) := by
  have hsub : (Finset.Icc 1 N).filter (· ∈ noSevenSet) ⊆
      (Finset.Iic N).filter (· ∈ noSevenSet) := by
    intro m hm
    obtain ⟨hm_Icc, hm_mem⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp hm_Icc).2, hm_mem⟩
  have hle : (((Finset.Icc 1 N).filter (· ∈ noSevenSet)).card : ℝ) ≤
      (((Finset.Iic N).filter (· ∈ noSevenSet)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (card_noSevenSet_Iic_le_rpow hN)

/-- Sharp two-sided enclosure for the decimal missing-digit saving exponent
`δ = 1 - Real.log 9 / Real.log 10` (`δ ≈ 0.045757...`):
`0.045 < 1 - Real.log 9 / Real.log 10 < 0.046`. -/
theorem noSeven_saving_exponent_bounds :
    (0.045 : ℝ) < 1 - Real.log 9 / Real.log 10 ∧ 1 - Real.log 9 / Real.log 10 < 0.046 :=
  Nat.decimal_missing_digit_exponent_bounds

/-- Maynard's `L¹`-exponent `0.32` lies strictly below the optimistic square-root cancellation
exponent `(1 - δ) / 2 = (Real.log 9 / Real.log 10) / 2` (`≈ 0.4771...`). -/
theorem maynard_l1_exponent_lt_half_noSeven_exponent :
    (0.32 : ℝ) < (Real.log 9 / Real.log 10) / 2 := by
  have hupper := noSeven_saving_exponent_bounds.2
  linarith

/-- General base-`b` power count: for `2 ≤ b`, `1 ≤ d < b`, and `k : ℕ`, exactly `(b - 1) ^ k`
natural numbers `m < b ^ k` omit `d` in base `b`. -/
theorem card_omitsDigit_lt_pow {b d : ℕ} (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hdb : d < b) (k : ℕ) :
    ((Finset.range (b ^ k)).filter (fun m : ℕ ↦ d ∉ Nat.digits b m)).card = (b - 1) ^ k := by
  have hcongr :
      (Finset.range (b ^ k)).filter (fun m : ℕ ↦ d ∉ Nat.digits b m) =
        (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d) := by
    refine Finset.filter_congr fun m _ ↦ ?_
    exact Nat.omitsDigit_iff.symm
  rw [hcongr]
  exact Nat.card_filter_omitsDigit_range_pow hb hd1 hdb k

/-- General base-`b` thin-set upper bound: for `2 ≤ b`, `1 ≤ d < b`, and `1 ≤ N`, the number of
integers in `[0, N]` omitting `d` in base `b` is at most
`(b - 1) * N ^ (Real.log (b - 1) / Real.log b)`. -/
theorem card_omitsDigit_Iic_le_rpow {b d N : ℕ} (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hdb : d < b)
    (hN : 1 ≤ N) :
    (((Finset.Iic N).filter (fun m : ℕ ↦ d ∉ Nat.digits b m)).card : ℝ) ≤
      ((b - 1 : ℕ) : ℝ) * (N : ℝ) ^ (Real.log ((b - 1 : ℕ) : ℝ) / Real.log (b : ℝ)) := by
  have hcongr :
      (Finset.Iic N).filter (fun m : ℕ ↦ d ∉ Nat.digits b m) =
        (Finset.Iic N).filter (Nat.OmitsDigit b d) := by
    refine Finset.filter_congr fun m _ ↦ ?_
    exact Nat.omitsDigit_iff.symm
  rw [hcongr]
  exact Nat.card_filter_omitsDigit_Iic_le_rpow hb hd1 hdb hN

/-- For every base `b ≥ 2`, the missing-digit growth exponent `Real.log (b - 1) / Real.log b` lies
in `[0, 1)`, confirming that omitting a digit produces a thin set of integers. -/
theorem omitsDigit_exponent_lt_one {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ Real.log ((b - 1 : ℕ) : ℝ) / Real.log (b : ℝ) ∧
      Real.log ((b - 1 : ℕ) : ℝ) / Real.log (b : ℝ) < 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hb_sub_ge : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ b - 1)
  have hb_sub_lt : ((b - 1 : ℕ) : ℝ) < (b : ℝ) := by
    exact_mod_cast (by omega : b - 1 < b)
  constructor
  · exact div_nonneg (Real.log_nonneg hb_sub_ge) hlogb.le
  · rw [div_lt_one hlogb]
    exact Real.log_lt_log (by positivity) hb_sub_lt

/-- In base `2`, no prime number omits the digit `1`: `{p | p.Prime ∧ 1 ∉ Nat.digits 2 p} = ∅`. -/
theorem setOf_prime_omits_binary_one_eq_empty :
    {p : ℕ | p.Prime ∧ 1 ∉ Nat.digits 2 p} = ∅ := by
  simpa only [Nat.omitsDigit_iff] using Nat.setOf_prime_omitsDigit_two_one_eq_empty

/-- In base `2`, a prime `p` omits the digit `0` if and only if `p` is a Mersenne prime
`2 ^ k - 1` with `2 ≤ k`. -/
theorem prime_omits_binary_zero_iff_mersenne {p : ℕ} :
    p.Prime ∧ 0 ∉ Nat.digits 2 p ↔ p.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ p = 2 ^ k - 1 := by
  simpa only [Nat.omitsDigit_iff] using Nat.prime_and_omitsDigit_two_zero_iff_mersenne

/-- Small Mersenne prime benchmarks (`3 = 2 ^ 2 - 1`, `7 = 2 ^ 3 - 1`, `31 = 2 ^ 5 - 1`,
`127 = 2 ^ 7 - 1`) omitting `0` in base `2`. -/
theorem mersenne_prime_binary_examples :
    ∀ p ∈ ({3, 7, 31, 127} : Finset ℕ), p.Prime ∧ 0 ∉ Nat.digits 2 p := by
  decide

/-! ### 3. Circle-Method Fourier Orthogonality Identities -/

/-- Orthogonality of integer-frequency characters $e^{2\pi i k \alpha}$ over `[0, 1]`. -/
private lemma integral_exp_two_pi_I_int_mul (k : ℤ) :
    (∫ α in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    change (∫ α in (0 : ℝ)..1, Complex.exp (c * (α : ℂ))) = 0
    rw [integral_exp_mul_complex hc]
    have hc1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have hexp : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hc0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [hc1, hc0, sub_self, zero_div]

private lemma intervalIntegrable_exp_two_pi_I_int_mul (k : ℤ) :
    IntervalIntegrable
      (fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)))
      MeasureTheory.volume 0 1 :=
  Continuous.intervalIntegrable (by fun_prop) 0 1

/-- Prime exponential sum $S(\alpha) = \sum_{p \le N} e^{2\pi i p \alpha}$ over primes `p ≤ N`. -/
noncomputable def primeExpSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ))

/-- Definitional unfolding of `primeExpSum`. -/
theorem primeExpSum_def (N : ℕ) (α : ℝ) :
    primeExpSum N α =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) := by
  rfl

/-- Filtering `Finset.Icc 1 N` vs `Finset.Iic N` by `Nat.Prime` gives the identical finset since
`0` is not prime. -/
theorem filter_prime_Icc_eq_filter_prime_Iic (N : ℕ) :
    (Finset.Icc 1 N).filter Nat.Prime = (Finset.Iic N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
  exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ ↦ ⟨hpN, hp⟩, fun ⟨hpN, hp⟩ ↦ ⟨⟨hp.one_le, hpN⟩, hp⟩⟩

/-- Equivalent formulation of `primeExpSum` summing over `(Finset.Iic N).filter Nat.Prime`. -/
theorem primeExpSum_eq_sum_Iic (N : ℕ) (α : ℝ) :
    primeExpSum N α =
      ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) := by
  rw [primeExpSum_def, filter_prime_Icc_eq_filter_prime_Iic]

/-- `primeExpSum 0 α = 0` since there are no primes `p ≤ 0`. -/
@[simp]
theorem primeExpSum_zero (α : ℝ) : primeExpSum 0 α = 0 := by
  simp [primeExpSum]

/-- `1`-periodicity of `primeExpSum` on the real line. -/
theorem primeExpSum_add_one (N : ℕ) (α : ℝ) :
    primeExpSum N (α + 1) = primeExpSum N α := by
  simp only [primeExpSum_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsplit :
      2 * Real.pi * Complex.I * (p : ℂ) * ((α + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ) +
          (p : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- At `α = 0`, `primeExpSum N 0` counts the primes `p ≤ N`. -/
@[simp]
theorem primeExpSum_eval_zero (N : ℕ) :
    primeExpSum N 0 = (((Finset.Icc 1 N).filter Nat.Prime).card : ℂ) := by
  simp [primeExpSum]

/-- Number of ordered binary Goldbach representations
$r(N) = \#\{(p, q) : 1 \le p, q \le N,\, p, q\text{ prime},\, p + q = N\}$. -/
def goldbachRepCount (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).filter Nat.Prime ×ˢ (Finset.Icc 1 N).filter Nat.Prime).filter
    (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 = N)).card

/-- Definitional unfolding of `goldbachRepCount`. -/
theorem goldbachRepCount_def (N : ℕ) :
    goldbachRepCount N =
      (((Finset.Icc 1 N).filter Nat.Prime ×ˢ (Finset.Icc 1 N).filter Nat.Prime).filter
        (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 = N)).card := by
  rfl

/-- Every pair of primes `(p, q)` with `p + q = N` automatically satisfies `1 ≤ p, q ≤ N`, so
`goldbachRepCount N` counts all ordered prime pairs summing to `N` without artificial truncation. -/
theorem mem_filter_goldbach_iff {N : ℕ} {pq : ℕ × ℕ} :
    pq ∈ (((Finset.Icc 1 N).filter Nat.Prime ×ˢ (Finset.Icc 1 N).filter Nat.Prime).filter
      (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 = N)) ↔
      pq.1.Prime ∧ pq.2.Prime ∧ pq.1 + pq.2 = N := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨_, hp⟩, ⟨_, hq⟩⟩, hsum⟩ ↦ ⟨hp, hq, hsum⟩, fun ⟨hp, hq, hsum⟩ ↦ ?_⟩
  have hp1 : 1 ≤ pq.1 := hp.one_le
  have hq1 : 1 ≤ pq.2 := hq.one_le
  exact ⟨⟨⟨⟨hp1, by omega⟩, hp⟩, ⟨⟨hq1, by omega⟩, hq⟩⟩, hsum⟩

/-- Small benchmark values of `goldbachRepCount`: `r(2) = 0`, `r(4) = 1` (`2 + 2`), `r(6) = 1`
(`3 + 3`), `r(8) = 2` (`3 + 5, 5 + 3`), and `r(10) = 3` (`3 + 7, 5 + 5, 7 + 3`). -/
theorem goldbachRepCount_small_values :
    goldbachRepCount 2 = 0 ∧
      goldbachRepCount 4 = 1 ∧
      goldbachRepCount 6 = 1 ∧
      goldbachRepCount 8 = 2 ∧
      goldbachRepCount 10 = 3 := by
  decide

/-- Circle-method Fourier identity for binary Goldbach representations: for every `N : ℕ`,
$\int_0^1 S(\alpha)^2 e^{-2\pi i N \alpha}\,d\alpha = r(N)$. -/
theorem goldbach_circle_method_identity (N : ℕ) :
    (∫ α in (0 : ℝ)..1,
      primeExpSum N α ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ))) =
      (goldbachRepCount N : ℂ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hexpand : ∀ α : ℝ,
      primeExpSum N α ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)) =
        ∑ pq ∈ P ×ˢ P,
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((pq.1 : ℤ) + (pq.2 : ℤ) - (N : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [primeExpSum_def, sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_int_mul]
    have hcond : ∀ pq : ℕ × ℕ,
        (if ((pq.1 : ℤ) + (pq.2 : ℤ) - (N : ℤ)) = 0 then (1 : ℂ) else 0) =
          if pq.1 + pq.2 = N then (1 : ℂ) else 0 := by
      intro pq
      have hiff : ((pq.1 : ℤ) + (pq.2 : ℤ) - (N : ℤ)) = 0 ↔ pq.1 + pq.2 = N := by
        omega
      by_cases hsum : pq.1 + pq.2 = N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hsum) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hsum,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    simp_rw [hcond, Finset.sum_boole]
    rw [goldbachRepCount_def]
  · intro pq _
    exact intervalIntegrable_exp_two_pi_I_int_mul ((pq.1 : ℤ) + (pq.2 : ℤ) - (N : ℤ))

/-- Exponential sum $M(\alpha) = \sum_{1 \le m \le N,\, m \in M} e^{2\pi i m \alpha}$ over positive
elements of a decidable subset `M : Set ℕ` up to `N`. -/
noncomputable def subsetExpSum (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (· ∈ M),
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

/-- Definitional unfolding of `subsetExpSum`. -/
theorem subsetExpSum_def (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    subsetExpSum M N α =
      ∑ m ∈ (Finset.Icc 1 N).filter (· ∈ M),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
  rfl

/-- Exponential sum $\sum_{0 \le m \le N,\, m \in M} e^{2\pi i m \alpha}$ over elements of a
decidable subset `M : Set ℕ` in `[0, N]`. -/
noncomputable def subsetExpSumIic (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Iic N).filter (· ∈ M),
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

/-- Definitional unfolding of `subsetExpSumIic`. -/
theorem subsetExpSumIic_def (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    subsetExpSumIic M N α =
      ∑ m ∈ (Finset.Iic N).filter (· ∈ M),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
  rfl

/-- `1`-periodicity of `subsetExpSum` on the real line. -/
theorem subsetExpSum_add_one (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    subsetExpSum M N (α + 1) = subsetExpSum M N α := by
  simp only [subsetExpSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsplit :
      2 * Real.pi * Complex.I * (m : ℂ) * ((α + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Complex conjugation reflects the argument of `subsetExpSum`:
$\overline{M(\alpha)} = M(-\alpha)$. -/
theorem conj_subsetExpSum (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    starRingEnd ℂ (subsetExpSum M N α) = subsetExpSum M N (-α) := by
  simp only [subsetExpSum_def, map_sum, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    Complex.ofReal_neg]
  ring

/-- General binary Fourier orthogonality over `Finset.Icc 1 N`: for any decidable subsets
`M₁, M₂ : Set ℕ`, integrating `subsetExpSum M₁ N α * subsetExpSum M₂ N (-α)` over `[0, 1]` counts
`1 ≤ n ≤ N` in `M₁ ∩ M₂`. -/
theorem subset_inter_circle_method_identity
    (M₁ M₂ : Set ℕ) [DecidablePred (· ∈ M₁)] [DecidablePred (· ∈ M₂)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, subsetExpSum M₁ N α * subsetExpSum M₂ N (-α)) =
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦ n ∈ M₁ ∧ n ∈ M₂)).card : ℂ) := by
  let S₁ := (Finset.Icc 1 N).filter (· ∈ M₁)
  let S₂ := (Finset.Icc 1 N).filter (· ∈ M₂)
  have hexpand : ∀ α : ℝ,
      subsetExpSum M₁ N α * subsetExpSum M₂ N (-α) =
        ∑ nm ∈ S₁ ×ˢ S₂,
          Complex.exp
            (2 * Real.pi * Complex.I * (((nm.1 : ℤ) - (nm.2 : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [subsetExpSum_def, subsetExpSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun nm _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_int_mul]
    have hcond : ∀ nm : ℕ × ℕ,
        (if ((nm.1 : ℤ) - (nm.2 : ℤ)) = 0 then (1 : ℂ) else 0) =
          if nm.1 = nm.2 then (1 : ℂ) else 0 := by
      intro nm
      have hiff : ((nm.1 : ℤ) - (nm.2 : ℤ)) = 0 ↔ nm.1 = nm.2 := by
        omega
      by_cases heq : nm.1 = nm.2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr heq) h,
          ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) heq,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    simp_rw [hcond, Finset.sum_boole]
    have hcard :
        ((S₁ ×ˢ S₂).filter (fun nm : ℕ × ℕ ↦ nm.1 = nm.2)).card =
          ((Finset.Icc 1 N).filter (fun n : ℕ ↦ n ∈ M₁ ∧ n ∈ M₂)).card := by
      symm
      refine Finset.card_bij (fun n _ ↦ (n, n)) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_Icc, hn₁, hn₂⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hn_Icc, hn₁⟩, Finset.mem_filter.mpr ⟨hn_Icc, hn₂⟩⟩, rfl⟩
      · intro n₁ _ n₂ _ heq
        exact (Prod.mk.inj heq).1
      · intro nm hnm
        obtain ⟨hnm_prod, hnm_eq⟩ := Finset.mem_filter.mp hnm
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hnm_prod
        obtain ⟨hn_Icc, hn₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, hm₂⟩ := Finset.mem_filter.mp h₂
        refine ⟨nm.1, Finset.mem_filter.mpr ⟨hn_Icc, hn₁, hnm_eq ▸ hm₂⟩, ?_⟩
        exact Prod.ext rfl hnm_eq
    exact_mod_cast hcard
  · intro nm _
    exact intervalIntegrable_exp_two_pi_I_int_mul ((nm.1 : ℤ) - (nm.2 : ℤ))

/-- Parseval `L²`-identity for `subsetExpSum` on `[0, 1]`, quantifying mean-square cancellation
$\int_0^1 |M(\alpha)|^2\,d\alpha = \#\{1 \le m \le N : m \in M\}$. -/
theorem integral_norm_sq_subsetExpSum (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖subsetExpSum M N α‖ ^ 2) =
      (((Finset.Icc 1 N).filter (· ∈ M)).card : ℝ) := by
  have hcast : ∀ α : ℝ,
      ((‖subsetExpSum M N α‖ ^ 2 : ℝ) : ℂ) =
        subsetExpSum M N α * subsetExpSum M N (-α) := by
    intro α
    rw [← conj_subsetExpSum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_complex :
      ((∫ α in (0 : ℝ)..1, ‖subsetExpSum M N α‖ ^ 2 : ℝ) : ℂ) =
        (((Finset.Icc 1 N).filter (· ∈ M)).card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hcast]
    rw [subset_inter_circle_method_identity]
    have hdiag :
        (Finset.Icc 1 N).filter (fun n : ℕ ↦ n ∈ M ∧ n ∈ M) =
          (Finset.Icc 1 N).filter (· ∈ M) :=
      Finset.filter_congr fun _ _ ↦ and_self_iff
    rw [hdiag]
  exact Complex.ofReal_injective hint_complex

/-- Parseval `L²`-identity for `primeExpSum` on `[0, 1]`:
$\int_0^1 |S(\alpha)|^2\,d\alpha = \#\{1 \le p \le N : p\text{ prime}\}$. -/
theorem integral_norm_sq_primeExpSum (N : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2) =
      (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := by
  have hprime_eq : ∀ α : ℝ, primeExpSum N α = subsetExpSum {p : ℕ | p.Prime} N α := by
    intro α
    simp only [primeExpSum_def, subsetExpSum_def]
    congr 1
  simp_rw [hprime_eq]
  simpa only [Set.mem_ofPred_eq] using integral_norm_sq_subsetExpSum {p : ℕ | p.Prime} N

/-- Circle-method Fourier identity for counting primes in a subset `M` up to `N`:
$\int_0^1 S(\alpha) M(-\alpha)\,d\alpha = \#\{1 \le p \le N : p\text{ prime},\, p \in M\}$. -/
theorem prime_subset_circle_method_identity (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * subsetExpSum M N (-α)) =
      (((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ M)).card : ℂ) := by
  have hprime_eq : ∀ α : ℝ, primeExpSum N α = subsetExpSum {p : ℕ | p.Prime} N α := by
    intro α
    simp only [primeExpSum_def, subsetExpSum_def]
    congr 1
  simp_rw [hprime_eq]
  simpa only [Set.mem_ofPred_eq] using subset_inter_circle_method_identity {p : ℕ | p.Prime} M N

/-- Circle-method Fourier identity using `subsetExpSumIic` (`0 ≤ m ≤ N`): because `0` is not
prime, including `m = 0` in $M(\alpha)$ leaves $\int_0^1 S(\alpha) M(-\alpha)\,d\alpha$ unchanged
and equal to the count of primes in `M` up to `N`. -/
theorem prime_subset_circle_method_identity_Iic (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * subsetExpSumIic M N (-α)) =
      (((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ M)).card : ℂ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let Q := (Finset.Iic N).filter (· ∈ M)
  have hexpand : ∀ α : ℝ,
      primeExpSum N α * subsetExpSumIic M N (-α) =
        ∑ pm ∈ P ×ˢ Q,
          Complex.exp
            (2 * Real.pi * Complex.I * (((pm.1 : ℤ) - (pm.2 : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [primeExpSum_def, subsetExpSumIic_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun pm _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_int_mul]
    have hcond : ∀ pm : ℕ × ℕ,
        (if ((pm.1 : ℤ) - (pm.2 : ℤ)) = 0 then (1 : ℂ) else 0) =
          if pm.1 = pm.2 then (1 : ℂ) else 0 := by
      intro pm
      have hiff : ((pm.1 : ℤ) - (pm.2 : ℤ)) = 0 ↔ pm.1 = pm.2 := by
        omega
      by_cases heq : pm.1 = pm.2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr heq) h,
          ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) heq,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    simp_rw [hcond, Finset.sum_boole]
    have hcard :
        ((P ×ˢ Q).filter (fun pm : ℕ × ℕ ↦ pm.1 = pm.2)).card =
          ((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ M)).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ (p, p)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_Icc, hp_prime, hpM⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hp_Icc, hp_prime⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp hp_Icc).2, hpM⟩
      · intro p₁ _ p₂ _ heq
        exact (Prod.mk.inj heq).1
      · intro pm hpm
        obtain ⟨hpm_prod, hpm_eq⟩ := Finset.mem_filter.mp hpm
        obtain ⟨hpP, hmQ⟩ := Finset.mem_product.mp hpm_prod
        obtain ⟨hp_Icc, hp_prime⟩ := Finset.mem_filter.mp hpP
        obtain ⟨_, hmM⟩ := Finset.mem_filter.mp hmQ
        refine ⟨pm.1, Finset.mem_filter.mpr ⟨hp_Icc, hp_prime, hpm_eq ▸ hmM⟩, ?_⟩
        exact Prod.ext rfl hpm_eq
    exact_mod_cast hcard
  · intro pm _
    exact intervalIntegrable_exp_two_pi_I_int_mul ((pm.1 : ℤ) - (pm.2 : ℤ))

/-- Missing-`7` circle-method Fourier identity (over `1 ≤ m ≤ N`):
$\int_0^1 S(\alpha) M(-\alpha)\,d\alpha =
  \#\{1 \le p \le N : p\text{ prime},\, p \in \mathcal{M}\}$. -/
theorem prime_noSevenSet_circle_method_identity (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * subsetExpSum noSevenSet N (-α)) =
      (((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card : ℂ) :=
  prime_subset_circle_method_identity noSevenSet N

/-- Missing-`7` circle-method Fourier identity (over `0 ≤ m ≤ N`):
$\int_0^1 S(\alpha) M(-\alpha)\,d\alpha =
  \#\{1 \le p \le N : p\text{ prime},\, p \in \mathcal{M}\}$. -/
theorem prime_noSevenSet_circle_method_identity_Iic (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * subsetExpSumIic noSevenSet N (-α)) =
      (((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card : ℂ) :=
  prime_subset_circle_method_identity_Iic noSevenSet N

/-! ### 4. Vanishing and Counterexamples for the Literal Unindexed Summand -/

/-- Literal unindexed sum $\sum_{1 \le m \le N,\, m \in M} e^{2\pi i \alpha}$ omitting the
summation variable `m` in the phase exponent. -/
noncomputable def literalUnindexedExpSum (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    ℂ :=
  ∑ _ ∈ (Finset.Icc 1 N).filter (· ∈ M), Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))

/-- Definitional unfolding of `literalUnindexedExpSum`. -/
theorem literalUnindexedExpSum_def (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    literalUnindexedExpSum M N α =
      ∑ _ ∈ (Finset.Icc 1 N).filter (· ∈ M), Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) := by
  rfl

/-- Literal unindexed sum $\sum_{0 \le m \le N,\, m \in M} e^{2\pi i \alpha}$ over `Finset.Iic N`
omitting `m` in the phase exponent. -/
noncomputable def literalUnindexedExpSumIic (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ)
    (α : ℝ) : ℂ :=
  ∑ _ ∈ (Finset.Iic N).filter (· ∈ M), Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))

/-- Definitional unfolding of `literalUnindexedExpSumIic`. -/
theorem literalUnindexedExpSumIic_def (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) (α : ℝ) :
    literalUnindexedExpSumIic M N α =
      ∑ _ ∈ (Finset.Iic N).filter (· ∈ M), Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) := by
  rfl

private lemma integral_primeExpSum_mul_exp_neg_two_pi_I_eq_zero (N : ℕ) :
    (∫ α in (0 : ℝ)..1,
      primeExpSum N α * Complex.exp (2 * Real.pi * Complex.I * ((-α : ℝ) : ℂ))) = 0 := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hexpand : ∀ α : ℝ,
      primeExpSum N α * Complex.exp (2 * Real.pi * Complex.I * ((-α : ℝ) : ℂ)) =
        ∑ p ∈ P,
          Complex.exp (2 * Real.pi * Complex.I * (((p : ℤ) - 1 : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [primeExpSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_int_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_two : 2 ≤ p := hp_prime.two_le
    have hne : ((p : ℤ) - 1) ≠ 0 := by
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro p _
    exact intervalIntegrable_exp_two_pi_I_int_mul ((p : ℤ) - 1)

/-- For every subset `M` and every `N : ℕ`, integrating `primeExpSum N α` against
`literalUnindexedExpSum M N (-α)` over `[0, 1]` yields `0`, because every prime `p` satisfies
`p ≥ 2` and hence `(p : ℤ) - 1 ≠ 0`. -/
theorem integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero
    (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * literalUnindexedExpSum M N (-α)) = 0 := by
  have hconst : ∀ α : ℝ,
      primeExpSum N α * literalUnindexedExpSum M N (-α) =
        (((Finset.Icc 1 N).filter (· ∈ M)).card : ℂ) *
          (primeExpSum N α * Complex.exp (2 * Real.pi * Complex.I * ((-α : ℝ) : ℂ))) := by
    intro α
    rw [literalUnindexedExpSum_def, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hconst]
  rw [intervalIntegral.integral_const_mul, integral_primeExpSum_mul_exp_neg_two_pi_I_eq_zero,
    mul_zero]

/-- Analogous vanishing over `Finset.Iic N`: for every subset `M` and every `N : ℕ`, integrating
`primeExpSum N α` against `literalUnindexedExpSumIic M N (-α)` over `[0, 1]` yields `0`. -/
theorem integral_primeExpSum_mul_literalUnindexedExpSumIic_eq_zero
    (M : Set ℕ) [DecidablePred (· ∈ M)] (N : ℕ) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * literalUnindexedExpSumIic M N (-α)) = 0 := by
  have hconst : ∀ α : ℝ,
      primeExpSum N α * literalUnindexedExpSumIic M N (-α) =
        (((Finset.Iic N).filter (· ∈ M)).card : ℂ) *
          (primeExpSum N α * Complex.exp (2 * Real.pi * Complex.I * ((-α : ℝ) : ℂ))) := by
    intro α
    rw [literalUnindexedExpSumIic_def, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hconst]
  rw [intervalIntegral.integral_const_mul, integral_primeExpSum_mul_exp_neg_two_pi_I_eq_zero,
    mul_zero]

/-- Concrete counterexample at `N = 2` on `noSevenSet` (summing over `1 ≤ m ≤ 2`): there is `1`
prime in `noSevenSet` up to `2` (namely `2`), whereas the integral with `literalUnindexedExpSum`
evaluates to `0 ≠ 1`. -/
theorem literal_unindexed_noSevenSet_counterexample_two :
    ((Finset.Icc 1 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card = 1 ∧
      (∫ α in (0 : ℝ)..1, primeExpSum 2 α * literalUnindexedExpSum noSevenSet 2 (-α)) ≠
        (((Finset.Icc 1 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card : ℂ) := by
  have hcard : ((Finset.Icc 1 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card = 1 := by
    decide
  refine ⟨hcard, ?_⟩
  rw [integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero, hcard, Nat.cast_one]
  exact zero_ne_one

/-- Concrete counterexample at `N = 2` on `noSevenSet` (summing over `0 ≤ m ≤ 2`): there is `1`
prime in `noSevenSet` in `[0, 2]`, whereas the integral with `literalUnindexedExpSumIic` evaluates
to `0 ≠ 1`. -/
theorem literal_unindexed_noSevenSet_counterexample_two_Iic :
    ((Finset.Iic 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card = 1 ∧
      (∫ α in (0 : ℝ)..1, primeExpSum 2 α * literalUnindexedExpSumIic noSevenSet 2 (-α)) ≠
        (((Finset.Iic 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card : ℂ) := by
  have hcard : ((Finset.Iic 2).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card = 1 := by
    decide
  refine ⟨hcard, ?_⟩
  rw [integral_primeExpSum_mul_literalUnindexedExpSumIic_eq_zero, hcard, Nat.cast_one]
  exact zero_ne_one

/-- All-`N ≥ 2` persistence of the discrepancy on `noSevenSet`: for every `N ≥ 2`, the literal
unindexed integral vanishes while the prime count in `noSevenSet` up to `N` is strictly positive
(since `2` is a prime in `noSevenSet`). -/
theorem literal_unindexed_noSevenSet_ne_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    (∫ α in (0 : ℝ)..1, primeExpSum N α * literalUnindexedExpSum noSevenSet N (-α)) ≠
      (((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card : ℂ) := by
  rw [integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero]
  have h2mem : 2 ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, Nat.prime_two, ?_⟩
    decide
  have hpos : 0 < ((Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p ∈ noSevenSet)).card :=
    Finset.card_pos.mpr ⟨2, h2mem⟩
  exact (Nat.cast_ne_zero.mpr hpos.ne').symm

end Papers.arxiv_2207_03463

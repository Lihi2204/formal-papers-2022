module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v2), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2203_07227.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_07227.OddSequence

/-!
# Ratio Bounds, Asymptotic Limit, and Errata Witnesses

This module establishes the exact block-of-5 structural identities relating the even and odd
Smarandache sigma-product-of-digits sequences `evenSigmaProd` ($a(n)$) and `oddSigmaProd`
($b(n)$), proves unconditionally that $4/5 \le a(n)/b(n) \le 2$ for all $n \ge 1$ and
$4/5 \le a(n)/b(n) < 1$ for all $n \ge 5$, deduces an explicit geometric convergence rate
$a(n)/b(n) \to 4/5$ as $n \to \infty$, and compiles counterexample witnesses for four source
errata, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_07227.evenSigmaProd_five_mul_add`,
  `Papers.arxiv_2203_07227.oddSigmaProd_five_mul_add`: block-of-5 formulas for
  $a(5q + r)$ and $b(5q + r)$ ($0 \le r \le 4$).
- `Papers.arxiv_2203_07227.five_mul_evenSigmaProd_five_mul` and
  `Papers.arxiv_2203_07227.four_mul_oddSigmaProd_le_five_mul_evenSigmaProd`:
  exact ratio $5a(5q) = 4b(5q)$ and global inequality $4b(n) \le 5a(n)$.
- `Papers.arxiv_2203_07227.evenSigmaProd_lt_oddSigmaProd`,
  `Papers.arxiv_2203_07227.ratio_mem_Icc`, and
  `Papers.arxiv_2203_07227.ratio_mem_Ico_of_five_le`: unconditional proof of the ratio bounds
  $4/5 \le a(n)/b(n) \le 2$ ($n \ge 1$) and $4/5 \le a(n)/b(n) < 1$ ($n \ge 5$).
- `Papers.arxiv_2203_07227.ratio_sub_four_fifths_le` and
  `Papers.arxiv_2203_07227.tendsto_evenSigmaProd_div_oddSigmaProd`: explicit convergence rate
  and unconditional limit $\lim_{n \to \infty} a(n)/b(n) = 4/5$.
- `Papers.arxiv_2203_07227.errata_def3_oddContribSum_even_endpoints`,
  `Papers.arxiv_2203_07227.errata_def3_example_typo`,
  `Papers.arxiv_2203_07227.errata_thm5_proof_k0`, and
  `Papers.arxiv_2203_07227.errata_cor_t8_proof_ratio_bound`: formal counterexample witnesses for
  the typos and invalid intermediate proof claims noted in `README.md#formalization-notes`.

## Source correspondence

Formalizes Section 5 (Conjecture , Eq. L668, and Corollary ) and
compiles counterexample witnesses for the errata in Definition 3(2) (L84–L87, L95), the proof of
Theorem 5  (L542), and the proof of Corollary  (L680) of Luca Onnis,
*On the general Smarandache's sigma product of digits*, `arXiv:2203.07227v2`,
`main.tex`.

## Formalization Notes

In the proof of Corollary  (`main.tex`, line 680), the intermediate inequality
$a(n)/b(n) \le f(n)/g(n)$ does not hold pointwise (see `errata_cor_t8_proof_ratio_bound`); here
both Conjecture  and Corollary  are proved unconditionally from the
block-of-5 decomposition. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_07227

open Finset Filter

/-! ### Part 1: Block-of-5 exact structure identities -/

/-- Exact value of `evenSigmaProd` within a block of 5 indices `5 * q + r` (`r ≤ 4`). -/
theorem evenSigmaProd_five_mul_add (q : ℕ) {r : ℕ} (hr : r ≤ 4) :
    evenSigmaProd (5 * q + r) = evenSigmaProd (5 * q) + prefixDigitProd q * (r * (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 5 * q + (r + 1) = (5 * q + r) + 1 by omega, evenSigmaProd_succ,
      ih (by omega), show 2 * (5 * q + r + 1) = 10 * q + 2 * (r + 1) by omega,
      digitProd_ten_mul_add_eq_prefix q (by omega)]
    ring

/-- Exact value of `oddSigmaProd` within a block of 5 indices `5 * q + r` (`r ≤ 4`). -/
theorem oddSigmaProd_five_mul_add (q : ℕ) {r : ℕ} (hr : r ≤ 4) :
    oddSigmaProd (5 * q + r) = oddSigmaProd (5 * q) + prefixDigitProd q * r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 5 * q + (r + 1) = (5 * q + r) + 1 by omega, oddSigmaProd_succ,
      ih (by omega), show 2 * (5 * q + r) + 1 = 10 * q + (2 * r + 1) by omega,
      digitProd_ten_mul_add_eq_prefix q (by omega)]
    ring

/-- Step identity for `evenSigmaProd` across a complete block of 5 indices. -/
theorem evenSigmaProd_five_mul_succ (q : ℕ) :
    evenSigmaProd (5 * (q + 1)) = evenSigmaProd (5 * q) + 20 * prefixDigitProd q := by
  rw [show 5 * (q + 1) = (5 * q + 4) + 1 by omega, evenSigmaProd_succ,
    show 2 * (5 * q + 4 + 1) = 10 * (q + 1) by omega, digitProd_ten_mul, add_zero,
    evenSigmaProd_five_mul_add q le_rfl]
  ring

/-- Step identity for `oddSigmaProd` across a complete block of 5 indices. -/
theorem oddSigmaProd_five_mul_succ (q : ℕ) :
    oddSigmaProd (5 * (q + 1)) = oddSigmaProd (5 * q) + 25 * prefixDigitProd q := by
  rw [show 5 * (q + 1) = (5 * q + 4) + 1 by omega, oddSigmaProd_succ,
    show 2 * (5 * q + 4) + 1 = 10 * q + 9 by omega,
    digitProd_ten_mul_add_eq_prefix q (by norm_num),
    oddSigmaProd_five_mul_add q le_rfl]
  ring

/-- Exact proportionality `5 * a(5q) = 4 * b(5q)` at every multiple of 5. -/
theorem five_mul_evenSigmaProd_five_mul (q : ℕ) :
    5 * evenSigmaProd (5 * q) = 4 * oddSigmaProd (5 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [evenSigmaProd_five_mul_succ, oddSigmaProd_five_mul_succ]
    omega

/-- Exact excess `5 * a(5q + r) - 4 * b(5q + r) = prefixDigitProd q * (r ^ 2 + 5 * r)` for
`r ≤ 4`. -/
theorem five_mul_evenSigmaProd_eq_four_mul_oddSigmaProd_add (q : ℕ) {r : ℕ} (hr : r ≤ 4) :
    5 * evenSigmaProd (5 * q + r) =
      4 * oddSigmaProd (5 * q + r) + prefixDigitProd q * (r ^ 2 + 5 * r) := by
  rw [evenSigmaProd_five_mul_add q hr, oddSigmaProd_five_mul_add q hr, mul_add, mul_add,
    five_mul_evenSigmaProd_five_mul q]
  ring

/-- Global lower-bound inequality `4 * b(n) ≤ 5 * a(n)` for every natural number `n`. -/
theorem four_mul_oddSigmaProd_le_five_mul_evenSigmaProd (n : ℕ) :
    4 * oddSigmaProd n ≤ 5 * evenSigmaProd n := by
  have h := five_mul_evenSigmaProd_eq_four_mul_oddSigmaProd_add (n / 5) (r := n % 5) (by omega)
  rw [show 5 * (n / 5) + n % 5 = n by omega] at h
  omega

/-! ### Part 2: Strict dominance `a(n) < b(n)` for `n ≥ 5` and ratio bounds -/

private lemma exists_pow_ten_bounds :
    ∀ q : ℕ, 1 ≤ q → ∃ k : ℕ, 10 ^ k ≤ q ∧ q < 10 ^ (k + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases h10 : q < 10
    · exact ⟨0, by simp [hq], by simpa using h10⟩
    · have hqdiv_pos : 1 ≤ q / 10 := by omega
      have hqdiv_lt : q / 10 < q := by omega
      rcases ih (q / 10) hqdiv_lt hqdiv_pos with ⟨k, hk1, hk2⟩
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · rw [pow_succ' 10 (k + 1)]
        omega

private lemma twenty_mul_lt_oddSigmaProd_five_mul_of_lt_ten {q : ℕ} (hq1 : 1 ≤ q)
    (hq10 : q < 10) : 20 * q < oddSigmaProd (5 * q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · have h := oddSigmaProd_five_mul_succ 0
      norm_num [oddSigmaProd_zero, prefixDigitProd_zero] at h ⊢
      omega
    · have hih := ih (by omega) (by omega)
      have hsucc := oddSigmaProd_five_mul_succ q
      have hpref : prefixDigitProd q = q := by
        rw [prefixDigitProd_of_ne_zero hq0, digitProd_of_lt_ten (by omega)]
      omega

private lemma oddSigmaProd_hundred : oddSigmaProd 100 = 2275 := by
  have h1 : oddSigmaProd 100 = oddContribSum 1 199 := by
    simpa using (oddContribSum_one_eq (n := 100) (by norm_num)).symm
  have hsplit : oddContribSum 1 199 = oddContribSum 1 99 + oddContribSum 100 199 := by
    simpa using oddContribSum_split (a := 1) (m := 99) (c := 199) (by norm_num) (by norm_num)
  have h50 : oddContribSum 1 99 = 1150 := by
    have h50eq := oddSigmaProd_five_mul_pow_eq 1
    have h44 := fortyFour_mul_oddSigmaProd_five_mul_pow 1
    norm_num at h50eq h44
    omega
  have h100 : oddContribSum 100 199 = 1125 := by
    have hlead := oddContribSum_leading_digit_block (m := 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hblk := oddContribSum_pow_ten_block (k := 2) (by norm_num)
    norm_num at hlead hblk
    omega
  omega

/-- For every `q ≥ 1`, twenty times the prefix digit product is strictly less than `b(5q)`. -/
theorem twenty_mul_prefixDigitProd_lt_oddSigmaProd_five_mul {q : ℕ} (hq : 1 ≤ q) :
    20 * prefixDigitProd q < oddSigmaProd (5 * q) := by
  by_cases h10 : q < 10
  · have hpref : prefixDigitProd q = q := by
      rw [prefixDigitProd_of_ne_zero (by omega), digitProd_of_lt_ten h10]
    rw [hpref]
    exact twenty_mul_lt_oddSigmaProd_five_mul_of_lt_ten hq h10
  · by_cases h20 : q < 20
    · have hpref : prefixDigitProd q = q - 10 := by
        rw [prefixDigitProd_of_ne_zero (by omega)]
        conv_lhs => rw [show q = 10 * 1 + (q - 10) by omega]
        rw [digitProd_ten_mul_add_eq_prefix 1 (by omega),
          prefixDigitProd_of_ne_zero (by norm_num),
          digitProd_of_lt_ten (by norm_num), one_mul]
      have h50 : oddSigmaProd 50 = 1150 := by
        have h44 := fortyFour_mul_oddSigmaProd_five_mul_pow 1
        norm_num at h44
        omega
      have hmono : oddSigmaProd 50 ≤ oddSigmaProd (5 * q) := oddSigmaProd_mono (by omega)
      omega
    · by_cases h100 : q < 100
      · have hpref : prefixDigitProd q ≤ 81 := by
          simpa using prefixDigitProd_le_nine_pow (q := q) (k := 2) (by omega)
        have hmono : oddSigmaProd 100 ≤ oddSigmaProd (5 * q) := oddSigmaProd_mono (by omega)
        have h100val := oddSigmaProd_hundred
        omega
      · rcases exists_pow_ten_bounds q (by omega) with ⟨k, hk1, hk2⟩
        have hk_ge : 2 ≤ k := by
          by_contra hlt
          have hk_le : k + 1 ≤ 2 := by omega
          have hpow : 10 ^ (k + 1) ≤ 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk_le
          omega
        have hpref : prefixDigitProd q ≤ 9 ^ (k + 1) := prefixDigitProd_le_nine_pow hk2
        have hmono : oddSigmaProd (5 * 10 ^ k) ≤ oddSigmaProd (5 * q) :=
          oddSigmaProd_mono (Nat.mul_le_mul_left 5 hk1)
        have h44 := fortyFour_mul_oddSigmaProd_five_mul_pow k
        have h5 : 125 ≤ 5 ^ (k + 1) := by
          calc
            125 = 5 ^ 3 := by norm_num
            _ ≤ 5 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h45 : 125 * 9 ^ (k + 1) ≤ 45 ^ (k + 1) := by
          rw [show (45 : ℕ) = 5 * 9 by norm_num, mul_pow]
          exact Nat.mul_le_mul_right _ h5
        have h9pos : 1 ≤ 9 ^ (k + 1) := Nat.one_le_pow (k + 1) 9 (by norm_num)
        omega

/-- Strict dominance `a(n) < b(n)` for every `n ≥ 5`. -/
theorem evenSigmaProd_lt_oddSigmaProd {n : ℕ} (hn : 5 ≤ n) :
    evenSigmaProd n < oddSigmaProd n := by
  set q := n / 5
  set r := n % 5
  have hq : 1 ≤ q := by omega
  have hr : r ≤ 4 := by omega
  have hsplit : 5 * q + r = n := by omega
  have h1 := five_mul_evenSigmaProd_eq_four_mul_oddSigmaProd_add q hr
  have h2 := oddSigmaProd_five_mul_add q hr
  have h3 := twenty_mul_prefixDigitProd_lt_oddSigmaProd_five_mul hq
  rw [hsplit] at h1 h2
  have h4 : prefixDigitProd q * (r ^ 2 + 5 * r) =
      prefixDigitProd q * r ^ 2 + prefixDigitProd q * (5 * r) := by ring
  have h5 : prefixDigitProd q * (5 * r) ≤ 20 * prefixDigitProd q := by
    calc
      prefixDigitProd q * (5 * r) ≤ prefixDigitProd q * 20 := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * prefixDigitProd q := mul_comm _ _
  omega

/-- Global upper bound `a(n) ≤ 2 * b(n)` for every natural number `n`. -/
theorem evenSigmaProd_le_two_mul_oddSigmaProd (n : ℕ) :
    evenSigmaProd n ≤ 2 * oddSigmaProd n := by
  by_cases hn : 5 ≤ n
  · have hlt := evenSigmaProd_lt_oddSigmaProd hn
    omega
  · have ha := evenSigmaProd_five_mul_add 0 (r := n) (by omega)
    have hb := oddSigmaProd_five_mul_add 0 (r := n) (by omega)
    simp only [mul_zero, zero_add, evenSigmaProd_zero, oddSigmaProd_zero, prefixDigitProd_zero,
      one_mul] at ha hb
    rw [ha, hb]
    nlinarith

/-- Unconditional ratio bounds `4 / 5 ≤ a(n) / b(n) ≤ 2` for every `n ≥ 1`. -/
theorem ratio_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    (4 / 5 : ℝ) ≤ (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) ∧
      (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) ≤ 2 := by
  have hb_pos : (0 : ℝ) < (oddSigmaProd n : ℝ) := by exact_mod_cast oddSigmaProd_pos hn
  have hlow : (4 : ℝ) * (oddSigmaProd n : ℝ) ≤ 5 * (evenSigmaProd n : ℝ) := by
    exact_mod_cast four_mul_oddSigmaProd_le_five_mul_evenSigmaProd n
  have hup : (evenSigmaProd n : ℝ) ≤ 2 * (oddSigmaProd n : ℝ) := by
    exact_mod_cast evenSigmaProd_le_two_mul_oddSigmaProd n
  constructor
  · rw [le_div_iff₀ hb_pos]
    linarith
  · rw [div_le_iff₀ hb_pos]
    linarith

/-- Unconditional tightened ratio bounds `4 / 5 ≤ a(n) / b(n) < 1` for every `n ≥ 5`. -/
theorem ratio_mem_Ico_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (4 / 5 : ℝ) ≤ (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) ∧
      (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) < 1 := by
  have hb_pos : (0 : ℝ) < (oddSigmaProd n : ℝ) := by exact_mod_cast oddSigmaProd_pos (by omega)
  refine ⟨(ratio_mem_Icc (by omega)).1, ?_⟩
  rw [div_lt_one hb_pos]
  exact_mod_cast evenSigmaProd_lt_oddSigmaProd hn

/-! ### Part 3: Explicit convergence rate and unconditional limit `a(n) / b(n) → 4 / 5` -/

/-- Explicit geometric upper bound on the excess `a(n) / b(n) - 4 / 5` for `n ≥ 5 * 10 ^ k`. -/
theorem ratio_sub_four_fifths_le {k n : ℕ} (hn : 5 * 10 ^ k ≤ n) :
    (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) - 4 / 5 ≤
      (72 / 5 : ℝ) * (1 / 5 : ℝ) ^ (k + 1) := by
  set q := n / 5
  set r := n % 5
  have h10k_pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hq_ge : 10 ^ k ≤ q := by omega
  have hr : r ≤ 4 := by omega
  have hsplit : 5 * q + r = n := by omega
  rcases exists_pow_ten_bounds q (by omega) with ⟨m, hm1, hm2⟩
  have hkm : k ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ k := by omega
    have hpow : 10 ^ (m + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hexcess_nat : 5 * evenSigmaProd n ≤ 4 * oddSigmaProd n + 36 * 9 ^ (m + 1) := by
    have heq := five_mul_evenSigmaProd_eq_four_mul_oddSigmaProd_add q hr
    rw [hsplit] at heq
    have hpref : prefixDigitProd q ≤ 9 ^ (m + 1) := prefixDigitProd_le_nine_pow hm2
    have hr_bound : r ^ 2 + 5 * r ≤ 36 := by nlinarith
    have hmul : prefixDigitProd q * (r ^ 2 + 5 * r) ≤ 9 ^ (m + 1) * 36 :=
      Nat.mul_le_mul hpref hr_bound
    linarith
  have hnum : 5 * (evenSigmaProd n : ℝ) - 4 * (oddSigmaProd n : ℝ) ≤
      36 * (9 : ℝ) ^ (m + 1) := by
    have hcast : (5 : ℝ) * (evenSigmaProd n : ℝ) ≤
        4 * (oddSigmaProd n : ℝ) + 36 * (9 : ℝ) ^ (m + 1) := by
      exact_mod_cast hexcess_nat
    linarith
  have hden_nat : 45 ^ (m + 1) ≤ 2 * oddSigmaProd n := by
    have hmono : oddSigmaProd (5 * 10 ^ m) ≤ oddSigmaProd n :=
      oddSigmaProd_mono (by omega)
    have h44 := fortyFour_mul_oddSigmaProd_five_mul_pow m
    have h45_ge : 45 ≤ 45 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 45
    omega
  have hden : (5 / 2 : ℝ) * (45 : ℝ) ^ (m + 1) ≤ 5 * (oddSigmaProd n : ℝ) := by
    have hcast : (45 : ℝ) ^ (m + 1) ≤ 2 * (oddSigmaProd n : ℝ) := by exact_mod_cast hden_nat
    linarith
  have hb_pos : (0 : ℝ) < (oddSigmaProd n : ℝ) := by exact_mod_cast oddSigmaProd_pos (by omega)
  have hdiff :
      (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) - 4 / 5 =
        (5 * (evenSigmaProd n : ℝ) - 4 * (oddSigmaProd n : ℝ)) / (5 * (oddSigmaProd n : ℝ)) := by
    field_simp
  rw [hdiff]
  have hpow_le : (1 / 5 : ℝ) ^ (m + 1) ≤ (1 / 5 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h45_eq : (45 : ℝ) ^ (m + 1) = (9 : ℝ) ^ (m + 1) * (5 : ℝ) ^ (m + 1) := by
    rw [show (45 : ℝ) = 9 * 5 by norm_num, mul_pow]
  have hsimp :
      (36 * (9 : ℝ) ^ (m + 1)) / ((5 / 2 : ℝ) * (45 : ℝ) ^ (m + 1)) =
        (72 / 5 : ℝ) * (1 / 5 : ℝ) ^ (m + 1) := by
    rw [h45_eq, one_div_pow]
    have h9ne : (9 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have h5ne : (5 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    field_simp
    ring
  calc
    (5 * (evenSigmaProd n : ℝ) - 4 * (oddSigmaProd n : ℝ)) / (5 * (oddSigmaProd n : ℝ))
        ≤ (36 * (9 : ℝ) ^ (m + 1)) / (5 * (oddSigmaProd n : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (36 * (9 : ℝ) ^ (m + 1)) / ((5 / 2 : ℝ) * (45 : ℝ) ^ (m + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (72 / 5 : ℝ) * (1 / 5 : ℝ) ^ (m + 1) := hsimp
    _ ≤ (72 / 5 : ℝ) * (1 / 5 : ℝ) ^ (k + 1) := by linarith

/-- Unconditional convergence of the ratio `a(n) / b(n)` to `4 / 5` as `n → ∞`. -/
theorem tendsto_evenSigmaProd_div_oddSigmaProd :
    Tendsto (fun n : ℕ ↦ (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ))
      atTop (nhds (4 / 5 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε * 5 / 72 by positivity) (by norm_num : (1 / 5 : ℝ) < 1)
  refine ⟨5 * 10 ^ k, fun n hn ↦ ?_⟩
  have h10k_pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hlow : (4 / 5 : ℝ) ≤ (evenSigmaProd n : ℝ) / (oddSigmaProd n : ℝ) :=
    (ratio_mem_Icc (by omega)).1
  have hup := ratio_sub_four_fifths_le hn
  have hpow_le : (1 / 5 : ℝ) ^ (k + 1) ≤ (1 / 5 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-! ### Part 4: Counterexample witnesses for source discrepancies -/

/-- Counterexample witness showing the odd-interval difference formula fails when evaluated at
even endpoints `d = 2, e = 6` (`oddContribSum 2 6 = 8 ≠ 9 = oddSigmaProd 3 - oddSigmaProd 0`). -/
theorem errata_def3_oddContribSum_even_endpoints :
    oddContribSum 2 6 ≠ oddSigmaProd 3 - oddSigmaProd 0 := by
  have hlhs : oddContribSum 2 6 = 8 := by
    rw [oddContribSum_def, show (Icc 2 6).filter Odd = {3, 5} by decide,
      Finset.sum_pair (by decide), digitProd_of_lt_ten (by norm_num),
      digitProd_of_lt_ten (by norm_num)]
  have hrhs : oddSigmaProd 3 = 9 := by
    have h := oddSigmaProd_five_mul_add 0 (r := 3) (by norm_num)
    simp only [mul_zero, zero_add, oddSigmaProd_zero, prefixDigitProd_zero, one_mul] at h
    omega
  rw [hlhs, hrhs, oddSigmaProd_zero]
  omega

/-- Counterexample witness showing `oddContribSum 3 7 = 15` differs from
`evenSigmaProd 4 - evenSigmaProd 1 = 18`. -/
theorem errata_def3_example_typo :
    oddContribSum 3 7 ≠ evenSigmaProd 4 - evenSigmaProd 1 := by
  have hlhs : oddContribSum 3 7 = 15 := oddContribSum_example.2
  have ha4 : evenSigmaProd 4 = 20 := by
    have h := evenSigmaProd_five_mul_add 0 (r := 4) le_rfl
    simp only [mul_zero, zero_add, evenSigmaProd_zero, prefixDigitProd_zero, one_mul] at h
    omega
  have ha1 : evenSigmaProd 1 = 2 := by
    have h := evenSigmaProd_five_mul_add 0 (r := 1) (by norm_num)
    simp only [mul_zero, zero_add, evenSigmaProd_zero, prefixDigitProd_zero, one_mul] at h
    omega
  rw [hlhs, ha4, ha1]
  omega

/-- Counterexample witness showing `b(5 * 10 ^ 0 + 1) ≠ b(5 * 10 ^ 0)` (`26 ≠ 25`). -/
theorem errata_thm5_proof_k0 :
    oddSigmaProd (5 * 10 ^ 0 + 1) ≠ oddSigmaProd (5 * 10 ^ 0) := by
  have h := oddSigmaProd_five_mul_add 1 (r := 1) (by norm_num)
  have hp1 : prefixDigitProd 1 = 1 := by
    rw [prefixDigitProd_of_ne_zero (by norm_num), digitProd_of_lt_ten (by norm_num)]
  norm_num [hp1] at h ⊢
  omega

private lemma thirtyThree_div_twenty_lt_log10FortyFive : (33 / 20 : ℝ) < log10FortyFive := by
  rw [log10FortyFive_def, Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 10))]
  have h1 : Real.log ((10 : ℝ) ^ (33 : ℕ)) < Real.log ((45 : ℝ) ^ (20 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma log10FortyFive_lt_five_thirds : log10FortyFive < (5 / 3 : ℝ) := by
  rw [log10FortyFive_def, Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 10))]
  have h1 : Real.log ((45 : ℝ) ^ (3 : ℕ)) < Real.log ((10 : ℝ) ^ (5 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma evenSigmaProd_fourteen : evenSigmaProd 14 = 80 := by
  have h5 := evenSigmaProd_five_mul_succ 0
  have h10 := evenSigmaProd_five_mul_succ 1
  have h14 := evenSigmaProd_five_mul_add 2 (r := 4) le_rfl
  have hp1 : prefixDigitProd 1 = 1 := by
    rw [prefixDigitProd_of_ne_zero (by norm_num), digitProd_of_lt_ten (by norm_num)]
  have hp2 : prefixDigitProd 2 = 2 := by
    rw [prefixDigitProd_of_ne_zero (by norm_num), digitProd_of_lt_ten (by norm_num)]
  norm_num [evenSigmaProd_zero, prefixDigitProd_zero, hp1, hp2] at h5 h10 h14
  omega

private lemma oddSigmaProd_fourteen : oddSigmaProd 14 = 82 := by
  have h5 := oddSigmaProd_five_mul_succ 0
  have h10 := oddSigmaProd_five_mul_succ 1
  have h14 := oddSigmaProd_five_mul_add 2 (r := 4) le_rfl
  have hp1 : prefixDigitProd 1 = 1 := by
    rw [prefixDigitProd_of_ne_zero (by norm_num), digitProd_of_lt_ten (by norm_num)]
  have hp2 : prefixDigitProd 2 = 2 := by
    rw [prefixDigitProd_of_ne_zero (by norm_num), digitProd_of_lt_ten (by norm_num)]
  norm_num [oddSigmaProd_zero, prefixDigitProd_zero, hp1, hp2] at h5 h10 h14
  omega

/-- Counterexample witness showing `f(14) / g(14) < a(14) / b(14)`, refuting the pointwise ratio
inequality `a(n) / b(n) ≤ f(n) / g(n)` used as an intermediate step in the source limit proof. -/
theorem errata_cor_t8_proof_ratio_bound :
    evenUpperBound 14 / oddUpperBound 14 < (evenSigmaProd 14 : ℝ) / (oddSigmaProd 14 : ℝ) := by
  have h30_1 : (30 : ℝ) ^ log10FortyFive < (30 : ℝ) ^ (5 / 3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) log10FortyFive_lt_five_thirds
  have h30_2 : (30 : ℝ) ^ (5 / 3 : ℝ) < 290 := by
    by_contra hge
    push Not at hge
    have hpow : (290 : ℝ) ^ (3 : ℕ) ≤ ((30 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [← Real.rpow_natCast ((30 : ℝ) ^ (5 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 30),
      show (5 / 3 : ℝ) * (3 : ℕ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hpow
    norm_num at hpow
  have h28_1 : (28 : ℝ) ^ (33 / 20 : ℝ) < (28 : ℝ) ^ log10FortyFive :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) thirtyThree_div_twenty_lt_log10FortyFive
  have h28_2 : (244 : ℝ) < (28 : ℝ) ^ (33 / 20 : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow : ((28 : ℝ) ^ (33 / 20 : ℝ)) ^ (20 : ℕ) ≤ (244 : ℝ) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 20
    rw [← Real.rpow_natCast ((28 : ℝ) ^ (33 / 20 : ℝ)) 20,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 28),
      show (33 / 20 : ℝ) * (20 : ℕ) = ((33 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hpow
    norm_num at hpow
  rw [evenUpperBound_eq_rpow 14, oddUpperBound_eq_rpow (by norm_num),
    evenSigmaProd_fourteen, oddSigmaProd_fourteen,
    show ((2 * 14 + 2 : ℕ) : ℝ) = 30 by norm_num,
    show ((2 * 14 : ℕ) : ℝ) = 28 by norm_num]
  have hden_pos : (0 : ℝ) < (25 / 44 : ℝ) * ((28 : ℝ) ^ log10FortyFive - 1) := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

end Papers.arxiv_2203_07227

end

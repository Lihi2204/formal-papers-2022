module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02917.FactorCounts

/-!
# Closed-Form Factor Counts, Subword Complexity, and Errata Counterexamples

Piecewise closed-form formulas for the Thue-Morse intertwining factor counts `fCount n` (`2 ≤ n`)
and `gCount n` (`3 ≤ n`), the resulting piecewise closed form for `oneSidedComplexity thueMorse n`
(`3 ≤ n`), and compiling counterexamples with sharp repairs for two statement discrepancies in
Jeffrey Shallit, *Intertwining of Complementary Thue-Morse Factors* (`arXiv:2203.02917v1`).

All fractional dyadic bounds `3 * 2^{k-2}` and `3 * 2^{k-1}` are stated over `ℚ` using integer
powers `(2 : ℚ) ^ ((k : ℤ) - 2)` and `(2 : ℚ) ^ ((k : ℤ) - 1)` to avoid natural-number exponent
truncation at `k = 1`, paired with cleared-denominator `ℕ` bridges, subtraction guards, and
`ℤ`-cast identities.

## Main declarations

- `Papers.«arxiv-2203.02917».existsUnique_dyadic_interval_fCount`,
  `Papers.«arxiv-2203.02917».dyadic_interval_fCount_iff`,
  `Papers.«arxiv-2203.02917».existsUnique_dyadic_interval_gCount`,
  `Papers.«arxiv-2203.02917».dyadic_interval_gCount_iff`: unique dyadic interval partitions of
  `{n : ℕ | 2 ≤ n}` and `{n : ℕ | 3 ≤ n}` (`1 ≤ k`) and their two-branch decompositions.
- `Papers.«arxiv-2203.02917».fCount_eq_two_pow`, `Papers.«arxiv-2203.02917».fCount_eq_two_mul_sub`,
  `Papers.«arxiv-2203.02917».fCount_eq_two_mul_sub_int`,
  `Papers.«arxiv-2203.02917».fCount_closed_form`,
  `Papers.«arxiv-2203.02917».fCount_branch_one_false_at_zero`: closed-form formulas for `fCount n`
  (`2 ≤ n`) and sharpness of `1 ≤ k` at `n = 2, k = 0`.
- `Papers.«arxiv-2203.02917».not_printed_gCount_branch_two`,
  `Papers.«arxiv-2203.02917».printed_gCount_uncovered_two_pow_add_one`,
  `Papers.«arxiv-2203.02917».printed_gCount_uncovered_three`,
  `Papers.«arxiv-2203.02917».gCount_eq_two_pow`, `Papers.«arxiv-2203.02917».gCount_eq_sub_two_pow`,
  `Papers.«arxiv-2203.02917».gCount_eq_sub_two_pow_int`,
  `Papers.«arxiv-2203.02917».gCount_closed_form`,
  `Papers.«arxiv-2203.02917».oneSidedComplexity_thueMorse_closed_form`: printed-branch
  counterexamples, sharp repaired closed form for `gCount n` (`3 ≤ n`), and piecewise subword
  complexity of `thueMorse` (`3 ≤ n`).
- `Papers.«arxiv-2203.02917».word01101`, `Papers.«arxiv-2203.02917».word01101_eq_infSlice`,
  `Papers.«arxiv-2203.02917».word01101_bitCompl_ne_10110`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_word01101`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_word01101_ne_patABBA`,
  `Papers.«arxiv-2203.02917».infSlice_thueMorse_four_five`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_10011`: formalization of `01101` (`I(01101) = (AB)^ω`)
  and the length-`5` factor `10011` realizing `(ABBA)^ω`.

## Source correspondence

- `int-arxiv.tex`, lines 605–614 (`f(n)` for `n ≥ 2`):
  `existsUnique_dyadic_interval_fCount`, `dyadic_interval_fCount_iff`, `fCount_eq_two_pow`,
  `fCount_eq_two_mul_sub`, `fCount_eq_two_mul_sub_int`, `fCount_closed_form`,
  `fCount_branch_one_false_at_zero`.
- `int-arxiv.tex`, lines 615–620 (`g(n)` for `n ≥ 3`):
  `existsUnique_dyadic_interval_gCount`, `dyadic_interval_gCount_iff`,
  `not_printed_gCount_branch_two`, `printed_gCount_uncovered_two_pow_add_one`,
  `printed_gCount_uncovered_three`, `gCount_eq_two_pow`, `gCount_eq_sub_two_pow`,
  `gCount_eq_sub_two_pow_int`, `gCount_closed_form`,
  `oneSidedComplexity_thueMorse_eq_add_two_pow`, `oneSidedComplexity_thueMorse_eq_four_mul_sub`,
  `oneSidedComplexity_thueMorse_closed_form`.
- `int-arxiv.tex`, lines 128–135 (introductory length-`5` example):
  `word01101`, `word01101_eq_infSlice`, `word01101_mem_language`, `word01101_bitCompl`,
  `word01101_bitCompl_ne_10110`, `infSlice_thueMorse_11_5_and_19_5`, `intertwiningSeq_word01101`,
  `intertwiningSeq_word01101_ne_patABBA`, `infSlice_thueMorse_four_five`, `word10011_mem_language`,
  `intertwiningSeq_10011`.

## Formalization notes

1. In `int-arxiv.tex`, lines 616–619 (`arXiv:2203.02917v1`), the
   second branch condition of `g(n)` (`n ≥ 3`) is printed as `3 * 2^{k-1} + 1 < n ≤ 2^k + 1`. Since
   `2^k < 3 * 2^{k-1}` for all `k : ℤ`, this range is empty (`not_printed_gCount_branch_two`) and
   leaves every `n = 2^m + 1` (`1 ≤ m`), including `n = 3` (`g(3) = 1`), uncovered
   (`printed_gCount_uncovered_two_pow_add_one`, `printed_gCount_uncovered_three`). Replacing
   `2^{k-1}` by `2^{k-2}` in that lower bound yields `3 * 2^{k-2} + 1 < n ≤ 2^k + 1` (`1 ≤ k`),
   giving `g(n) = n - 2^{k-1} - 1` (`gCount_eq_sub_two_pow`, `gCount_closed_form`). Moreover,
   restricting to `1 ≤ k` is essential (`fCount_branch_one_false_at_zero` at `n = 2, k = 0`).
2. In `int-arxiv.tex`, lines 128–135 (`arXiv:2203.02917v1`), the
   prose pairs `01101` (`t[0..4]`) with `10010`, highlights `10110` at indices `11` and `19` in
   blue, and states that `I(01101) = (ABBA)^ω`. Here `01101.bitCompl = 10010 ≠ 10110`
   (`word01101_bitCompl_ne_10110`) and dyadic scaling `(2 * 0, 2 * 2 + 1) ↦ (0, 3)` gives
   `I(01101) = I(011) = (AB)^ω ≠ (ABBA)^ω` (`intertwiningSeq_word01101`,
   `intertwiningSeq_word01101_ne_patABBA`), whereas `t[4..8] = 10011` reduces to `t[2..4] = 101`
   and satisfies `I(10011) = (ABBA)^ω` (`intertwiningSeq_10011`).
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Cleared-Denominator Bridges and Dyadic Interval Partitions -/

private lemma four_mul_two_zpow_sub_two (k : ℕ) :
    (4 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) = (2 : ℚ) ^ k := by
  calc (4 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2)
      = (2 : ℚ) ^ (2 : ℤ) * (2 : ℚ) ^ ((k : ℤ) - 2) := by norm_num
    _ = (2 : ℚ) ^ ((2 : ℤ) + ((k : ℤ) - 2)) := (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm
    _ = (2 : ℚ) ^ (k : ℤ) := by congr 1; omega
    _ = (2 : ℚ) ^ k := zpow_natCast (2 : ℚ) k

private lemma two_mul_two_zpow_sub_one (k : ℕ) :
    (2 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) = (2 : ℚ) ^ k := by
  calc (2 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)
      = (2 : ℚ) ^ (1 : ℤ) * (2 : ℚ) ^ ((k : ℤ) - 1) := by norm_num
    _ = (2 : ℚ) ^ ((1 : ℤ) + ((k : ℤ) - 1)) := (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm
    _ = (2 : ℚ) ^ (k : ℤ) := by congr 1; omega
    _ = (2 : ℚ) ^ k := zpow_natCast (2 : ℚ) k

private lemma two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with | zero => omega | succ j => simp [Nat.pow_succ]; omega

/-- Cleared-denominator `ℕ` equivalence for `3 * 2^{k-2} < n` over `ℚ` when `1 ≤ k`. -/
theorem three_mul_two_zpow_sub_two_lt_iff {n k : ℕ} (hk : 1 ≤ k) :
    (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ↔ 3 * 2 ^ (k - 1) < 2 * n := by
  have h4 := four_mul_two_zpow_sub_two k; have hk2 := two_pow_eq_two_mul_pred hk
  have hiff : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ↔
      ((3 * 2 ^ k : ℕ) : ℚ) < ((4 * n : ℕ) : ℚ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hiff, Nat.cast_lt]; omega

/-- Cleared-denominator `ℕ` equivalence for `n ≤ 3 * 2^{k-1}` over `ℚ` when `1 ≤ k`. -/
theorem le_three_mul_two_zpow_sub_one_iff {n k : ℕ} (hk : 1 ≤ k) :
    (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) ↔ n ≤ 3 * 2 ^ (k - 1) := by
  have h2 := two_mul_two_zpow_sub_one k; have hk2 := two_pow_eq_two_mul_pred hk
  have hiff : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) ↔
      ((2 * n : ℕ) : ℚ) ≤ ((3 * 2 ^ k : ℕ) : ℚ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hiff, Nat.cast_le]; omega

/-- Cleared-denominator `ℕ` equivalence for `3 * 2^{k-2} + 1 < n` over `ℚ` when `1 ≤ k`. -/
theorem three_mul_two_zpow_sub_two_add_one_lt_iff {n k : ℕ} (hk : 1 ≤ k) :
    (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ↔ 3 * 2 ^ (k - 1) + 2 < 2 * n := by
  have h4 := four_mul_two_zpow_sub_two k; have hk2 := two_pow_eq_two_mul_pred hk
  have hiff : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ↔
      ((3 * 2 ^ k + 4 : ℕ) : ℚ) < ((4 * n : ℕ) : ℚ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hiff, Nat.cast_lt]; omega

/-- Cleared-denominator `ℕ` equivalence for `n ≤ 3 * 2^{k-1} + 1` over `ℚ` when `1 ≤ k`. -/
theorem le_three_mul_two_zpow_sub_one_add_one_iff {n k : ℕ} (hk : 1 ≤ k) :
    (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1 ↔ n ≤ 3 * 2 ^ (k - 1) + 1 := by
  have h2 := two_mul_two_zpow_sub_one k; have hk2 := two_pow_eq_two_mul_pred hk
  have hiff : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1 ↔
      ((2 * n : ℕ) : ℚ) ≤ ((3 * 2 ^ k + 2 : ℕ) : ℚ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hiff, Nat.cast_le]; omega

private lemma dyadic_nat_lt_false {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁)
    (hhi₁ : n ≤ 3 * 2 ^ (k₁ - 1)) (hlo₂ : 3 * 2 ^ (k₂ - 1) < 2 * n) (hlt : k₁ < k₂) : False := by
  have hpow : 2 * 2 ^ (k₁ - 1) ≤ 2 ^ (k₂ - 1) := by
    calc 2 * 2 ^ (k₁ - 1) = 2 ^ ((k₁ - 1) + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ (k₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma existsUnique_dyadic_interval_fCount_nat {n : ℕ} (hn : 2 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧ 3 * 2 ^ (k - 1) < 2 * n ∧ n ≤ 3 * 2 ^ (k - 1) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 3 * 2 ^ (k - 1) < 2 * n ∧ n ≤ 3 * 2 ^ (k - 1) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, by omega, by simp, by simp⟩
    | succ m hm ih =>
      obtain ⟨k, hk, hlo, hhi⟩ := ih
      by_cases hlt : m < 3 * 2 ^ (k - 1)
      · exact ⟨k, hk, by omega, by omega⟩
      · have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        have hk2 := two_pow_eq_two_mul_pred hk
        exact ⟨k + 1, by omega, by simp [hk2]; omega, by simp [hk2]; omega⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact False.elim (dyadic_nat_lt_false hj.1 hj.2.2 hk.2.1 hlt)
  · rfl
  · exact False.elim (dyadic_nat_lt_false hk.1 hk.2.2 hj.2.1 hgt)

/-- Every integer `n ≥ 2` lies in `(3 * 2^{k-2}, 3 * 2^{k-1}]` for a unique integer `k ≥ 1`. -/
theorem existsUnique_dyadic_interval_fCount {n : ℕ} (hn : 2 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) := by
  have heq : (fun k : ℕ ↦ 1 ≤ k ∧ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) =
      (fun k : ℕ ↦ 1 ≤ k ∧ 3 * 2 ^ (k - 1) < 2 * n ∧ n ≤ 3 * 2 ^ (k - 1)) := by
    funext k
    exact propext ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨hk, (three_mul_two_zpow_sub_two_lt_iff hk).1 h1,
      (le_three_mul_two_zpow_sub_one_iff hk).1 h2⟩,
      fun ⟨hk, h1, h2⟩ ↦ ⟨hk, (three_mul_two_zpow_sub_two_lt_iff hk).2 h1,
        (le_three_mul_two_zpow_sub_one_iff hk).2 h2⟩⟩
  rw [heq]; exact existsUnique_dyadic_interval_fCount_nat hn

/-- For `1 ≤ k`, `(3 * 2^{k-2}, 3 * 2^{k-1}]` is partitioned by `(3 * 2^{k-2}, 2^k + 1]` and
`(2^k + 1, 3 * 2^{k-1}]`. -/
theorem dyadic_interval_fCount_iff {n k : ℕ} (hk : 1 ≤ k) :
    ((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) ↔
      ((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ∧ n ≤ 2 ^ k + 1) ∨
        (2 ^ k + 1 < n ∧ (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) := by
  rw [three_mul_two_zpow_sub_two_lt_iff hk, le_three_mul_two_zpow_sub_one_iff hk]
  have hk2 := two_pow_eq_two_mul_pred hk; have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega

/-- Every integer `n ≥ 3` lies in `(3 * 2^{k-2} + 1, 3 * 2^{k-1} + 1]` for a unique `k ≥ 1`. -/
theorem existsUnique_dyadic_interval_gCount {n : ℕ} (hn : 3 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1 := by
  have hn1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have heq : (fun k : ℕ ↦ 1 ≤ k ∧ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1) =
      (fun k : ℕ ↦ 1 ≤ k ∧ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < ((n - 1 : ℕ) : ℚ) ∧
        ((n - 1 : ℕ) : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) := by
    funext k
    exact propext ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨hk, by linarith, by linarith⟩,
      fun ⟨hk, h1, h2⟩ ↦ ⟨hk, by linarith, by linarith⟩⟩
  rw [heq]; exact existsUnique_dyadic_interval_fCount (by omega)

/-- For `1 ≤ k`, `(3 * 2^{k-2} + 1, 3 * 2^{k-1} + 1]` is partitioned by
`(3 * 2^{k-2} + 1, 2^k + 1]` and `(2^k + 1, 3 * 2^{k-1} + 1]`. -/
theorem dyadic_interval_gCount_iff {n k : ℕ} (hk : 1 ≤ k) :
    ((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧
      (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1) ↔
      ((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧ n ≤ 2 ^ k + 1) ∨
        (2 ^ k + 1 < n ∧ (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1) := by
  rw [three_mul_two_zpow_sub_two_add_one_lt_iff hk, le_three_mul_two_zpow_sub_one_add_one_iff hk]
  have hk2 := two_pow_eq_two_mul_pred hk; have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega

/-! ### 2. Closed Form for `fCount n` (`2 ≤ n`) -/

/-- Cleared-denominator `ℕ` form of the first closed-form branch of `fCount` (`2 ≤ n`, `1 ≤ k`). -/
theorem fCount_eq_two_pow_of_nat {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : 3 * 2 ^ (k - 1) < 2 * n) (hhi : n ≤ 2 ^ k + 1) : fCount n = 2 ^ k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hk1 : k = 1
    · subst hk1; have hn3 : n = 2 ∨ n = 3 := by simp at hhi; omega
      rcases hn3 with rfl | rfl <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 1 ≤ j := by omega
      have hj2 := two_pow_eq_two_mul_pred hj; have hj_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
      simp only [Nat.add_sub_cancel] at hlo; rw [Nat.pow_succ] at hhi ⊢
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm2 : 2 ≤ m := by omega
        rw [fCount_two_mul hm2, ih m (by omega) hm2 hj (by omega) (by omega),
          ih (m + 1) (by omega) (by omega) hj (by omega) (by omega)]; omega
      · rw [fCount_two_mul_add_one (by omega),
          ih (m + 1) (by omega) (by omega) hj (by omega) (by omega)]; omega

/-- First closed-form branch of `fCount`: for `2 ≤ n`, `1 ≤ k`, `3 * 2^{k-2} < n`, and
`n ≤ 2 ^ k + 1`, we have `fCount n = 2 ^ k`. -/
theorem fCount_eq_two_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ)) (hhi : n ≤ 2 ^ k + 1) :
    fCount n = 2 ^ k :=
  fCount_eq_two_pow_of_nat hn hk ((three_mul_two_zpow_sub_two_lt_iff hk).1 hlo) hhi

/-- Subtraction guard for the second branch of `fCount`: `2 ^ k + 1 < n` implies
`2 ^ k + 2 < 2 * n`. -/
theorem two_pow_add_two_lt_two_mul {n k : ℕ} (hlo : 2 ^ k + 1 < n) : 2 ^ k + 2 < 2 * n := by
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

private lemma fCount_eq_two_mul_sub_aux {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 ≤ n) (hhi : n ≤ 3 * 2 ^ (k - 1)) : fCount n = 2 * n - 2 ^ k - 2 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases heq : n = 2 ^ k + 1
    · subst heq; have hk2 := two_pow_eq_two_mul_pred hk
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      rw [fCount_eq_two_pow_of_nat hn hk (by omega) (by omega)]; omega
    · have hlt : 2 ^ k + 1 < n := by omega
      have hk_gt : 2 ≤ k := by
        by_contra hnot; have hk1 : k = 1 := by omega
        subst hk1; simp at hlt hhi; omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 1 ≤ j := by omega
      have hj2 := two_pow_eq_two_mul_pred hj; have hj_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
      simp only [Nat.add_sub_cancel] at hhi; rw [Nat.pow_succ] at hlt ⊢
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm2 : 2 ≤ m := by omega
        rw [fCount_two_mul hm2, ih m (by omega) hm2 hj (by omega) (by omega)]
        by_cases hm_top : m = 3 * 2 ^ (j - 1)
        · have hm1_pow : fCount (m + 1) = 2 ^ (j + 1) :=
            fCount_eq_two_pow_of_nat (by omega) (by omega)
              (by simp [hj2, hm_top]; omega) (by rw [Nat.pow_succ]; omega)
          rw [hm1_pow, Nat.pow_succ]; omega
        · rw [ih (m + 1) (by omega) (by omega) hj (by omega) (by omega)]; omega
      · rw [fCount_two_mul_add_one (by omega),
          ih (m + 1) (by omega) (by omega) hj (by omega) (by omega)]; omega

/-- Cleared-denominator `ℕ` form of the second closed-form branch of `fCount` (`2 ≤ n`, `1 ≤ k`). -/
theorem fCount_eq_two_mul_sub_of_nat {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : n ≤ 3 * 2 ^ (k - 1)) : fCount n = 2 * n - 2 ^ k - 2 :=
  fCount_eq_two_mul_sub_aux hn hk (by omega) hhi

/-- Second closed-form branch of `fCount`: for `2 ≤ n`, `1 ≤ k`, `2 ^ k + 1 < n`, and
`n ≤ 3 * 2^{k-1}`, we have `fCount n = 2 * n - 2 ^ k - 2`. -/
theorem fCount_eq_two_mul_sub {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) :
    fCount n = 2 * n - 2 ^ k - 2 :=
  fCount_eq_two_mul_sub_of_nat hn hk hlo ((le_three_mul_two_zpow_sub_one_iff hk).1 hhi)

/-- `ℤ`-cast form of the second closed-form branch of `fCount`, free of `ℕ` subtraction. -/
theorem fCount_eq_two_mul_sub_int {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1)) :
    (fCount n : ℤ) = 2 * (n : ℤ) - 2 ^ k - 2 := by
  have hnat := fCount_eq_two_mul_sub hn hk hlo hhi
  have hsub := two_pow_add_two_lt_two_mul hlo
  have heq : (fCount n : ℤ) + ((2 ^ k : ℕ) : ℤ) + 2 = 2 * (n : ℤ) := by
    exact_mod_cast (by omega : fCount n + 2 ^ k + 2 = 2 * n)
  push_cast at heq; linarith

/-- Combined piecewise closed form for `fCount n` (`2 ≤ n`): there exists a unique `k ≥ 1` placing
`n` in one of the two dyadic branches with the corresponding exact value of `fCount n`. -/
theorem fCount_closed_form {n : ℕ} (hn : 2 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧
      (((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) < (n : ℚ) ∧ n ≤ 2 ^ k + 1 ∧ fCount n = 2 ^ k) ∨
        (2 ^ k + 1 < n ∧ (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) ∧
          2 ^ k + 2 < 2 * n ∧ fCount n = 2 * n - 2 ^ k - 2)) := by
  obtain ⟨k, ⟨hk, hlo, hhi⟩, huniq⟩ := existsUnique_dyadic_interval_fCount hn
  refine ⟨k, ⟨hk, ?_⟩, fun j ⟨hj, hbranch⟩ ↦ huniq j ⟨hj, (dyadic_interval_fCount_iff hj).2 ?_⟩⟩
  · rcases (dyadic_interval_fCount_iff hk).1 ⟨hlo, hhi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, fCount_eq_two_pow hn hk h1 h2⟩
    · exact Or.inr ⟨h1, h2, two_pow_add_two_lt_two_mul h1, fCount_eq_two_mul_sub hn hk h1 h2⟩
  · rcases hbranch with ⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- Sharpness of `1 ≤ k` in the first branch of `fCount`: at `n = 2` and `k = 0`,
`3 * 2^{0-2} < 2 ≤ 2 ^ 0 + 1` holds while `fCount 2 = 2 ≠ 2 ^ 0`. -/
theorem fCount_branch_one_false_at_zero :
    (3 : ℚ) * (2 : ℚ) ^ ((0 : ℤ) - 2) < (2 : ℚ) ∧ 2 ≤ 2 ^ 0 + 1 ∧
      fCount 2 = 2 ∧ fCount 2 ≠ 2 ^ 0 := by
  refine ⟨by norm_num, by omega, fCount_two, ?_⟩; rw [fCount_two]; omega

/-! ### 3. Closed Form for `gCount n` (`3 ≤ n`), Printed-Branch Counterexamples, and Complexity -/

private lemma two_zpow_lt_three_mul_two_zpow_sub_one (k : ℤ) :
    (2 : ℚ) ^ k < (3 : ℚ) * (2 : ℚ) ^ (k - 1) := by
  have hk : k = (k - 1) + 1 := by omega
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
  have hstep : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [hk, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring
  linarith

/-- The printed second-branch condition `3 * 2^{k-1} + 1 < n ≤ 2^k + 1` for `g(n)` is empty for
every `n : ℕ` and `k : ℤ`. -/
theorem not_printed_gCount_branch_two (n : ℕ) (k : ℤ) :
    ¬ ((3 : ℚ) * (2 : ℚ) ^ (k - 1) + 1 < (n : ℚ) ∧ (n : ℚ) ≤ (2 : ℚ) ^ k + 1) := by
  rintro ⟨h1, h2⟩; have hlt := two_zpow_lt_three_mul_two_zpow_sub_one k; linarith

/-- Subtraction guard for the repaired second branch of `gCount`: `1 ≤ k` and `3 * 2^{k-2} + 1 < n`
imply `2 ^ (k - 1) + 1 < n`. -/
theorem two_pow_sub_one_add_one_lt {n k : ℕ} (hk : 1 ≤ k)
    (hlo : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ)) : 2 ^ (k - 1) + 1 < n := by
  have hnat := (three_mul_two_zpow_sub_two_add_one_lt_iff hk).1 hlo
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega

private lemma gCount_closed_aux (n : ℕ) (hn : 3 ≤ n) :
    (∀ k, 1 ≤ k → 2 ^ k + 1 < n → n ≤ 3 * 2 ^ (k - 1) + 1 → gCount n = 2 ^ (k - 1)) ∧
      (∀ k, 1 ≤ k → 3 * 2 ^ (k - 1) + 2 < 2 * n → n ≤ 2 ^ k + 1 →
        gCount n = n - 2 ^ (k - 1) - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3; refine ⟨fun k hk hlo _ ↦ ?_, fun k _ hlo _ ↦ ?_⟩
      · have := two_pow_eq_two_mul_pred hk; have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
      · have : 2 ^ (k - 1) = 1 := by have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
        rw [gCount_three, this]
    · by_cases hn4 : n = 4
      · subst hn4; refine ⟨fun k hk hlo _ ↦ ?_, fun k hk hlo hhi ↦ ?_⟩
        · have hk1 : k = 1 := by
            by_contra hne; have := two_pow_eq_two_mul_pred hk
            have := two_pow_eq_two_mul_pred (k := k - 1) (by omega)
            have : 1 ≤ 2 ^ (k - 1 - 1) := Nat.one_le_two_pow; omega
          subst hk1; simpa using gCount_two_mul (n := 2) (by omega)
        · have hk1 : k = 1 := by
            by_contra hne; have := two_pow_eq_two_mul_pred (k := k - 1) (by omega)
            have : 1 ≤ 2 ^ (k - 1 - 1) := Nat.one_le_two_pow; omega
          subst hk1; simp at hhi
      · refine ⟨fun k hk hlo hhi ↦ ?_, fun k hk hlo hhi ↦ ?_⟩
        · have hk2_ge : 2 ≤ k := by
            by_contra hnot; have hk1 : k = 1 := by omega
            subst hk1; simp at hhi; omega
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hj : 1 ≤ j := by omega
          have hj2 := two_pow_eq_two_mul_pred hj
          have hj_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
          simp only [Nat.add_sub_cancel] at hhi ⊢; rw [Nat.pow_succ] at hlo
          rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
          · have hm3 : 3 ≤ m := by omega
            have hm1_val := (ih (m + 1) (by omega) (by omega)).1 j hj (by omega) (by omega)
            have hm_val : gCount m = 2 ^ (j - 1) := by
              by_cases hmeq : m = 2 ^ j + 1
              · rw [(ih m (by omega) hm3).2 j hj (by omega) (by omega)]; omega
              · exact (ih m (by omega) hm3).1 j hj (by omega) (by omega)
            rw [gCount_two_mul (by omega), hm_val, hm1_val]; omega
          · rw [gCount_two_mul_add_one (by omega),
              (ih (m + 1) (by omega) (by omega)).1 j hj (by omega) (by omega)]; omega
        · have hk2_ge : 2 ≤ k := by
            by_contra hnot; have hk1 : k = 1 := by omega
            subst hk1; simp at hhi; omega
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hj : 1 ≤ j := by omega
          have hj2 := two_pow_eq_two_mul_pred hj
          have hj_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
          simp only [Nat.add_sub_cancel] at hlo ⊢; rw [Nat.pow_succ] at hhi
          rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
          · have hm3 : 3 ≤ m := by omega
            have hm1_val := (ih (m + 1) (by omega) (by omega)).2 j hj (by omega) (by omega)
            have hm_val : gCount m = m - 2 ^ (j - 1) - 1 := by
              by_cases hlow : 2 * m = 3 * 2 ^ (j - 1) + 2
              · have hj_ge2 : 2 ≤ j := by
                  by_contra hnot; have hj1 : j = 1 := by omega
                  subst hj1; simp at hlow; omega
                have hj1_2 : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
                  simpa [show j - 1 - 1 = j - 2 by omega] using
                    two_pow_eq_two_mul_pred (k := j - 1) (by omega)
                have hj2_pos : 1 ≤ 2 ^ (j - 2) := Nat.one_le_two_pow
                have hm_pow := (ih m (by omega) hm3).1 (j - 1) (by omega)
                  (by omega) (by simp [show j - 1 - 1 = j - 2 by omega]; omega)
                rw [show j - 1 - 1 = j - 2 by omega] at hm_pow
                rw [hm_pow]; omega
              · exact (ih m (by omega) hm3).2 j hj (by omega) (by omega)
            rw [gCount_two_mul (by omega), hm_val, hm1_val]; omega
          · rw [gCount_two_mul_add_one (by omega),
              (ih (m + 1) (by omega) (by omega)).2 j hj (by omega) (by omega)]; omega

/-- Cleared-denominator `ℕ` form of the first closed-form branch of `gCount` (`3 ≤ n`, `1 ≤ k`). -/
theorem gCount_eq_two_pow_of_nat {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : n ≤ 3 * 2 ^ (k - 1) + 1) : gCount n = 2 ^ (k - 1) :=
  (gCount_closed_aux n hn).1 k hk hlo hhi

/-- First closed-form branch of `gCount`: for `3 ≤ n`, `1 ≤ k`, `2 ^ k + 1 < n`, and
`n ≤ 3 * 2^{k-1} + 1`, we have `gCount n = 2 ^ (k - 1)`. -/
theorem gCount_eq_two_pow {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1) :
    gCount n = 2 ^ (k - 1) :=
  gCount_eq_two_pow_of_nat hn hk hlo ((le_three_mul_two_zpow_sub_one_add_one_iff hk).1 hhi)

/-- Cleared-denominator `ℕ` form of the repaired second branch of `gCount` (`3 ≤ n`, `1 ≤ k`). -/
theorem gCount_eq_sub_two_pow_of_nat {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : 3 * 2 ^ (k - 1) + 2 < 2 * n) (hhi : n ≤ 2 ^ k + 1) :
    gCount n = n - 2 ^ (k - 1) - 1 :=
  (gCount_closed_aux n hn).2 k hk hlo hhi

/-- Repaired second closed-form branch of `gCount`: for `3 ≤ n`, `1 ≤ k`, `3 * 2^{k-2} + 1 < n`,
and `n ≤ 2 ^ k + 1`, we have `gCount n = n - 2 ^ (k - 1) - 1`. -/
theorem gCount_eq_sub_two_pow {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ)) (hhi : n ≤ 2 ^ k + 1) :
    gCount n = n - 2 ^ (k - 1) - 1 :=
  gCount_eq_sub_two_pow_of_nat hn hk ((three_mul_two_zpow_sub_two_add_one_lt_iff hk).1 hlo) hhi

/-- `ℤ`-cast form of the repaired second closed-form branch of `gCount`, free of `ℕ` subtraction. -/
theorem gCount_eq_sub_two_pow_int {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ)) (hhi : n ≤ 2 ^ k + 1) :
    (gCount n : ℤ) = (n : ℤ) - 2 ^ (k - 1) - 1 := by
  have hnat := gCount_eq_sub_two_pow hn hk hlo hhi
  have hsub := two_pow_sub_one_add_one_lt hk hlo
  have heq : (gCount n : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) + 1 = (n : ℤ) := by
    exact_mod_cast (by omega : gCount n + 2 ^ (k - 1) + 1 = n)
  push_cast at heq; linarith

/-- Combined piecewise closed form for `gCount n` (`3 ≤ n`): there exists a unique `k ≥ 1` placing
`n` in one of the two repaired dyadic branches with the corresponding exact value of `gCount n`. -/
theorem gCount_closed_form {n : ℕ} (hn : 3 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧
      ((2 ^ k + 1 < n ∧ (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1 ∧
          gCount n = 2 ^ (k - 1)) ∨
        ((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧ n ≤ 2 ^ k + 1 ∧
          2 ^ (k - 1) + 1 < n ∧ gCount n = n - 2 ^ (k - 1) - 1)) := by
  obtain ⟨k, ⟨hk, hlo, hhi⟩, huniq⟩ := existsUnique_dyadic_interval_gCount hn
  refine ⟨k, ⟨hk, ?_⟩, fun j ⟨hj, hbranch⟩ ↦ huniq j ⟨hj, (dyadic_interval_gCount_iff hj).2 ?_⟩⟩
  · rcases (dyadic_interval_gCount_iff hk).1 ⟨hlo, hhi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, two_pow_sub_one_add_one_lt hk h1, gCount_eq_sub_two_pow hn hk h1 h2⟩
    · exact Or.inl ⟨h1, h2, gCount_eq_two_pow hn hk h1 h2⟩
  · rcases hbranch with ⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

/-- Infinite family of uncovered inputs for the printed `g(n)` display: for `1 ≤ m`, `n = 2 ^ m + 1`
satisfies `3 ≤ n` and `gCount n = 2 ^ (m - 1)`, yet no `k : ℤ` satisfies either printed branch. -/
theorem printed_gCount_uncovered_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    (3 ≤ 2 ^ m + 1 ∧ gCount (2 ^ m + 1) = 2 ^ (m - 1)) ∧
      ¬ ∃ k : ℤ,
        ((2 : ℚ) ^ k + 1 < ((2 ^ m + 1 : ℕ) : ℚ) ∧
            ((2 ^ m + 1 : ℕ) : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ (k - 1) + 1) ∨
          ((3 : ℚ) * (2 : ℚ) ^ (k - 1) + 1 < ((2 ^ m + 1 : ℕ) : ℚ) ∧
            ((2 ^ m + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ k + 1) := by
  have hm_pred_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hm2 := two_pow_eq_two_mul_pred hm
  have hg : gCount (2 ^ m + 1) = 2 ^ (m - 1) := by
    have hval := gCount_eq_sub_two_pow_of_nat (n := 2 ^ m + 1) (k := m) (by omega) hm
      (by omega) (by omega)
    omega
  refine ⟨⟨by omega, hg⟩, ?_⟩
  rintro ⟨k, ⟨h1, h2⟩ | hbranch2⟩
  · have hcast : ((2 ^ m + 1 : ℕ) : ℚ) = (2 : ℚ) ^ (m : ℤ) + 1 := by
      rw [zpow_natCast]; push_cast; ring
    rw [hcast] at h1 h2
    have hkm : k < (m : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).1 (by linarith)
    have hle_pow : (2 : ℚ) ^ (k - 1) ≤ (2 : ℚ) ^ ((m : ℤ) - 2) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    have h4 := four_mul_two_zpow_sub_two m
    have h4_cast : (2 : ℚ) ^ m = (2 : ℚ) ^ (m : ℤ) := (zpow_natCast (2 : ℚ) m).symm
    have hpos_m : (0 : ℚ) < (2 : ℚ) ^ (m : ℤ) := zpow_pos (by norm_num) (m : ℤ)
    linarith
  · exact not_printed_gCount_branch_two (2 ^ m + 1) k hbranch2

/-- Concrete uncovered-point witness at `n = 3`: `3 ≤ 3` and `gCount 3 = 1`, yet no integer `k : ℤ`
satisfies either printed branch condition for `g(3)`. -/
theorem printed_gCount_uncovered_three :
    (3 ≤ 3 ∧ gCount 3 = 1) ∧
      ¬ ∃ k : ℤ,
        ((2 : ℚ) ^ k + 1 < (3 : ℚ) ∧ (3 : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ (k - 1) + 1) ∨
          ((3 : ℚ) * (2 : ℚ) ^ (k - 1) + 1 < (3 : ℚ) ∧ (3 : ℚ) ≤ (2 : ℚ) ^ k + 1) := by
  simpa using printed_gCount_uncovered_two_pow_add_one (m := 1) (by omega)

/-- Subword complexity of `thueMorse` on `(3 * 2^{k-2} + 1, 2^k + 1]` (`3 ≤ n`, `1 ≤ k`):
`oneSidedComplexity thueMorse n = 2 * n + 2 ^ k - 2`. -/
theorem oneSidedComplexity_thueMorse_eq_add_two_pow {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ)) (hhi : n ≤ 2 ^ k + 1) :
    oneSidedComplexity thueMorse n = 2 * n + 2 ^ k - 2 := by
  have hf := fCount_eq_two_pow (by omega) hk (by linarith) hhi
  have hg := gCount_eq_sub_two_pow hn hk hlo hhi
  have hsub := two_pow_sub_one_add_one_lt hk hlo; have hk2 := two_pow_eq_two_mul_pred hk
  rw [oneSidedComplexity_thueMorse_eq (by omega), hf, hg]; omega

/-- Subword complexity of `thueMorse` on `(2^k + 1, 3 * 2^{k-1} + 1]` (`3 ≤ n`, `1 ≤ k`):
`oneSidedComplexity thueMorse n = 4 * n - 2 ^ k - 4`. -/
theorem oneSidedComplexity_thueMorse_eq_four_mul_sub {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hlo : 2 ^ k + 1 < n) (hhi : (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1) :
    oneSidedComplexity thueMorse n = 4 * n - 2 ^ k - 4 := by
  have hg := gCount_eq_two_pow hn hk hlo hhi
  have hhi_nat := (le_three_mul_two_zpow_sub_one_add_one_iff hk).1 hhi
  have hk2 := two_pow_eq_two_mul_pred hk; have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [oneSidedComplexity_thueMorse_eq (by omega), hg]
  by_cases htop : n = 3 * 2 ^ (k - 1) + 1
  · have hf : fCount n = 2 ^ (k + 1) :=
      fCount_eq_two_pow_of_nat (by omega) (by omega)
        (by simp [hk2, htop]; omega) (by rw [Nat.pow_succ]; omega)
    rw [hf, Nat.pow_succ]; omega
  · rw [fCount_eq_two_mul_sub_of_nat (by omega) hk hlo (by omega)]; omega

/-- Piecewise closed form for `oneSidedComplexity thueMorse n` (`3 ≤ n`), recovered from
`oneSidedComplexity_thueMorse_eq` and the closed forms of `fCount` and `gCount`. -/
theorem oneSidedComplexity_thueMorse_closed_form {n : ℕ} (hn : 3 ≤ n) :
    ∃! k : ℕ, 1 ≤ k ∧
      (((3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) + 1 < (n : ℚ) ∧ n ≤ 2 ^ k + 1 ∧
          oneSidedComplexity thueMorse n = 2 * n + 2 ^ k - 2) ∨
        (2 ^ k + 1 < n ∧ (n : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 1) + 1 ∧
          2 ^ k + 4 < 4 * n ∧ oneSidedComplexity thueMorse n = 4 * n - 2 ^ k - 4)) := by
  obtain ⟨k, ⟨hk, hlo, hhi⟩, huniq⟩ := existsUnique_dyadic_interval_gCount hn
  refine ⟨k, ⟨hk, ?_⟩, fun j ⟨hj, hbranch⟩ ↦ huniq j ⟨hj, (dyadic_interval_gCount_iff hj).2 ?_⟩⟩
  · rcases (dyadic_interval_gCount_iff hk).1 ⟨hlo, hhi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, oneSidedComplexity_thueMorse_eq_add_two_pow hn hk h1 h2⟩
    · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact Or.inr ⟨h1, h2, by omega, oneSidedComplexity_thueMorse_eq_four_mul_sub hn hk h1 h2⟩
  · rcases hbranch with ⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-! ### 4. Length-`5` Factor `01101` Counterexample and `10011` Repair Witness -/

/-- The binary word `01101` (`[false, true, true, false, true]`). -/
def word01101 : List Bool := [false, true, true, false, true]
/-- Definitional unfolding of `word01101`. -/
theorem word01101_def : word01101 = [false, true, true, false, true] := by rfl

/-- The prefix `t[0..4]` of `thueMorse` of length `5` equals `word01101` (`01101`). -/
theorem word01101_eq_infSlice : InfiniteWord.infSlice thueMorse 0 5 = word01101 := by
  obtain ⟨h0, h1, h2, h3, h4, _, _, _⟩ := thueMorse_small_vals
  rw [show (5 : ℕ) = 3 + 2 by omega, infSlice_add, infSlice_three_eq_triple, infSlice_two_eq_pair,
    word01101_def]
  simp [h0, h1, h2, h3, h4]

/-- The binary word `01101` is a length-`5` factor of `thueMorse`. -/
theorem word01101_mem_language : word01101 ∈ oneSidedLanguageOfLength thueMorse 5 :=
  mem_oneSidedLanguageOfLength_iff.2 ⟨0, word01101_eq_infSlice⟩
/-- The bitwise complement of `word01101` (`01101`) is `10010`. -/
theorem word01101_bitCompl : word01101.bitCompl = [true, false, false, true, false] := by
  rw [word01101_def]; simp [List.bitCompl_cons, List.bitCompl_nil]
/-- The bitwise complement of `01101` (`10010`) is distinct from `10110`. -/
theorem word01101_bitCompl_ne_10110 :
    word01101.bitCompl ≠ [true, false, true, true, false] := by
  rw [word01101_bitCompl]; decide

/-- At starting positions `11` and `19`, the length-`5` slices of `thueMorse` equal `10110`. -/
theorem infSlice_thueMorse_11_5_and_19_5 :
    InfiniteWord.infSlice thueMorse 11 5 = [true, false, true, true, false] ∧
      InfiniteWord.infSlice thueMorse 19 5 = [true, false, true, true, false] := by
  obtain ⟨_, _, _, h3, h4, h5, h6, h7⟩ := thueMorse_small_vals
  have hsl3 : InfiniteWord.infSlice thueMorse 3 5 = [false, true, false, false, true] := by
    rw [show (5 : ℕ) = 3 + 2 by omega, infSlice_add, infSlice_three_eq_triple, infSlice_two_eq_pair]
    simp [h3, h4, h5, h6, h7]
  have hc : ([false, true, false, false, true] : List Bool).bitCompl =
      [true, false, true, true, false] := by simp [List.bitCompl_cons, List.bitCompl_nil]
  refine ⟨?_, ?_⟩
  · simpa [hsl3, hc] using infSlice_thueMorse_two_pow_add (m := 3) (i := 3) (n := 5) (by omega)
  · simpa [hsl3, hc] using infSlice_thueMorse_two_pow_add (m := 4) (i := 3) (n := 5) (by omega)

/-- The intertwining sequence of `word01101` (`01101`) is `patAB` (`(AB)^ω`). -/
theorem intertwiningSeq_word01101 : intertwiningSeq word01101 = patAB := by
  obtain ⟨h0, h1, h2, _, _, _, _, _⟩ := thueMorse_small_vals
  have hsl3 : InfiniteWord.infSlice thueMorse 0 3 = [false, true, true] := by
    rw [infSlice_three_eq_triple]; simp [h0, h1, h2]
  rw [← word01101_eq_infSlice]
  simpa [hsl3] using (intertwiningSeq_infSlice_even_odd 0 (n := 2) (by omega)).trans
    (by rw [hsl3, intertwiningSeq_011])

/-- The intertwining sequence of `word01101` (`01101`) is not `patABBA` (`(ABBA)^ω`). -/
theorem intertwiningSeq_word01101_ne_patABBA : intertwiningSeq word01101 ≠ patABBA := by
  rw [intertwiningSeq_word01101]; intro h
  have h2 := congrFun h 2; simp [patAB_apply, patABBA_apply] at h2

/-- At starting position `4`, the length-`5` slice of `thueMorse` equals `10011`. -/
theorem infSlice_thueMorse_four_five :
    InfiniteWord.infSlice thueMorse 4 5 = [true, false, false, true, true] := by
  obtain ⟨_, _, _, _, h4, h5, h6, h7⟩ := thueMorse_small_vals
  have h8 : thueMorse 8 = true := by simpa [h4] using thueMorse_two_mul 4
  rw [show (5 : ℕ) = 3 + 2 by omega, infSlice_add, infSlice_three_eq_triple, infSlice_two_eq_pair]
  simp [h4, h5, h6, h7, h8]

/-- The binary word `10011` is a length-`5` factor of `thueMorse`. -/
theorem word10011_mem_language :
    [true, false, false, true, true] ∈ oneSidedLanguageOfLength thueMorse 5 :=
  mem_oneSidedLanguageOfLength_iff.2 ⟨4, infSlice_thueMorse_four_five⟩

/-- Genuine length-`5` Thue-Morse factor realizing `(ABBA)^ω`:
`intertwiningSeq [true, false, false, true, true] = patABBA`. -/
theorem intertwiningSeq_10011 :
    intertwiningSeq [true, false, false, true, true] = patABBA := by
  obtain ⟨_, _, h2, h3, h4, _, _, _⟩ := thueMorse_small_vals
  have hsl3 : InfiniteWord.infSlice thueMorse 2 3 = [true, false, true] := by
    rw [infSlice_three_eq_triple]; simp [h2, h3, h4]
  rw [← infSlice_thueMorse_four_five]
  simpa [hsl3] using (intertwiningSeq_infSlice_even_odd 2 (n := 2) (by omega)).trans
    (by rw [hsl3, intertwiningSeq_101])

end Papers.arxiv_2203_02917

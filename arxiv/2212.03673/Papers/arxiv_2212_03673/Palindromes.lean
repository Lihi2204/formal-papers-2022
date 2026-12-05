module

/- Source paper attribution (adapted work):
Title: On some results on Practical Numbers
Authors: Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
Source: arXiv:2212.03673 (staged source dated 2022-12-07), https://arxiv.org/abs/2212.03673
Copyright: Copyright (c) 2022 Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic

public import Papers.arxiv_2212_03673.Basic

/-!
# Infinitely Many Palindromic Practical Numbers (`arXiv:2212.03673`)

Formalization of Subsection 2.3 of Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla,
*On some results on Practical Numbers* (`main.tex`,
`arXiv:2212.03673`): the decimal repdigit sequence
`Papers.arxiv_2212_03673.repEight n = 8 * (10 ^ (2 ^ n) - 1) / 9` consists of base-`10`
palindromes for all `n : ℕ` and practical numbers for all `1 ≤ n`, yielding infinitely many
base-`10` palindromic practical numbers.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.repEight`, `Papers.arxiv_2212_03673.repEight_def`,
  `Papers.arxiv_2212_03673.repEight_zero`, `Papers.arxiv_2212_03673.repEight_one`,
  `Papers.arxiv_2212_03673.repEight_succ`, `Papers.arxiv_2212_03673.repEight_strictMono`:
  the sequence `8 * (10 ^ (2 ^ n) - 1) / 9`, initial values (`8`, `88`), recurrence
  `repEight (n + 1) = repEight n * (10 ^ (2 ^ n) + 1)`, and strict monotonicity.
- `Papers.arxiv_2212_03673.isPalindromicInBase_ten_repEight`: every `repEight n` is palindromic
  in base `10`.
- `Papers.arxiv_2212_03673.isPractical_repEight`: every `repEight n` with `1 ≤ n` is a practical
  number.
- `Papers.arxiv_2212_03673.infinite_isPalindromicInBase_ten_isPractical`: there are infinitely
  many base-`10` palindromic practical numbers.

## Source correspondence

- `main.tex`:
  - Subsection 2.3, palindromic practical numbers (`main.tex` lines 138–147):
    `Papers.arxiv_2212_03673.repEight`, `Papers.arxiv_2212_03673.repEight_def`,
    `Papers.arxiv_2212_03673.repEight_zero`, `Papers.arxiv_2212_03673.repEight_one`,
    `Papers.arxiv_2212_03673.repEight_succ`, `Papers.arxiv_2212_03673.repEight_strictMono`,
    `Papers.arxiv_2212_03673.isPalindromicInBase_ten_repEight`,
    `Papers.arxiv_2212_03673.isPractical_repEight`,
    `Papers.arxiv_2212_03673.infinite_isPalindromicInBase_ten_isPractical`.

## Formalization Notes

None.
-/

public section

namespace Nat
abbrev IsPalindromicInBase := PaperLib.Nat.IsPalindromicInBase
end Nat

namespace Papers.arxiv_2212_03673

open scoped ArithmeticFunction.sigma

/-- The `n`-th repdigit number consisting of `2 ^ n` base-`10` digits equal to `8`, given by
`8 * (10 ^ (2 ^ n) - 1) / 9`. -/
def repEight (n : ℕ) : ℕ :=
  8 * (10 ^ (2 ^ n) - 1) / 9

/-- Definitional equality for `repEight`. -/
theorem repEight_def (n : ℕ) : repEight n = 8 * (10 ^ (2 ^ n) - 1) / 9 := by
  rfl

/-- Base evaluation `repEight 0 = 8`. -/
@[simp]
theorem repEight_zero : repEight 0 = 8 := by
  rw [repEight_def]
  decide

/-- Base evaluation `repEight 1 = 88`. -/
@[simp]
theorem repEight_one : repEight 1 = 88 := by
  rw [repEight_def]
  decide

private lemma repEight_eq_ofDigits (n : ℕ) :
    repEight n = Nat.ofDigits 10 (List.replicate (2 ^ n) 8) := by
  have hgeom := PaperLib.Nat.ofDigits_replicate_one 10 (2 ^ n) (by decide)
  have hsub : 10 ^ (2 ^ n) - 1 = 9 * Nat.ofDigits 10 (List.replicate (2 ^ n) 1) := by
    omega
  have hmul :
      Nat.ofDigits 10 (List.replicate (2 ^ n) 8) =
        8 * Nat.ofDigits 10 (List.replicate (2 ^ n) 1) := by
    rw [Nat.mul_ofDigits, List.map_replicate, mul_one]
  rw [repEight_def, hsub, hmul]
  have hdiv :
      8 * (9 * Nat.ofDigits 10 (List.replicate (2 ^ n) 1)) =
        9 * (8 * Nat.ofDigits 10 (List.replicate (2 ^ n) 1)) := by
    ring
  rw [hdiv, Nat.mul_div_right _ (by decide)]

private lemma nine_mul_repEight (n : ℕ) :
    9 * repEight n = 8 * (10 ^ (2 ^ n) - 1) := by
  have hgeom := PaperLib.Nat.ofDigits_replicate_one 10 (2 ^ n) (by decide)
  have hmul :
      Nat.ofDigits 10 (List.replicate (2 ^ n) 8) =
        8 * Nat.ofDigits 10 (List.replicate (2 ^ n) 1) := by
    rw [Nat.mul_ofDigits, List.map_replicate, mul_one]
  rw [repEight_eq_ofDigits, hmul]
  omega

/-- Recurrence identity `repEight (n + 1) = repEight n * (10 ^ (2 ^ n) + 1)`. -/
theorem repEight_succ (n : ℕ) : repEight (n + 1) = repEight n * (10 ^ (2 ^ n) + 1) := by
  have hx : 1 ≤ 10 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' hx
  have hsq : 10 ^ (2 ^ (n + 1)) - 1 = (10 ^ (2 ^ n) - 1) * (10 ^ (2 ^ n) + 1) := by
    rw [pow_succ, pow_mul, hy, Nat.add_sub_cancel]
    have hring : (y + 1) ^ 2 = y * (y + 1 + 1) + 1 := by ring
    omega
  have hnine : 9 * repEight (n + 1) = 9 * (repEight n * (10 ^ (2 ^ n) + 1)) := by
    calc
      9 * repEight (n + 1)
          = 8 * (10 ^ (2 ^ (n + 1)) - 1) := nine_mul_repEight (n + 1)
      _ = 8 * ((10 ^ (2 ^ n) - 1) * (10 ^ (2 ^ n) + 1)) := by rw [hsq]
      _ = (8 * (10 ^ (2 ^ n) - 1)) * (10 ^ (2 ^ n) + 1) := by ring
      _ = (9 * repEight n) * (10 ^ (2 ^ n) + 1) := by rw [← nine_mul_repEight n]
      _ = 9 * (repEight n * (10 ^ (2 ^ n) + 1)) := by ring
  omega

/-- Strict monotonicity of `repEight`. -/
theorem repEight_strictMono : StrictMono repEight := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpow : 10 ≤ 10 ^ (2 ^ n) := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
  have hnine := nine_mul_repEight n
  have hpos : 0 < repEight n := by omega
  have hgt : 1 < 10 ^ (2 ^ n) + 1 := by omega
  rw [repEight_succ]
  exact lt_mul_of_one_lt_right hpos hgt

/-- Every term `repEight n` is palindromic in base `10`. -/
theorem isPalindromicInBase_ten_repEight (n : ℕ) :
    Nat.IsPalindromicInBase 10 (repEight n) := by
  refine PaperLib.Nat.isPalindromicInBase_iff_ofDigits.mpr
    ⟨List.replicate (2 ^ n) 8, ?_, ?_, ?_, ?_, (repEight_eq_ofDigits n).symm⟩
  · simp
  · rw [List.getLast_replicate]
    decide
  · intro d hd
    rw [List.mem_replicate] at hd
    omega
  · exact List.Palindrome.of_reverse_eq List.reverse_replicate

/-- Every term `repEight n` with `1 ≤ n` is a practical number. -/
theorem isPractical_repEight {n : ℕ} (hn : 1 ≤ n) : (repEight n).IsPractical := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h88 : repEight 1 = 8 * 11 := by
      rw [repEight_one]
    have hσ8 : σ 1 8 = 15 := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
      norm_num [Finset.sum_range_succ]
    rw [h88]
    exact PaperLib.Nat.isPractical_eight.mul_of_le_one_add_sigma (by decide) (by omega)
  | succ k hk ih =>
    have hσ : 2 * repEight k - 1 ≤ σ 1 (repEight k) := two_mul_sub_one_le_sigma_one ih
    have hpow : 10 ≤ 10 ^ (2 ^ k) := by
      calc
        10 = 10 ^ 1 := (pow_one 10).symm
        _ ≤ 10 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
    have hnine := nine_mul_repEight k
    have hle : 10 ^ (2 ^ k) + 1 ≤ 1 + σ 1 (repEight k) := by omega
    rw [repEight_succ]
    exact ih.mul_of_le_one_add_sigma (by omega) hle

/-- There are infinitely many base-`10` palindromic practical numbers. -/
theorem infinite_isPalindromicInBase_ten_isPractical :
    {n : ℕ | Nat.IsPalindromicInBase 10 n ∧ n.IsPractical}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ repEight (k + 1)) ?_ ?_
  · intro a b hab
    exact Nat.succ.inj (repEight_strictMono.injective hab)
  · intro k
    exact ⟨isPalindromicInBase_ten_repEight (k + 1), isPractical_repEight (Nat.succ_pos k)⟩

end Papers.arxiv_2212_03673

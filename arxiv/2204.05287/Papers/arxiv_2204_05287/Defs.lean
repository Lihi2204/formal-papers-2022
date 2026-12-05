module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.PrefixOrder
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Basic.Real.ENatENNReal

import Mathlib.Data.Nat.Log
import TauCeti.Data.Nat.Digits

/-!
# Definitions and Word-Combinatorial Infrastructure (`arxiv-2204.05287`)

Binary word operations, base-$2$ expansions, pattern-counting sequences $e_v(n)$ and pattern words
$g_v(n) = e_v(n) \bmod 2$, `ℕ∞`-valued monochromatic progression lengths $A_v(n, d), A_v(d)$,
admissible pairs, limit-point constants $C_v, B_v$, upper limits $L_{0,v}, L_v$, and aligned blocks
$G_v(n)$ for Bartosz Sobolewski, *On monochromatic arithmetic progressions in binary words
associated with pattern sequences* (`arXiv:2204.05287v2`).

## Main declarations
- `Papers.arxiv_2204_05287.bitNotWord`, `Papers.arxiv_2204_05287.wordPow`,
  `Papers.arxiv_2204_05287.binWordVal`, `Papers.arxiv_2204_05287.paddedBinWord`,
  `Papers.arxiv_2204_05287.binExpansion`, `Papers.arxiv_2204_05287.binLength`,
  `Papers.arxiv_2204_05287.binPrefixSuffixSet`.
- `Papers.arxiv_2204_05287.leadingZeros`, `Papers.arxiv_2204_05287.trailingZeros`,
  `Papers.arxiv_2204_05287.patternCount`, `Papers.arxiv_2204_05287.patternWord`,
  `Papers.arxiv_2204_05287.rudinShapiroOdd`,
  `Papers.arxiv_2204_05287.wordOccurrenceCount_append_mid`,
  `Papers.arxiv_2204_05287.rudinShapiro_two_pow_mul_add`.
- `Papers.arxiv_2204_05287.monoProgLenFrom`, `Papers.arxiv_2204_05287.monoProgLen`,
  `Papers.arxiv_2204_05287.patternProgLenFrom`, `Papers.arxiv_2204_05287.patternProgLen`,
  `Papers.arxiv_2204_05287.IsAdmissiblePair`, `Papers.arxiv_2204_05287.IsNonZeroPattern`,
  `Papers.arxiv_2204_05287.IsLimitCongSolution`, `Papers.arxiv_2204_05287.minLimitCongPair`,
  `Papers.arxiv_2204_05287.patternConstC`, `Papers.arxiv_2204_05287.patternConstB`,
  `Papers.arxiv_2204_05287.limsupProgRatioFromZero`,
  `Papers.arxiv_2204_05287.limsupProgRatio`, `Papers.arxiv_2204_05287.patternBlock`,
  `Papers.arxiv_2204_05287.patternBlockAlphabet`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- , : `bitNotWord`, `wordPow`, `binWordVal`,
  `paddedBinWord`, `binExpansion`, `binLength`, `patternCount`, `patternWord`, `monoProgLenFrom`,
  `monoProgLen`, `patternProgLenFrom`, `patternProgLen`, `patternCount_zero_zero_one_nine`.
- , : `sum_wordOccurrenceCount_two_eq_pred`,
  `wordOccurrenceCount_zero_one_eq_one_zero`, `binPrefixSuffixSet`, `IsAdmissiblePair`,
  `rudinShapiroOdd`, `rudinShapiro_two_pow_mul_add`.
- , , : `leadingZeros`, `trailingZeros`,
  `exists_leading_trailing_zeros_decomp`, `IsNonZeroPattern`, `IsLimitCongSolution`,
  `minLimitCongPair`, `patternConstC`, `patternConstB`, `limsupProgRatioFromZero`,
  `limsupProgRatio`, `patternBlock`, `patternBlockAlphabet`.

## Formalization Notes
None. -/

public section
open scoped ENNReal
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Binary Words and Canonical Base-2 Representations -/

/-- Bitwise Boolean negation $\overline{w}$ of a binary word `w : List Bool`. -/
def bitNotWord (w : List Bool) : List Bool := w.map (! ·)
theorem bitNotWord_def (w : List Bool) : bitNotWord w = w.map (! ·) := by rfl
@[simp, grind =] theorem bitNotWord_nil : bitNotWord [] = [] := by rfl
@[simp, grind =] theorem bitNotWord_cons (b w) :
    bitNotWord (b :: w) = (!b) :: bitNotWord w := by rfl
@[simp, grind =] theorem bitNotWord_append (u v) :
    bitNotWord (u ++ v) = bitNotWord u ++ bitNotWord v := by simp [bitNotWord]
@[simp, grind =] theorem bitNotWord_replicate (n b) :
    bitNotWord (List.replicate n b) = List.replicate n (!b) := by simp [bitNotWord]
@[simp, grind =] theorem length_bitNotWord (w) : (bitNotWord w).length = w.length := by
  simp [bitNotWord]
@[simp, grind =] theorem bitNotWord_bitNotWord (w) : bitNotWord (bitNotWord w) = w := by
  simp [bitNotWord, Function.comp_def]
@[simp, grind =] theorem getElem_bitNotWord (w : List Bool) (i : ℕ)
    (hi : i < (bitNotWord w).length) :
    (bitNotWord w)[i] = !w[i]'(by simpa [bitNotWord] using hi) := by simp [bitNotWord]
@[simp, grind =] theorem reverse_bitNotWord (w) :
    (bitNotWord w).reverse = bitNotWord w.reverse := by simp [bitNotWord]
/-- The $n$-fold concatenation power $w^n$ of a binary word `w : List Bool`. -/
def wordPow (w : List Bool) (n : ℕ) : List Bool := (List.replicate n w).flatten
theorem wordPow_def (w : List Bool) (n : ℕ) : wordPow w n = (List.replicate n w).flatten := by rfl
@[simp, grind =] theorem wordPow_zero (w : List Bool) : wordPow w 0 = [] := by rfl
@[simp, grind =] theorem wordPow_one (w : List Bool) : wordPow w 1 = w := by simp [wordPow]
@[grind =] theorem wordPow_succ (w n) : wordPow w (n + 1) = w ++ wordPow w n := by
  simp [wordPow, List.replicate_succ]
@[simp, grind =] theorem length_wordPow (w n) : (wordPow w n).length = n * w.length := by
  simp [wordPow]
@[simp, grind =] theorem wordPow_singleton (b : Bool) (n : ℕ) :
    wordPow [b] n = List.replicate n b := by induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, ih, List.replicate_succ, List.singleton_append]
/-- Base-$2$ natural number value $[w]_2$ represented most-significant-bit first by `w`. -/
def binWordVal (w : List Bool) : ℕ := w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
theorem binWordVal_def (w) : binWordVal w = w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 := by rfl
private lemma foldl_binStep_eq (w : List Bool) (init : ℕ) :
    w.foldl (fun acc b ↦ 2 * acc + b.toNat) init = 2 ^ w.length * init + binWordVal w := by
  induction w generalizing init with
  | nil => simp [binWordVal]
  | cons b w ih => simp only [binWordVal, List.foldl_cons, List.length_cons, mul_zero,
      zero_add] at ih ⊢; rw [ih (2 * init + b.toNat), ih b.toNat]; ring
@[simp, grind =] theorem binWordVal_nil : binWordVal [] = 0 := by rfl
@[simp, grind =] theorem binWordVal_cons (b : Bool) (w : List Bool) :
    binWordVal (b :: w) = 2 ^ w.length * b.toNat + binWordVal w := by
  simpa [binWordVal] using foldl_binStep_eq w b.toNat
@[grind =] theorem binWordVal_singleton (b : Bool) : binWordVal [b] = b.toNat := by simp
@[simp, grind =] theorem binWordVal_append (u v : List Bool) :
    binWordVal (u ++ v) = 2 ^ v.length * binWordVal u + binWordVal v := by
  rw [binWordVal_def, List.foldl_append, ← binWordVal_def, foldl_binStep_eq]
@[grind =] theorem binWordVal_snoc (w b) : binWordVal (w ++ [b]) = 2 * binWordVal w + b.toNat := by
  simp
@[simp, grind =] theorem binWordVal_replicate_false (k) : binWordVal (List.replicate k false) = 0 :=
  by induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
@[simp, grind =] theorem binWordVal_replicate_true (k : ℕ) :
    binWordVal (List.replicate k true) = 2 ^ k - 1 := by induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, binWordVal_cons, List.length_replicate, Bool.toNat_true, mul_one, ih,
      pow_succ']; have := @Nat.one_le_two_pow k; omega
/-- Every binary word `w` represents an integer strictly less than $2^{|w|}$. -/
theorem binWordVal_lt_two_pow (w : List Bool) : binWordVal w < 2 ^ w.length := by induction w with
  | nil => simp
  | cons b w ih => rw [binWordVal_cons, List.length_cons, pow_succ']; cases b <;>
      simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add] <;> omega
/-- A binary word beginning with `true` has value at least $2^{|w| - 1}$. -/
theorem two_pow_pred_le_binWordVal_of_head_true {w : List Bool} (hw : w.head? = some true) :
    2 ^ (w.length - 1) ≤ binWordVal w := by cases w with
  | nil => simp at hw
  | cons b w => simp only [List.head?_cons, Option.some.injEq] at hw; subst hw; simp
/-- Bitwise negation complements the binary value within $[0, 2^{|w|} - 1]$. -/
theorem binWordVal_bitNotWord (w : List Bool) :
    binWordVal (bitNotWord w) + binWordVal w = 2 ^ w.length - 1 := by induction w with
  | nil => simp
  | cons b w ih =>
    rw [bitNotWord_cons, binWordVal_cons, binWordVal_cons, length_bitNotWord, List.length_cons,
      pow_succ']; have hpow : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
      mul_zero, mul_one, zero_add] <;> omega
/-- On binary words of equal length, `List.WordLexLe` is equivalent to `≤` on `binWordVal`. -/
theorem wordLexLe_iff_binWordVal_le {u v : List Bool} (hlen : u.length = v.length) :
    List.WordLexLe u v ↔ binWordVal u ≤ binWordVal v := by induction u generalizing v with
  | nil => cases v <;> simp at hlen ⊢
  | cons a u ih => cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases eq_or_ne a b with rfl | hab
      · rw [List.wordLexLe_cons_iff, ih hlen]; simp [hlen]
      · cases a <;> cases b <;> try exact absurd rfl hab
        · have hlex : List.WordLexLe (false :: u) (true :: v) :=
            Or.inr (List.Lex.rel Bool.false_lt_true)
          have := binWordVal_lt_two_pow u; simp only [hlex, binWordVal_cons, Bool.toNat_false,
            mul_zero, zero_add, Bool.toNat_true, mul_one, ← hlen, true_iff]; omega
        · have hnlex : ¬ List.WordLexLe (true :: u) (false :: v) := by
            rw [List.wordLexLe_iff]; rintro (heq | hlt)
            · simp at heq
            · cases hlt with | rel hab' => cases hab'
          have := binWordVal_lt_two_pow v; simp only [hnlex, binWordVal_cons, Bool.toNat_true,
            mul_one, Bool.toNat_false, mul_zero, zero_add, hlen, false_iff]; omega
/-- Binary words of the same length with equal base-$2$ value are identical. -/
theorem binWordVal_inj_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (hval : binWordVal u = binWordVal v) : u = v :=
  List.wordLexLe_antisymm ((wordLexLe_iff_binWordVal_le hlen).mpr hval.le)
    ((wordLexLe_iff_binWordVal_le hlen.symm).mpr hval.ge)
/-- Fixed-width $k$-bit binary representation of $n \bmod 2^k$, ordered from bit `k - 1` to `0`. -/
def paddedBinWord (k n : ℕ) : List Bool := List.ofFn fun i : Fin k ↦ n.testBit (k - 1 - i.1)
theorem paddedBinWord_def (k n) :
    paddedBinWord k n = List.ofFn fun i : Fin k ↦ n.testBit (k - 1 - i.1) := by rfl
@[simp, grind =] theorem length_paddedBinWord (k n) : (paddedBinWord k n).length = k := by
  simp [paddedBinWord]
@[simp, grind =] theorem paddedBinWord_zero_left (n : ℕ) : paddedBinWord 0 n = [] := by rfl
private lemma paddedBinWord_succ_cons (k n : ℕ) :
    paddedBinWord (k + 1) n = n.testBit k :: paddedBinWord k n := by
  simp only [paddedBinWord, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel,
    Nat.sub_zero, List.cons.injEq, true_and]; congr 1; funext i; congr 1; omega
private lemma testBit_eq_decide_div_mod (n k : ℕ) : n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]
@[simp, grind =] theorem binWordVal_paddedBinWord (k n : ℕ) :
    binWordVal (paddedBinWord k n) = n % 2 ^ k := by induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [paddedBinWord_succ_cons, binWordVal_cons, length_paddedBinWord, ih,
      testBit_eq_decide_div_mod, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h, add_comm]
@[simp, grind =] theorem paddedBinWord_mod (k n) :
    paddedBinWord k (n % 2 ^ k) = paddedBinWord k n :=
  binWordVal_inj_of_length_eq (by simp) (by simp)
@[simp, grind =] theorem paddedBinWord_binWordVal (w) : paddedBinWord w.length (binWordVal w) = w :=
  binWordVal_inj_of_length_eq (length_paddedBinWord _ _)
    (by rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt (binWordVal_lt_two_pow w)])
@[simp, grind =] theorem paddedBinWord_add_mul_two_pow (k n m : ℕ) :
    paddedBinWord k (n + m * 2 ^ k) = paddedBinWord k n := by
  rw [← paddedBinWord_mod k (n + m * 2 ^ k), Nat.add_mul_mod_self_right, paddedBinWord_mod]
/-- Canonical binary representation $(n)_2$ of $n \in \mathbb{N}$ without leading zeros. -/
def binExpansion (n : ℕ) : List Bool := ((Nat.digits 2 n).map (· == 1)).reverse
theorem binExpansion_def (n) : binExpansion n = ((Nat.digits 2 n).map (· == 1)).reverse := by rfl
@[simp, grind =] theorem binExpansion_zero : binExpansion 0 = [] := by rfl
@[simp, grind =] theorem binExpansion_one : binExpansion 1 = [true] := by rfl
@[simp, grind =] theorem binExpansion_eq_nil_iff {n : ℕ} : binExpansion n = [] ↔ n = 0 := by
  simp [binExpansion, Nat.digits_eq_nil_iff_eq_zero]
/-- Appending `false` to `(n)_2` yields `(2 * n)_2` whenever `0 < n`. -/
theorem binExpansion_two_mul_of_pos {n : ℕ} (hn : 0 < n) :
    binExpansion (2 * n) = binExpansion n ++ [false] := by
  rw [binExpansion_def, show 2 * n = 0 + 2 * n by omega,
    Nat.digits_add 2 Nat.one_lt_two 0 n Nat.zero_lt_two (Or.inr hn.ne')]; simp [binExpansion_def]
@[simp, grind =] theorem binExpansion_two_mul_add_one (n : ℕ) :
    binExpansion (2 * n + 1) = binExpansion n ++ [true] := by
  rw [binExpansion_def, add_comm,
    Nat.digits_add 2 Nat.one_lt_two 1 n Nat.one_lt_two (Or.inl one_ne_zero)]
  simp [binExpansion_def]
/-- Appending `true` to `(n)_2` yields `(2 * n + 1)_2` for `0 < n`. -/
theorem binExpansion_two_mul_add_one_of_pos {n : ℕ} (hn : 0 < n) :
    binExpansion (2 * n + 1) = binExpansion n ++ [true] := by
  rw [binExpansion_def, add_comm,
    Nat.digits_add 2 Nat.one_lt_two 1 n Nat.one_lt_two (Or.inr hn.ne')]; simp [binExpansion_def]
private lemma binExpansion_snoc_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    binExpansion n = binExpansion (n / 2) ++ [decide (n % 2 = 1)] := by
  have := Nat.div_add_mod n 2; rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · conv_lhs => rw [show n = 2 * (n / 2) by omega]
    simp [hm, binExpansion_two_mul_of_pos (show 0 < n / 2 by omega)]
  · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
    simp [hm]
/-- Every positive integer has canonical binary expansion starting with `true`. -/
theorem head?_binExpansion_of_pos {n : ℕ} (hn : 0 < n) : (binExpansion n).head? = some true := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 1 with rfl | _
    · simp
    · have hq_pos : 0 < n / 2 := by omega
      rw [binExpansion_snoc_of_two_le (by omega),
        List.head?_append_of_ne_nil _ (binExpansion_eq_nil_iff.not.mpr hq_pos.ne')]
      exact ih (n / 2) (Nat.div_lt_self hn Nat.one_lt_two) hq_pos
@[simp, grind =] theorem binWordVal_binExpansion (n : ℕ) : binWordVal (binExpansion n) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · interval_cases n <;> simp
    · rw [binExpansion_snoc_of_two_le hge, binWordVal_snoc,
        ih (n / 2) (Nat.div_lt_self (by omega) Nat.one_lt_two)]; have := Nat.div_add_mod n 2
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega
/-- Any binary word starting with `true` is the canonical binary expansion of its value. -/
theorem binExpansion_binWordVal_of_head_true {w : List Bool} (hw : w.head? = some true) :
    binExpansion (binWordVal w) = w := by induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton u b ih =>
    rcases eq_or_ne u [] with rfl | hu
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hw; subst hw; simp
    · rw [List.head?_append_of_ne_nil _ hu] at hw
      have hpos := Nat.lt_of_lt_of_le (by positivity) (two_pow_pred_le_binWordVal_of_head_true hw)
      rw [binWordVal_snoc]; cases b <;> simp [binExpansion_two_mul_of_pos hpos, ih hw]
/-- Uniqueness characterization of `binExpansion n` via `binWordVal` and no leading `false`. -/
theorem binExpansion_eq_iff {n : ℕ} {w : List Bool} :
    binExpansion n = w ↔ binWordVal w = n ∧ w.head? ≠ some false := by
  refine ⟨?_, fun ⟨rfl, hhead⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨binWordVal_binExpansion n, ?_⟩; rcases eq_or_ne n 0 with rfl | hn <;>
      [simp; simp [head?_binExpansion_of_pos (Nat.pos_of_ne_zero hn)]]
  · cases w with
    | nil => simp
    | cons b w => cases b <;> [simp at hhead; exact binExpansion_binWordVal_of_head_true rfl]
/-- Canonical binary expansion of $2^k$: `true` followed by $k$ `false` bits. -/
theorem binExpansion_two_pow (k : ℕ) :
    binExpansion (2 ^ k) = true :: List.replicate k false := by rw [binExpansion_eq_iff]; simp
/-- Canonical binary expansion of $2^k - 1$: $k$ `true` bits. -/
theorem binExpansion_two_pow_sub_one (k : ℕ) :
    binExpansion (2 ^ k - 1) = List.replicate k true := by
  rw [binExpansion_eq_iff]; refine ⟨binWordVal_replicate_true k, ?_⟩
  cases k <;> simp [List.replicate_succ]
/-- Block decomposition `(2 ^ k * m + r)_2 = (m)_2 ++ paddedBinWord k r` for `0 < m, r < 2 ^ k`. -/
theorem binExpansion_two_pow_mul_add {k m r : ℕ} (hm : 0 < m) (hr : r < 2 ^ k) :
    binExpansion (2 ^ k * m + r) = binExpansion m ++ paddedBinWord k r := by
  rw [binExpansion_eq_iff]; refine ⟨by rw [binWordVal_append, length_paddedBinWord,
    binWordVal_binExpansion, binWordVal_paddedBinWord, Nat.mod_eq_of_lt hr], ?_⟩
  rw [List.head?_append_of_ne_nil _ (binExpansion_eq_nil_iff.not.mpr hm.ne'),
    head?_binExpansion_of_pos hm]; simp
/-- For `n < 2 ^ k`, `paddedBinWord k n` pads `binExpansion n` on the left with leading zeros. -/
theorem paddedBinWord_eq_replicate_append_binExpansion {k n : ℕ} (hn : n < 2 ^ k) :
    paddedBinWord k n = List.replicate (k - (binExpansion n).length) false ++ binExpansion n := by
  have hle : (binExpansion n).length ≤ k := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · by_contra! hlt
      have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (show k ≤ (binExpansion n).length - 1 by
        omega)
      have hval := two_pow_pred_le_binWordVal_of_head_true
        (head?_binExpansion_of_pos (Nat.pos_of_ne_zero hn0))
      rw [binWordVal_binExpansion] at hval; omega
  refine binWordVal_inj_of_length_eq (by simp; omega) ?_
  rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hn, binWordVal_append,
    binWordVal_replicate_false, mul_zero, zero_add, binWordVal_binExpansion]
/-- Length $\ell(n) = |(n)_2|$ of the canonical binary expansion of $n \in \mathbb{N}$. -/
def binLength (n : ℕ) : ℕ := (binExpansion n).length
theorem binLength_def (n : ℕ) : binLength n = (binExpansion n).length := by rfl
@[simp, grind =] theorem binLength_zero : binLength 0 = 0 := by rfl
@[simp, grind =] theorem binLength_one : binLength 1 = 1 := by rfl
@[simp, grind =] theorem length_binExpansion (n) : (binExpansion n).length = binLength n := by rfl
@[simp, grind =] theorem binLength_pos_iff {n : ℕ} : 0 < binLength n ↔ 0 < n := by
  rw [binLength_def, List.length_pos_iff_ne_nil, ne_eq, binExpansion_eq_nil_iff,
    Nat.pos_iff_ne_zero]
/-- Lower dyadic bound $2^{\ell(n) - 1} \le n$ for every positive integer $n$. -/
theorem two_pow_pred_le_of_pos {n : ℕ} (hn : 0 < n) : 2 ^ (binLength n - 1) ≤ n := by
  simpa using two_pow_pred_le_binWordVal_of_head_true (head?_binExpansion_of_pos hn)
/-- Strict upper dyadic bound $n < 2^{\ell(n)}$ for all $n \in \mathbb{N}$. -/
theorem lt_two_pow_binLength (n : ℕ) : n < 2 ^ binLength n := by
  simpa using binWordVal_lt_two_pow (binExpansion n)
/-- Any integer $n \in [2^k, 2^{k+1})$ has binary length $k + 1$. -/
theorem binLength_eq_of_Ico_two_pow {k n : ℕ} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    binLength n = k + 1 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by positivity) hlo; have := binLength_pos_iff.mpr hn
  have := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (lt_of_le_of_lt hlo (lt_two_pow_binLength n))
  have := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (lt_of_le_of_lt (two_pow_pred_le_of_pos hn) hhi); omega
/-- Logarithmic formula $\ell(n) = \lfloor \log_2 n \rfloor + 1$ for `0 < n`. -/
theorem binLength_eq_log_add_one {n : ℕ} (hn : 0 < n) : binLength n = Nat.log 2 n + 1 :=
  binLength_eq_of_Ico_two_pow (Nat.pow_log_le_self 2 hn.ne')
    (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
@[simp, grind =] theorem binLength_two_pow (k : ℕ) : binLength (2 ^ k) = k + 1 := by
  rw [binLength_def, binExpansion_two_pow]; simp
/-- Doubling a positive integer increments its binary length by `1`. -/
theorem binLength_two_mul_of_pos {n : ℕ} (hn : 0 < n) : binLength (2 * n) = binLength n + 1 := by
  rw [binLength_def, binExpansion_two_mul_of_pos hn, List.length_append, List.length_singleton,
    length_binExpansion]
@[simp, grind =] theorem binLength_two_mul_add_one (n) :
    binLength (2 * n + 1) = binLength n + 1 := by
  rw [binLength_def, binExpansion_two_mul_add_one, List.length_append, List.length_singleton,
    length_binExpansion]
/-- Set $D(p, s)$ of integers $d$ whose binary expansion starts with `p` and ends with `s`. -/
def binPrefixSuffixSet (p s : List Bool) : Set ℕ :=
  {d : ℕ | p <+: binExpansion d ∧ s <:+ binExpansion d}
theorem binPrefixSuffixSet_def (p s) :
    binPrefixSuffixSet p s = {d : ℕ | p <+: binExpansion d ∧ s <:+ binExpansion d} := by rfl
@[simp, grind =] theorem mem_binPrefixSuffixSet_iff {p s : List Bool} {d : ℕ} :
    d ∈ binPrefixSuffixSet p s ↔ p <+: binExpansion d ∧ s <:+ binExpansion d := by rfl

/-! ### 2. Word Occurrence Splitting, Pattern Counts $e_v(n)$, and Pattern Words $\mathbf{g}_v$ -/

/-- Number of leading `false` digits of a binary word `v`. -/
def leadingZeros (v : List Bool) : ℕ := (v.takeWhile (! ·)).length
theorem leadingZeros_def (v : List Bool) : leadingZeros v = (v.takeWhile (! ·)).length := by rfl
@[simp, grind =] theorem leadingZeros_nil : leadingZeros [] = 0 := by rfl
@[simp, grind =] theorem leadingZeros_cons_true (v) : leadingZeros (true :: v) = 0 := by rfl
@[simp, grind =] theorem leadingZeros_cons_false (v) :
    leadingZeros (false :: v) = leadingZeros v + 1 := by simp [leadingZeros]
@[simp, grind =] theorem leadingZeros_eq_zero_iff {v : List Bool} :
    leadingZeros v = 0 ↔ v.head? ≠ some false := by
  cases v with | nil => simp | cons b v => cases b <;> simp
/-- Number of trailing `false` digits of a binary word `v`. -/
def trailingZeros (v : List Bool) : ℕ := (v.reverse.takeWhile (! ·)).length
theorem trailingZeros_def (v) : trailingZeros v = (v.reverse.takeWhile (! ·)).length := by rfl
private lemma trailingZeros_eq_leadingZeros_reverse (v) :
    trailingZeros v = leadingZeros v.reverse := by rfl
@[simp, grind =] theorem trailingZeros_nil : trailingZeros [] = 0 := by rfl
@[simp, grind =] theorem trailingZeros_snoc_true (v) : trailingZeros (v ++ [true]) = 0 := by
  rw [trailingZeros_eq_leadingZeros_reverse, List.reverse_append, List.reverse_singleton,
    List.singleton_append, leadingZeros_cons_true]
@[simp, grind =] theorem trailingZeros_snoc_false (v) :
    trailingZeros (v ++ [false]) = trailingZeros v + 1 := by
  rw [trailingZeros_eq_leadingZeros_reverse, List.reverse_append, List.reverse_singleton,
    List.singleton_append, leadingZeros_cons_false, ← trailingZeros_eq_leadingZeros_reverse]
@[simp, grind =] theorem trailingZeros_eq_zero_iff {v} :
    trailingZeros v = 0 ↔ v.getLast? ≠ some false := by
  rw [trailingZeros_eq_leadingZeros_reverse, leadingZeros_eq_zero_iff, List.head?_reverse]
private lemma exists_leadingZeros_decomp {w : List Bool} (hw : true ∈ w) :
    ∃ t : List Bool, t.head? = some true ∧ w = List.replicate (leadingZeros w) false ++ t := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · obtain ⟨t, ht, hwt⟩ := ih ((List.mem_cons.mp hw).resolve_left (by decide))
      exact ⟨t, ht, by rw [leadingZeros_cons_false, List.replicate_succ, List.cons_append, ← hwt]⟩
    · exact ⟨true :: w, rfl, by simp⟩
/-- Canonical decomposition `v = 0^i ++ u ++ 0^j` for any binary word `v` containing `true`. -/
theorem exists_leading_trailing_zeros_decomp {v : List Bool} (hv : true ∈ v) :
    ∃ u : List Bool, u.head? = some true ∧ u.getLast? = some true ∧
      v = List.replicate (leadingZeros v) false ++ u ++ List.replicate (trailingZeros v) false := by
  obtain ⟨w₁, hw₁_head, hv_eq⟩ := exists_leadingZeros_decomp hv
  have hw₁_true : true ∈ w₁.reverse := List.mem_reverse.mpr (List.mem_of_head? hw₁_head)
  obtain ⟨r, hr_head, hw₁_rev⟩ := exists_leadingZeros_decomp hw₁_true
  have hw₁_eq : w₁ = r.reverse ++ List.replicate (leadingZeros w₁.reverse) false := by
    simpa [List.reverse_append, List.reverse_replicate] using congrArg List.reverse hw₁_rev
  have hr_ne : r.reverse ≠ [] := by cases r <;> simp at hr_head ⊢
  have htrail : trailingZeros v = leadingZeros w₁.reverse := by
    have hlead_app : ∀ {x y : List Bool}, true ∈ x → leadingZeros (x ++ y) = leadingZeros x := by
      intro x y hx; induction x with
      | nil => simp at hx
      | cons b x ih =>
        cases b <;> [simp [ih ((List.mem_cons.mp hx).resolve_left (by decide))]; simp]
    rw [trailingZeros_eq_leadingZeros_reverse, hv_eq, List.reverse_append, hlead_app hw₁_true]
  refine ⟨r.reverse, ?_, List.getLast?_reverse.trans hr_head, ?_⟩
  · rw [hw₁_eq, List.head?_append_of_ne_nil _ hr_ne] at hw₁_head; exact hw₁_head
  · conv_lhs => rw [hv_eq, hw₁_eq]
    rw [htrail, List.append_assoc]
/-- A pattern `v` cannot occur inside a strictly shorter word `w`. -/
theorem wordOccurrenceCount_eq_zero_of_lt {α : Type*} [DecidableEq α] {v w : List α}
    (h : w.length < v.length) : InfiniteWord.wordOccurrenceCount v w = 0 := by
  rw [InfiniteWord.wordOccurrenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi; omega
/-- Every nonempty word `v` occurs inside itself exactly once. -/
theorem wordOccurrenceCount_self {α : Type*} [DecidableEq α] {v : List α} (hv : v ≠ []) :
    InfiniteWord.wordOccurrenceCount v v = 1 := by
  have hpos := List.length_pos_of_ne_nil hv; rw [InfiniteWord.wordOccurrenceCount_def]
  have hset : ((Finset.range v.length).filter
      fun i ↦ i + v.length ≤ v.length ∧ (v.drop i).take v.length = v) = {0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hle, _⟩ ↦ by omega, fun h ↦ by subst h; simp [hpos]⟩
  rw [hset, Finset.card_singleton]
@[simp, grind =] theorem wordOccurrenceCount_bitNotWord (v w : List Bool) :
    InfiniteWord.wordOccurrenceCount (bitNotWord v) (bitNotWord w) =
      InfiniteWord.wordOccurrenceCount v w := by
  have hinj : Function.Injective (! · : Bool → Bool) := fun a b h ↦ by
    cases a <;> cases b <;> simp_all
  rw [bitNotWord_def, bitNotWord_def, InfiniteWord.wordOccurrenceCount_def,
    InfiniteWord.wordOccurrenceCount_def]; congr 1; ext i
  simp [← List.map_drop, ← List.map_take, (List.map_injective_iff.mpr hinj).eq_iff]
private lemma wordOccurrenceCount_reverse_le {α : Type*} [DecidableEq α] (v w : List α) :
    InfiniteWord.wordOccurrenceCount v w ≤
      InfiniteWord.wordOccurrenceCount v.reverse w.reverse := by
  rcases eq_or_ne v [] with rfl | hv
  · simp
  · by_cases hlt : w.length < v.length
    · simp [wordOccurrenceCount_eq_zero_of_lt hlt]
    · have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def]
      refine Finset.card_le_card_of_injOn (fun i ↦ w.length - v.length - i) (fun i hi ↦ ?_) ?_
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi ⊢
        refine ⟨by omega, by omega, ?_⟩; rw [← List.reverse_inj, List.reverse_reverse]
        refine (List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_).trans hi.2.2
        simp only [List.length_reverse, List.length_take, List.length_drop] at hk₁
        rw [List.getElem_reverse, List.getElem_take, List.getElem_drop, List.getElem_reverse,
          List.getElem_take, List.getElem_drop]; congr 1
        have : ((w.reverse.drop (w.length - v.length - i)).take v.length).length = v.length := by
          simp; omega
        omega
      · intro i₁ hi₁ i₂ hi₂ (heq : w.length - v.length - i₁ = w.length - v.length - i₂)
        simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂; omega
@[simp, grind =] theorem wordOccurrenceCount_reverse {α : Type*} [DecidableEq α] (v w : List α) :
    InfiniteWord.wordOccurrenceCount v.reverse w.reverse = InfiniteWord.wordOccurrenceCount v w :=
  le_antisymm (by simpa using wordOccurrenceCount_reverse_le v.reverse w.reverse)
    (wordOccurrenceCount_reverse_le v w)
private lemma wordOccurrenceCount_append_buffer_aux {α : Type*} [DecidableEq α] {v z : List α}
    (hv : 1 ≤ v.length) (hz : v.length - 1 ≤ z.length) (u r : List α) :
    InfiniteWord.wordOccurrenceCount v (u ++ (z ++ r)) =
      ((Finset.range u.length).filter fun i ↦ ((u ++ z).drop i).take v.length = v).card +
        InfiniteWord.wordOccurrenceCount v (z ++ r) := by
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, List.length_append,
    Finset.sum_range_add]; congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi_lt := Finset.mem_range.mp hi
    rw [← List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega), List.length_append]
    simp [show i + v.length ≤ u.length + (z.length + r.length) by omega]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]; simp [Nat.add_assoc]
/-- Middle-buffer splitting for `wordOccurrenceCount` when `2 ≤ v.length` and
`v.length - 1 ≤ z.length`. -/
theorem wordOccurrenceCount_append_mid {α : Type*} [DecidableEq α] {v z : List α}
    (hv : 2 ≤ v.length) (hz : v.length - 1 ≤ z.length) (u w : List α) :
    InfiniteWord.wordOccurrenceCount v (u ++ z ++ w) + InfiniteWord.wordOccurrenceCount v z =
      InfiniteWord.wordOccurrenceCount v (u ++ z) +
        InfiniteWord.wordOccurrenceCount v (z ++ w) := by
  have hv1 : 1 ≤ v.length := Nat.le_trans (by decide : 1 ≤ 2) hv
  have h1 := wordOccurrenceCount_append_buffer_aux hv1 hz u w
  have h2 := wordOccurrenceCount_append_buffer_aux hv1 hz u []
  simp only [List.append_nil, ← List.append_assoc] at h1 h2; omega
/-- Additive middle-buffer splitting when `z.length = v.length - 1` and `2 ≤ v.length`. -/
theorem wordOccurrenceCount_append_mid_of_length_eq {α : Type*} [DecidableEq α] {v z : List α}
    (hv : 2 ≤ v.length) (hz : z.length = v.length - 1) (u w : List α) :
    InfiniteWord.wordOccurrenceCount v (u ++ z ++ w) = InfiniteWord.wordOccurrenceCount v (u ++ z) +
      InfiniteWord.wordOccurrenceCount v (z ++ w) := by
  have hmid := wordOccurrenceCount_append_mid hv hz.ge u w
  have hz0 := wordOccurrenceCount_eq_zero_of_lt (v := v) (w := z) (by omega); omega
/-- Single-bit overlap splitting for `[true, true]` across an intermediate singleton `[b]`. -/
theorem wordOccurrenceCount_pair_true_append_singleton (u : List Bool) (b : Bool) (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [true, true] (u ++ [b] ++ w) =
      InfiniteWord.wordOccurrenceCount [true, true] (u ++ [b]) +
        InfiniteWord.wordOccurrenceCount [true, true] ([b] ++ w) :=
  wordOccurrenceCount_append_mid_of_length_eq (by decide) rfl u w
private lemma wordOccurrenceCount_two_cons_cons (x y a b : Bool) (rest : List Bool) :
    InfiniteWord.wordOccurrenceCount [x, y] (a :: b :: rest) =
      InfiniteWord.wordOccurrenceCount [x, y] [a, b] +
        InfiniteWord.wordOccurrenceCount [x, y] (b :: rest) := by
  simpa using wordOccurrenceCount_append_mid_of_length_eq (v := [x, y]) (z := [b]) (by simp) rfl
    [a] rest
/-- Total occurrences of the four length-$2$ binary blocks in `u ≠ []` equals `u.length - 1`. -/
theorem sum_wordOccurrenceCount_two_eq_pred {u : List Bool} (hu : u ≠ []) :
    InfiniteWord.wordOccurrenceCount [true, true] u +
      InfiniteWord.wordOccurrenceCount [false, false] u +
      InfiniteWord.wordOccurrenceCount [false, true] u +
      InfiniteWord.wordOccurrenceCount [true, false] u = u.length - 1 := by induction u with
  | nil => exact absurd rfl hu
  | cons a tail ih => cases tail with
    | nil => cases a <;> decide
    | cons b rest =>
      have hpair : InfiniteWord.wordOccurrenceCount [true, true] [a, b] +
          InfiniteWord.wordOccurrenceCount [false, false] [a, b] +
          InfiniteWord.wordOccurrenceCount [false, true] [a, b] +
          InfiniteWord.wordOccurrenceCount [true, false] [a, b] = 1 := by
        cases a <;> cases b <;> decide
      have hrec := ih (List.cons_ne_nil b rest)
      rw [wordOccurrenceCount_two_cons_cons true true,
        wordOccurrenceCount_two_cons_cons false false, wordOccurrenceCount_two_cons_cons false true,
        wordOccurrenceCount_two_cons_cons true false]; simp only [List.length_cons] at hrec ⊢; omega
private lemma wordOccurrenceCount_zero_one_aux (a : Bool) (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [false, true] (a :: w ++ [false]) + a.toNat =
      InfiniteWord.wordOccurrenceCount [true, false] (a :: w ++ [false]) := by
  induction w generalizing a with
  | nil => cases a <;> decide
  | cons b w ih =>
    have hstep : InfiniteWord.wordOccurrenceCount [false, true] [a, b] + a.toNat =
        InfiniteWord.wordOccurrenceCount [true, false] [a, b] + b.toNat := by
      cases a <;> cases b <;> decide
    have hih := ih b; simp only [List.cons_append] at hih ⊢
    rw [wordOccurrenceCount_two_cons_cons false true,
      wordOccurrenceCount_two_cons_cons true false]; omega
/-- In `[false] ++ w ++ [false]`, `[false, true]` and `[true, false]` occur equally often. -/
theorem wordOccurrenceCount_zero_one_eq_one_zero (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [false, true] ([false] ++ w ++ [false]) =
      InfiniteWord.wordOccurrenceCount [true, false] ([false] ++ w ++ [false]) := by
  simpa using wordOccurrenceCount_zero_one_aux false w
/-- Number $e_v(n)$ of occurrences of `v` in `(n)_2` (with `leadingZeros v` initial zeros if
`true ∈ v`). -/
def patternCount (v : List Bool) (n : ℕ) : ℕ := if true ∈ v then
    InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ binExpansion n)
  else InfiniteWord.wordOccurrenceCount v (binExpansion n)
theorem patternCount_def (v : List Bool) (n : ℕ) : patternCount v n = if true ∈ v then
    InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ binExpansion n)
  else InfiniteWord.wordOccurrenceCount v (binExpansion n) := by rfl
/-- Binary pattern sequence $g_v(n) = (e_v(n) \bmod 2)$ associated with a pattern `v`. -/
def patternWord (v : List Bool) (n : ℕ) : Bool := decide (patternCount v n % 2 = 1)
theorem patternWord_def (v) (n) : patternWord v n = decide (patternCount v n % 2 = 1) := by rfl
/-- Odd-index subsequence $s_n = r_{2n+1}$ of the Rudin–Shapiro sequence. -/
def rudinShapiroOdd (n : ℕ) : Bool := TauCeti.rudinShapiro (2 * n + 1)
theorem rudinShapiroOdd_def (n : ℕ) : rudinShapiroOdd n = TauCeti.rudinShapiro (2 * n + 1) := by rfl
@[simp, grind =] theorem patternCount_zero {v} (hv : v ≠ []) : patternCount v 0 = 0 := by
  rw [patternCount_def, binExpansion_zero, List.append_nil]; split_ifs with htrue
  · obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp htrue
    have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
    have hlen := congrArg List.length hv_eq
    simp only [List.length_append, List.length_replicate] at hlen
    exact wordOccurrenceCount_eq_zero_of_lt (by simp; omega)
  · exact wordOccurrenceCount_eq_zero_of_lt (by simpa using List.length_pos_of_ne_nil hv)
@[simp, grind =] theorem patternWord_zero {v} (hv : v ≠ []) : patternWord v 0 = false := by
  rw [patternWord_def, patternCount_zero hv]; rfl
private lemma wordOccurrenceCount_singleton {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    InfiniteWord.wordOccurrenceCount [a] w = w.count a := by induction w with
  | nil => simp
  | cons b w ih =>
    have hsplit := wordOccurrenceCount_append_buffer_aux (v := [a]) (z := []) le_rfl (by simp) [b] w
    rcases eq_or_ne b a with rfl | hba <;>
      simpa [Finset.range_one, Finset.filter_singleton, ih, Nat.add_comm, *] using hsplit
@[simp, grind =] theorem patternCount_singleton_true (n : ℕ) :
    patternCount [true] n = (Nat.digits 2 n).sum := by
  have hc : patternCount [true] n = (binExpansion n).count true := by
    simp [patternCount_def, wordOccurrenceCount_singleton]
  rw [hc, binExpansion_def, List.count_reverse]
  suffices ∀ ds : List ℕ, (∀ d ∈ ds, d < 2) → (ds.map (· == 1)).count true = ds.sum from
    this (Nat.digits 2 n) fun d hd ↦ Nat.digits_lt_base Nat.one_lt_two hd
  intro ds hlt; induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd2 : d < 2 := hlt d List.mem_cons_self
    rw [List.map_cons, List.count_cons, List.sum_cons,
      ← ih fun x hx ↦ hlt x (List.mem_cons_of_mem d hx)]
    interval_cases d <;> [simp; simp [add_comm]]
@[simp, grind =] theorem patternWord_singleton_true (n) :
    patternWord [true] n = TauCeti.thueMorse n := by
  rw [patternWord_def, patternCount_singleton_true, thueMorse_def]
/-- The numbers of `false` and `true` digits in `(n)_2` sum to `binLength n`. -/
theorem patternCount_singleton_false_add_singleton_true (n : ℕ) :
    patternCount [false] n + patternCount [true] n = binLength n := by
  have hf : patternCount [false] n = (binExpansion n).count false := by
    simp [patternCount_def, wordOccurrenceCount_singleton]
  have ht : patternCount [true] n = (binExpansion n).count true := by
    simp [patternCount_def, wordOccurrenceCount_singleton]
  rw [hf, ht, binLength_def]; induction binExpansion n with
  | nil => rfl
  | cons b w ih => cases b <;>
      [rw [List.count_cons_self, List.count_cons_of_ne Bool.false_ne_true, List.length_cons, ← ih];
       rw [List.count_cons_of_ne Bool.false_ne_true.symm, List.count_cons_self, List.length_cons,
         ← ih]] <;> ring
/-- Appending a trailing zero digit (`2 * n`) preserves `patternCount v` when `v` ends in `true`. -/
theorem patternCount_two_mul_of_getLast_true {v : List Bool} (hv : v.getLast? = some true)
    (n : ℕ) : patternCount v (2 * n) = patternCount v n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rfl
  · have htrue := List.mem_of_getLast? hv; have hv_pos : 0 < v.length := by cases v <;> simp at hv ⊢
    simp only [patternCount_def, htrue, ↓reduceIte,
      binExpansion_two_mul_of_pos (Nat.pos_of_ne_zero hn0), ← List.append_assoc]
    set w := List.replicate (leadingZeros v) false ++ binExpansion n
    refine le_antisymm ?_ ((Nat.le_add_right _ _).trans
      (InfiniteWord.wordOccurrenceCount_append_ge v w [false]))
    rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append,
      List.length_singleton] at hi ⊢
    have hfit : i + v.length ≤ w.length := by
      rcases Nat.lt_or_eq_of_le hi.2.1 with hlt | heq
      · omega
      · have h2 := hi.2.2; rw [List.drop_append_of_le_length (by omega),
          List.take_of_length_le (by simp; omega)] at h2
        have hl := congrArg List.getLast? h2; simp [hv] at hl
    have h2 := hi.2.2; rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)] at h2; exact ⟨by omega, hfit, h2⟩
@[simp, grind =] theorem patternCount_pair_true_two_mul (n) :
    patternCount [true, true] (2 * n) = patternCount [true, true] n :=
  patternCount_two_mul_of_getLast_true rfl n
private lemma patternCount_pair_true_two_mul_add_one (n : ℕ) :
    patternCount [true, true] (2 * n + 1) = patternCount [true, true] n + n % 2 := by
  rcases lt_or_ge n 2 with hlt | hge
  · interval_cases n <;> decide
  · simp only [patternCount_def, List.mem_cons, true_or, ↓reduceIte, leadingZeros_cons_true,
      List.replicate_zero, List.nil_append, binExpansion_two_mul_add_one]
    conv_lhs => rw [binExpansion_snoc_of_two_le hge]
    rw [wordOccurrenceCount_pair_true_append_singleton, ← binExpansion_snoc_of_two_le hge]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> rfl
@[simp, grind =] theorem patternWord_pair_true (n) :
    patternWord [true, true] n = TauCeti.rudinShapiro n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [List.cons_ne_nil]
    · have hdiv := Nat.div_add_mod n 2
      have hq_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) Nat.one_lt_two
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · rw [show n = 2 * (n / 2) by omega, patternWord_def, patternCount_pair_true_two_mul,
          ← patternWord_def, ih (n / 2) hq_lt, rudinShapiro_two_mul]
      · rw [show n = 2 * (n / 2) + 1 by omega, patternWord_def,
          patternCount_pair_true_two_mul_add_one, rudinShapiro_two_mul_add_one, ← ih (n / 2) hq_lt,
          patternWord_def]; rcases Nat.mod_two_eq_zero_or_one (n / 2) with hqm | hqm <;>
          rcases Nat.mod_two_eq_zero_or_one (patternCount [true, true] (n / 2)) with hc | hc <;>
          simp [hqm, Nat.add_mod, hc]
/-- Benchmark check $e_{001}(9) = 2$: prepending two zeros to $(9)_2 = 1001$ gives `001001`. -/
theorem patternCount_zero_zero_one_nine : patternCount [false, false, true] 9 = 2 := by decide
/-- Dyadic decomposition identity for Rudin–Shapiro on `2 ^ k * m + l` (`1 ≤ k`, `l < 2 ^ k`). -/
theorem rudinShapiro_two_pow_mul_add {k l : ℕ} (hk : 1 ≤ k) (hl : l < 2 ^ k) (m : ℕ) :
    TauCeti.rudinShapiro (2 ^ k * m + l) =
      if l < 2 ^ (k - 1) then bne (TauCeti.rudinShapiro m) (TauCeti.rudinShapiro l)
      else bne (rudinShapiroOdd m) (TauCeti.rudinShapiro l) := by
  induction k, hk using Nat.le_induction generalizing l with
  | base => interval_cases l <;> [simp; simp [rudinShapiroOdd_def]]
  | succ k hk ih =>
    have hdiv := Nat.div_add_mod l 2; have hq_lt : l / 2 < 2 ^ k := by rw [pow_succ] at hl; omega
    have hlt_iff : l / 2 < 2 ^ (k - 1) ↔ l < 2 ^ k := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      omega
    simp only [Nat.add_sub_cancel]; rcases Nat.mod_two_eq_zero_or_one l with hm | hm
    · have hl_eq : l = 2 * (l / 2) := by omega
      have hrl : TauCeti.rudinShapiro l = TauCeti.rudinShapiro (l / 2) := by
        conv_lhs => rw [hl_eq, rudinShapiro_two_mul]
      rw [show 2 ^ (k + 1) * m + l = 2 * (2 ^ k * m + l / 2) by rw [pow_succ', mul_assoc]; omega,
        rudinShapiro_two_mul, ih hq_lt]; simp [hlt_iff, hrl]
    · have hl_eq : l = 2 * (l / 2) + 1 := by omega
      have hpar : (2 ^ k * m + l / 2) % 2 = (l / 2) % 2 := by
        rw [← Nat.sub_add_cancel hk, pow_succ', mul_assoc, Nat.mul_add_mod_self_left]
      have hrl : TauCeti.rudinShapiro l = if (l / 2) % 2 = 1 then
          !TauCeti.rudinShapiro (l / 2) else TauCeti.rudinShapiro (l / 2) := by
        conv_lhs => rw [hl_eq, rudinShapiro_two_mul_add_one]
      rw [show 2 ^ (k + 1) * m + l = 2 * (2 ^ k * m + l / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega,
        rudinShapiro_two_mul_add_one, hpar, ih hq_lt]; simp only [hlt_iff, hrl]
      split_ifs <;> cases TauCeti.rudinShapiro m <;> cases rudinShapiroOdd m <;>
        cases TauCeti.rudinShapiro (l / 2) <;> rfl

/-! ### 3. Monochromatic Arithmetic Progression Lengths in `ℕ∞` -/

/-- Maximal length `A_f(n, d) : ℕ∞` of a monochromatic progression of difference `d` from `n`. -/
noncomputable def monoProgLenFrom {α : Type*} (f : ℕ → α) (n d : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ f (n + l * d) ≠ f n})
theorem monoProgLenFrom_def {α : Type*} (f : ℕ → α) (n d : ℕ) : monoProgLenFrom f n d =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ f (n + l * d) ≠ f n}) := by rfl
/-- Supremum `A_f(d) = ⨆ n, A_f(n, d) : ℕ∞` of monochromatic progression lengths of step `d`. -/
noncomputable def monoProgLen {α : Type*} (f : ℕ → α) (d : ℕ) : ℕ∞ :=
  sSup (Set.range fun n : ℕ ↦ monoProgLenFrom f n d)
theorem monoProgLen_def {α} (f : ℕ → α) (d) :
    monoProgLen f d = sSup (Set.range fun n : ℕ ↦ monoProgLenFrom f n d) := by rfl
/-- Maximal progression length $A_v(n, d) \in \mathbb{N}_\infty$ in `patternWord v`. -/
noncomputable def patternProgLenFrom (v : List Bool) (n d : ℕ) : ℕ∞ :=
  monoProgLenFrom (patternWord v) n d
theorem patternProgLenFrom_def (v n d) :
    patternProgLenFrom v n d = monoProgLenFrom (patternWord v) n d := by rfl
/-- Supremum progression length $A_v(d) \in \mathbb{N}_\infty$ in `patternWord v`. -/
noncomputable def patternProgLen (v : List Bool) (d : ℕ) : ℕ∞ := monoProgLen (patternWord v) d
theorem patternProgLen_def (v d) : patternProgLen v d = monoProgLen (patternWord v) d := by rfl
/-- Every monochromatic progression starting at `n` has length at least `1`. -/
theorem one_le_monoProgLenFrom {α : Type*} (f : ℕ → α) (n d : ℕ) : 1 ≤ monoProgLenFrom f n d := by
  rw [monoProgLenFrom_def, le_sInf_iff]; rintro _ ⟨l, ⟨hl, _⟩, rfl⟩; exact mod_cast hl
/-- The supremum progression length `monoProgLen f d` is always at least `1`. -/
theorem one_le_monoProgLen {α : Type*} (f : ℕ → α) (d : ℕ) : 1 ≤ monoProgLen f d :=
  (one_le_monoProgLenFrom f 0 d).trans (le_sSup (Set.mem_range_self 0))
theorem natCast_le_monoProgLenFrom_iff {α : Type*} {f : ℕ → α} {n d L : ℕ} :
    (L : ℕ∞) ≤ monoProgLenFrom f n d ↔ ∀ i < L, f (n + i * d) = f n := by
  rw [monoProgLenFrom_def, le_sInf_iff]; constructor
  · intro h i hi; rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · by_contra hne
      exact (not_le.mpr hi) (Nat.cast_le.mp (h _ ⟨i, ⟨Nat.pos_of_ne_zero hi0, hne⟩, rfl⟩))
  · rintro h _ ⟨l, ⟨_, hne⟩, rfl⟩; exact mod_cast le_of_not_gt fun hl ↦ hne (h l hl)
theorem monoProgLenFrom_lt_natCast_iff {α : Type*} {f : ℕ → α} {n d L : ℕ} :
    monoProgLenFrom f n d < (L : ℕ∞) ↔ ∃ l, 1 ≤ l ∧ l < L ∧ f (n + l * d) ≠ f n := by
  rw [monoProgLenFrom_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨l, ⟨hl, hne⟩, rfl⟩, hlt⟩ ↦ ⟨l, hl, Nat.cast_lt.mp hlt, hne⟩,
    fun ⟨l, hl, hlt, hne⟩ ↦ ⟨(l : ℕ∞), ⟨l, ⟨hl, hne⟩, rfl⟩, mod_cast hlt⟩⟩
theorem monoProgLenFrom_le_natCast_iff {α : Type*} {f : ℕ → α} {n d L : ℕ} :
    monoProgLenFrom f n d ≤ (L : ℕ∞) ↔ ∃ l, 1 ≤ l ∧ l ≤ L ∧ f (n + l * d) ≠ f n := by
  have hstep : monoProgLenFrom f n d ≤ (L : ℕ∞) ↔ monoProgLenFrom f n d < ((L + 1 : ℕ) : ℕ∞) := by
    cases monoProgLenFrom f n d with | top => simp | coe m => exact_mod_cast Nat.le_iff_lt_add_one
  rw [hstep, monoProgLenFrom_lt_natCast_iff]; exact ⟨fun ⟨l, hl, h, hn⟩ ↦
    ⟨l, hl, Nat.lt_succ_iff.mp h, hn⟩, fun ⟨l, hl, h, hn⟩ ↦ ⟨l, hl, Nat.lt_succ_iff.mpr h, hn⟩⟩
theorem monoProgLenFrom_eq_natCast_iff {α : Type*} {f : ℕ → α} {n d L : ℕ} (hL : 1 ≤ L) :
    monoProgLenFrom f n d = (L : ℕ∞) ↔ (∀ i < L, f (n + i * d) = f n) ∧ f (n + L * d) ≠ f n := by
  rw [le_antisymm_iff, monoProgLenFrom_le_natCast_iff, natCast_le_monoProgLenFrom_iff]
  refine ⟨fun ⟨⟨l, _, hle, hne⟩, hall⟩ ↦ ?_, fun ⟨hall, hne⟩ ↦ ⟨⟨L, hL, le_rfl, hne⟩, hall⟩⟩
  rcases lt_or_eq_of_le hle with hlt | rfl <;> [exact absurd (hall l hlt) hne; exact ⟨hall, hne⟩]
/-- Pointwise bound `monoProgLenFrom f n d ≤ monoProgLen f d`. -/
theorem monoProgLenFrom_le_monoProgLen {α} (f : ℕ → α) (n d) :
    monoProgLenFrom f n d ≤ monoProgLen f d := le_sSup (Set.mem_range_self n)
theorem monoProgLen_le_iff {α} {f : ℕ → α} {d : ℕ} {B : ℕ∞} :
    monoProgLen f d ≤ B ↔ ∀ n : ℕ, monoProgLenFrom f n d ≤ B := by
  rw [monoProgLen_def, sSup_le_iff]; simp
private lemma natCast_succ_le_enat_iff (M : ℕ) (x : ℕ∞) :
    ((M + 1 : ℕ) : ℕ∞) ≤ x ↔ (M : ℕ∞) < x := by
  cases x with | top => simp | coe m => exact_mod_cast Iff.rfl
theorem natCast_le_monoProgLen_iff {α : Type*} {f : ℕ → α} {d L : ℕ} :
    (L : ℕ∞) ≤ monoProgLen f d ↔ ∃ n : ℕ, (L : ℕ∞) ≤ monoProgLenFrom f n d := by cases L with
  | zero => simp
  | succ M => rw [natCast_succ_le_enat_iff, monoProgLen_def, lt_sSup_iff]; simp only
      [Set.mem_range, exists_exists_eq_and, ← natCast_succ_le_enat_iff]
theorem monoProgLen_eq_natCast_iff {α : Type*} {f : ℕ → α} {d L : ℕ} (hL : 1 ≤ L) :
    monoProgLen f d = (L : ℕ∞) ↔
      (∀ n : ℕ, monoProgLenFrom f n d ≤ (L : ℕ∞)) ∧ ∃ n : ℕ, (L : ℕ∞) ≤ monoProgLenFrom f n d := by
  have hsub : (L - 1) + 1 = L := Nat.sub_add_cancel hL
  rw [le_antisymm_iff, monoProgLen_le_iff, ← hsub, natCast_succ_le_enat_iff, monoProgLen_def,
    lt_sSup_iff]; simp only [Set.mem_range, exists_exists_eq_and, ← natCast_succ_le_enat_iff, hsub]
/-- Shifting the start of an arithmetic progression by `k` steps changes its length by `≤ k`. -/
theorem monoProgLenFrom_shift_le {α : Type*} (f : ℕ → α) (n d k : ℕ) :
    monoProgLenFrom f n d ≤ (k : ℕ∞) + monoProgLenFrom f (n + k * d) d := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hsame : f (n + k * d) = f n
    · cases hrem : monoProgLenFrom f (n + k * d) d with
      | top => simp
      | coe m =>
        have h1 := one_le_monoProgLenFrom f (n + k * d) d; rw [hrem] at h1
        have hne := ((monoProgLenFrom_eq_natCast_iff (Nat.cast_le.mp h1)).mp hrem).2
        rw [hsame, show n + k * d + m * d = n + (k + m) * d by ring] at hne
        rw [← Nat.cast_add]; exact monoProgLenFrom_le_natCast_iff.mpr ⟨k + m, by omega, le_rfl, hne⟩
    · exact (monoProgLenFrom_le_natCast_iff.mpr ⟨k, Nat.pos_of_ne_zero hk0, le_rfl, hsame⟩).trans
        le_self_add
@[simp] theorem monoProgLenFrom_not (f : ℕ → Bool) (n d : ℕ) :
    monoProgLenFrom (fun m ↦ !f m) n d = monoProgLenFrom f n d := by simp [monoProgLenFrom_def]
@[simp] theorem monoProgLenFrom_bne_const (f : ℕ → Bool) (c : Bool) (n d : ℕ) :
    monoProgLenFrom (fun m ↦ bne (f m) c) n d = monoProgLenFrom f n d := by
  cases c <;> simp [monoProgLenFrom_def]
@[simp, grind =] theorem patternProgLenFrom_singleton_true (n d) :
    patternProgLenFrom [true] n d = monoProgLenFrom TauCeti.thueMorse n d := by
  simp [patternProgLenFrom_def, funext patternWord_singleton_true]
@[simp, grind =] theorem patternProgLen_singleton_true (d) :
    patternProgLen [true] d = monoProgLen TauCeti.thueMorse d := by
  simp [patternProgLen_def, monoProgLen_def, ← patternProgLenFrom_def]
@[simp, grind =] theorem patternProgLenFrom_pair_true (n d) :
    patternProgLenFrom [true, true] n d = monoProgLenFrom TauCeti.rudinShapiro n d := by
  simp [patternProgLenFrom_def, funext patternWord_pair_true]
@[simp, grind =] theorem patternProgLen_pair_true (d) :
    patternProgLen [true, true] d = monoProgLen TauCeti.rudinShapiro d := by
  simp [patternProgLen_def, monoProgLen_def, ← patternProgLenFrom_def]
/-- Doubling the common difference preserves `monoProgLenFrom TauCeti.rudinShapiro 0`. -/
theorem monoProgLenFrom_rudinShapiro_zero_two_mul (d : ℕ) :
    monoProgLenFrom TauCeti.rudinShapiro 0 (2 * d) = monoProgLenFrom TauCeti.rudinShapiro 0 d := by
  rw [monoProgLenFrom_def, monoProgLenFrom_def]; congr 2; ext l; simp [mul_left_comm l 2 d]
/-- Doubling the common difference preserves `monoProgLenFrom TauCeti.thueMorse 0`. -/
theorem monoProgLenFrom_thueMorse_zero_two_mul (d : ℕ) :
    monoProgLenFrom TauCeti.thueMorse 0 (2 * d) = monoProgLenFrom TauCeti.thueMorse 0 d := by
  rw [monoProgLenFrom_def, monoProgLenFrom_def]; congr 2; ext l; simp [mul_left_comm l 2 d]

/-! ### 4. Admissible Pairs, Limit-Point Constants, Upper Limits, and Pattern Blocks -/

/-- Admissibility of `(i, j)` for binary prefix-suffix blocks `(p, s)`. -/
def IsAdmissiblePair (p s : List Bool) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i < s.length ∧ Odd j ∧ ∀ d ∈ binPrefixSuffixSet p s,
    2 * (2 ^ (binLength d - i) * j + 1) < d ∧
      (patternCount [true, true] d + patternCount [true, true] (j * d) +
        patternCount [true, true] ((2 ^ (binLength d - i) * j + 1) * d)) % 2 = 1
theorem isAdmissiblePair_def (p s : List Bool) (i j : ℕ) :
    IsAdmissiblePair p s i j = (1 ≤ i ∧ i < s.length ∧ Odd j ∧ ∀ d ∈ binPrefixSuffixSet p s,
      2 * (2 ^ (binLength d - i) * j + 1) < d ∧
        (patternCount [true, true] d + patternCount [true, true] (j * d) +
          patternCount [true, true] ((2 ^ (binLength d - i) * j + 1) * d)) % 2 = 1) := by rfl
@[simp, grind =] theorem isAdmissiblePair_iff {p s : List Bool} {i j : ℕ} :
    IsAdmissiblePair p s i j ↔ 1 ≤ i ∧ i < s.length ∧ Odd j ∧ ∀ d ∈ binPrefixSuffixSet p s,
      2 * (2 ^ (binLength d - i) * j + 1) < d ∧
        (patternCount [true, true] d + patternCount [true, true] (j * d) +
          patternCount [true, true] ((2 ^ (binLength d - i) * j + 1) * d)) % 2 = 1 := by rfl
/-- Membership in $V = \{v \in \{0, 1\}^* : |v| \ge 2 \text{ and } v \ne 0^i\}$. -/
def IsNonZeroPattern (v : List Bool) : Prop := 2 ≤ v.length ∧ true ∈ v
theorem isNonZeroPattern_def (v) : IsNonZeroPattern v = (2 ≤ v.length ∧ true ∈ v) := by rfl
@[simp, grind =] theorem isNonZeroPattern_iff {v} : IsNonZeroPattern v ↔ 2 ≤ v.length ∧ true ∈ v :=
  by rfl
/-- Congruence $|0^i x|_v + |y x|_v + |y 0^j|_v \equiv 1 \pmod 2$ for $|x| = |y| = |v| - 1$. -/
def IsLimitCongSolution (v x y : List Bool) : Prop := x.length = v.length - 1 ∧
  y.length = v.length - 1 ∧ (InfiniteWord.wordOccurrenceCount v
    (List.replicate (leadingZeros v) false ++ x) + InfiniteWord.wordOccurrenceCount v (y ++ x) +
    InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (trailingZeros v) false)) % 2 = 1
theorem isLimitCongSolution_def (v x y) : IsLimitCongSolution v x y = (x.length = v.length - 1 ∧
    y.length = v.length - 1 ∧ (InfiniteWord.wordOccurrenceCount v
      (List.replicate (leadingZeros v) false ++ x) + InfiniteWord.wordOccurrenceCount v (y ++ x) +
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (trailingZeros v) false)) % 2 = 1) :=
  by rfl
@[simp, grind =] theorem isLimitCongSolution_iff {v x y} : IsLimitCongSolution v x y ↔
    x.length = v.length - 1 ∧ y.length = v.length - 1 ∧ (InfiniteWord.wordOccurrenceCount v
      (List.replicate (leadingZeros v) false ++ x) + InfiniteWord.wordOccurrenceCount v (y ++ x) +
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (trailingZeros v) false)) % 2 = 1 :=
  by rfl
/-- Decidability of `IsLimitCongSolution`. -/
instance instDecidableIsLimitCongSolution (v x y : List Bool) :
    Decidable (IsLimitCongSolution v x y) := decidable_of_iff _ isLimitCongSolution_iff.symm
/-- Computable minimal solution `(x_min, y_min)` to `IsLimitCongSolution v`. -/
def minLimitCongPair (v : List Bool) : List Bool × List Bool :=
  (((List.range (2 ^ (v.length - 1))).flatMap fun xv ↦ (List.range (2 ^ (v.length - 1))).map
    fun yv ↦ (paddedBinWord (v.length - 1) xv, paddedBinWord (v.length - 1) yv)).find?
    fun p ↦ decide (IsLimitCongSolution v p.1 p.2)).getD ([], [])
theorem minLimitCongPair_def (v) : minLimitCongPair v =
    (((List.range (2 ^ (v.length - 1))).flatMap fun xv ↦ (List.range (2 ^ (v.length - 1))).map
      fun yv ↦ (paddedBinWord (v.length - 1) xv, paddedBinWord (v.length - 1) yv)).find?
      fun p ↦ decide (IsLimitCongSolution v p.1 p.2)).getD ([], []) := by rfl
private lemma flatMap_range_map_range {β : Type*} (M N : ℕ) (f : ℕ → ℕ → β) :
    ((List.range M).flatMap fun a ↦ (List.range N).map fun b ↦ f a b) =
      (List.range (M * N)).map fun m ↦ f (m / N) (m % N) := by induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
      List.range_add, List.map_append, List.map_map]; congr 1; refine List.map_congr_left fun b hb ↦
      ?_
    have hlt : b < N := List.mem_range.mp hb; have hN : 0 < N := (Nat.zero_le b).trans_lt hlt
    simp [Function.comp_apply, mul_comm M N, Nat.mul_add_div hN, Nat.div_eq_of_lt hlt,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
private lemma exists_find?_range_of_exists {K : ℕ} {P : ℕ → Bool} (h : ∃ m < K, P m = true) :
    ∃ m₀ < K, (List.range K).find? P = some m₀ ∧ P m₀ = true ∧ ∀ m < m₀, P m = false := by
  rcases hfind : (List.range K).find? P with _ | m₀
  · obtain ⟨m, hm, hPm⟩ := h
    exact absurd hPm (by simp [List.find?_eq_none.mp hfind m (List.mem_range.mpr hm)])
  · obtain ⟨hPm₀, as, bs, hseq, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
    have hlen := congrArg List.length hseq
    simp only [List.length_range, List.length_append, List.length_cons] at hlen
    have hm₀_eq : as.length = m₀ := by
      have h1 := congrArg (·[as.length]?) hseq; rw [List.getElem?_range (by omega),
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    refine ⟨m₀, by omega, rfl, hPm₀, fun m hm ↦ ?_⟩; have h1 := congrArg (·[m]?) hseq
    rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)] at h1
    simpa using hbefore m (Option.some.inj h1 ▸ List.getElem_mem (by omega))
/-- Whenever `IsLimitCongSolution v` is satisfiable, `minLimitCongPair v` is a solution and is
lexicographically minimal with respect to `List.WordLexLe` on `.1` then `.2`. -/
theorem minLimitCongPair_spec {v : List Bool} (h : ∃ x y : List Bool, IsLimitCongSolution v x y) :
    IsLimitCongSolution v (minLimitCongPair v).1 (minLimitCongPair v).2 ∧
      ∀ x y : List Bool, IsLimitCongSolution v x y → List.WordLexLe (minLimitCongPair v).1 x ∧
        ((minLimitCongPair v).1 = x → List.WordLexLe (minLimitCongPair v).2 y) := by
  set k := v.length - 1; set N := 2 ^ k; have hN_def : N = 2 ^ k := rfl
  have hN_pos : 0 < N := by positivity
  let pairOf : ℕ → List Bool × List Bool := fun m ↦
    (paddedBinWord k (m / N), paddedBinWord k (m % N))
  let P : ℕ → Bool := fun m ↦ decide (IsLimitCongSolution v (pairOf m).1 (pairOf m).2)
  have hencode : ∀ {x y : List Bool}, IsLimitCongSolution v x y →
      N * binWordVal x + binWordVal y < N * N ∧ P (N * binWordVal x + binWordVal y) = true := by
    intro x y hxy; have hxl : x.length = k := hxy.1; have hyl : y.length = k := hxy.2.1
    have hxv : binWordVal x < N := by rw [hN_def, ← hxl]; exact binWordVal_lt_two_pow x
    have hyv : binWordVal y < N := by rw [hN_def, ← hyl]; exact binWordVal_lt_two_pow y
    refine ⟨by calc N * binWordVal x + binWordVal y < N * (binWordVal x + 1) := by ring_nf; omega
      _ ≤ N * N := Nat.mul_le_mul_left N hxv, ?_⟩
    simp only [P, pairOf, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hyv, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hyv, ← hxl, paddedBinWord_binWordVal]
    rw [hxl, ← hyl, paddedBinWord_binWordVal]; exact decide_eq_true hxy
  obtain ⟨x₀, y₀, hx₀y₀⟩ := h; obtain ⟨m₀, hm₀_lt, hfind, hPm₀, hmin⟩ :=
    exists_find?_range_of_exists ⟨_, (hencode hx₀y₀).1, (hencode hx₀y₀).2⟩
  have hpair_eq : minLimitCongPair v = pairOf m₀ := by
    rw [minLimitCongPair_def, flatMap_range_map_range, List.find?_map]
    change ((List.range (N * N)).find? P |>.map pairOf).getD ([], []) = pairOf m₀; simp [hfind]
  rw [hpair_eq]; refine ⟨of_decide_eq_true hPm₀, fun x y hxy ↦ ?_⟩
  have hm_ge : m₀ ≤ N * binWordVal x + binWordVal y := by
    by_contra! hlt; have hf := hmin _ hlt; rw [(hencode hxy).2] at hf; simp at hf
  have hq₀_lt : m₀ / N < 2 ^ k := (Nat.div_lt_iff_lt_mul hN_pos).mpr hm₀_lt
  have hr₀_lt : m₀ % N < 2 ^ k := Nat.mod_lt m₀ hN_pos
  have hm₀_eq := Nat.div_add_mod m₀ N; have hxl : x.length = k := hxy.1
  have hyl : y.length = k := hxy.2.1
  have hyv : binWordVal y < N := by rw [hN_def, ← hyl]; exact binWordVal_lt_two_pow y
  have hval_fst : binWordVal (pairOf m₀).1 = m₀ / N := by
    simp only [pairOf, binWordVal_paddedBinWord]; exact Nat.mod_eq_of_lt hq₀_lt
  have hval_snd : binWordVal (pairOf m₀).2 = m₀ % N := by
    simp only [pairOf, binWordVal_paddedBinWord]; exact Nat.mod_eq_of_lt hr₀_lt
  have hle_fst : m₀ / N ≤ binWordVal x := by
    by_contra! hgt; have hgt' : binWordVal x + 1 ≤ m₀ / N := hgt
    have := Nat.mul_le_mul_left N hgt'; rw [Nat.mul_add, mul_one] at this; omega
  refine ⟨(wordLexLe_iff_binWordVal_le (by simp [pairOf, hxl])).mpr (hval_fst.trans_le hle_fst),
    fun heq_x ↦ ?_⟩
  have hqx_eq : N * (m₀ / N) = N * binWordVal x := by rw [← hval_fst, heq_x]
  exact (wordLexLe_iff_binWordVal_le (by simp [pairOf, hyl])).mpr (hval_snd.trans_le (by omega))
/-- Uniqueness characterization of `minLimitCongPair v = (x, y)` whenever a solution exists. -/
theorem minLimitCongPair_eq_iff {v x y : List Bool}
    (h : ∃ x₀ y₀ : List Bool, IsLimitCongSolution v x₀ y₀) :
    minLimitCongPair v = (x, y) ↔ IsLimitCongSolution v x y ∧ ∀ x' y' : List Bool,
      IsLimitCongSolution v x' y' → List.WordLexLe x x' ∧ (x = x' → List.WordLexLe y y') := by
  obtain ⟨hsol₀, hmin₀⟩ := minLimitCongPair_spec h
  refine ⟨fun heq ↦ by rw [heq] at hsol₀ hmin₀; exact ⟨hsol₀, hmin₀⟩, fun ⟨hsol, hmin⟩ ↦ ?_⟩
  have h1 := hmin₀ x y hsol; have h2 := hmin (minLimitCongPair v).1 (minLimitCongPair v).2 hsol₀
  have hx_eq : (minLimitCongPair v).1 = x := List.wordLexLe_antisymm h1.1 h2.1
  exact Prod.ext hx_eq (List.wordLexLe_antisymm (h1.2 hx_eq) (h2.2 hx_eq.symm))
/-- Leading limit-point constant $C_v \in \mathbb{Q}$ associated with a binary pattern `v`. -/
def patternConstC (v : List Bool) : ℚ := if v = [true] then 1 else if true ∈ v then
    (binWordVal (minLimitCongPair v).1 : ℚ) / 2 ^ (trailingZeros v + v.length - 1) else 0
theorem patternConstC_def (v) : patternConstC v = if v = [true] then 1 else if true ∈ v then
    (binWordVal (minLimitCongPair v).1 : ℚ) / 2 ^ (trailingZeros v + v.length - 1) else 0 := by rfl
@[simp, grind =] theorem patternConstC_singleton_true : patternConstC [true] = 1 := by rfl
@[simp, grind =] theorem patternConstC_of_not_mem_true {v} (hv : true ∉ v) : patternConstC v = 0 :=
  by simp [patternConstC, show v ≠ [true] from fun h ↦ hv (h ▸ List.mem_singleton_self true), hv]
/-- Explicit formula for $C_v$ on every pattern $v \in V$ (`IsNonZeroPattern v`). -/
theorem patternConstC_of_isNonZeroPattern {v} (hv : IsNonZeroPattern v) :
    patternConstC v =
      (binWordVal (minLimitCongPair v).1 : ℚ) / 2 ^ (trailingZeros v + v.length - 1) := by
  rcases hv with ⟨hlen, htrue⟩
  simp [patternConstC, show v ≠ [true] by rintro rfl; simp at hlen, htrue]
/-- Constant offset $B_v = [y_{\min}]_2 - 2^{\mathrm{trailingZeros}(v)} C_v \in \mathbb{Q}$. -/
def patternConstB (v : List Bool) : ℚ :=
  (binWordVal (minLimitCongPair v).2 : ℚ) - 2 ^ trailingZeros v * patternConstC v
theorem patternConstB_def (v) : patternConstB v =
    (binWordVal (minLimitCongPair v).2 : ℚ) - 2 ^ trailingZeros v * patternConstC v := by rfl
/-- Asymptotic upper limit $L_{0,v} = \limsup_{d \to \infty} A_v(0, d) / d$ in `ℝ≥0∞`. -/
noncomputable def limsupProgRatioFromZero (v : List Bool) : ℝ≥0∞ :=
  Filter.limsup (fun d : ℕ ↦ ENat.toENNReal (patternProgLenFrom v 0 d) / (d : ℝ≥0∞)) Filter.atTop
theorem limsupProgRatioFromZero_def (v) : limsupProgRatioFromZero v = Filter.limsup
    (fun d : ℕ ↦ ENat.toENNReal (patternProgLenFrom v 0 d) / (d : ℝ≥0∞)) Filter.atTop := by rfl
/-- Asymptotic upper limit $L_v = \limsup_{d \to \infty} A_v(d) / d$ in `ℝ≥0∞`. -/
noncomputable def limsupProgRatio (v : List Bool) : ℝ≥0∞ :=
  Filter.limsup (fun d : ℕ ↦ ENat.toENNReal (patternProgLen v d) / (d : ℝ≥0∞)) Filter.atTop
theorem limsupProgRatio_def (v) : limsupProgRatio v = Filter.limsup
    (fun d : ℕ ↦ ENat.toENNReal (patternProgLen v d) / (d : ℝ≥0∞)) Filter.atTop := by rfl
/-- The $n$-th $2^{|v| - 1}$-aligned block $G_v(n)$ of `patternWord v`. -/
def patternBlock (v : List Bool) (n : ℕ) : List Bool :=
  List.ofFn fun j : Fin (2 ^ (v.length - 1)) ↦ patternWord v (2 ^ (v.length - 1) * n + j.1)
theorem patternBlock_def (v n) : patternBlock v n = List.ofFn fun j : Fin (2 ^ (v.length - 1)) ↦
    patternWord v (2 ^ (v.length - 1) * n + j.1) := by rfl
@[simp, grind =] theorem length_patternBlock (v n) :
    (patternBlock v n).length = 2 ^ (v.length - 1) := by simp [patternBlock]
@[simp, grind =] theorem getElem_patternBlock (v : List Bool) (n j : ℕ)
    (hj : j < (patternBlock v n).length) :
    (patternBlock v n)[j] = patternWord v (2 ^ (v.length - 1) * n + j) := by simp [patternBlock]
/-- Block alphabet $\Sigma_v = \{G_v(n) : n \in \mathbb{N}\}$ of `patternWord v`. -/
def patternBlockAlphabet (v : List Bool) : Set (List Bool) := Set.range (patternBlock v)
theorem patternBlockAlphabet_def (v) : patternBlockAlphabet v = Set.range (patternBlock v) := by rfl
@[simp, grind =] theorem mem_patternBlockAlphabet_iff {v w} :
    w ∈ patternBlockAlphabet v ↔ ∃ n : ℕ, patternBlock v n = w := by rfl
end Papers.arxiv_2204_05287

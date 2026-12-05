module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Gabriel F.
   Lipnik, "A Note on the Relation between Recognisable Series and Regular Sequences, and their
   Minimal Linear Representations", arXiv:2201.13446, https://arxiv.org/abs/2201.13446, DOI:
   https://doi.org/10.1016/j.jsc.2023.102295. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Positional Radix Words, Standard Expansions, and Trailing Zeros

For a radix `q : ℕ`, words over the digit alphabet `Fin q` represent non-negative integers in
base `q` read least significant digit first: a word `b = a₀ … a_ℓ` evaluates to
`∑ j, aⱼ qʲ` (`Papers.arxiv_2201_13446.wordValue`). Appending `0` at the most significant end
leaves `wordValue` unchanged, whereas general recognisable series over `Fin q` may distinguish `b`
from `b ++ [0]`.

For `q ≥ 2`, every natural number `n` has a unique standard `q`-ary expansion
(`Papers.arxiv_2201_13446.qaryExpansion`, `Papers.arxiv_2201_13446.IsStandardExpansion`),
characterised by having base-`q` value `n` and not having `[0]` as a suffix (in particular, the
standard expansion of `0` is the empty word `[]`). Moreover, for `q ≠ 0`, every word
`b : List (Fin q)` decomposes uniquely as `c ++ List.replicate ℓ 0` where `[0]` is not a suffix
of `c` (`Papers.arxiv_2201_13446.stripTrailingZeros`, `Papers.arxiv_2201_13446.trailingZeroCount`,
`Papers.arxiv_2201_13446.existsUnique_append_replicate_zero`).

## Main declarations

- `Papers.arxiv_2201_13446.wordValue`: positional base-`q` value of `b : List (Fin q)`, read least
  significant digit first, with `wordValue_eq_sum_fin`, `wordValue_append`, and trailing-zero
  invariance (`wordValue_append_zero`, `wordValue_append_replicate_zero`).
- `Papers.arxiv_2201_13446.qaryExpansion`: canonical `q`-ary digit word of `n : ℕ` for `q ≥ 2`,
  bridged to `Nat.digits` via `map_val_qaryExpansion` and `qaryExpansion_eq_map_ofNat`, and
  satisfying the Euclidean step identity `qaryExpansion_mul_add`.
- `Papers.arxiv_2201_13446.IsStandardExpansion`: predicate that `b : List (Fin q)` has base-`q`
  value `n` and does not end with `0`, characterised via `not_zero_suffix_iff_getLast_ne_zero` and
  `isStandardExpansion_iff_eq_qaryExpansion`.
- `Papers.arxiv_2201_13446.stripTrailingZeros`, `Papers.arxiv_2201_13446.trailingZeroCount`,
  `Papers.arxiv_2201_13446.existsUnique_append_replicate_zero`: unique maximal trailing-zero
  factorisation `b = c ++ 0^ℓ` with `¬ [0] <:+ c`.

## Source correspondence

Corresponds to `minimization-notes-content.tex` (`arXiv:2201.13446v5`):
- Section 1.2, `\label{section:recognisable-series-regular-sequences}` (digit alphabet
  `\calA_q = {0, …, q - 1}` and standard `q`-ary expansion `\digits_q(n)`):
  `Papers.arxiv_2201_13446.qaryExpansion`, `Papers.arxiv_2201_13446.IsStandardExpansion`,
  `Papers.arxiv_2201_13446.isStandardExpansion_qaryExpansion`,
  `Papers.arxiv_2201_13446.isStandardExpansion_iff_eq_qaryExpansion`.
- Section 1.3, `\label{ex:minimzation-gone-wrong}` (characterisation of words without trailing
  zeros): `Papers.arxiv_2201_13446.not_zero_suffix_iff_getLast_ne_zero`,
  `Papers.arxiv_2201_13446.trailingZeroCount_eq_zero_iff`.
- Section 3, before `\label{lemma:associated-recognisable-series-well-defined}` (positional value
  `\val(b) = ∑_{j=0}^{ℓ-1} a_j q^j`, with `\val(ε) = 0`):
  `Papers.arxiv_2201_13446.wordValue`, `Papers.arxiv_2201_13446.wordValue_nil`,
  `Papers.arxiv_2201_13446.wordValue_eq_sum_fin`.
- Section 3, Lemma 3.3 (`\label{lemma:associated-recognisable-series-well-defined}`, maximal
  trailing-zero decomposition `b = c 0^ℓ` and `\val(b) = \val(c)`):
  `Papers.arxiv_2201_13446.stripTrailingZeros`, `Papers.arxiv_2201_13446.trailingZeroCount`,
  `Papers.arxiv_2201_13446.stripTrailingZeros_append_replicate`,
  `Papers.arxiv_2201_13446.not_zero_suffix_stripTrailingZeros`,
  `Papers.arxiv_2201_13446.wordValue_stripTrailingZeros`,
  `Papers.arxiv_2201_13446.existsUnique_append_replicate_zero`.
- Section 3, Theorem 3.6 (`\label{theorem}`, Euclidean step `q n + r` on standard `q`-ary
  expansions): `Papers.arxiv_2201_13446.qaryExpansion_mul_add`.
-/

public section

namespace Papers.arxiv_2201_13446

/-! ### Positional `q`-ary word value -/

/-- Positional base-`q` value of a digit word `b : List (Fin q)`, read least significant digit
first (`∑ j, b[j] * q ^ j`, with the empty word evaluating to `0`). -/
def wordValue {q : ℕ} (b : List (Fin q)) : ℕ :=
  Nat.ofDigits q (b.map Fin.val)

/-- Definitional unfolding of `wordValue` in terms of `Nat.ofDigits`. -/
theorem wordValue_def {q : ℕ} (b : List (Fin q)) :
    wordValue b = Nat.ofDigits q (b.map Fin.val) := by
  rfl

/-- The empty word has positional base-`q` value `0`. -/
@[simp, grind =]
theorem wordValue_nil {q : ℕ} : wordValue ([] : List (Fin q)) = 0 := by
  rfl

/-- Prepending a least significant digit `a` evaluates to `a + q * wordValue b`. -/
@[simp, grind =]
theorem wordValue_cons {q : ℕ} (a : Fin q) (b : List (Fin q)) :
    wordValue (a :: b) = a.val + q * wordValue b := by
  rfl

/-- A single-digit word `[a]` has positional value `a`. -/
@[simp high, grind =]
theorem wordValue_singleton {q : ℕ} (a : Fin q) : wordValue [a] = a.val := by
  simp

/-- Positional value of a concatenated word `b ++ c` in base `q`. -/
theorem wordValue_append {q : ℕ} (b c : List (Fin q)) :
    wordValue (b ++ c) = wordValue b + q ^ b.length * wordValue c := by
  rw [wordValue_def, List.map_append, Nat.ofDigits_append, List.length_map]
  rfl

/-- Appending a single most significant digit `a` adds `q ^ b.length * a` to `wordValue b`. -/
theorem wordValue_append_singleton {q : ℕ} (b : List (Fin q)) (a : Fin q) :
    wordValue (b ++ [a]) = wordValue b + q ^ b.length * a.val := by
  rw [wordValue_append, wordValue_singleton]

/-- Explicit positional sum formula `wordValue b = ∑ j : Fin b.length, b[j] * q ^ j`. -/
theorem wordValue_eq_sum_fin {q : ℕ} (b : List (Fin q)) :
    wordValue b = ∑ j : Fin b.length, (b[j] : ℕ) * q ^ (j : ℕ) := by
  induction b with
  | nil => simp
  | cons a b ih =>
    rw [wordValue_cons, ih]
    change a.val + q * ∑ j : Fin b.length, (b[j] : ℕ) * q ^ (j : ℕ) =
      ∑ j : Fin (b.length + 1), ((a :: b)[j] : ℕ) * q ^ (j : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- The positional base-`q` value of a word `b` is strictly less than `q ^ b.length`. -/
theorem wordValue_lt_pow_length {q : ℕ} (b : List (Fin q)) :
    wordValue b < q ^ b.length := by
  induction b with
  | nil => simp
  | cons a b ih =>
    rw [wordValue_cons, List.length_cons, pow_succ']
    calc
      a.val + q * wordValue b < q + q * wordValue b := Nat.add_lt_add_right a.isLt _
      _ = q * (wordValue b + 1) := by ring
      _ ≤ q * q ^ b.length := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ih)

/-- A word consisting of `ℓ` zero digits has positional value `0`. -/
@[simp, grind =]
theorem wordValue_replicate_zero {q : ℕ} [NeZero q] (ℓ : ℕ) :
    wordValue (List.replicate ℓ (0 : Fin q)) = 0 := by
  simp [wordValue_def]

/-- Appending `ℓ` trailing zero digits in the most significant positions preserves `wordValue`. -/
@[simp, grind =]
theorem wordValue_append_replicate_zero {q : ℕ} [NeZero q] (b : List (Fin q)) (ℓ : ℕ) :
    wordValue (b ++ List.replicate ℓ (0 : Fin q)) = wordValue b := by
  rw [wordValue_append, wordValue_replicate_zero, mul_zero, add_zero]

/-- Appending a single trailing zero digit preserves `wordValue`. -/
@[simp, grind =]
theorem wordValue_append_zero {q : ℕ} [NeZero q] (b : List (Fin q)) :
    wordValue (b ++ [(0 : Fin q)]) = wordValue b := by
  simpa using wordValue_append_replicate_zero b 1

/-! ### Standard `q`-ary expansion -/

/-- Canonical base-`q` expansion of `n : ℕ` as a word in `List (Fin q)`, read least significant
digit first (empty when `n = 0` or when `q < 2`). -/
def qaryExpansion (q : ℕ) (n : ℕ) : List (Fin q) :=
  if hq : 2 ≤ q then
    (Nat.digits q n).attach.map (fun d ↦ ⟨d.1, Nat.digits_lt_base hq d.2⟩)
  else
    []

/-- Definitional unfolding of `qaryExpansion`. -/
theorem qaryExpansion_def (q : ℕ) (n : ℕ) :
    qaryExpansion q n =
      if hq : 2 ≤ q then
        (Nat.digits q n).attach.map (fun d ↦ ⟨d.1, Nat.digits_lt_base hq d.2⟩)
      else
        [] := by
  rfl

/-- The canonical base-`q` expansion of `0` is the empty word `[]`. -/
@[simp, grind =]
theorem qaryExpansion_zero (q : ℕ) : qaryExpansion q 0 = [] := by
  simp [qaryExpansion_def]

/-- For `2 ≤ q`, mapping `Fin.val` over `qaryExpansion q n` recovers `Nat.digits q n`. -/
theorem map_val_qaryExpansion {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (qaryExpansion q n).map Fin.val = Nat.digits q n := by
  simp only [qaryExpansion_def, hq, ↓reduceDIte, List.map_map]
  exact List.attach_map_subtype_val (Nat.digits q n)

/-- For `2 ≤ q`, `qaryExpansion q n` agrees with `(Nat.digits q n).map (Fin.ofNat q)`. -/
theorem qaryExpansion_eq_map_ofNat {q : ℕ} [NeZero q] (hq : 2 ≤ q) (n : ℕ) :
    qaryExpansion q n = (Nat.digits q n).map (Fin.ofNat q) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [map_val_qaryExpansion hq, List.map_map]
  conv_lhs => rw [← List.map_id (Nat.digits q n)]
  refine (List.map_congr_left fun d hd ↦ ?_).symm
  simp only [Function.comp_apply, Fin.val_ofNat, id_eq]
  exact Nat.mod_eq_of_lt (Nat.digits_lt_base hq hd)

/-- For `2 ≤ q`, `qaryExpansion q n` evaluates to `n` under `wordValue`. -/
theorem wordValue_qaryExpansion {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    wordValue (qaryExpansion q n) = n := by
  rw [wordValue_def, map_val_qaryExpansion hq, Nat.ofDigits_digits]

/-- For `2 ≤ q`, `qaryExpansion q` is injective. -/
theorem qaryExpansion_injective {q : ℕ} (hq : 2 ≤ q) :
    Function.Injective (qaryExpansion q) :=
  Function.LeftInverse.injective (wordValue_qaryExpansion hq)

/-- For `2 ≤ q`, `qaryExpansion q n` is empty if and only if `n = 0`. -/
theorem qaryExpansion_eq_nil_iff {q : ℕ} (hq : 2 ≤ q) {n : ℕ} :
    qaryExpansion q n = [] ↔ n = 0 := by
  rw [← Nat.digits_eq_nil_iff_eq_zero (b := q), ← map_val_qaryExpansion hq, List.map_eq_nil_iff]

/-- For `2 ≤ q`, a digit `r : Fin q`, and `n : ℕ` not both zero, the canonical base-`q` expansion
of `q * n + r` prepends `r` to `qaryExpansion q n`. -/
theorem qaryExpansion_mul_add {q : ℕ} (hq : 2 ≤ q) (r : Fin q) (n : ℕ)
    (h : r.val ≠ 0 ∨ n ≠ 0) :
    qaryExpansion q (q * n + r.val) = r :: qaryExpansion q n := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [map_val_qaryExpansion hq, add_comm (q * n) r.val,
    Nat.digits_add q hq r.val n r.isLt h, List.map_cons, map_val_qaryExpansion hq]

/-- Predicate that `b : List (Fin q)` is a standard base-`q` expansion of `n : ℕ`, meaning that
`wordValue b = n` and `[0]` is not a suffix of `b`. -/
def IsStandardExpansion {q : ℕ} [NeZero q] (b : List (Fin q)) (n : ℕ) : Prop :=
  wordValue b = n ∧ ¬ [(0 : Fin q)] <:+ b

/-- Definitional unfolding of `IsStandardExpansion`. -/
theorem isStandardExpansion_def {q : ℕ} [NeZero q] (b : List (Fin q)) (n : ℕ) :
    IsStandardExpansion b n = (wordValue b = n ∧ ¬ [(0 : Fin q)] <:+ b) := by
  rfl

/-- Logical characterisation of `IsStandardExpansion`. -/
@[simp, grind =]
theorem isStandardExpansion_iff {q : ℕ} [NeZero q] {b : List (Fin q)} {n : ℕ} :
    IsStandardExpansion b n ↔ wordValue b = n ∧ ¬ [(0 : Fin q)] <:+ b := by
  rfl

/-- `[0]` is not a suffix of `b : List (Fin q)` if and only if whenever `b` is non-empty, its
last digit is non-zero. -/
theorem not_zero_suffix_iff_getLast_ne_zero {q : ℕ} [NeZero q] (b : List (Fin q)) :
    ¬ [(0 : Fin q)] <:+ b ↔ ∀ h : b ≠ [], b.getLast h ≠ 0 := by
  constructor
  · intro hb h hlast
    apply hb
    refine ⟨b.dropLast, ?_⟩
    rw [← hlast]
    exact List.dropLast_append_getLast h
  · rintro hb ⟨t, rfl⟩
    have hne : t ++ [(0 : Fin q)] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil _ _)
    apply hb hne
    rw [List.getLast_append_of_right_ne_nil t [(0 : Fin q)] (List.cons_ne_nil _ _)]
    rfl

/-- For `2 ≤ q`, `[0]` is never a suffix of `qaryExpansion q n`. -/
theorem not_zero_suffix_qaryExpansion {q : ℕ} [NeZero q] (hq : 2 ≤ q) (n : ℕ) :
    ¬ [(0 : Fin q)] <:+ qaryExpansion q n := by
  rw [not_zero_suffix_iff_getLast_ne_zero]
  intro h hlast
  have hn : n ≠ 0 := by
    rintro rfl
    exact h (qaryExpansion_zero q)
  have hval : ((qaryExpansion q n).getLast h).val = 0 := by
    rw [hlast]
    rfl
  have hmap : (Nat.digits q n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) =
      ((qaryExpansion q n).getLast h).val := by
    simp [← map_val_qaryExpansion hq n]
  exact Nat.getLast_digit_ne_zero q hn (hmap.trans hval)

/-- For `2 ≤ q`, `qaryExpansion q n` is a standard base-`q` expansion of `n`. -/
theorem isStandardExpansion_qaryExpansion {q : ℕ} [NeZero q] (hq : 2 ≤ q) (n : ℕ) :
    IsStandardExpansion (qaryExpansion q n) n :=
  ⟨wordValue_qaryExpansion hq n, not_zero_suffix_qaryExpansion hq n⟩

/-- For `2 ≤ q`, `b` is a standard base-`q` expansion of `n` if and only if
`b = qaryExpansion q n`. -/
theorem isStandardExpansion_iff_eq_qaryExpansion {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {b : List (Fin q)} {n : ℕ} :
    IsStandardExpansion b n ↔ b = qaryExpansion q n := by
  constructor
  · rintro ⟨rfl, hnsuf⟩
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [map_val_qaryExpansion hq, wordValue_def]
    symm
    refine Nat.digits_ofDigits q hq (b.map Fin.val) ?_ ?_
    · intro l hl
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact a.isLt
    · intro hmap
      have hb : b ≠ [] := fun hb0 ↦ hmap (by simp [hb0])
      have hne := (not_zero_suffix_iff_getLast_ne_zero b).mp hnsuf hb
      rw [List.getLast_map]
      exact Fin.val_ne_of_ne hne
  · rintro rfl
    exact isStandardExpansion_qaryExpansion hq n

/-! ### Maximal trailing-zero decomposition -/

/-- Prefix of `b : List (Fin q)` obtained by removing all trailing `0` digits from the most
significant end. -/
def stripTrailingZeros {q : ℕ} [NeZero q] (b : List (Fin q)) : List (Fin q) :=
  (b.reverse.dropWhile (· == 0)).reverse

/-- Definitional unfolding of `stripTrailingZeros`. -/
theorem stripTrailingZeros_def {q : ℕ} [NeZero q] (b : List (Fin q)) :
    stripTrailingZeros b = (b.reverse.dropWhile (· == 0)).reverse := by
  rfl

/-- Number of maximal trailing `0` digits at the most significant end of `b : List (Fin q)`. -/
def trailingZeroCount {q : ℕ} [NeZero q] (b : List (Fin q)) : ℕ :=
  (b.reverse.takeWhile (· == 0)).length

/-- Definitional unfolding of `trailingZeroCount`. -/
theorem trailingZeroCount_def {q : ℕ} [NeZero q] (b : List (Fin q)) :
    trailingZeroCount b = (b.reverse.takeWhile (· == 0)).length := by
  rfl

private lemma takeWhile_beq_zero_eq_replicate {q : ℕ} [NeZero q] (l : List (Fin q)) :
    l.takeWhile (· == 0) = List.replicate (l.takeWhile (· == 0)).length 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons]
    by_cases ha : (a == (0 : Fin q)) = true
    · simp only [ha, ↓reduceIte, List.length_cons, List.replicate_succ]
      rw [beq_iff_eq.mp ha, ← ih]
    · simp [ha]

private lemma dropWhile_beq_zero_ne_zero_cons {q : ℕ} [NeZero q] (l t : List (Fin q)) :
    l.dropWhile (· == 0) ≠ (0 : Fin q) :: t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.dropWhile_cons]
    by_cases ha : (a == (0 : Fin q)) = true
    · simpa [ha] using ih
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, ne_eq, List.cons.injEq, not_and]
      intro ha0
      exact absurd (beq_iff_eq.mpr ha0) ha

/-- Removing trailing zeros from the empty word yields `[]`. -/
@[simp high, grind =]
theorem stripTrailingZeros_nil {q : ℕ} [NeZero q] :
    stripTrailingZeros ([] : List (Fin q)) = [] := by
  rfl

/-- The empty word has `0` trailing zeros. -/
@[simp, grind =]
theorem trailingZeroCount_nil {q : ℕ} [NeZero q] :
    trailingZeroCount ([] : List (Fin q)) = 0 := by
  rfl

/-- Appending a trailing `0` leaves `stripTrailingZeros` unchanged. -/
@[simp, grind =]
theorem stripTrailingZeros_append_zero {q : ℕ} [NeZero q] (b : List (Fin q)) :
    stripTrailingZeros (b ++ [(0 : Fin q)]) = stripTrailingZeros b := by
  simp [stripTrailingZeros_def]

/-- Appending a trailing `0` increments `trailingZeroCount` by `1`. -/
@[simp, grind =]
theorem trailingZeroCount_append_zero {q : ℕ} [NeZero q] (b : List (Fin q)) :
    trailingZeroCount (b ++ [(0 : Fin q)]) = trailingZeroCount b + 1 := by
  simp [trailingZeroCount_def]

/-- Appending a non-zero digit `a` produces a word unchanged by `stripTrailingZeros`. -/
theorem stripTrailingZeros_append_of_ne_zero {q : ℕ} [NeZero q] (b : List (Fin q)) {a : Fin q}
    (ha : a ≠ 0) : stripTrailingZeros (b ++ [a]) = b ++ [a] := by
  have hbeq : (a == (0 : Fin q)) = false := beq_false_of_ne ha
  rw [stripTrailingZeros_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.dropWhile_cons, hbeq]
  simp

/-- Appending a non-zero digit `a` resets `trailingZeroCount` to `0`. -/
theorem trailingZeroCount_append_of_ne_zero {q : ℕ} [NeZero q] (b : List (Fin q)) {a : Fin q}
    (ha : a ≠ 0) : trailingZeroCount (b ++ [a]) = 0 := by
  have hbeq : (a == (0 : Fin q)) = false := beq_false_of_ne ha
  rw [trailingZeroCount_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.takeWhile_cons, hbeq]
  simp

/-- Appending `ℓ` trailing zeros leaves `stripTrailingZeros` unchanged. -/
@[simp, grind =]
theorem stripTrailingZeros_append_replicate_zero {q : ℕ} [NeZero q] (b : List (Fin q)) (ℓ : ℕ) :
    stripTrailingZeros (b ++ List.replicate ℓ (0 : Fin q)) = stripTrailingZeros b := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.replicate_succ', ← List.append_assoc, stripTrailingZeros_append_zero, ih]

/-- Appending `ℓ` trailing zeros increases `trailingZeroCount` by `ℓ`. -/
@[simp, grind =]
theorem trailingZeroCount_append_replicate_zero {q : ℕ} [NeZero q] (b : List (Fin q)) (ℓ : ℕ) :
    trailingZeroCount (b ++ List.replicate ℓ (0 : Fin q)) = trailingZeroCount b + ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.replicate_succ', ← List.append_assoc, trailingZeroCount_append_zero, ih, Nat.add_assoc]

/-- Stripping trailing zeros from `List.replicate ℓ 0` yields `[]`. -/
@[simp, grind =]
theorem stripTrailingZeros_replicate_zero {q : ℕ} [NeZero q] (ℓ : ℕ) :
    stripTrailingZeros (List.replicate ℓ (0 : Fin q)) = [] := by
  simpa using stripTrailingZeros_append_replicate_zero ([] : List (Fin q)) ℓ

/-- The word `List.replicate ℓ 0` has `ℓ` trailing zeros. -/
@[simp, grind =]
theorem trailingZeroCount_replicate_zero {q : ℕ} [NeZero q] (ℓ : ℕ) :
    trailingZeroCount (List.replicate ℓ (0 : Fin q)) = ℓ := by
  simpa using trailingZeroCount_append_replicate_zero ([] : List (Fin q)) ℓ

/-- Every word `b` equals `stripTrailingZeros b` followed by `trailingZeroCount b` copies of `0`. -/
theorem stripTrailingZeros_append_replicate {q : ℕ} [NeZero q] (b : List (Fin q)) :
    stripTrailingZeros b ++ List.replicate (trailingZeroCount b) (0 : Fin q) = b := by
  rw [stripTrailingZeros_def, trailingZeroCount_def, ← List.reverse_replicate,
    ← takeWhile_beq_zero_eq_replicate b.reverse, ← List.reverse_append,
    List.takeWhile_append_dropWhile, List.reverse_reverse]

/-- `[0]` is never a suffix of `stripTrailingZeros b`. -/
theorem not_zero_suffix_stripTrailingZeros {q : ℕ} [NeZero q] (b : List (Fin q)) :
    ¬ [(0 : Fin q)] <:+ stripTrailingZeros b := by
  rintro ⟨t, ht⟩
  have hrev := congrArg List.reverse ht
  rw [stripTrailingZeros_def, List.reverse_reverse, List.reverse_append,
    List.reverse_singleton, List.singleton_append] at hrev
  exact dropWhile_beq_zero_ne_zero_cons b.reverse t.reverse hrev.symm

/-- If `[0]` is not a suffix of `b`, then `stripTrailingZeros b = b`. -/
@[simp]
theorem stripTrailingZeros_eq_self_of_not_zero_suffix {q : ℕ} [NeZero q] {b : List (Fin q)}
    (hb : ¬ [(0 : Fin q)] <:+ b) : stripTrailingZeros b = b := by
  have hdecomp := stripTrailingZeros_append_replicate b
  cases hcount : trailingZeroCount b with
  | zero =>
    rw [hcount, List.replicate_zero, List.append_nil] at hdecomp
    exact hdecomp
  | succ k =>
    exfalso
    apply hb
    refine ⟨stripTrailingZeros b ++ List.replicate k (0 : Fin q), ?_⟩
    rw [List.append_assoc, ← List.replicate_succ', ← hcount]
    exact hdecomp

/-- `stripTrailingZeros` is idempotent. -/
@[simp, grind =]
theorem stripTrailingZeros_idem {q : ℕ} [NeZero q] (b : List (Fin q)) :
    stripTrailingZeros (stripTrailingZeros b) = stripTrailingZeros b :=
  stripTrailingZeros_eq_self_of_not_zero_suffix (not_zero_suffix_stripTrailingZeros b)

/-- `stripTrailingZeros b = b` if and only if `[0]` is not a suffix of `b`. -/
theorem stripTrailingZeros_eq_self_iff {q : ℕ} [NeZero q] {b : List (Fin q)} :
    stripTrailingZeros b = b ↔ ¬ [(0 : Fin q)] <:+ b :=
  ⟨fun h ↦ h ▸ not_zero_suffix_stripTrailingZeros b, stripTrailingZeros_eq_self_of_not_zero_suffix⟩

/-- `trailingZeroCount b = 0` if and only if `[0]` is not a suffix of `b`. -/
theorem trailingZeroCount_eq_zero_iff {q : ℕ} [NeZero q] {b : List (Fin q)} :
    trailingZeroCount b = 0 ↔ ¬ [(0 : Fin q)] <:+ b := by
  constructor
  · intro h0
    have hdecomp := stripTrailingZeros_append_replicate b
    rw [h0, List.replicate_zero, List.append_nil] at hdecomp
    exact hdecomp ▸ not_zero_suffix_stripTrailingZeros b
  · intro hb
    have hdecomp := stripTrailingZeros_append_replicate b
    rw [stripTrailingZeros_eq_self_of_not_zero_suffix hb] at hdecomp
    have hlen := congrArg List.length hdecomp
    simp only [List.length_append, List.length_replicate] at hlen
    omega

/-- `stripTrailingZeros b` has `0` trailing zeros. -/
@[simp, grind =]
theorem trailingZeroCount_stripTrailingZeros {q : ℕ} [NeZero q] (b : List (Fin q)) :
    trailingZeroCount (stripTrailingZeros b) = 0 :=
  trailingZeroCount_eq_zero_iff.mpr (not_zero_suffix_stripTrailingZeros b)

/-- Stripping trailing zeros preserves the positional base-`q` value `wordValue`. -/
@[simp, grind =]
theorem wordValue_stripTrailingZeros {q : ℕ} [NeZero q] (b : List (Fin q)) :
    wordValue (stripTrailingZeros b) = wordValue b := by
  conv_rhs => rw [← stripTrailingZeros_append_replicate b]
  rw [wordValue_append_replicate_zero]

/-- `stripTrailingZeros b` is a standard base-`q` expansion of `wordValue b`. -/
theorem isStandardExpansion_stripTrailingZeros {q : ℕ} [NeZero q] (b : List (Fin q)) :
    IsStandardExpansion (stripTrailingZeros b) (wordValue b) :=
  ⟨wordValue_stripTrailingZeros b, not_zero_suffix_stripTrailingZeros b⟩

/-- `stripTrailingZeros b` coincides with `qaryExpansion q (wordValue b)`. -/
theorem stripTrailingZeros_eq_qaryExpansion_wordValue {q : ℕ} [NeZero q] (b : List (Fin q)) :
    stripTrailingZeros b = qaryExpansion q (wordValue b) := by
  obtain rfl | hq : q = 1 ∨ 2 ≤ q := by
    have hne := NeZero.ne q
    omega
  · have hqary : qaryExpansion 1 (wordValue b) = [] := by simp [qaryExpansion_def]
    rw [hqary]
    by_contra hne
    have hlast := (not_zero_suffix_iff_getLast_ne_zero (stripTrailingZeros b)).mp
      (not_zero_suffix_stripTrailingZeros b) hne
    exact hlast (Subsingleton.elim _ _)
  · exact (isStandardExpansion_iff_eq_qaryExpansion hq).mp
      (isStandardExpansion_stripTrailingZeros b)

/-- Every word `b : List (Fin q)` decomposes uniquely as `c ++ List.replicate ℓ 0` with `[0]` not
a suffix of `c`. -/
theorem existsUnique_append_replicate_zero {q : ℕ} [NeZero q] (b : List (Fin q)) :
    ∃! p : List (Fin q) × ℕ,
      ¬ [(0 : Fin q)] <:+ p.1 ∧ p.1 ++ List.replicate p.2 (0 : Fin q) = b := by
  refine ⟨(stripTrailingZeros b, trailingZeroCount b),
    ⟨not_zero_suffix_stripTrailingZeros b, stripTrailingZeros_append_replicate b⟩, ?_⟩
  rintro ⟨c, ℓ⟩ ⟨hc, hcb⟩
  have hc_eq : c = stripTrailingZeros b := by
    have hstrip := congrArg stripTrailingZeros hcb
    rwa [stripTrailingZeros_append_replicate_zero,
      stripTrailingZeros_eq_self_of_not_zero_suffix hc] at hstrip
  have hℓ_eq : ℓ = trailingZeroCount b := by
    have hcnt := congrArg trailingZeroCount hcb
    rw [trailingZeroCount_append_replicate_zero,
      trailingZeroCount_eq_zero_iff.mpr hc, zero_add] at hcnt
    exact hcnt
  exact Prod.ext hc_eq hℓ_eq

end Papers.arxiv_2201_13446

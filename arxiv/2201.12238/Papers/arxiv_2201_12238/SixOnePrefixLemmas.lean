module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyBalanced
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix-Extension Identities for $(6, 1)$-Locally Balanced Binary Words

This module formalizes the prefix-constrained counts, prefix-weight counts, bitwise-complement
symmetries, and the four auxiliary prefix-extension identities for binary $(6, 1)$-locally balanced
words from Wang, Lu, Lan, Ge, and Zhang (`arXiv:2201.12238v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.sixOneCount`, `Papers.arxiv_2201_12238.HasWordPrefix`,
  `Papers.arxiv_2201_12238.prefixBalancedWords`, `Papers.arxiv_2201_12238.prefixBalancedCount`,
  `Papers.arxiv_2201_12238.HasPrefixWeight`,
  `Papers.arxiv_2201_12238.prefixWeightBalancedWords`,
  `Papers.arxiv_2201_12238.prefixWeightBalancedCount`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_complement`,
  `Papers.arxiv_2201_12238.prefixWeightBalancedCount_complement`:
  prefix-constrained and prefix-weight-constrained $(6, 1)$-locally balanced word counts and
  bitwise-complement symmetry.
- `Papers.arxiv_2201_12238.sixOneCount_eq_prefix_three`,
  `Papers.arxiv_2201_12238.sixOneCount_eq_prefix_four`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_one_one_zero`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_zero_zero_one`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_zero_four`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_one_four`,
  `Papers.arxiv_2201_12238.sixOneCount_recurrence_diff`:
  prefix-extension identities with sharp length thresholds (`n ≥ 6` and `n ≥ 4`), accompanied by
  explicit small-length counterexamples at `n ∈ {0, 1, 2, 3, 4, 5}`.

## Source correspondence

Corresponds to the prefix-extension lemmas (Lemmas 2–5, lines 319–367)
of Section V in
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

In Section V, the four auxiliary prefix-extension identities are
stated without explicit lower bounds on the word length `n`. For short lengths, the vacuum of
length-$6$ windows allows boundary words such as `00000` and `11111` to violate prefix-extension
bijections: the first prefix identity fails at `n ∈ {0, 1, 2, 5}` (while holding for
`n ∈ {3, 4}` and `n ≥ 6`), the second fails at `n = 5`, the third fails at `n ∈ {0, 1, 5}`, and
the fourth fails at `n ∈ {0, 1, 2, 3}` (holding for `n ≥ 4`). The main recurrence is finalized in
`SixOneRecurrence.lean`.
-/

public section

namespace Papers.arxiv_2201_12238

section PrefixDefinitionsAndComplement

/-- Number `f_n = |Σ^n(6, 1)|` of `(6, 1)`-locally balanced binary words of length `n`. -/
def sixOneCount (n : ℕ) : ℕ :=
  (Coding.locallyBalancedWords n 6 1).card

/-- Definitional unfolding of `sixOneCount`. -/
lemma sixOneCount_def (n : ℕ) :
    sixOneCount n = (Coding.locallyBalancedWords n 6 1).card := by
  rfl

/-- Predicate asserting that binary word `x` of length `n` has `z` of length `p` as a prefix. -/
@[expose] def HasWordPrefix {n p : ℕ} (z : Fin p → ZMod 2) (x : Fin n → ZMod 2) : Prop :=
  ∃ h : p ≤ n, Coding.wordSlice x 0 p (by omega) = z

/-- Definitional unfolding of `HasWordPrefix`. -/
lemma hasWordPrefix_def {n p : ℕ} (z : Fin p → ZMod 2) (x : Fin n → ZMod 2) :
    HasWordPrefix z x ↔ ∃ h : p ≤ n, Coding.wordSlice x 0 p (by omega) = z := by
  rfl

/-- Characterization of `HasWordPrefix`. -/
@[simp, grind =]
lemma hasWordPrefix_iff {n p : ℕ} (z : Fin p → ZMod 2) (x : Fin n → ZMod 2) :
    HasWordPrefix z x ↔ ∃ h : p ≤ n, Coding.wordSlice x 0 p (by omega) = z := by
  rfl

/-- Prefix comparison when `p ≤ n` is known. -/
lemma hasWordPrefix_iff_of_le {n p : ℕ} {z : Fin p → ZMod 2} {x : Fin n → ZMod 2} (h : p ≤ n) :
    HasWordPrefix z x ↔ Coding.wordSlice x 0 p (by omega) = z := by
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨h, hz⟩⟩

/-- Decidability of `HasWordPrefix z` on binary words of length `n`. -/
instance instDecidablePredHasWordPrefix (n p : ℕ) (z : Fin p → ZMod 2) :
    DecidablePred (HasWordPrefix (n := n) z) :=
  fun x ↦
    if h : p ≤ n then
      decidable_of_iff (Coding.wordSlice x 0 p (by omega) = z)
        ⟨fun hz ↦ ⟨h, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
    else
      isFalse fun ⟨h', _⟩ ↦ h h'

/-- Set of `(6, 1)`-locally balanced binary words of length `n` having prefix `z`. -/
@[expose] def prefixBalancedWords (n p : ℕ) (z : Fin p → ZMod 2) : Finset (Fin n → ZMod 2) :=
  (Coding.locallyBalancedWords n 6 1).filter (HasWordPrefix z)

/-- Membership in `prefixBalancedWords n p z`. -/
@[simp, grind =]
lemma mem_prefixBalancedWords {n p : ℕ} {z : Fin p → ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ prefixBalancedWords n p z ↔ Coding.IsLocallyBalanced 6 1 x ∧ HasWordPrefix z x := by
  simp [prefixBalancedWords]

/-- Number `f_n(z)` of `(6, 1)`-locally balanced binary words of length `n` with prefix `z`. -/
@[expose] def prefixBalancedCount (n p : ℕ) (z : Fin p → ZMod 2) : ℕ :=
  (prefixBalancedWords n p z).card

/-- Definitional unfolding of `prefixBalancedCount`. -/
lemma prefixBalancedCount_def (n p : ℕ) (z : Fin p → ZMod 2) :
    prefixBalancedCount n p z = (prefixBalancedWords n p z).card := by
  rfl

/-- Predicate asserting that `x` has length at least `s` and prefix weight `wt(x[0; s]) = t`. -/
def HasPrefixWeight {n : ℕ} (s t : ℕ) (x : Fin n → ZMod 2) : Prop :=
  ∃ h : s ≤ n, hammingNorm (Coding.wordSlice x 0 s (by omega)) = t

/-- Definitional unfolding of `HasPrefixWeight`. -/
lemma hasPrefixWeight_def {n : ℕ} (s t : ℕ) (x : Fin n → ZMod 2) :
    HasPrefixWeight s t x ↔
      ∃ h : s ≤ n, hammingNorm (Coding.wordSlice x 0 s (by omega)) = t := by
  rfl

/-- Characterization of `HasPrefixWeight`. -/
@[simp, grind =]
lemma hasPrefixWeight_iff {n : ℕ} (s t : ℕ) (x : Fin n → ZMod 2) :
    HasPrefixWeight s t x ↔
      ∃ h : s ≤ n, hammingNorm (Coding.wordSlice x 0 s (by omega)) = t := by
  rfl

/-- Prefix-weight comparison when `s ≤ n` is known. -/
lemma hasPrefixWeight_iff_of_le {n : ℕ} {s t : ℕ} {x : Fin n → ZMod 2} (h : s ≤ n) :
    HasPrefixWeight s t x ↔ hammingNorm (Coding.wordSlice x 0 s (by omega)) = t := by
  exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨h, ht⟩⟩

/-- Decidability of `HasPrefixWeight s t` on binary words of length `n`. -/
instance instDecidablePredHasPrefixWeight (n s t : ℕ) :
    DecidablePred (HasPrefixWeight (n := n) s t) :=
  fun x ↦
    if h : s ≤ n then
      decidable_of_iff (hammingNorm (Coding.wordSlice x 0 s (by omega)) = t)
        (hasPrefixWeight_iff_of_le h).symm
    else
      isFalse fun hx ↦ h (hasPrefixWeight_iff s t x |>.mp hx).1

/-- Set `X_n(6, 1; s, t)` of `(6, 1)`-locally balanced binary words of length `n` whose prefix of
length `s` has Hamming weight `t`. -/
def prefixWeightBalancedWords (n s t : ℕ) : Finset (Fin n → ZMod 2) :=
  (Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight s t)

/-- Membership in `prefixWeightBalancedWords n s t`. -/
@[simp, grind =]
lemma mem_prefixWeightBalancedWords {n s t : ℕ} {x : Fin n → ZMod 2} :
    x ∈ prefixWeightBalancedWords n s t ↔
      Coding.IsLocallyBalanced 6 1 x ∧ HasPrefixWeight s t x := by
  simp [prefixWeightBalancedWords]

/-- Number `f_n(s, t) = |X_n(6, 1; s, t)|` of `(6, 1)`-locally balanced binary words of length
`n` whose prefix of length `s` has Hamming weight `t`. -/
def prefixWeightBalancedCount (n s t : ℕ) : ℕ :=
  (prefixWeightBalancedWords n s t).card

/-- Definitional unfolding of `prefixWeightBalancedCount`. -/
lemma prefixWeightBalancedCount_def (n s t : ℕ) :
    prefixWeightBalancedCount n s t = (prefixWeightBalancedWords n s t).card := by
  rfl

private lemma complement_involutive {n : ℕ} (x : Fin n → ZMod 2) :
    (fun i ↦ 1 - (1 - x i)) = x := by
  ext i
  ring

private lemma zmod_two_one_sub_ne_zero_iff (b : ZMod 2) : 1 - b ≠ 0 ↔ ¬ (b ≠ 0) := by
  rcases Coding.zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- Hamming weight of the bitwise complement `fun i ↦ 1 - x i` equals `n - hammingNorm x`. -/
theorem hammingNorm_complement {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm (fun i ↦ 1 - x i) = n - hammingNorm x := by
  have hsum : hammingNorm (fun i ↦ 1 - x i) + hammingNorm x = n := by
    have hfilt : (Finset.univ.filter (fun i : Fin n ↦ 1 - x i ≠ 0)) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ (x i ≠ 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_one_sub_ne_zero_iff]
    rw [hammingNorm, hammingNorm, hfilt, add_comm]
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i ↦ x i ≠ 0)
  omega

/-- Bitwise complement `x ↦ fun i ↦ 1 - x i` preserves `(6, 1)`-local balance. -/
theorem isLocallyBalanced_six_one_complement {n : ℕ} {x : Fin n → ZMod 2} :
    Coding.IsLocallyBalanced 6 1 (fun i ↦ 1 - x i) ↔ Coding.IsLocallyBalanced 6 1 x := by
  rw [Coding.isLocallyBalanced_six_one_iff, Coding.isLocallyBalanced_six_one_iff]
  refine forall₂_congr fun i h ↦ ?_
  have hslice : Coding.wordSlice (fun j ↦ 1 - x j) i 6 h =
      fun j ↦ 1 - Coding.wordSlice x i 6 h j := by
    ext j
    rfl
  rw [hslice, hammingNorm_complement]
  have hle : hammingNorm (Coding.wordSlice x i 6 h) ≤ 6 := Coding.hammingNorm_binary_le _
  omega

/-- Bitwise complement symmetry for prefix-constrained `(6, 1)`-locally balanced counts:
`f_n(1 - z) = f_n(z)`. -/
theorem prefixBalancedCount_complement (n p : ℕ) (z : Fin p → ZMod 2) :
    prefixBalancedCount n p (fun i ↦ 1 - z i) = prefixBalancedCount n p z := by
  rw [prefixBalancedCount_def, prefixBalancedCount_def]
  refine Finset.card_bij (fun x _ ↦ fun i ↦ 1 - x i) ?_ ?_ ?_
  · intro x hx
    rw [mem_prefixBalancedWords] at hx ⊢
    rcases hx with ⟨hlb, h, hz⟩
    refine ⟨isLocallyBalanced_six_one_complement.mpr hlb, h, ?_⟩
    ext j
    have hj := congr_fun hz j
    simp only [Coding.wordSlice_apply, zero_add] at hj ⊢
    rw [hj]
    ring
  · intro x₁ _ x₂ _ h
    have h' := congr_arg (fun f : Fin n → ZMod 2 ↦ fun i ↦ 1 - f i) h
    simpa [complement_involutive] using h'
  · intro y hy
    rw [mem_prefixBalancedWords] at hy
    rcases hy with ⟨hlb, h, hz⟩
    refine ⟨fun i ↦ 1 - y i, mem_prefixBalancedWords.mpr ?_, complement_involutive y⟩
    refine ⟨isLocallyBalanced_six_one_complement.mpr hlb, h, ?_⟩
    ext j
    have hj := congr_fun hz j
    simp only [Coding.wordSlice_apply, zero_add] at hj ⊢
    rw [hj]

/-- Bitwise complement symmetry for prefix-weight `(6, 1)`-locally balanced counts:
`f_n(s, s - t) = f_n(s, t)` for all `t ≤ s`. -/
theorem prefixWeightBalancedCount_complement (n : ℕ) {s t : ℕ} (ht : t ≤ s) :
    prefixWeightBalancedCount n s (s - t) = prefixWeightBalancedCount n s t := by
  rw [prefixWeightBalancedCount_def, prefixWeightBalancedCount_def]
  refine Finset.card_bij (fun x _ ↦ fun i ↦ 1 - x i) ?_ ?_ ?_
  · intro x hx
    rw [mem_prefixWeightBalancedWords] at hx ⊢
    rcases hx with ⟨hlb, h, hwt⟩
    refine ⟨isLocallyBalanced_six_one_complement.mpr hlb, h, ?_⟩
    have hslice : Coding.wordSlice (fun i ↦ 1 - x i) 0 s (by omega) =
        fun i ↦ 1 - Coding.wordSlice x 0 s (by omega) i := rfl
    rw [hslice, hammingNorm_complement, hwt]
    omega
  · intro x₁ _ x₂ _ h
    have h' := congr_arg (fun f : Fin n → ZMod 2 ↦ fun i ↦ 1 - f i) h
    simpa [complement_involutive] using h'
  · intro y hy
    rw [mem_prefixWeightBalancedWords] at hy
    rcases hy with ⟨hlb, h, hwt⟩
    refine ⟨fun i ↦ 1 - y i, mem_prefixWeightBalancedWords.mpr ?_, complement_involutive y⟩
    refine ⟨isLocallyBalanced_six_one_complement.mpr hlb, h, ?_⟩
    have hslice : Coding.wordSlice (fun i ↦ 1 - y i) 0 s (by omega) =
        fun i ↦ 1 - Coding.wordSlice y 0 s (by omega) i := rfl
    rw [hslice, hammingNorm_complement, hwt]

end PrefixDefinitionsAndComplement

section PrefixExtensionIdentities

private def bitInd (b : ZMod 2) : ℕ :=
  if b ≠ 0 then 1 else 0

@[simp]
private lemma bitInd_zero : bitInd 0 = 0 := rfl

@[simp]
private lemma bitInd_one : bitInd 1 = 1 := rfl

@[simp]
private lemma bitInd_eq_zero_iff (b : ZMod 2) : bitInd b = 0 ↔ b = 0 := by
  rcases Coding.zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

@[simp]
private lemma bitInd_eq_one_iff (b : ZMod 2) : bitInd b = 1 ↔ b = 1 := by
  rcases Coding.zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma bitInd_le_one (b : ZMod 2) : bitInd b ≤ 1 := by
  unfold bitInd
  split_ifs <;> omega

@[simp]
private lemma fin_append_zero {p n : ℕ} (z : Fin (p + 1) → ZMod 2) (x : Fin n → ZMod 2) :
    Fin.append z x 0 = z 0 :=
  rfl

@[simp]
private lemma fin_append_lt {p n : ℕ} (z : Fin p → ZMod 2) (x : Fin n → ZMod 2)
    (k : ℕ) (hk : k < p + n) (h : k < p := by omega) :
    Fin.append z x ⟨k, hk⟩ = z ⟨k, h⟩ :=
  Fin.append_left z x ⟨k, h⟩

@[simp]
private lemma fin_append_ge {p n : ℕ} (z : Fin p → ZMod 2) (x : Fin n → ZMod 2)
    (k : ℕ) (hk : k < p + n) (h : p ≤ k := by omega) :
    Fin.append z x ⟨k, hk⟩ = x ⟨k - p, by omega⟩ := by
  have hidx : (⟨k, hk⟩ : Fin (p + n)) = Fin.natAdd p ⟨k - p, by omega⟩ := by
    ext; simp; omega
  rw [hidx, Fin.append_right]

private lemma hammingNorm_eq_sum_bitInd {m : ℕ} (w : Fin m → ZMod 2) :
    hammingNorm w = ∑ i : Fin m, bitInd (w i) := by
  rw [hammingNorm, Finset.card_filter]
  rfl

private lemma hammingNorm_fin6 (w : Fin 6 → ZMod 2) :
    hammingNorm w =
      bitInd (w ⟨0, by omega⟩) + bitInd (w ⟨1, by omega⟩) + bitInd (w ⟨2, by omega⟩) +
        bitInd (w ⟨3, by omega⟩) + bitInd (w ⟨4, by omega⟩) + bitInd (w ⟨5, by omega⟩) := by
  rw [hammingNorm_eq_sum_bitInd, Fin.sum_univ_six]
  rfl

private lemma hammingNorm_fin5 (w : Fin 5 → ZMod 2) :
    hammingNorm w =
      bitInd (w ⟨0, by omega⟩) + bitInd (w ⟨1, by omega⟩) + bitInd (w ⟨2, by omega⟩) +
        bitInd (w ⟨3, by omega⟩) + bitInd (w ⟨4, by omega⟩) := by
  rw [hammingNorm_eq_sum_bitInd, Fin.sum_univ_five]
  rfl

private lemma hammingNorm_fin4 (w : Fin 4 → ZMod 2) :
    hammingNorm w =
      bitInd (w ⟨0, by omega⟩) + bitInd (w ⟨1, by omega⟩) +
        bitInd (w ⟨2, by omega⟩) + bitInd (w ⟨3, by omega⟩) := by
  rw [hammingNorm_eq_sum_bitInd, Fin.sum_univ_four]
  rfl

private lemma hammingNorm_fin3 (w : Fin 3 → ZMod 2) :
    hammingNorm w =
      bitInd (w ⟨0, by omega⟩) + bitInd (w ⟨1, by omega⟩) + bitInd (w ⟨2, by omega⟩) := by
  rw [hammingNorm_eq_sum_bitInd, Fin.sum_univ_three]
  rfl

private lemma hammingNorm_fin2 (w : Fin 2 → ZMod 2) :
    hammingNorm w = bitInd (w 0) + bitInd (w 1) := by
  rw [hammingNorm_eq_sum_bitInd, Fin.sum_univ_two]

private lemma sixOneCount_eq_sum_prefixWeight {n s : ℕ} (hs : s ≤ n) :
    sixOneCount n = ∑ t ∈ Finset.range (s + 1), prefixWeightBalancedCount n s t := by
  rw [sixOneCount_def]
  simp_rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords]
  have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ)
      (fun t ↦ (Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight s t)) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, hasPrefixWeight_iff] at hx₁ hx₂
    rcases hx₁.2 with ⟨_, ht₁⟩
    rcases hx₂.2 with ⟨_, ht₂⟩
    exact hne (ht₁.symm.trans ht₂)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, hasPrefixWeight_iff]
  constructor
  · intro hx
    refine ⟨hammingNorm (Coding.wordSlice x 0 s (by omega)), ?_, hx, hs, rfl⟩
    have hle : hammingNorm (Coding.wordSlice x 0 s (by omega)) ≤ s :=
      Coding.hammingNorm_binary_le _
    omega
  · rintro ⟨_, _, hx, _⟩
    exact hx

private lemma prefixWeightBalancedWords_zero_eq {n s : ℕ} (hs : s ≤ n) :
    prefixWeightBalancedWords n s 0 = prefixBalancedWords n s (fun _ ↦ 0) := by
  ext x
  simp only [mem_prefixWeightBalancedWords, mem_prefixBalancedWords, hasPrefixWeight_iff_of_le hs,
    hasWordPrefix_iff_of_le hs]
  refine and_congr_right fun _ ↦ ?_
  rw [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h0
    ext i
    by_contra hne
    exact h0 (Finset.mem_univ i) hne
  · intro hz i _ hne
    exact hne (congr_fun hz i)

private lemma prefixWeightBalancedCount_zero_eq {n s : ℕ} (hs : s ≤ n) :
    prefixWeightBalancedCount n s 0 = prefixBalancedCount n s (fun _ ↦ 0) := by
  rw [prefixWeightBalancedCount_def, prefixBalancedCount_def, prefixWeightBalancedWords_zero_eq hs]

private lemma prefixWeightBalancedCount_self_eq {n s : ℕ} (hs : s ≤ n) :
    prefixWeightBalancedCount n s s = prefixBalancedCount n s (fun _ ↦ 1) := by
  have h1 := prefixWeightBalancedCount_complement n (t := 0) (Nat.zero_le s)
  have h2 := prefixBalancedCount_complement n s (fun _ : Fin s ↦ (0 : ZMod 2))
  simp only [Nat.sub_zero, sub_zero] at h1 h2
  rw [h1, prefixWeightBalancedCount_zero_eq hs, h2]

private lemma wordSlice_append_left' {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (i ℓ : ℕ) (h : i + ℓ ≤ m) (h' : i + ℓ ≤ m + n) :
    Coding.wordSlice (Fin.append u v) i ℓ h' = Coding.wordSlice u i ℓ h :=
  Coding.wordSlice_append_left u v i ℓ h

private lemma wordSlice_append_right' {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (i ℓ : ℕ) (hm : m ≤ i) (h : i + ℓ ≤ m + n) (h' : i - m + ℓ ≤ n) :
    Coding.wordSlice (Fin.append u v) i ℓ h = Coding.wordSlice v (i - m) ℓ h' :=
  Coding.wordSlice_append_right u v i ℓ hm h

private lemma isLocallyBalanced_six_one_append_iff {p n : ℕ}
    (z : Fin p → ZMod 2) (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.append z x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧
        ∀ (i : ℕ), i < p → ∀ (hi : i + 6 ≤ p + n),
          2 ≤ hammingNorm (Coding.wordSlice (Fin.append z x) i 6 hi) ∧
            hammingNorm (Coding.wordSlice (Fin.append z x) i 6 hi) ≤ 4 := by
  rw [Coding.isLocallyBalanced_six_one_iff, Coding.isLocallyBalanced_six_one_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i _ hi ↦ h i hi⟩
    have h1 := h (p + i) (by omega)
    rw [wordSlice_append_right' z x (p + i) 6 (Nat.le_add_right p i) (by omega) (by omega)] at h1
    have hsub : Coding.wordSlice x (p + i - p) 6 (by omega) = Coding.wordSlice x i 6 hi := by
      congr 1
      omega
    rwa [hsub] at h1
  · rintro ⟨hx, hpre⟩ i hi
    by_cases hip : i < p
    · exact hpre i hip hi
    · have hp_le : p ≤ i := by omega
      have h1 := hx (i - p) (by omega)
      rwa [wordSlice_append_right' z x i 6 hp_le hi (by omega)]

private lemma isLocallyBalanced_six_one_append_prefix_iff {p n : ℕ} (hn : 6 ≤ n)
    (z : Fin p → ZMod 2) (x : Fin n → ZMod 2) (P : Prop)
    (hstep :
      (2 ≤ bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
          bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) + bitInd (x ⟨5, by omega⟩) ∧
        bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
          bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) + bitInd (x ⟨5, by omega⟩) ≤ 4) →
      (∀ k : Fin n, bitInd (x k) ≤ 1) →
      ((∀ (i : ℕ), i < p → ∀ (hi : i + 6 ≤ p + n),
        2 ≤ hammingNorm (Coding.wordSlice (Fin.append z x) i 6 hi) ∧
          hammingNorm (Coding.wordSlice (Fin.append z x) i 6 hi) ≤ 4) ↔ P)) :
    Coding.IsLocallyBalanced 6 1 (Fin.append z x) ↔ Coding.IsLocallyBalanced 6 1 x ∧ P := by
  rw [isLocallyBalanced_six_one_append_iff]
  refine and_congr_right fun hlb ↦ ?_
  have h06 := (Coding.isLocallyBalanced_six_one_iff x).mp hlb 0 (by omega)
  simp only [hammingNorm_fin6, Coding.wordSlice_apply, zero_add] at h06
  exact hstep h06 fun k ↦ bitInd_le_one (x k)

private lemma card_prefixBalancedWords_append {p n : ℕ} (z : Fin p → ZMod 2)
    (P : (Fin n → ZMod 2) → Prop) [DecidablePred P]
    (hiff : ∀ x : Fin n → ZMod 2,
      Coding.IsLocallyBalanced 6 1 (Fin.append z x) ↔ Coding.IsLocallyBalanced 6 1 x ∧ P x) :
    prefixBalancedCount (p + n) p z = ((Coding.locallyBalancedWords n 6 1).filter P).card := by
  rw [prefixBalancedCount_def]
  refine Finset.card_bij (fun y _ (j : Fin n) ↦ y ⟨p + j.1, by omega⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_prefixBalancedWords] at hy
    rcases hy with ⟨hlb, _, hz⟩
    set x : Fin n → ZMod 2 := fun j ↦ y ⟨p + j.1, by omega⟩
    have happ : Fin.append z x = y := by
      ext i
      by_cases hip : i.1 < p
      · have hidx : i = Fin.castAdd n ⟨i.1, hip⟩ := Fin.ext rfl
        rw [hidx, Fin.append_left]
        have hj := congr_fun hz ⟨i.1, hip⟩
        symm
        simpa [Coding.wordSlice_apply] using hj
      · have hp_le : p ≤ i.1 := by omega
        have hidx : i = Fin.natAdd p ⟨i.1 - p, by omega⟩ := by
          ext
          simp
          omega
        rw [hidx, Fin.append_right]
        simp only [x]
        congr 1
    rw [← happ] at hlb
    have hx := (hiff x).mp hlb
    simp [hx.1, hx.2]
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_prefixBalancedWords] at hy₁ hy₂
    rcases hy₁ with ⟨_, _, hz₁⟩
    rcases hy₂ with ⟨_, _, hz₂⟩
    ext i
    by_cases hip : i.1 < p
    · have h1 := congr_fun hz₁ ⟨i.1, hip⟩
      have h2 := congr_fun hz₂ ⟨i.1, hip⟩
      simpa [Coding.wordSlice_apply] using h1.trans h2.symm
    · have h1 := congr_fun heq ⟨i.1 - p, by omega⟩
      have hidx : (⟨p + (i.1 - p), by omega⟩ : Fin (p + n)) = i := by
        ext
        simp
        omega
      simpa [hidx] using h1
  · intro x hx
    simp only [Finset.mem_filter, Coding.mem_locallyBalancedWords] at hx
    refine ⟨Fin.append z x, mem_prefixBalancedWords.mpr ?_, ?_⟩
    · refine ⟨(hiff x).mpr hx, Nat.le_add_right p n, ?_⟩
      rw [wordSlice_append_left' z x 0 p (by omega) (by omega), Coding.wordSlice_zero_left]
    · ext j
      have hidx : (⟨p + j.1, by omega⟩ : Fin (p + n)) = Fin.natAdd p j := rfl
      rw [hidx, Fin.append_right]

private lemma append_one_one_one_lb_iff {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.append ![1, 1, 1] x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧ (HasPrefixWeight 3 0 x ∨ HasPrefixWeight 3 1 x) := by
  refine isLocallyBalanced_six_one_append_prefix_iff hn ![1, 1, 1] x _ fun h06 hb ↦ ?_
  have hb3 := hb ⟨3, by omega⟩; have hb4 := hb ⟨4, by omega⟩; have hb5 := hb ⟨5, by omega⟩
  rw [hasPrefixWeight_iff_of_le (by omega : 3 ≤ n), hasPrefixWeight_iff_of_le (by omega : 3 ≤ n)]
  simp only [hammingNorm_fin3, Coding.wordSlice_apply, zero_add]
  have hw0 : hammingNorm (Coding.wordSlice (Fin.append ![1, 1, 1] x) 0 6 (by omega)) =
      3 + bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw1 : hammingNorm (Coding.wordSlice (Fin.append ![1, 1, 1] x) 1 6 (by omega)) =
      2 + bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw2 : hammingNorm (Coding.wordSlice (Fin.append ![1, 1, 1] x) 2 6 (by omega)) =
      1 + bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) := by
    simp [hammingNorm_fin6]
  constructor
  · intro hpre
    have h0 := hpre 0 (by omega) (by omega)
    rw [hw0] at h0
    omega
  · intro hwt i _ hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [hw0]; omega
    · rw [hw1]; omega
    · rw [hw2]; omega

/-- For `n ≥ 6`, `f_n = f_{n+3}(000) + f_{n+3}(111)`. -/
theorem sixOneCount_eq_prefix_three {n : ℕ} (hn : 6 ≤ n) :
    sixOneCount n = prefixBalancedCount (n + 3) 3 ![0, 0, 0] +
      prefixBalancedCount (n + 3) 3 ![1, 1, 1] := by
  have h111 : prefixBalancedCount (n + 3) 3 ![1, 1, 1] =
      prefixWeightBalancedCount n 3 0 + prefixWeightBalancedCount n 3 1 := by
    rw [Nat.add_comm n 3, card_prefixBalancedWords_append ![1, 1, 1]
      (fun x ↦ HasPrefixWeight 3 0 x ∨ HasPrefixWeight 3 1 x) (append_one_one_one_lb_iff hn)]
    simp_rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords]
    have hdisj : Disjoint
        ((Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight 3 0))
        ((Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight 3 1)) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [Finset.mem_filter, hasPrefixWeight_iff] at hx0 hx1
      rcases hx0.2 with ⟨_, h0⟩
      rcases hx1.2 with ⟨_, h1⟩
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have h000 :
      prefixBalancedCount (n + 3) 3 ![0, 0, 0] = prefixBalancedCount (n + 3) 3 ![1, 1, 1] := by
    have hcomp : (fun i : Fin 3 ↦ 1 - (![1, 1, 1] : Fin 3 → ZMod 2) i) = ![0, 0, 0] := by
      ext i
      fin_cases i <;> decide
    rw [← hcomp, prefixBalancedCount_complement]
  have hsum := sixOneCount_eq_sum_prefixWeight (n := n) (s := 3) (by omega)
  have hrange : Finset.range 4 = {0, 1, 2, 3} := rfl
  rw [hrange] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum
  have hc2 : prefixWeightBalancedCount n 3 2 = prefixWeightBalancedCount n 3 1 := by
    simpa using prefixWeightBalancedCount_complement n (s := 3) (t := 1) (by omega)
  have hc3 : prefixWeightBalancedCount n 3 3 = prefixWeightBalancedCount n 3 0 := by
    simpa using prefixWeightBalancedCount_complement n (s := 3) (t := 0) (by omega)
  omega

private lemma append_one_zero_zero_zero_lb_iff {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.append ![1, 0, 0, 0] x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧ (HasPrefixWeight 3 2 x ∨ HasPrefixWeight 3 3 x) := by
  refine isLocallyBalanced_six_one_append_prefix_iff hn ![1, 0, 0, 0] x _ fun h06 hb ↦ ?_
  have hb0 := hb ⟨0, by omega⟩; have hb1 := hb ⟨1, by omega⟩
  have hb2 := hb ⟨2, by omega⟩; have hb3 := hb ⟨3, by omega⟩
  have hb4 := hb ⟨4, by omega⟩; have hb5 := hb ⟨5, by omega⟩
  rw [hasPrefixWeight_iff_of_le (by omega : 3 ≤ n), hasPrefixWeight_iff_of_le (by omega : 3 ≤ n)]
  simp only [hammingNorm_fin3, Coding.wordSlice_apply, zero_add]
  have hw0 : hammingNorm (Coding.wordSlice (Fin.append ![1, 0, 0, 0] x) 0 6 (by omega)) =
      1 + bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw1 : hammingNorm (Coding.wordSlice (Fin.append ![1, 0, 0, 0] x) 1 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw2 : hammingNorm (Coding.wordSlice (Fin.append ![1, 0, 0, 0] x) 2 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw3 : hammingNorm (Coding.wordSlice (Fin.append ![1, 0, 0, 0] x) 3 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) := by
    simp [hammingNorm_fin6]
  constructor
  · intro hpre
    have h1 := hpre 1 (by omega) (by omega)
    rw [hw1] at h1
    omega
  · intro hwt i _ hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hw0]; omega
    · rw [hw1]; omega
    · rw [hw2]; omega
    · rw [hw3]; omega

/-- For `n ≥ 6`, `f_n = f_{n+4}(1000) + f_{n+4}(0111)`. -/
theorem sixOneCount_eq_prefix_four {n : ℕ} (hn : 6 ≤ n) :
    sixOneCount n = prefixBalancedCount (n + 4) 4 ![1, 0, 0, 0] +
      prefixBalancedCount (n + 4) 4 ![0, 1, 1, 1] := by
  have h1000 : prefixBalancedCount (n + 4) 4 ![1, 0, 0, 0] =
      prefixWeightBalancedCount n 3 2 + prefixWeightBalancedCount n 3 3 := by
    rw [Nat.add_comm n 4, card_prefixBalancedWords_append ![1, 0, 0, 0]
      (fun x ↦ HasPrefixWeight 3 2 x ∨ HasPrefixWeight 3 3 x)
      (append_one_zero_zero_zero_lb_iff hn)]
    simp_rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords]
    have hdisj : Disjoint
        ((Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight 3 2))
        ((Coding.locallyBalancedWords n 6 1).filter (HasPrefixWeight 3 3)) := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      simp only [Finset.mem_filter, hasPrefixWeight_iff] at hx2 hx3
      rcases hx2.2 with ⟨_, h2⟩
      rcases hx3.2 with ⟨_, h3⟩
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have h0111 : prefixBalancedCount (n + 4) 4 ![0, 1, 1, 1] =
      prefixBalancedCount (n + 4) 4 ![1, 0, 0, 0] := by
    have hcomp : (fun i : Fin 4 ↦ 1 - (![1, 0, 0, 0] : Fin 4 → ZMod 2) i) = ![0, 1, 1, 1] := by
      ext i
      fin_cases i <;> decide
    rw [← hcomp, prefixBalancedCount_complement]
  have hsum := sixOneCount_eq_sum_prefixWeight (n := n) (s := 3) (by omega)
  have hrange : Finset.range 4 = {0, 1, 2, 3} := rfl
  rw [hrange] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum
  have hc0 : prefixWeightBalancedCount n 3 0 = prefixWeightBalancedCount n 3 3 := by
    simpa using (prefixWeightBalancedCount_complement n (s := 3) (t := 0) (by omega)).symm
  have hc1 : prefixWeightBalancedCount n 3 1 = prefixWeightBalancedCount n 3 2 := by
    simpa using (prefixWeightBalancedCount_complement n (s := 3) (t := 1) (by omega)).symm
  omega

/-- Exact validity of the first prefix-extension identity at `n = 3` (`8 = 4 + 4`). -/
theorem sixOneCount_eq_prefix_three_at_three :
    sixOneCount 3 = prefixBalancedCount 6 3 ![0, 0, 0] + prefixBalancedCount 6 3 ![1, 1, 1] := by
  decide

/-- Exact validity of the first prefix-extension identity at `n = 4` (`16 = 8 + 8`). -/
theorem sixOneCount_eq_prefix_three_at_four :
    sixOneCount 4 = prefixBalancedCount 7 3 ![0, 0, 0] + prefixBalancedCount 7 3 ![1, 1, 1] := by
  decide

/-- Exact validity of the four-bit prefix-extension identity at `n = 3` (`8 = 4 + 4`). -/
theorem sixOneCount_eq_prefix_four_at_three :
    sixOneCount 3 = prefixBalancedCount 7 4 ![1, 0, 0, 0] +
      prefixBalancedCount 7 4 ![0, 1, 1, 1] := by
  decide

/-- Small-length representation of `prefixBalancedCount (p + n) p z` when `n < 6`. -/
lemma prefixBalancedCount_add_of_lt {p n : ℕ} (hn : n < 6) (z : Fin p → ZMod 2) :
    prefixBalancedCount (p + n) p z =
      ((Coding.locallyBalancedWords n 6 1).filter
        (fun x ↦ Coding.IsLocallyBalanced 6 1 (Fin.append z x))).card :=
  card_prefixBalancedWords_append z _ fun x ↦
    ⟨fun h ↦ ⟨Coding.isLocallyBalanced_of_lt hn x, h⟩, fun h ↦ h.2⟩

/-- Exact validity of the four-bit prefix-extension identity at `n = 4` (`16 = 8 + 8`). -/
theorem sixOneCount_eq_prefix_four_at_four :
    sixOneCount 4 = prefixBalancedCount 8 4 ![1, 0, 0, 0] +
      prefixBalancedCount 8 4 ![0, 1, 1, 1] := by
  rw [show (8 : ℕ) = 4 + 4 from rfl,
    prefixBalancedCount_add_of_lt (by decide : 4 < 6),
    prefixBalancedCount_add_of_lt (by decide : 4 < 6)]
  decide

/-- Counterexample at `n = 0` for `sixOneCount_eq_prefix_three` (`1 ≠ 1 + 1`). -/
theorem sixOneCount_ne_prefix_three_zero :
    sixOneCount 0 ≠ prefixBalancedCount 3 3 ![0, 0, 0] + prefixBalancedCount 3 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 1` for `sixOneCount_eq_prefix_three` (`2 ≠ 2 + 2`). -/
theorem sixOneCount_ne_prefix_three_one :
    sixOneCount 1 ≠ prefixBalancedCount 4 3 ![0, 0, 0] + prefixBalancedCount 4 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 2` for `sixOneCount_eq_prefix_three` (`4 ≠ 4 + 4`). -/
theorem sixOneCount_ne_prefix_three_two :
    sixOneCount 2 ≠ prefixBalancedCount 5 3 ![0, 0, 0] + prefixBalancedCount 5 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 5` for `sixOneCount_eq_prefix_three` (`32 ≠ 15 + 15`). -/
theorem sixOneCount_ne_prefix_three_five :
    sixOneCount 5 ≠ prefixBalancedCount 8 3 ![0, 0, 0] + prefixBalancedCount 8 3 ![1, 1, 1] := by
  rw [show (8 : ℕ) = 3 + 5 from rfl,
    prefixBalancedCount_add_of_lt (by decide : 5 < 6),
    prefixBalancedCount_add_of_lt (by decide : 5 < 6)]
  decide

/-- Counterexample at `n = 0` for `sixOneCount_eq_prefix_four` (`1 ≠ 1 + 1`). -/
theorem sixOneCount_ne_prefix_four_zero :
    sixOneCount 0 ≠ prefixBalancedCount 4 4 ![1, 0, 0, 0] +
      prefixBalancedCount 4 4 ![0, 1, 1, 1] := by
  decide

/-- Counterexample at `n = 1` for `sixOneCount_eq_prefix_four` (`2 ≠ 2 + 2`). -/
theorem sixOneCount_ne_prefix_four_one :
    sixOneCount 1 ≠ prefixBalancedCount 5 4 ![1, 0, 0, 0] +
      prefixBalancedCount 5 4 ![0, 1, 1, 1] := by
  decide

/-- Counterexample at `n = 2` for `sixOneCount_eq_prefix_four` (`4 ≠ 3 + 3`). -/
theorem sixOneCount_ne_prefix_four_two :
    sixOneCount 2 ≠ prefixBalancedCount 6 4 ![1, 0, 0, 0] +
      prefixBalancedCount 6 4 ![0, 1, 1, 1] := by
  decide

/-- Counterexample at `n = 5` for `sixOneCount_eq_prefix_four` (`32 ≠ 15 + 15`). -/
theorem sixOneCount_ne_prefix_four_five :
    sixOneCount 5 ≠ prefixBalancedCount 9 4 ![1, 0, 0, 0] +
      prefixBalancedCount 9 4 ![0, 1, 1, 1] := by
  rw [show (9 : ℕ) = 4 + 5 from rfl,
    prefixBalancedCount_add_of_lt (by decide : 5 < 6),
    prefixBalancedCount_add_of_lt (by decide : 5 < 6)]
  decide

/-- Counterexample witness at `n = 5` for the first prefix-extension identity: `00000` belongs
to `X_5(6, 1; 3, 0)`, while prepending `111` gives `11100000 ∉ Σ^8(6, 1)`. -/
theorem allZeros5_lemma1_counterexample_witness :
    (![0, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∈ prefixWeightBalancedWords 5 3 0 ∧
      (![1, 1, 1, 0, 0, 0, 0, 0] : Fin 8 → ZMod 2) ∉ Coding.locallyBalancedWords 8 6 1 := by
  decide

private lemma append_one_one_zero_lb_iff {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ZMod 2) :
    (Coding.IsLocallyBalanced 6 1 (Fin.append ![1, 1] x) ∧ HasWordPrefix ![0] x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧
        (HasWordPrefix ![0] x ∧ ¬ HasWordPrefix ![0, 1, 1, 1] x) := by
  rw [isLocallyBalanced_six_one_append_iff]
  constructor
  · rintro ⟨⟨hlb, hpre⟩, hx0⟩
    refine ⟨hlb, hx0, fun hx0111 ↦ ?_⟩
    have h0 := hpre 0 (by omega) (by omega)
    rw [hasWordPrefix_iff_of_le (by omega : 4 ≤ n)] at hx0111
    have hwt : hammingNorm (Coding.wordSlice (Fin.append ![1, 1] x) 0 6 (by omega)) = 5 := by
      have h0' : x ⟨0, by omega⟩ = 0 := by
        simpa [Coding.wordSlice_apply] using congr_fun hx0111 0
      have h1' : x ⟨1, by omega⟩ = 1 := by
        simpa [Coding.wordSlice_apply] using congr_fun hx0111 1
      have h2' : x ⟨2, by omega⟩ = 1 := by
        simpa [Coding.wordSlice_apply] using congr_fun hx0111 2
      have h3' : x ⟨3, by omega⟩ = 1 := by
        simpa [Coding.wordSlice_apply] using congr_fun hx0111 3
      simp [hammingNorm_fin6, h0', h1', h2', h3']
    omega
  · rintro ⟨hlb, hx0, hnot⟩
    refine ⟨⟨hlb, fun i _ hi ↦ ?_⟩, hx0⟩
    have h06 := (Coding.isLocallyBalanced_six_one_iff x).mp hlb 0 (by omega)
    simp only [hammingNorm_fin6, Coding.wordSlice_apply, zero_add] at h06
    rw [hasWordPrefix_iff_of_le (by omega : 1 ≤ n)] at hx0
    have hx0_val : x ⟨0, by omega⟩ = 0 := by
      simpa [Coding.wordSlice_apply] using congr_fun hx0 0
    have hb : ∀ k : Fin n, bitInd (x k) ≤ 1 := fun k ↦ bitInd_le_one (x k)
    have hb1 := hb ⟨1, by omega⟩; have hb2 := hb ⟨2, by omega⟩
    have hb3 := hb ⟨3, by omega⟩; have hb4 := hb ⟨4, by omega⟩; have hb5 := hb ⟨5, by omega⟩
    have hb0 : bitInd (x ⟨0, by omega⟩) = 0 := by simp [hx0_val]
    have hb123 : bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) ≤ 2 := by
      by_contra hgt
      have h1 : bitInd (x ⟨1, by omega⟩) = 1 := by omega
      have h2 : bitInd (x ⟨2, by omega⟩) = 1 := by omega
      have h3 : bitInd (x ⟨3, by omega⟩) = 1 := by omega
      apply hnot
      rw [hasWordPrefix_iff_of_le (by omega : 4 ≤ n)]
      ext j
      fin_cases j
      · simpa [Coding.wordSlice_apply] using hx0_val
      · simpa [Coding.wordSlice_apply] using h1
      · simpa [Coding.wordSlice_apply] using h2
      · simpa [Coding.wordSlice_apply] using h3
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hw0 : hammingNorm (Coding.wordSlice (Fin.append ![1, 1] x) 0 6 (by omega)) =
          2 + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
            bitInd (x ⟨3, by omega⟩) := by
        simp [hammingNorm_fin6, hb0]
      rw [hw0]; omega
    · have hw1 : hammingNorm (Coding.wordSlice (Fin.append ![1, 1] x) 1 6 (by omega)) =
          1 + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
            bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) := by
        simp [hammingNorm_fin6, hb0]
      rw [hw1]; omega

/-- For `n ≥ 6`, `f_{n+2}(110) = f_n(0) - f_n(0111)`. -/
theorem prefixBalancedCount_one_one_zero {n : ℕ} (hn : 6 ≤ n) :
    prefixBalancedCount (n + 2) 3 ![1, 1, 0] =
      prefixBalancedCount n 1 ![0] - prefixBalancedCount n 4 ![0, 1, 1, 1] := by
  have hsub : prefixBalancedWords n 4 ![0, 1, 1, 1] ⊆ prefixBalancedWords n 1 ![0] := by
    intro x hx
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 4 ≤ n)] at hx
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 1 ≤ n)]
    refine ⟨hx.1, ?_⟩
    ext j
    fin_cases j
    simpa [Coding.wordSlice_apply] using congr_fun hx.2 0
  have hsdiff :
      prefixBalancedCount n 1 ![0] - prefixBalancedCount n 4 ![0, 1, 1, 1] =
        ((Coding.locallyBalancedWords n 6 1).filter
          (fun x ↦ HasWordPrefix ![0] x ∧ ¬ HasWordPrefix ![0, 1, 1, 1] x)).card := by
    rw [prefixBalancedCount_def, prefixBalancedCount_def, ← Finset.card_sdiff_of_subset hsub]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, mem_prefixBalancedWords, Finset.mem_filter,
      Coding.mem_locallyBalancedWords]
    tauto
  rw [hsdiff, Nat.add_comm n 2, prefixBalancedCount_def]
  refine Finset.card_bij (fun y _ (j : Fin n) ↦ y ⟨2 + j.1, by omega⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 3 ≤ 2 + n)] at hy
    rcases hy with ⟨hlb, hz⟩
    set x : Fin n → ZMod 2 := fun j ↦ y ⟨2 + j.1, by omega⟩
    have happ : Fin.append ![1, 1] x = y := by
      ext i
      by_cases hi2 : i.1 < 2
      · have hj := congr_fun hz ⟨i.1, by omega⟩
        simp only [Coding.wordSlice_apply, zero_add] at hj
        have hidx : i = Fin.castAdd n ⟨i.1, hi2⟩ := Fin.ext rfl
        rw [hidx, Fin.append_left]
        change ![1, 1] ⟨i.1, hi2⟩ = y ⟨i.1, by omega⟩
        rw [hj]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hidx : i = Fin.natAdd 2 ⟨i.1 - 2, by omega⟩ := by ext; simp; omega
        rw [hidx, Fin.append_right]
        simp only [x]
        congr 1
    have hx0 : HasWordPrefix ![0] x := by
      rw [hasWordPrefix_iff_of_le (by omega : 1 ≤ n)]
      ext j
      fin_cases j
      have hj := congr_fun hz 2
      simpa [Coding.wordSlice_apply, x] using hj
    rw [← happ] at hlb
    have hx := (append_one_one_zero_lb_iff hn x).mp ⟨hlb, hx0⟩
    simp only [Finset.mem_filter, Coding.mem_locallyBalancedWords]
    exact ⟨hx.1, hx.2⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 3 ≤ 2 + n)] at hy₁ hy₂
    ext i
    by_cases hi2 : i.1 < 2
    · have h1 := congr_fun hy₁.2 ⟨i.1, by omega⟩
      have h2 := congr_fun hy₂.2 ⟨i.1, by omega⟩
      simp only [Coding.wordSlice_apply, zero_add] at h1 h2
      have hi_eq : (⟨i.1, by omega⟩ : Fin (2 + n)) = i := Fin.ext rfl
      rw [← hi_eq]
      exact h1.trans h2.symm
    · have h1 := congr_fun heq ⟨i.1 - 2, by omega⟩
      have hidx : (⟨2 + (i.1 - 2), by omega⟩ : Fin (2 + n)) = i := by
        ext; simp; omega
      simpa [hidx] using h1
  · intro x hx
    simp only [Finset.mem_filter, Coding.mem_locallyBalancedWords] at hx
    have hlb : Coding.IsLocallyBalanced 6 1 (Fin.append ![1, 1] x) :=
      ((append_one_one_zero_lb_iff hn x).mpr hx).1
    refine ⟨Fin.append ![1, 1] x, mem_prefixBalancedWords.mpr ⟨hlb, by omega, ?_⟩, ?_⟩
    · rw [hasWordPrefix_iff_of_le (by omega : 1 ≤ n)] at hx
      have hx0 : x ⟨0, by omega⟩ = 0 := by
        simpa [Coding.wordSlice_apply] using congr_fun hx.2.1 0
      ext j
      fin_cases j
      · rfl
      · rfl
      · simpa [Coding.wordSlice_apply] using hx0
    · ext j
      simp

/-- For `n ≥ 6`, `f_{n+2}(001) = f_n(1) - f_n(1000)`. -/
theorem prefixBalancedCount_zero_zero_one {n : ℕ} (hn : 6 ≤ n) :
    prefixBalancedCount (n + 2) 3 ![0, 0, 1] =
      prefixBalancedCount n 1 ![1] - prefixBalancedCount n 4 ![1, 0, 0, 0] := by
  have hc1 : prefixBalancedCount (n + 2) 3 ![0, 0, 1] =
      prefixBalancedCount (n + 2) 3 ![1, 1, 0] := by
    have h : (fun i : Fin 3 ↦ 1 - (![1, 1, 0] : Fin 3 → ZMod 2) i) = ![0, 0, 1] := by
      ext i; fin_cases i <;> decide
    rw [← h, prefixBalancedCount_complement]
  have hc2 : prefixBalancedCount n 1 ![1] = prefixBalancedCount n 1 ![0] := by
    have h : (fun i : Fin 1 ↦ 1 - (![0] : Fin 1 → ZMod 2) i) = ![1] := by
      ext i; fin_cases i; decide
    rw [← h, prefixBalancedCount_complement]
  have hc3 : prefixBalancedCount n 4 ![1, 0, 0, 0] = prefixBalancedCount n 4 ![0, 1, 1, 1] := by
    have h : (fun i : Fin 4 ↦ 1 - (![0, 1, 1, 1] : Fin 4 → ZMod 2) i) = ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> decide
    rw [← h, prefixBalancedCount_complement]
  rw [hc1, hc2, hc3]
  exact prefixBalancedCount_one_one_zero hn

/-- Counterexample witness at `n = 5` for the second prefix-extension identity: `00000` starts
with `0` and not `0111`, yet `1100000 ∉ Σ^7(6, 1)`. -/
theorem allZeros5_lemma2_counterexample_witness :
    (![0, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∈ prefixBalancedWords 5 1 ![0] ∧
      (![0, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∉ prefixBalancedWords 5 4 ![0, 1, 1, 1] ∧
      (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ∉ Coding.locallyBalancedWords 7 6 1 := by
  decide

/-- Counterexample at `n = 5` for `prefixBalancedCount_one_one_zero` (`13 ≠ 16 - 2`). -/
theorem prefixBalancedCount_one_one_zero_ne_five :
    prefixBalancedCount 7 3 ![1, 1, 0] ≠
      prefixBalancedCount 5 1 ![0] - prefixBalancedCount 5 4 ![0, 1, 1, 1] := by
  decide

/-- Counterexample at `n = 5` for `prefixBalancedCount_zero_zero_one` (`13 ≠ 16 - 2`). -/
theorem prefixBalancedCount_zero_zero_one_ne_five :
    prefixBalancedCount 7 3 ![0, 0, 1] ≠
      prefixBalancedCount 5 1 ![1] - prefixBalancedCount 5 4 ![1, 0, 0, 0] := by
  decide

private lemma append_zero_four_lb_iff {n : ℕ} (hn : 6 ≤ n) (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.append ![0, 0, 0, 0] x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧ HasWordPrefix ![1, 1] x := by
  refine isLocallyBalanced_six_one_append_prefix_iff hn ![0, 0, 0, 0] x _ fun h06 hb ↦ ?_
  have hb2 := hb ⟨2, by omega⟩; have hb3 := hb ⟨3, by omega⟩
  have hb4 := hb ⟨4, by omega⟩; have hb5 := hb ⟨5, by omega⟩
  have hw0 : hammingNorm (Coding.wordSlice (Fin.append ![0, 0, 0, 0] x) 0 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw1 : hammingNorm (Coding.wordSlice (Fin.append ![0, 0, 0, 0] x) 1 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw2 : hammingNorm (Coding.wordSlice (Fin.append ![0, 0, 0, 0] x) 2 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) := by
    simp [hammingNorm_fin6]
  have hw3 : hammingNorm (Coding.wordSlice (Fin.append ![0, 0, 0, 0] x) 3 6 (by omega)) =
      bitInd (x ⟨0, by omega⟩) + bitInd (x ⟨1, by omega⟩) + bitInd (x ⟨2, by omega⟩) +
        bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) := by
    simp [hammingNorm_fin6]
  rw [hasWordPrefix_iff_of_le (by omega : 2 ≤ n)]
  constructor
  · intro hpre
    have h0 := hpre 0 (by omega) (by omega)
    rw [hw0] at h0
    have hb0 := hb ⟨0, by omega⟩; have hb1 := hb ⟨1, by omega⟩
    have h1 : bitInd (x ⟨0, by omega⟩) = 1 := by omega
    have h2 : bitInd (x ⟨1, by omega⟩) = 1 := by omega
    ext j
    fin_cases j
    · simpa [Coding.wordSlice_apply] using h1
    · simpa [Coding.wordSlice_apply] using h2
  · intro hx11 i _ hi
    have h0' : x ⟨0, by omega⟩ = 1 := by
      simpa [Coding.wordSlice_apply] using congr_fun hx11 0
    have h1' : x ⟨1, by omega⟩ = 1 := by
      simpa [Coding.wordSlice_apply] using congr_fun hx11 1
    have hb0' : bitInd (x ⟨0, by omega⟩) = 1 := by simp [h0']
    have hb1' : bitInd (x ⟨1, by omega⟩) = 1 := by simp [h1']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hw0]; omega
    · rw [hw1]; omega
    · rw [hw2]; omega
    · rw [hw3]; omega

/-- For `n ≥ 6`, `f_{n+4}(0000) = f_n(11)`. -/
theorem prefixBalancedCount_zero_four {n : ℕ} (hn : 6 ≤ n) :
    prefixBalancedCount (n + 4) 4 ![0, 0, 0, 0] = prefixBalancedCount n 2 ![1, 1] := by
  rw [Nat.add_comm n 4, card_prefixBalancedWords_append ![0, 0, 0, 0]
    (HasWordPrefix ![1, 1]) (append_zero_four_lb_iff hn)]
  rfl

/-- For `n ≥ 6`, `f_{n+4}(1111) = f_n(00)`. -/
theorem prefixBalancedCount_one_four {n : ℕ} (hn : 6 ≤ n) :
    prefixBalancedCount (n + 4) 4 ![1, 1, 1, 1] = prefixBalancedCount n 2 ![0, 0] := by
  have hc1 : prefixBalancedCount (n + 4) 4 ![1, 1, 1, 1] =
      prefixBalancedCount (n + 4) 4 ![0, 0, 0, 0] := by
    have h : (fun i : Fin 4 ↦ 1 - (![0, 0, 0, 0] : Fin 4 → ZMod 2) i) = ![1, 1, 1, 1] := by
      ext i; fin_cases i <;> decide
    rw [← h, prefixBalancedCount_complement]
  have hc2 : prefixBalancedCount n 2 ![0, 0] = prefixBalancedCount n 2 ![1, 1] := by
    have h : (fun i : Fin 2 ↦ 1 - (![1, 1] : Fin 2 → ZMod 2) i) = ![0, 0] := by
      ext i; fin_cases i <;> decide
    rw [← h, prefixBalancedCount_complement]
  rw [hc1, hc2]
  exact prefixBalancedCount_zero_four hn

/-- Counterexample witness at `n = 5` for the third prefix-extension identity: `11111` starts
with `11` in `Σ^5(6, 1)`, while `000011111 ∉ Σ^9(6, 1)`. -/
theorem allOnes5_lemma3_counterexample_witness :
    (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2) ∈ prefixBalancedWords 5 2 ![1, 1] ∧
      (![0, 0, 0, 0, 1, 1, 1, 1, 1] : Fin 9 → ZMod 2) ∉ Coding.locallyBalancedWords 9 6 1 := by
  decide

/-- Counterexample at `n = 0` for `prefixBalancedCount_zero_four` (`1 ≠ 0`). -/
theorem prefixBalancedCount_zero_four_ne_zero :
    prefixBalancedCount 4 4 ![0, 0, 0, 0] ≠ prefixBalancedCount 0 2 ![1, 1] := by
  decide

/-- Counterexample at `n = 1` for `prefixBalancedCount_zero_four` (`2 ≠ 0`). -/
theorem prefixBalancedCount_zero_four_ne_one :
    prefixBalancedCount 5 4 ![0, 0, 0, 0] ≠ prefixBalancedCount 1 2 ![1, 1] := by
  decide

/-- Counterexample at `n = 5` for `prefixBalancedCount_zero_four` (`7 ≠ 8`). -/
theorem prefixBalancedCount_zero_four_ne_five :
    prefixBalancedCount 9 4 ![0, 0, 0, 0] ≠ prefixBalancedCount 5 2 ![1, 1] := by
  rw [show (9 : ℕ) = 4 + 5 from rfl, prefixBalancedCount_add_of_lt (by decide : 5 < 6)]
  decide

/-- Counterexample at `n = 0` for `prefixBalancedCount_one_four` (`1 ≠ 0`). -/
theorem prefixBalancedCount_one_four_ne_zero :
    prefixBalancedCount 4 4 ![1, 1, 1, 1] ≠ prefixBalancedCount 0 2 ![0, 0] := by
  decide

/-- Counterexample at `n = 1` for `prefixBalancedCount_one_four` (`2 ≠ 0`). -/
theorem prefixBalancedCount_one_four_ne_one :
    prefixBalancedCount 5 4 ![1, 1, 1, 1] ≠ prefixBalancedCount 1 2 ![0, 0] := by
  decide

/-- Counterexample at `n = 5` for `prefixBalancedCount_one_four` (`7 ≠ 8`). -/
theorem prefixBalancedCount_one_four_ne_five :
    prefixBalancedCount 9 4 ![1, 1, 1, 1] ≠ prefixBalancedCount 5 2 ![0, 0] := by
  rw [show (9 : ℕ) = 4 + 5 from rfl, prefixBalancedCount_add_of_lt (by decide : 5 < 6)]
  decide

private lemma append_bit_lb_iff {m : ℕ} (hm : 5 ≤ m) (b : ZMod 2) (x : Fin m → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.append ![b] x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧
        2 ≤ bitInd b + hammingNorm (Coding.wordSlice x 0 5 (by omega)) ∧
          bitInd b + hammingNorm (Coding.wordSlice x 0 5 (by omega)) ≤ 4 := by
  rw [isLocallyBalanced_six_one_append_iff]
  refine and_congr_right fun _ ↦ ?_
  have hw0 : hammingNorm (Coding.wordSlice (Fin.append ![b] x) 0 6 (by omega)) =
      bitInd b + hammingNorm (Coding.wordSlice x 0 5 (by omega)) := by
    simp [hammingNorm_fin6, hammingNorm_fin5]
    omega
  constructor
  · intro h
    have h0 := h 0 (by omega) (by omega)
    rwa [hw0] at h0
  · intro h i _ hi
    have hi0 : i = 0 := by omega
    subst hi0
    rwa [hw0]

private lemma sixOneCount_add_one_sub {m : ℕ} (hm : 6 ≤ m) :
    (sixOneCount (m + 1) : ℤ) - sixOneCount m =
      prefixWeightBalancedCount m 5 2 + prefixWeightBalancedCount m 5 3 := by
  have h1 : 1 ≤ 1 + m := by omega
  have hsum1 : sixOneCount (1 + m) =
      prefixBalancedCount (1 + m) 1 ![0] + prefixBalancedCount (1 + m) 1 ![1] := by
    rw [sixOneCount_def]
    simp_rw [prefixBalancedCount_def, prefixBalancedWords]
    have hdisj : Disjoint
        ((Coding.locallyBalancedWords (1 + m) 6 1).filter (HasWordPrefix ![0]))
        ((Coding.locallyBalancedWords (1 + m) 6 1).filter (HasWordPrefix ![1])) := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      simp only [Finset.mem_filter, hasWordPrefix_iff_of_le h1] at hy0 hy1
      have h0 : y ⟨0, by omega⟩ = 0 := by
        simpa [Coding.wordSlice_apply] using congr_fun hy0.2 0
      have h1' : y ⟨0, by omega⟩ = 1 := by
        simpa [Coding.wordSlice_apply] using congr_fun hy1.2 0
      rw [h0] at h1'
      exact absurd h1' (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, hasWordPrefix_iff_of_le h1]
    constructor
    · intro hy
      rcases Coding.zmod_two_eq_zero_or_one (y ⟨0, by omega⟩) with h0 | h1'
      · exact Or.inl ⟨hy, by ext j; fin_cases j; simpa [Coding.wordSlice_apply] using h0⟩
      · exact Or.inr ⟨hy, by ext j; fin_cases j; simpa [Coding.wordSlice_apply] using h1'⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have h0 : prefixBalancedCount (1 + m) 1 ![0] =
      prefixWeightBalancedCount m 5 2 + prefixWeightBalancedCount m 5 3 +
        prefixWeightBalancedCount m 5 4 := by
    rw [card_prefixBalancedWords_append ![0]
      (fun x ↦ HasPrefixWeight 5 2 x ∨ HasPrefixWeight 5 3 x ∨ HasPrefixWeight 5 4 x)
      (fun x ↦ by
        rw [append_bit_lb_iff (by omega) 0 x,
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m),
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m),
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m), bitInd_zero, Nat.zero_add]
        refine and_congr_right fun _ ↦ ?_
        omega)]
    simp_rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords]
    have hd23 : Disjoint
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 2))
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 3)) := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      simp only [Finset.mem_filter, hasPrefixWeight_iff_of_le (by omega : 5 ≤ m)] at hx2 hx3
      omega
    have hd234 : Disjoint
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 2) ∪
          (Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 3))
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 4)) := by
      rw [Finset.disjoint_left]
      intro x hx23 hx4
      simp only [Finset.mem_union, Finset.mem_filter,
        hasPrefixWeight_iff_of_le (by omega : 5 ≤ m)] at hx23 hx4
      rcases hx23 with ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
    rw [← Finset.card_union_of_disjoint hd23, ← Finset.card_union_of_disjoint hd234]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have h1c : prefixBalancedCount (1 + m) 1 ![1] =
      prefixWeightBalancedCount m 5 1 + prefixWeightBalancedCount m 5 2 +
        prefixWeightBalancedCount m 5 3 := by
    rw [card_prefixBalancedWords_append ![1]
      (fun x ↦ HasPrefixWeight 5 1 x ∨ HasPrefixWeight 5 2 x ∨ HasPrefixWeight 5 3 x)
      (fun x ↦ by
        rw [append_bit_lb_iff (by omega) 1 x,
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m),
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m),
          hasPrefixWeight_iff_of_le (by omega : 5 ≤ m), bitInd_one]
        refine and_congr_right fun _ ↦ ?_
        omega)]
    simp_rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords]
    have hd12 : Disjoint
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 1))
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 2)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, hasPrefixWeight_iff_of_le (by omega : 5 ≤ m)] at hx1 hx2
      omega
    have hd123 : Disjoint
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 1) ∪
          (Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 2))
        ((Coding.locallyBalancedWords m 6 1).filter (HasPrefixWeight 5 3)) := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      simp only [Finset.mem_union, Finset.mem_filter,
        hasPrefixWeight_iff_of_le (by omega : 5 ≤ m)] at hx12 hx3
      rcases hx12 with ⟨_, h1'⟩ | ⟨_, h2⟩ <;> omega
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hw50 : prefixWeightBalancedCount m 5 0 = 0 := by
    rw [prefixWeightBalancedCount_def, prefixWeightBalancedWords, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro x hx
    rw [Coding.mem_locallyBalancedWords] at hx
    have h06 := (Coding.isLocallyBalanced_six_one_iff x).mp hx 0 hm
    rw [hasPrefixWeight_iff_of_le (by omega : 5 ≤ m)]
    intro hwt
    have hwt6 : hammingNorm (Coding.wordSlice x 0 6 hm) =
        hammingNorm (Coding.wordSlice x 0 5 (by omega)) + bitInd (x ⟨5, by omega⟩) := by
      simp [hammingNorm_fin6, hammingNorm_fin5]
    have hb5 : bitInd (x ⟨5, by omega⟩) ≤ 1 := bitInd_le_one _
    omega
  have hw55 : prefixWeightBalancedCount m 5 5 = 0 := by
    have hc := prefixWeightBalancedCount_complement m (s := 5) (t := 0) (by omega)
    simpa [hw50] using hc
  have hsum_m := sixOneCount_eq_sum_prefixWeight (n := m) (s := 5) (by omega)
  have hrange : Finset.range 6 = {0, 1, 2, 3, 4, 5} := rfl
  rw [hrange] at hsum_m
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum_m
  rw [Nat.add_comm m 1, hsum1, h0, h1c]
  omega

private lemma hammingNorm_wordSlice_zero_succ {m s : ℕ} (y : Fin (1 + m) → ZMod 2)
    (hs : s + 1 ≤ 1 + m) :
    hammingNorm (Coding.wordSlice y 0 (s + 1) (by omega)) =
      bitInd (y ⟨0, by omega⟩) +
        hammingNorm (Coding.wordSlice (fun j : Fin m ↦ y ⟨1 + j.1, by omega⟩) 0 s (by omega)) := by
  rw [hammingNorm_eq_sum_bitInd, hammingNorm_eq_sum_bitInd, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Coding.wordSlice_apply, Nat.add_comm]

private lemma prefixWeightBalancedCount_succ {s m t : ℕ} (hs : s ≤ m) (ht1 : 1 ≤ t)
    (hlb_iff : ∀ (b : ZMod 2) (x : Fin m → ZMod 2),
      Coding.IsLocallyBalanced 6 1 x →
        bitInd b + hammingNorm (Coding.wordSlice x 0 s (by omega)) = t →
        Coding.IsLocallyBalanced 6 1 (Fin.append ![b] x)) :
    prefixWeightBalancedCount (1 + m) (s + 1) t =
      prefixWeightBalancedCount m s (t - 1) + prefixWeightBalancedCount m s t := by
  have hdisj : Disjoint (prefixWeightBalancedWords m s (t - 1))
      (prefixWeightBalancedWords m s t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_prefixWeightBalancedWords, hasPrefixWeight_iff_of_le hs] at hx1 hx2
    omega
  rw [prefixWeightBalancedCount_def, prefixWeightBalancedCount_def, prefixWeightBalancedCount_def,
    ← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun y _ (j : Fin m) ↦ y ⟨1 + j.1, by omega⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_prefixWeightBalancedWords, hasPrefixWeight_iff_of_le (by omega : s + 1 ≤ 1 + m)] at hy
    rcases hy with ⟨hlb, hwt⟩
    set x : Fin m → ZMod 2 := fun j ↦ y ⟨1 + j.1, by omega⟩
    have hx_lb : Coding.IsLocallyBalanced 6 1 x := by
      rw [Coding.isLocallyBalanced_six_one_iff]
      intro i hi
      have h1 := (Coding.isLocallyBalanced_six_one_iff y).mp hlb (1 + i) (by omega)
      have hslice : Coding.wordSlice y (1 + i) 6 (by omega) = Coding.wordSlice x i 6 hi := by
        ext j
        simp [Coding.wordSlice_apply, x, Nat.add_assoc]
      rwa [hslice] at h1
    have hwt_split : hammingNorm (Coding.wordSlice y 0 (s + 1) (by omega)) =
        bitInd (y ⟨0, by omega⟩) + hammingNorm (Coding.wordSlice x 0 s (by omega)) :=
      hammingNorm_wordSlice_zero_succ y (by omega : s + 1 ≤ 1 + m)
    rw [Finset.mem_union, mem_prefixWeightBalancedWords, mem_prefixWeightBalancedWords,
      hasPrefixWeight_iff_of_le hs, hasPrefixWeight_iff_of_le hs]
    rcases Coding.zmod_two_eq_zero_or_one (y ⟨0, by omega⟩) with hy0 | hy1
    · have hb0 : bitInd (y ⟨0, by omega⟩) = 0 := by rw [hy0]; rfl
      exact Or.inr ⟨hx_lb, by omega⟩
    · have hb1 : bitInd (y ⟨0, by omega⟩) = 1 := by rw [hy1]; rfl
      exact Or.inl ⟨hx_lb, by omega⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_prefixWeightBalancedWords,
      hasPrefixWeight_iff_of_le (by omega : s + 1 ≤ 1 + m)] at hy₁ hy₂
    ext i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have h1 := congr_arg (fun f : Fin m → ZMod 2 ↦
          hammingNorm (Coding.wordSlice f 0 s (by omega))) heq
      have hs1 := hammingNorm_wordSlice_zero_succ y₁ (by omega : s + 1 ≤ 1 + m)
      have hs2 := hammingNorm_wordSlice_zero_succ y₂ (by omega : s + 1 ≤ 1 + m)
      rcases Coding.zmod_two_eq_zero_or_one (y₁ ⟨0, by omega⟩) with ha | ha <;>
        rcases Coding.zmod_two_eq_zero_or_one (y₂ ⟨0, by omega⟩) with hb | hb
      · exact ha.trans hb.symm
      · exfalso; rw [ha, bitInd_zero] at hs1; rw [hb, bitInd_one] at hs2; omega
      · exfalso; rw [ha, bitInd_one] at hs1; rw [hb, bitInd_zero] at hs2; omega
      · exact ha.trans hb.symm
    · have h1 := congr_fun heq ⟨i.1 - 1, by omega⟩
      have hidx : (⟨1 + (i.1 - 1), by omega⟩ : Fin (1 + m)) = i := by
        ext; simp; omega
      simpa [hidx] using h1
  · intro x hx
    rw [Finset.mem_union, mem_prefixWeightBalancedWords, mem_prefixWeightBalancedWords,
      hasPrefixWeight_iff_of_le hs, hasPrefixWeight_iff_of_le hs] at hx
    rcases hx with ⟨hlb, hwt⟩ | ⟨hlb, hwt⟩
    · have hwt1 : bitInd 1 + hammingNorm (Coding.wordSlice x 0 s (by omega)) = t := by
        rw [bitInd_one]; omega
      refine ⟨Fin.append ![1] x, mem_prefixWeightBalancedWords.mpr ⟨hlb_iff 1 x hlb hwt1,
          (hasPrefixWeight_iff_of_le (by omega : s + 1 ≤ 1 + m)).mpr ?_⟩, ?_⟩
      · rw [hammingNorm_wordSlice_zero_succ _ (by omega)]
        have h0 : Fin.append ![1] x ⟨0, by omega⟩ = 1 := rfl
        have htail : (fun j : Fin m ↦ Fin.append ![1] x ⟨1 + j.1, by omega⟩) = x := by
          ext j; simp
        rw [h0, htail, bitInd_one]
        omega
      · ext j; simp
    · have hwt0 : bitInd 0 + hammingNorm (Coding.wordSlice x 0 s (by omega)) = t := by
        rw [bitInd_zero]; omega
      refine ⟨Fin.append ![0] x, mem_prefixWeightBalancedWords.mpr ⟨hlb_iff 0 x hlb hwt0,
          (hasPrefixWeight_iff_of_le (by omega : s + 1 ≤ 1 + m)).mpr ?_⟩, ?_⟩
      · rw [hammingNorm_wordSlice_zero_succ _ (by omega)]
        have h0 : Fin.append ![0] x ⟨0, by omega⟩ = 0 := rfl
        have htail : (fun j : Fin m ↦ Fin.append ![0] x ⟨1 + j.1, by omega⟩) = x := by
          ext j; simp
        rw [h0, htail, bitInd_zero]
        omega
      · ext j; simp

/-- For `n ≥ 4`,
`f_{n+3} - f_{n+2} - f_{n+1} - f_n = -f_{n+1}(0000) - f_{n+1}(1111) - f_n(000) - f_n(111)`. -/
theorem sixOneCount_recurrence_diff {n : ℕ} (hn : 4 ≤ n) :
    (sixOneCount (n + 3) : ℤ) - sixOneCount (n + 2) - sixOneCount (n + 1) - sixOneCount n =
      -(prefixBalancedCount (n + 1) 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount (n + 1) 4 ![1, 1, 1, 1] -
        prefixBalancedCount n 3 ![0, 0, 0] -
        prefixBalancedCount n 3 ![1, 1, 1] := by
  have hdiff1 := sixOneCount_add_one_sub (m := n + 2) (by omega)
  have h23 : n + 2 + 1 = n + 3 := rfl
  rw [h23] at hdiff1
  have hw52 : prefixWeightBalancedCount (n + 2) 5 2 =
      prefixWeightBalancedCount (n + 1) 4 1 + prefixWeightBalancedCount (n + 1) 4 2 := by
    rw [Nat.add_comm (n + 1) 1]
    refine prefixWeightBalancedCount_succ (s := 4) (m := n + 1) (t := 2) (by omega) (by omega) ?_
    intro b x hx hwt
    rw [append_bit_lb_iff (by omega)]
    have hb : bitInd b ≤ 1 := bitInd_le_one b
    have h4 : bitInd (x ⟨4, by omega⟩) ≤ 1 := bitInd_le_one _
    have hwt5 : hammingNorm (Coding.wordSlice x 0 5 (by omega)) =
        hammingNorm (Coding.wordSlice x 0 4 (by omega)) + bitInd (x ⟨4, by omega⟩) := by
      simp [hammingNorm_fin5, hammingNorm_fin4]
    exact ⟨hx, by omega, by omega⟩
  have hw53 : prefixWeightBalancedCount (n + 2) 5 3 =
      prefixWeightBalancedCount (n + 1) 4 2 + prefixWeightBalancedCount (n + 1) 4 3 := by
    have hc1 : prefixWeightBalancedCount (n + 2) 5 3 = prefixWeightBalancedCount (n + 2) 5 2 := by
      simpa using prefixWeightBalancedCount_complement (n + 2) (s := 5) (t := 2) (by omega)
    have hc2 : prefixWeightBalancedCount (n + 1) 4 3 = prefixWeightBalancedCount (n + 1) 4 1 := by
      simpa using prefixWeightBalancedCount_complement (n + 1) (s := 4) (t := 1) (by omega)
    omega
  have hw42 : prefixWeightBalancedCount (n + 1) 4 2 =
      prefixWeightBalancedCount n 3 1 + prefixWeightBalancedCount n 3 2 := by
    rw [Nat.add_comm n 1]
    refine prefixWeightBalancedCount_succ (s := 3) (m := n) (t := 2) (by omega) (by omega) ?_
    intro b x hx hwt
    by_cases hn4 : n = 4
    · subst hn4
      exact Coding.isLocallyBalanced_of_lt (by omega) _
    · have hn5 : 5 ≤ n := by omega
      rw [append_bit_lb_iff hn5]
      have hb : bitInd b ≤ 1 := bitInd_le_one b
      have h3 : bitInd (x ⟨3, by omega⟩) ≤ 1 := bitInd_le_one _
      have h4 : bitInd (x ⟨4, by omega⟩) ≤ 1 := bitInd_le_one _
      have hwt5 : hammingNorm (Coding.wordSlice x 0 5 (by omega)) =
          hammingNorm (Coding.wordSlice x 0 3 (by omega)) +
            bitInd (x ⟨3, by omega⟩) + bitInd (x ⟨4, by omega⟩) := by
        simp [hammingNorm_fin5, hammingNorm_fin3]
      exact ⟨hx, by omega, by omega⟩
  have hsum4 := sixOneCount_eq_sum_prefixWeight (n := n + 1) (s := 4) (by omega)
  have hr4 : Finset.range 5 = {0, 1, 2, 3, 4} := rfl
  rw [hr4] at hsum4
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum4
  have hsum3 := sixOneCount_eq_sum_prefixWeight (n := n) (s := 3) (by omega)
  have hr3 : Finset.range 4 = {0, 1, 2, 3} := rfl
  rw [hr3] at hsum3
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum3
  have hz40 : prefixWeightBalancedCount (n + 1) 4 0 =
      prefixBalancedCount (n + 1) 4 ![0, 0, 0, 0] := by
    rw [prefixWeightBalancedCount_zero_eq (by omega)]
    congr 1; ext i; fin_cases i <;> rfl
  have hz44 : prefixWeightBalancedCount (n + 1) 4 4 =
      prefixBalancedCount (n + 1) 4 ![1, 1, 1, 1] := by
    rw [prefixWeightBalancedCount_self_eq (by omega)]
    congr 1; ext i; fin_cases i <;> rfl
  have hz30 : prefixWeightBalancedCount n 3 0 = prefixBalancedCount n 3 ![0, 0, 0] := by
    rw [prefixWeightBalancedCount_zero_eq (by omega)]
    congr 1; ext i; fin_cases i <;> rfl
  have hz33 : prefixWeightBalancedCount n 3 3 = prefixBalancedCount n 3 ![1, 1, 1] := by
    rw [prefixWeightBalancedCount_self_eq (by omega)]
    congr 1; ext i; fin_cases i <;> rfl
  zify at hw52 hw53 hw42 hsum4 hsum3 hz40 hz44 hz30 hz33
  omega

/-- Counterexample at `n = 0` for `sixOneCount_recurrence_diff` (`1 ≠ 0`). -/
theorem sixOneCount_recurrence_diff_ne_zero :
    (sixOneCount 3 : ℤ) - sixOneCount 2 - sixOneCount 1 - sixOneCount 0 ≠
      -(prefixBalancedCount 1 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount 1 4 ![1, 1, 1, 1] -
        prefixBalancedCount 0 3 ![0, 0, 0] -
        prefixBalancedCount 0 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 1` for `sixOneCount_recurrence_diff` (`2 ≠ 0`). -/
theorem sixOneCount_recurrence_diff_ne_one :
    (sixOneCount 4 : ℤ) - sixOneCount 3 - sixOneCount 2 - sixOneCount 1 ≠
      -(prefixBalancedCount 2 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount 2 4 ![1, 1, 1, 1] -
        prefixBalancedCount 1 3 ![0, 0, 0] -
        prefixBalancedCount 1 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 2` for `sixOneCount_recurrence_diff` (`4 ≠ 0`). -/
theorem sixOneCount_recurrence_diff_ne_two :
    (sixOneCount 5 : ℤ) - sixOneCount 4 - sixOneCount 3 - sixOneCount 2 ≠
      -(prefixBalancedCount 3 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount 3 4 ![1, 1, 1, 1] -
        prefixBalancedCount 2 3 ![0, 0, 0] -
        prefixBalancedCount 2 3 ![1, 1, 1] := by
  decide

/-- Counterexample at `n = 3` for `sixOneCount_recurrence_diff` (`-6 ≠ -4`). -/
theorem sixOneCount_recurrence_diff_ne_three :
    (sixOneCount 6 : ℤ) - sixOneCount 5 - sixOneCount 4 - sixOneCount 3 ≠
      -(prefixBalancedCount 4 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount 4 4 ![1, 1, 1, 1] -
        prefixBalancedCount 3 3 ![0, 0, 0] -
        prefixBalancedCount 3 3 ![1, 1, 1] := by
  decide

end PrefixExtensionIdentities

end Papers.arxiv_2201_12238

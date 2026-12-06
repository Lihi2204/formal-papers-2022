/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleSpace
public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.SubwordComplexity

/-!
# Core Definitions on Finite Words, Squares, Rational Periods, and Graph Cycle Vectors

Formalizes the foundational definitions of Section 2 of S. Brlek and S. Li, *"On the number of
squares in a finite word"* (`arXiv:2204.10204v2`,
`Introduction.tex`): word alphabets, contiguous factors, factor
complexity, cyclic conjugates, squares, primitive factors, rational periods, and unsigned edge-visit
cycle vectors on multigraphs.

## Main declarations

* `Papers.arxiv_2204_10204.wordAlphabet`, `Papers.arxiv_2204_10204.wordFactors`,
  `Papers.arxiv_2204_10204.wordFactorsOfLength`, `Papers.arxiv_2204_10204.wordComplexity`
* `Papers.arxiv_2204_10204.wordConjPrefix`, `Papers.arxiv_2204_10204.wordConjSuffix`,
  `Papers.arxiv_2204_10204.wordConj`, `Papers.arxiv_2204_10204.conjugacyClass_eq_image_wordConj`
* `Papers.arxiv_2204_10204.IsSquareWord`, `Papers.arxiv_2204_10204.wordSquares`,
  `Papers.arxiv_2204_10204.wordNonemptySquares`, `Papers.arxiv_2204_10204.wordSquareCount`,
  `Papers.arxiv_2204_10204.wordPrimitiveFactors`, `Papers.arxiv_2204_10204.IsRationalPeriod`,
  `Papers.arxiv_2204_10204.isRationalPeriod_witness`
* `Papers.arxiv_2204_10204.unsignedCycleVector`,
  `Papers.arxiv_2204_10204.walkChain_eq_unsignedCycleVector`

## Source correspondence

Corresponds to `Introduction.tex` (Section 2):
* Word alphabet, factors, and complexity (`Introduction.tex:72-74`) — `wordAlphabet`,
  `wordFactors`, `wordFactorsOfLength`, `wordComplexity`.
* Conjugacy and cyclic decompositions (`Introduction.tex:77-80`) — `wordConjPrefix`,
  `wordConjSuffix`, `wordConj`, `conjugacyClass_eq_image_wordConj`.
* Powers, squares, primitivity, and rational periods (`Introduction.tex:82-83`) — `IsSquareWord`,
  `wordSquares`, `wordNonemptySquares`, `wordSquareCount`, `wordPrimitiveFactors`,
  `isPrimitive_iff_not_power`, `IsRationalPeriod`.
* Graph unsigned cycle vectors (`Introduction.tex:113`) — `unsignedCycleVector`,
  `walkChain_eq_unsignedCycleVector`.
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Word Alphabet, Factors, Complexity, and Conjugacy -/

section WordBasics

variable {α : Type*}

/-- The alphabet $\mathrm{Alph}(w)$ of distinct letters occurring in a finite word `w : List α`. -/
def wordAlphabet (w : List α) : Set α := {a : α | a ∈ w}

/-- Unfolding characterization of `wordAlphabet`. -/
theorem wordAlphabet_def (w : List α) : wordAlphabet w = {a : α | a ∈ w} := by rfl

@[simp, grind =]
theorem mem_wordAlphabet {w : List α} {a : α} : a ∈ wordAlphabet w ↔ a ∈ w := by rfl

/-- `wordAlphabet w` is finite for every finite word `w`. -/
theorem finite_wordAlphabet (w : List α) : (wordAlphabet w).Finite := by
  classical
  have h : wordAlphabet w = (w.toFinset : Set α) := by ext a; simp
  rw [h]; exact w.toFinset.finite_toSet

/-- Over a decidable alphabet, `(wordAlphabet w).ncard = w.toFinset.card`. -/
theorem wordAlphabet_ncard_eq_card_toFinset [DecidableEq α] (w : List α) :
    (wordAlphabet w).ncard = w.toFinset.card := by
  have h : wordAlphabet w = (w.toFinset : Set α) := by ext a; simp
  rw [h, Set.ncard_coe_finset]

/-- The alphabet cardinality `(wordAlphabet w).ncard` never exceeds `w.length`. -/
theorem wordAlphabet_ncard_le_length (w : List α) : (wordAlphabet w).ncard ≤ w.length := by
  classical
  rw [wordAlphabet_ncard_eq_card_toFinset]; exact toFinset_card_le w

/-- The set $\mathrm{Fac}(w)$ of all contiguous factors of `w : List α`. -/
def wordFactors (w : List α) : Set (List α) := {u : List α | u <:+: w}

/-- Unfolding characterization of `wordFactors`. -/
theorem wordFactors_def (w : List α) : wordFactors w = {u : List α | u <:+: w} := by rfl

@[simp, grind =]
theorem mem_wordFactors {w u : List α} : u ∈ wordFactors w ↔ u <:+: w := by rfl

/-- Every finite word has only finitely many contiguous factors. -/
theorem finite_wordFactors (w : List α) : (wordFactors w).Finite := by
  refine (Set.finite_range fun p : Fin (w.length + 1) × Fin (w.length + 1) ↦
    (w.drop p.1.1).take p.2.1).subset ?_
  rintro u ⟨s, t, hst⟩
  have hsum : s.length + (u.length + t.length) = w.length := by
    have := congrArg length hst; simpa [length_append] using this
  refine ⟨(⟨s.length, by omega⟩, ⟨u.length, by omega⟩), ?_⟩
  dsimp only
  rw [← hst, append_assoc, drop_left, take_left]

/-- The set $L_w(i)$ of length-`i` factors of `w : List α`. -/
def wordFactorsOfLength (w : List α) (i : ℕ) : Set (List α) :=
  {u : List α | u <:+: w ∧ u.length = i}

/-- Unfolding characterization of `wordFactorsOfLength`. -/
theorem wordFactorsOfLength_def (w : List α) (i : ℕ) :
    wordFactorsOfLength w i = {u : List α | u <:+: w ∧ u.length = i} := by rfl

@[simp, grind =]
theorem mem_wordFactorsOfLength {w : List α} {i : ℕ} {u : List α} :
    u ∈ wordFactorsOfLength w i ↔ u <:+: w ∧ u.length = i := by rfl

/-- Over a decidable alphabet, `wordFactorsOfLength w i` agrees with `(w.subwordSet i : Set _)`. -/
theorem wordFactorsOfLength_eq_subwordSet [DecidableEq α] (w : List α) (i : ℕ) :
    wordFactorsOfLength w i = (w.subwordSet i : Set (List α)) := by
  ext u; simp only [mem_wordFactorsOfLength, Finset.mem_coe, mem_subwordSet]

/-- For every `i`, `wordFactorsOfLength w i` is finite. -/
theorem finite_wordFactorsOfLength (w : List α) (i : ℕ) : (wordFactorsOfLength w i).Finite :=
  (finite_wordFactors w).subset fun _ h ↦ h.1

/-- The factor complexity $C_w(i) = |L_w(i)|$ of `w : List α` at length `i`. -/
noncomputable def wordComplexity (w : List α) (i : ℕ) : ℕ :=
  (wordFactorsOfLength w i).ncard

/-- Unfolding characterization of `wordComplexity`. -/
theorem wordComplexity_def (w : List α) (i : ℕ) :
    wordComplexity w i = (wordFactorsOfLength w i).ncard := by rfl

/-- Over a decidable alphabet, `wordComplexity w i` agrees with `w.subwordComplexity i`. -/
theorem wordComplexity_eq_subwordComplexity [DecidableEq α] (w : List α) (i : ℕ) :
    wordComplexity w i = w.subwordComplexity i := by
  rw [wordComplexity_def, wordFactorsOfLength_eq_subwordSet, Set.ncard_coe_finset,
    subwordComplexity_def]

@[simp]
theorem wordComplexity_zero (w : List α) : wordComplexity w 0 = 1 := by
  have h : wordFactorsOfLength w 0 = {[]} := by
    ext u; simp only [mem_wordFactorsOfLength, Set.mem_singleton_iff, length_eq_zero_iff]
    exact ⟨And.right, fun hu ↦ ⟨hu ▸ List.nil_infix, hu⟩⟩
  rw [wordComplexity_def, h, Set.ncard_singleton]

/-- Length-`1` factor complexity of `w` equals `(wordAlphabet w).ncard`. -/
theorem wordComplexity_one_eq_ncard_alphabet (w : List α) :
    wordComplexity w 1 = (wordAlphabet w).ncard := by
  classical
  have hbij : wordFactorsOfLength w 1 = (fun a : α ↦ [a]) '' wordAlphabet w := by
    ext u; simp only [mem_wordFactorsOfLength, Set.mem_image, mem_wordAlphabet]
    constructor
    · rintro ⟨hu, hlen⟩; obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hlen
      exact ⟨a, hu.subset (by simp), rfl⟩
    · rintro ⟨a, ha, rfl⟩; obtain ⟨s, t, hst⟩ := List.append_of_mem ha
      exact ⟨⟨s, t, by simpa using hst.symm⟩, rfl⟩
  rw [wordComplexity_def, hbij, Set.ncard_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)]

/-- Factors strictly longer than `w` do not exist, so `wordComplexity w i = 0` when
`w.length < i`. -/
theorem wordComplexity_eq_zero_of_lt {w : List α} {i : ℕ} (hi : w.length < i) :
    wordComplexity w i = 0 := by
  have h : wordFactorsOfLength w i = ∅ := by
    ext u; simp only [mem_wordFactorsOfLength, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu, rfl⟩; exact absurd hu.length_le (Nat.not_le_of_gt hi)
  rw [wordComplexity_def, h, Set.ncard_empty]

/-- Stepwise complexity inequality `wordComplexity w i ≤ wordComplexity w (i + 1) + 1`. -/
theorem wordComplexity_le_succ (w : List α) (i : ℕ) :
    wordComplexity w i ≤ wordComplexity w (i + 1) + 1 := by
  classical
  rw [wordComplexity_eq_subwordComplexity, wordComplexity_eq_subwordComplexity,
    Tuple.listSubwordComplexity_eq_subwordComplexity_get,
    Tuple.listSubwordComplexity_eq_subwordComplexity_get]
  exact Tuple.subwordComplexity_le_succ i w.get

/-- Prefix component $w_p(i) = w_1 \cdots w_{i-1}$ (`[]` when `i ≤ 1`) of `w : List α`. -/
def wordConjPrefix (w : List α) (i : ℕ) : List α := w.take (i - 1)

/-- Suffix component $w_s(i) = w_i \cdots w_{|w|}$ (`w` when `i ≤ 1`) of `w : List α`. -/
def wordConjSuffix (w : List α) (i : ℕ) : List α := w.drop (i - 1)

/-- The `i`-th cyclic conjugate $w(i) = w_s(i) w_p(i)$ of `w : List α`. -/
def wordConj (w : List α) (i : ℕ) : List α := wordConjSuffix w i ++ wordConjPrefix w i

/-- Unfolding characterization of `wordConjPrefix`. -/
theorem wordConjPrefix_def (w : List α) (i : ℕ) : wordConjPrefix w i = w.take (i - 1) := by rfl

/-- Unfolding characterization of `wordConjSuffix`. -/
theorem wordConjSuffix_def (w : List α) (i : ℕ) : wordConjSuffix w i = w.drop (i - 1) := by rfl

/-- Unfolding characterization of `wordConj`. -/
theorem wordConj_def (w : List α) (i : ℕ) :
    wordConj w i = wordConjSuffix w i ++ wordConjPrefix w i := by rfl

@[simp] theorem wordConjPrefix_one (w : List α) : wordConjPrefix w 1 = [] := by
  simp [wordConjPrefix_def]

@[simp] theorem wordConjSuffix_one (w : List α) : wordConjSuffix w 1 = w := by
  simp [wordConjSuffix_def]

@[simp] theorem wordConj_one (w : List α) : wordConj w 1 = w := by
  simp [wordConj_def]

/-- Reassembling `wordConjPrefix w i ++ wordConjSuffix w i` recovers `w`. -/
theorem wordConjPrefix_append_wordConjSuffix (w : List α) (i : ℕ) :
    wordConjPrefix w i ++ wordConjSuffix w i = w :=
  take_append_drop (i - 1) w

@[simp]
theorem length_wordConj (w : List α) (i : ℕ) : (wordConj w i).length = w.length := by
  rw [wordConj_def, wordConjSuffix_def, wordConjPrefix_def, length_append,
    Nat.add_comm, ← length_append, take_append_drop]

/-- For `i - 1 ≤ w.length`, `wordConj w i = w.rotate (i - 1)`. -/
theorem wordConj_eq_rotate {w : List α} {i : ℕ} (hi : i - 1 ≤ w.length) :
    wordConj w i = w.rotate (i - 1) := by
  rw [wordConj_def, wordConjSuffix_def, wordConjPrefix_def, rotate_eq_drop_append_take hi]

/-- Every `wordConj w i` is cyclic-conjugate to `w`. -/
theorem wordConj_isRotated (w : List α) (i : ℕ) : wordConj w i ~r w := by
  rw [wordConj_def, wordConjSuffix_def, wordConjPrefix_def]
  exact isRotated_iff_exists_append.mpr
    ⟨w.drop (i - 1), w.take (i - 1), rfl, (take_append_drop (i - 1) w).symm⟩

/-- For nonempty `w`, its conjugacy class `[w]` equals `wordConj w '' Set.Icc 1 w.length`. -/
theorem conjugacyClass_eq_image_wordConj {w : List α} (hw : w ≠ []) :
    {u : List α | u ~r w} = wordConj w '' Set.Icc 1 w.length := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  refine ⟨fun hu ↦ ?_, fun ⟨i, _, hi⟩ ↦ hi ▸ wordConj_isRotated w i⟩
  obtain ⟨k, hk⟩ := hu.symm
  have hpos : 0 < w.length := length_pos_of_ne_nil hw
  refine ⟨k % w.length + 1, ⟨Nat.succ_pos _, Nat.mod_lt k hpos⟩, ?_⟩
  have hle : k % w.length + 1 - 1 ≤ w.length := by
    rw [Nat.add_sub_cancel]; exact (Nat.mod_lt k hpos).le
  rw [wordConj_eq_rotate hle, Nat.add_sub_cancel, rotate_mod, hk]

/-- On `Set.Icc 1 w.length`, `wordConj w` is injective whenever `w` is primitive. -/
theorem wordConj_injOn_Icc {w : List α} (hw : w.IsPrimitive) :
    Set.InjOn (wordConj w) (Set.Icc 1 w.length) := by
  intro i hi j hj heq
  rw [Set.mem_Icc] at hi hj
  rw [wordConj_eq_rotate (by omega), wordConj_eq_rotate (by omega)] at heq
  have hnod := List.nodup_iff_injective_getElem.mp hw.nodup_map_range_rotate
  have hinj := Fin.ext_iff.mp (@hnod ⟨i - 1, by simp; omega⟩ ⟨j - 1, by simp; omega⟩
    (by simpa using heq))
  dsimp at hinj; omega

end WordBasics

/-! ### 2. Squares, Primitive Factors, and Rational Periods -/

section SquaresAndRationalPowers

variable {α : Type*}

/-- Predicate asserting that `u : List α` is a square `v ++ v`. -/
def IsSquareWord (u : List α) : Prop := ∃ v : List α, u = v ++ v

/-- Unfolding characterization of `IsSquareWord`. -/
theorem isSquareWord_def (u : List α) : IsSquareWord u ↔ ∃ v : List α, u = v ++ v := by rfl

@[simp, grind =]
theorem isSquareWord_iff {u : List α} : IsSquareWord u ↔ ∃ v : List α, u = v ++ v := by rfl

/-- Equivalence between `IsSquareWord u` and `∃ v, u = v.wordPow 2`. -/
theorem isSquareWord_iff_exists_wordPow {u : List α} :
    IsSquareWord u ↔ ∃ v : List α, u = v.wordPow 2 := by
  simp [isSquareWord_iff, wordPow_succ, wordPow_zero]

/-- Every square word has even length. -/
theorem IsSquareWord.even_length {u : List α} (hu : IsSquareWord u) : Even u.length := by
  obtain ⟨v, rfl⟩ := hu; exact ⟨v.length, length_append⟩

/-- The empty word `[]` is a square. -/
theorem isSquareWord_nil : IsSquareWord ([] : List α) := ⟨[], rfl⟩

/-- Every nonempty square `u` equals `v.wordPow (2 * n)` for some primitive `v` and `1 ≤ n`. -/
theorem IsSquareWord.exists_isPrimitive_wordPow_two_mul {u : List α} (hu : IsSquareWord u)
    (hne : u ≠ []) : ∃ v : List α, v.IsPrimitive ∧ ∃ n : ℕ, 1 ≤ n ∧ u = v.wordPow (2 * n) := by
  obtain ⟨y, rfl⟩ := hu
  have hy : y ≠ [] := fun hnil ↦ by subst hnil; exact hne rfl
  obtain ⟨n, hn, hy_pow⟩ := wordPow_primitiveRoot hy
  refine ⟨y.primitiveRoot, primitiveRoot_isPrimitive hy, n, hn, ?_⟩
  conv_lhs => rw [← hy_pow]
  rw [two_mul, wordPow_add]

/-- A finite word is primitive if and only if it is nonempty and not an integer power `u^k` with
`2 ≤ k`. -/
theorem isPrimitive_iff_not_power {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ ¬ ∃ (u : List α) (k : ℕ), 2 ≤ k ∧ w = u.wordPow k :=
  isPrimitive_iff_not_exists_wordPow

/-- The set of all square factors of `w : List α`. -/
def wordSquares (w : List α) : Set (List α) := {u : List α | u <:+: w ∧ IsSquareWord u}

/-- The set of all nonempty square factors of `w : List α`. -/
def wordNonemptySquares (w : List α) : Set (List α) :=
  {u : List α | u <:+: w ∧ IsSquareWord u ∧ u ≠ []}

/-- The number `S(w)` of distinct square factors of `w : List α`. -/
noncomputable def wordSquareCount (w : List α) : ℕ := (wordSquares w).ncard

/-- The set $\mathrm{Prim}(w)$ of primitive factors of `w : List α`. -/
def wordPrimitiveFactors (w : List α) : Set (List α) :=
  {u : List α | u <:+: w ∧ u.IsPrimitive}

/-- Unfolding characterization of `wordSquares`. -/
theorem wordSquares_def (w : List α) :
    wordSquares w = {u : List α | u <:+: w ∧ IsSquareWord u} := by rfl

/-- Unfolding characterization of `wordNonemptySquares`. -/
theorem wordNonemptySquares_def (w : List α) :
    wordNonemptySquares w = {u : List α | u <:+: w ∧ IsSquareWord u ∧ u ≠ []} := by rfl

/-- Unfolding characterization of `wordSquareCount`. -/
theorem wordSquareCount_def (w : List α) : wordSquareCount w = (wordSquares w).ncard := by rfl

/-- Unfolding characterization of `wordPrimitiveFactors`. -/
theorem wordPrimitiveFactors_def (w : List α) :
    wordPrimitiveFactors w = {u : List α | u <:+: w ∧ u.IsPrimitive} := by rfl

@[simp, grind =]
theorem mem_wordSquares {w u : List α} : u ∈ wordSquares w ↔ u <:+: w ∧ IsSquareWord u := by rfl

@[simp, grind =]
theorem mem_wordNonemptySquares {w u : List α} :
    u ∈ wordNonemptySquares w ↔ u <:+: w ∧ IsSquareWord u ∧ u ≠ [] := by rfl

@[simp, grind =]
theorem mem_wordPrimitiveFactors {w u : List α} :
    u ∈ wordPrimitiveFactors w ↔ u <:+: w ∧ u.IsPrimitive := by rfl

/-- `wordSquares w` is finite. -/
theorem finite_wordSquares (w : List α) : (wordSquares w).Finite :=
  (finite_wordFactors w).subset fun _ h ↦ h.1

/-- `wordNonemptySquares w` is finite. -/
theorem finite_wordNonemptySquares (w : List α) : (wordNonemptySquares w).Finite :=
  (finite_wordFactors w).subset fun _ h ↦ h.1

/-- `wordPrimitiveFactors w` is finite. -/
theorem finite_wordPrimitiveFactors (w : List α) : (wordPrimitiveFactors w).Finite :=
  (finite_wordFactors w).subset fun _ h ↦ h.1

/-- The empty word `[]` belongs to `wordSquares w` for every word `w`. -/
theorem nil_mem_wordSquares (w : List α) : [] ∈ wordSquares w := ⟨List.nil_infix, isSquareWord_nil⟩

/-- Partition of `wordSquares w` into `{[]}` and `wordNonemptySquares w`. -/
theorem wordSquares_eq_insert_wordNonemptySquares (w : List α) :
    wordSquares w = insert [] (wordNonemptySquares w) := by
  ext u; simp only [mem_wordSquares, Set.mem_insert_iff, mem_wordNonemptySquares]
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · simp [hu]

/-- Relation `S(w) = |{nonempty squares of w}| + 1`. -/
theorem wordSquareCount_eq_wordNonemptySquares_ncard_add_one (w : List α) :
    wordSquareCount w = (wordNonemptySquares w).ncard + 1 := by
  rw [wordSquareCount_def, wordSquares_eq_insert_wordNonemptySquares,
    Set.ncard_insert_of_notMem (by simp) (finite_wordNonemptySquares w)]

/-- Predicate asserting that `w : List α` is a rational power `u^q` of period `q > 1` with exact
length `(w.length : ℚ) = q * u.length`. -/
def IsRationalPeriod (w : List α) (q : ℚ) : Prop :=
  1 < q ∧ ∃ u : List α, w = u.ratPow q ∧ (w.length : ℚ) = q * u.length

/-- Unfolding characterization of `IsRationalPeriod`. -/
theorem isRationalPeriod_def (w : List α) (q : ℚ) :
    IsRationalPeriod w q ↔
      1 < q ∧ ∃ u : List α, w = u.ratPow q ∧ (w.length : ℚ) = q * u.length := by rfl

@[simp, grind =]
theorem isRationalPeriod_iff {w : List α} {q : ℚ} :
    IsRationalPeriod w q ↔
      1 < q ∧ ∃ u : List α, w = u.ratPow q ∧ (w.length : ℚ) = q * u.length := by rfl

/-- For `0 ≤ q`, `u.ratPow q` decomposes as `u.wordPow ⌊q⌋₊ ++ u₀` with `u₀ <+: u`. -/
theorem ratPow_eq_wordPow_append_prefix (u : List α) {q : ℚ} (hq : 0 ≤ q) :
    ∃ u₀ : List α, u₀ <+: u ∧ u.ratPow q = u.wordPow ⌊q⌋₊ ++ u₀ := by
  rcases eq_or_ne u [] with rfl | hu
  · exact ⟨[], prefix_rfl, by simp⟩
  · have hpos : 0 < u.length := length_pos_of_ne_nil hu
    have huq : (⌊q⌋₊ * u.length : ℚ) ≤ q * u.length :=
      mul_le_mul_of_nonneg_right (Nat.floor_le hq) (Nat.cast_nonneg _)
    have hq_lt : q * u.length < ((⌊q⌋₊ + 1 : ℕ) : ℚ) * u.length := by
      push_cast
      exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) (Nat.cast_pos.mpr hpos)
    have hfloor_lo : ⌊q⌋₊ * u.length ≤ ⌊q * u.length⌋₊ := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast huq) : ⌊q⌋₊ * u.length ≤ ⌊q * u.length⌋₊)
    have hmul_ne : (⌊q⌋₊ + 1) * u.length ≠ 0 := (Nat.mul_pos (Nat.succ_pos _) hpos).ne'
    have hfloor_hi : ⌊q * u.length⌋₊ < (⌊q⌋₊ + 1) * u.length :=
      (Nat.floor_lt' hmul_ne).mpr (by exact_mod_cast hq_lt)
    set r := ⌊q * u.length⌋₊ - ⌊q⌋₊ * u.length
    have hr_lt : r < u.length := by rw [Nat.succ_mul] at hfloor_hi; omega
    have hm_eq : ⌊q * u.length⌋₊ = r + ⌊q⌋₊ * u.length := by omega
    refine ⟨u.take r, take_prefix r u, ?_⟩
    simp only [ratPow_def, hq, ↓reduceIte, periodicPrefix_def, hm_eq,
      Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr_lt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]

/-- Characterization of `IsRationalPeriod w q` as `1 < q` together with `w = u^⌊q⌋₊ ++ u₀` for
some prefix `u₀ <+: u` satisfying `(w.length : ℚ) = q * u.length`. -/
theorem isRationalPeriod_iff_exists_wordPow_append_prefix {w : List α} {q : ℚ} :
    IsRationalPeriod w q ↔
      1 < q ∧ ∃ u u₀ : List α, u₀ <+: u ∧ w = u.wordPow ⌊q⌋₊ ++ u₀ ∧
        (w.length : ℚ) = q * u.length := by
  refine and_congr_right fun hq1 ↦ ⟨?_, ?_⟩
  · rintro ⟨u, rfl, hlen⟩
    obtain ⟨u₀, hu₀, hpow⟩ := ratPow_eq_wordPow_append_prefix u (by linarith)
    exact ⟨u, u₀, hu₀, hpow, hlen⟩
  · rintro ⟨u, u₀, hu₀, rfl, hlen⟩
    refine ⟨u, ?_, hlen⟩
    rcases eq_or_ne u [] with rfl | hu
    · obtain rfl : u₀ = [] := eq_nil_of_prefix_nil hu₀
      simp
    · have hpos : 0 < u.length := length_pos_of_ne_nil hu
      have hlt : u₀.length < u.length ∨ u₀.length = u.length :=
        lt_or_eq_of_le hu₀.length_le
      have hlen_rat : (⌊q * u.length⌋₊ : ℚ) = q * u.length := by
        have hm : (q * u.length : ℚ) = ((u.wordPow ⌊q⌋₊ ++ u₀).length : ℕ) := hlen.symm
        rw [hm, Nat.floor_natCast]
      have hfl_rat : ((⌊q * u.length⌋₊ : ℕ) : ℚ) = ((u.wordPow ⌊q⌋₊ ++ u₀).length : ℚ) :=
        hlen_rat.trans hlen.symm
      have hfl : ⌊q * u.length⌋₊ = (u.wordPow ⌊q⌋₊ ++ u₀).length := by exact_mod_cast hfl_rat
      simp only [ratPow_def, (by linarith : (0 : ℚ) ≤ q), ↓reduceIte, hfl, length_append,
        length_wordPow]
      rcases hlt with hlt | heq
      · rw [periodicPrefix_def, Nat.add_comm (⌊q⌋₊ * u.length) u₀.length,
          Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, ← prefix_iff_eq_take.mp hu₀]
      · have hfl' : ⌊q * u.length⌋₊ = (⌊q⌋₊ + 1) * u.length := by
          rw [hfl, length_append, length_wordPow, Nat.succ_mul, heq]
        have hfl_q : q * u.length = ((⌊q⌋₊ + 1 : ℕ) : ℚ) * u.length := by
          calc q * u.length = (⌊q * u.length⌋₊ : ℚ) := hlen_rat.symm
            _ = (((⌊q⌋₊ + 1) * u.length : ℕ) : ℚ) := by exact_mod_cast hfl'
            _ = ((⌊q⌋₊ + 1 : ℕ) : ℚ) * u.length := by push_cast; rfl
        have hq_eq : q = ((⌊q⌋₊ + 1 : ℕ) : ℚ) :=
          mul_right_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne') hfl_q
        exfalso
        have hfl_eq := Nat.lt_floor_add_one q
        conv_lhs at hfl_eq => rw [hq_eq]
        push_cast at hfl_eq
        exact lt_irrefl _ hfl_eq

/-- Concrete non-degenerate witness for `IsRationalPeriod`: the 5-letter binary word `ababa`
has rational period `5 / 2` with base `[false, true]`. -/
theorem isRationalPeriod_witness :
    IsRationalPeriod ([false, true, false, true, false] : List Bool) (5 / 2) := by
  refine isRationalPeriod_iff_exists_wordPow_append_prefix.mpr ⟨by norm_num, [false, true], [false],
    ⟨[true], rfl⟩, ?_, by norm_num⟩
  have hfl : ⌊(5 / 2 : ℚ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [hfl, wordPow_succ, wordPow_succ, wordPow_zero]; rfl

end SquaresAndRationalPowers

/-! ### 3. Unsigned Edge-Visit Cycle Vectors on Multigraphs -/

section CycleVectors

variable {α β : Type*}

/-- The unsigned edge-visit count vector $\mu(C) : E(G) \to \mathbb{R}$ of a closed walk
`c : G.Walk u u`, sending each edge `e` to the number of times `c` traverses `e`. -/
noncomputable def unsignedCycleVector (G : Graph α β) {u : α} (c : G.Walk u u) : E(G) → ℝ :=
  fun e ↦ (@List.count β (@instBEqOfDecidableEq β (Classical.decEq β)) e.1 c.edges : ℝ)

/-- Unfolding characterization of `unsignedCycleVector`. -/
theorem unsignedCycleVector_def (G : Graph α β) {u : α} (c : G.Walk u u) :
    unsignedCycleVector G c =
      fun e ↦ (@List.count β (@instBEqOfDecidableEq β (Classical.decEq β)) e.1 c.edges : ℝ) := by
  rfl

@[simp, grind =]
theorem unsignedCycleVector_apply (G : Graph α β) {u : α} (c : G.Walk u u) (e : E(G)) :
    unsignedCycleVector G c e =
      (@List.count β (@instBEqOfDecidableEq β (Classical.decEq β)) e.1 c.edges : ℝ) := by
  rfl

/-- Over any `[DecidableEq β]`, `unsignedCycleVector G c e = (c.edges.count e.1 : ℝ)`. -/
theorem unsignedCycleVector_apply_decidable [DecidableEq β] (G : Graph α β) {u : α}
    (c : G.Walk u u) (e : E(G)) :
    unsignedCycleVector G c e = (c.edges.count e.1 : ℝ) := by
  rw [unsignedCycleVector_apply]
  have heq : Classical.decEq β = ‹DecidableEq β› := Subsingleton.elim _ _
  rw [heq]

/-- For a closed walk following an orientation `o`, the signed `1`-chain `o.walkChain ℝ c`
coincides pointwise with the unsigned visit-count vector `unsignedCycleVector G c`. -/
theorem walkChain_eq_unsignedCycleVector {G : Graph α β} (o : G.Orientation) {u : α}
    {c : G.Walk u u} (hc : c.FollowsOrientation o) (e : E(G)) :
    o.walkChain ℝ c e = unsignedCycleVector G c e := by
  have h := @Graph.Orientation.walkChain_apply_of_followsOrientation _ _ _ (Classical.decEq β)
    o ℝ _ _ _ c hc e
  simpa [unsignedCycleVector_apply] using h

end CycleVectors

end Papers.arxiv_2204_10204

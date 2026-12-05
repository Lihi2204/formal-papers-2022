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

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import Mathlib.Data.Nat.Nth

import PaperLib.Computability.AutomaticSequence.LinearRecurrence

/-!
# Intertwining Sequences of Complementary Thue-Morse Factors

Foundational definitions and canonical-carrier bridges for Jeffrey Shallit, *Intertwining of
Complementary Thue-Morse Factors* (`arXiv:2203.02917v1`).

Over the canonical Thue-Morse sequence `TauCeti.thueMorse : ℕ → Bool`, finite factors are modeled
via `InfiniteWord.oneSidedWordFactors` and `InfiniteWord.oneSidedLanguageOfLength` with contiguous
slices `InfiniteWord.infSlice` and bitwise complement `List.bitCompl`. For any nonempty factor `x`
of `TauCeti.thueMorse`, recurrence (`isRecurrent_thueMorse`) guarantees infinitely many occurrences
of `x` and `x.bitCompl`, ordered strictly monotonically via `occPos` (`Nat.nth`) to form the
infinite intertwining sequence `intertwiningSeq x : ℕ → IntertwiningLetter`.

## Main declarations

- `Papers.«arxiv-2203.02917».AreComplementary`,
  `Papers.«arxiv-2203.02917».isRecurrent_thueMorse`,
  `Papers.«arxiv-2203.02917».isBitComplInvariant_thueMorse`: complementary binary words,
  recurrence, and complement-invariance of the Thue-Morse word.
- `Papers.«arxiv-2203.02917».IntertwiningLetter`,
  `Papers.«arxiv-2203.02917».RepeatPattern`,
  `Papers.«arxiv-2203.02917».thueMorseAB`, `Papers.«arxiv-2203.02917».thueMorseBA`,
  `Papers.«arxiv-2203.02917».patAB`, `Papers.«arxiv-2203.02917».patBA`,
  `Papers.«arxiv-2203.02917».patABBA`, `Papers.«arxiv-2203.02917».patBAAB`: intertwining alphabet
  and the six canonical infinite occurrence patterns.
- `Papers.«arxiv-2203.02917».isOccOrCompl`, `Papers.«arxiv-2203.02917».occPos`,
  `Papers.«arxiv-2203.02917».intertwiningSeq`: occurrence positions and intertwining sequence
  `I(x)` of a nonempty Thue-Morse factor, with order-preserving and doubling transport lemmas.

## Source correspondence

- `int-arxiv.tex`, lines 96–112 (Section 1 definitions, recurrence,
  and complement-invariance of `t`): `AreComplementary`, `areComplementary_0110_1001`,
  `isRecurrent_thueMorse`, `isBitComplInvariant_thueMorse`,
  `bitCompl_mem_oneSidedWordFactors_thueMorse`.
- `int-arxiv.tex`, lines 147–173 (`\label{main}` carriers):
  `IntertwiningLetter`, `RepeatPattern`, `thueMorseAB`, `thueMorseBA`, `patAB`, `patBA`, `patABBA`,
  `patBAAB`, `isOccOrCompl`, `occPos`, `intertwiningSeq`.

## Formalization notes

See `README.md#formalization-notes` for notes on Section 1's prose display and Section 4's closed
form.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Thue-Morse Factors, Complementarity, and Recurrence -/

/-- Two finite binary words `x` and `y` are complementary if `x = y.bitCompl`. -/
def AreComplementary (x y : List Bool) : Prop :=
  x = y.bitCompl

theorem areComplementary_def (x y : List Bool) :
    AreComplementary x y = (x = y.bitCompl) := by rfl

@[simp, grind =]
theorem areComplementary_iff {x y : List Bool} :
    AreComplementary x y ↔ x = y.bitCompl := by rfl

theorem AreComplementary.symm {x y : List Bool} (h : AreComplementary x y) :
    AreComplementary y x := by
  rw [areComplementary_iff] at h ⊢
  rw [h, List.bitCompl_bitCompl]

/-- Concrete check from Section 1: `0110` and `1001` are complementary binary words. -/
theorem areComplementary_0110_1001 :
    AreComplementary [false, true, true, false] [true, false, false, true] := by
  rw [areComplementary_iff]
  decide

private lemma infSlice_eq_listInfSlice {α : Type*} (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice w i n = List.infSlice w i n := by
  rw [InfiniteWord.infSlice_def, List.infSlice_eq_ofFn]

private lemma isFactorOfInf_iff_mem_oneSidedWordFactors {α : Type*} {u : List α} {w : ℕ → α} :
    List.IsFactorOfInf u w ↔ u ∈ oneSidedWordFactors w := by
  simp only [List.isFactorOfInf_iff, mem_oneSidedWordFactors_iff, infSlice_eq_listInfSlice]

@[simp]
theorem infSlice_bitCompl (w : ℕ → Bool) (i n : ℕ) :
    (InfiniteWord.infSlice w i n).bitCompl = InfiniteWord.infSlice (fun k ↦ !w k) i n := by
  rw [List.bitCompl_def]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.getElem_map, getElem_infSlice]

/-- Shifting a Thue-Morse slice by `2 ^ m` with `i + n ≤ 2 ^ m` bitwise-complements the slice. -/
theorem infSlice_thueMorse_two_pow_add {m i n : ℕ} (h : i + n ≤ 2 ^ m) :
    InfiniteWord.infSlice thueMorse (2 ^ m + i) n =
      (InfiniteWord.infSlice thueMorse i n).bitCompl := by
  rw [infSlice_bitCompl]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [length_infSlice] at hk₁
  rw [getElem_infSlice, getElem_infSlice]
  have hlt : i + k < 2 ^ m := by omega
  simpa only [Nat.add_assoc] using thueMorse_two_pow_add hlt

/-- The Thue-Morse sequence is recurrent: every finite factor occurs infinitely often. -/
theorem isRecurrent_thueMorse : IsRecurrentOneSided thueMorse :=
  isUniformlyRecurrentOneSided_thueMorse.isRecurrentOneSided

/-- An infinite binary sequence is closed under bitwise complementation of factors if whenever `w`
is a factor of `s`, its bitwise complement `w.bitCompl` is also a factor of `s`. -/
def IsBitComplInvariant (s : ℕ → Bool) : Prop :=
  ∀ w : List Bool, List.IsFactorOfInf w s → List.IsFactorOfInf w.bitCompl s

/-- The Thue-Morse sequence is closed under bitwise complementation of factors. -/
theorem isBitComplInvariant_thueMorse : IsBitComplInvariant thueMorse := by
  intro w hw
  rw [isFactorOfInf_iff_mem_oneSidedWordFactors, mem_oneSidedWordFactors_iff] at hw ⊢
  obtain ⟨i, hi⟩ := hw
  refine ⟨2 ^ (i + w.length) + i, ?_⟩
  rw [List.length_bitCompl,
    infSlice_thueMorse_two_pow_add (Nat.lt_two_pow_self (n := i + w.length)).le, hi]

theorem bitCompl_mem_oneSidedWordFactors_thueMorse {x : List Bool} :
    x.bitCompl ∈ oneSidedWordFactors thueMorse ↔ x ∈ oneSidedWordFactors thueMorse := by
  simp only [← isFactorOfInf_iff_mem_oneSidedWordFactors]
  exact ⟨fun h ↦ by simpa only [List.bitCompl_bitCompl] using isBitComplInvariant_thueMorse _ h,
    fun h ↦ isBitComplInvariant_thueMorse _ h⟩

theorem bitCompl_mem_oneSidedLanguageOfLength_thueMorse {n : ℕ} {x : List Bool} :
    x.bitCompl ∈ oneSidedLanguageOfLength thueMorse n ↔
      x ∈ oneSidedLanguageOfLength thueMorse n := by
  constructor
  · intro ⟨i, hi⟩
    have hxlen : x.length = n := by
      have := congrArg List.length hi
      simpa [List.length_bitCompl] using this.symm
    have hmem : x.bitCompl ∈ oneSidedWordFactors thueMorse :=
      ⟨i, by simpa [List.length_bitCompl, hxlen] using hi⟩
    obtain ⟨j, hj⟩ := bitCompl_mem_oneSidedWordFactors_thueMorse.1 hmem
    exact ⟨j, by simpa [hxlen] using hj⟩
  · intro ⟨i, hi⟩
    have hxlen : x.length = n := by
      have := congrArg List.length hi
      simpa using this.symm
    have hmem : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simpa [hxlen] using hi⟩
    obtain ⟨j, hj⟩ := bitCompl_mem_oneSidedWordFactors_thueMorse.2 hmem
    exact ⟨j, by simpa [List.length_bitCompl, hxlen] using hj⟩

theorem ne_bitCompl_self {x : List Bool} (hne : x ≠ []) : x ≠ x.bitCompl := by
  cases x with
  | nil => contradiction
  | cons b bs =>
    intro heq
    rw [List.bitCompl_cons] at heq
    injection heq with hb _
    cases b <;> simp at hb

theorem infSlice_ne_bitCompl {w : ℕ → Bool} {j : ℕ} {x : List Bool} (hne : x ≠ [])
    (hx : InfiniteWord.infSlice w j x.length = x) :
    InfiniteWord.infSlice w j x.length ≠ x.bitCompl := by
  rw [hx]
  exact ne_bitCompl_self hne

/-! ### 2. Intertwining Alphabet and Canonical Infinite Patterns -/

/-- Two-letter alphabet `{A, B}` marking occurrences of a factor `x` (`A`) and its complement
`x.bitCompl` (`B`). -/
inductive IntertwiningLetter : Type
  | A : IntertwiningLetter
  | B : IntertwiningLetter
  deriving DecidableEq, Repr

instance instFintypeIntertwiningLetter : Fintype IntertwiningLetter where
  elems := {.A, .B}
  complete x := by cases x <;> simp

/-- Involutive letter swap exchanging `A` and `B`. -/
def IntertwiningLetter.swap : IntertwiningLetter → IntertwiningLetter
  | .A => .B
  | .B => .A

@[simp, grind =]
theorem IntertwiningLetter.swap_A : IntertwiningLetter.A.swap = .B := by rfl

@[simp, grind =]
theorem IntertwiningLetter.swap_B : IntertwiningLetter.B.swap = .A := by rfl

@[simp, grind =]
theorem IntertwiningLetter.swap_swap (c : IntertwiningLetter) : c.swap.swap = c := by
  cases c <;> rfl

@[simp]
theorem IntertwiningLetter.swap_ne_self (c : IntertwiningLetter) : c.swap ≠ c := by
  cases c <;> decide

/-- The four repeating pattern stems `{AB, BA, ABBA, BAAB}` occurring for factors of length at
least `2`. -/
inductive RepeatPattern : Type
  | AB : RepeatPattern
  | BA : RepeatPattern
  | ABBA : RepeatPattern
  | BAAB : RepeatPattern
  deriving DecidableEq, Repr

instance instFintypeRepeatPattern : Fintype RepeatPattern where
  elems := {.AB, .BA, .ABBA, .BAAB}
  complete p := by cases p <;> simp

/-- Complement-swapped partner of a repeating pattern stem. -/
def RepeatPattern.swap : RepeatPattern → RepeatPattern
  | .AB => .BA
  | .BA => .AB
  | .ABBA => .BAAB
  | .BAAB => .ABBA

@[simp]
theorem RepeatPattern.swap_AB : RepeatPattern.AB.swap = .BA := by rfl

@[simp]
theorem RepeatPattern.swap_BA : RepeatPattern.BA.swap = .AB := by rfl

@[simp]
theorem RepeatPattern.swap_ABBA : RepeatPattern.ABBA.swap = .BAAB := by rfl

@[simp]
theorem RepeatPattern.swap_BAAB : RepeatPattern.BAAB.swap = .ABBA := by rfl

@[simp]
theorem RepeatPattern.swap_swap (p : RepeatPattern) : p.swap.swap = p := by
  cases p <;> rfl

/-- The Thue-Morse sequence coded on `{A, B}` via `0 ↦ A`, `1 ↦ B` (`ABBABAABBAABABBA...`). -/
def thueMorseAB (k : ℕ) : IntertwiningLetter :=
  if thueMorse k then .B else .A

theorem thueMorseAB_def (k : ℕ) :
    thueMorseAB k = if thueMorse k then .B else .A := by rfl

@[simp]
theorem thueMorseAB_apply (k : ℕ) :
    thueMorseAB k = if thueMorse k then .B else .A := by rfl

/-- The Thue-Morse sequence coded on `{A, B}` via `0 ↦ B`, `1 ↦ A` (`BAABABBAABBABAAB...`). -/
def thueMorseBA (k : ℕ) : IntertwiningLetter :=
  if thueMorse k then .A else .B

theorem thueMorseBA_def (k : ℕ) :
    thueMorseBA k = if thueMorse k then .A else .B := by rfl

@[simp]
theorem thueMorseBA_apply (k : ℕ) :
    thueMorseBA k = if thueMorse k then .A else .B := by rfl

/-- The `2`-periodic sequence `(AB)^ω = ABABAB...`. -/
def patAB (k : ℕ) : IntertwiningLetter :=
  if k % 2 = 0 then .A else .B

theorem patAB_def (k : ℕ) : patAB k = if k % 2 = 0 then .A else .B := by rfl

@[simp]
theorem patAB_apply (k : ℕ) : patAB k = if k % 2 = 0 then .A else .B := by rfl

/-- The `2`-periodic sequence `(BA)^ω = BABABA...`. -/
def patBA (k : ℕ) : IntertwiningLetter :=
  if k % 2 = 0 then .B else .A

theorem patBA_def (k : ℕ) : patBA k = if k % 2 = 0 then .B else .A := by rfl

@[simp]
theorem patBA_apply (k : ℕ) : patBA k = if k % 2 = 0 then .B else .A := by rfl

/-- The `4`-periodic sequence `(ABBA)^ω = ABBAABBA...`. -/
def patABBA (k : ℕ) : IntertwiningLetter :=
  if k % 4 = 0 ∨ k % 4 = 3 then .A else .B

theorem patABBA_def (k : ℕ) :
    patABBA k = if k % 4 = 0 ∨ k % 4 = 3 then .A else .B := by rfl

@[simp]
theorem patABBA_apply (k : ℕ) :
    patABBA k = if k % 4 = 0 ∨ k % 4 = 3 then .A else .B := by rfl

/-- The `4`-periodic sequence `(BAAB)^ω = BAABBAAB...`. -/
def patBAAB (k : ℕ) : IntertwiningLetter :=
  if k % 4 = 0 ∨ k % 4 = 3 then .B else .A

theorem patBAAB_def (k : ℕ) :
    patBAAB k = if k % 4 = 0 ∨ k % 4 = 3 then .B else .A := by rfl

@[simp]
theorem patBAAB_apply (k : ℕ) :
    patBAAB k = if k % 4 = 0 ∨ k % 4 = 3 then .B else .A := by rfl

/-- Infinite periodic sequence `p^ω : ℕ → IntertwiningLetter` associated with a stem `p`. -/
def RepeatPattern.toSeq : RepeatPattern → ℕ → IntertwiningLetter
  | .AB => patAB
  | .BA => patBA
  | .ABBA => patABBA
  | .BAAB => patBAAB

@[simp]
theorem RepeatPattern.toSeq_AB : RepeatPattern.AB.toSeq = patAB := by rfl

@[simp]
theorem RepeatPattern.toSeq_BA : RepeatPattern.BA.toSeq = patBA := by rfl

@[simp]
theorem RepeatPattern.toSeq_ABBA : RepeatPattern.ABBA.toSeq = patABBA := by rfl

@[simp]
theorem RepeatPattern.toSeq_BAAB : RepeatPattern.BAAB.toSeq = patBAAB := by rfl

theorem swap_thueMorseAB (k : ℕ) : (thueMorseAB k).swap = thueMorseBA k := by
  simp only [thueMorseAB_apply, thueMorseBA_apply]
  cases thueMorse k <;> rfl

theorem swap_thueMorseBA (k : ℕ) : (thueMorseBA k).swap = thueMorseAB k := by
  simp only [thueMorseAB_apply, thueMorseBA_apply]
  cases thueMorse k <;> rfl

theorem swap_patAB (k : ℕ) : (patAB k).swap = patBA k := by
  simp only [patAB_apply, patBA_apply]
  split_ifs <;> rfl

theorem swap_patBA (k : ℕ) : (patBA k).swap = patAB k := by
  simp only [patAB_apply, patBA_apply]
  split_ifs <;> rfl

theorem swap_patABBA (k : ℕ) : (patABBA k).swap = patBAAB k := by
  simp only [patABBA_apply, patBAAB_apply]
  split_ifs <;> rfl

theorem swap_patBAAB (k : ℕ) : (patBAAB k).swap = patABBA k := by
  simp only [patABBA_apply, patBAAB_apply]
  split_ifs <;> rfl

theorem RepeatPattern.swap_toSeq (p : RepeatPattern) (k : ℕ) :
    (p.toSeq k).swap = p.swap.toSeq k := by
  cases p <;> simp only [RepeatPattern.toSeq_AB, RepeatPattern.toSeq_BA,
    RepeatPattern.toSeq_ABBA, RepeatPattern.toSeq_BAAB, RepeatPattern.swap_AB,
    RepeatPattern.swap_BA, RepeatPattern.swap_ABBA, RepeatPattern.swap_BAAB,
    swap_patAB, swap_patBA, swap_patABBA, swap_patBAAB]

theorem RepeatPattern.toSeq_injective : Function.Injective RepeatPattern.toSeq := by
  intro p q h
  cases p <;> cases q
  · rfl
  · have := congrFun h 0; simp at this
  · have := congrFun h 2; simp at this
  · have := congrFun h 0; simp at this
  · have := congrFun h 0; simp at this
  · rfl
  · have := congrFun h 0; simp at this
  · have := congrFun h 2; simp at this
  · have := congrFun h 2; simp at this
  · have := congrFun h 0; simp at this
  · rfl
  · have := congrFun h 0; simp at this
  · have := congrFun h 0; simp at this
  · have := congrFun h 2; simp at this
  · have := congrFun h 0; simp at this
  · rfl

theorem thueMorseAB_ne_repeatPattern (p : RepeatPattern) : thueMorseAB ≠ p.toSeq := by
  intro h
  have h0 : thueMorseAB 0 = .A := by simp [thueMorse_zero]
  have h2 : thueMorseAB 2 = .B := by
    have : thueMorse 2 = true := by simpa using thueMorse_two_pow 1
    simp [this]
  have h4 : thueMorseAB 4 = .B := by
    have : thueMorse 4 = true := by simpa using thueMorse_two_pow 2
    simp [this]
  cases p
  · have := congrFun h 2; rw [h2] at this; simp at this
  · have := congrFun h 0; rw [h0] at this; simp at this
  · have := congrFun h 4; rw [h4] at this; simp at this
  · have := congrFun h 0; rw [h0] at this; simp at this

theorem thueMorseBA_ne_repeatPattern (p : RepeatPattern) : thueMorseBA ≠ p.toSeq := by
  intro h
  apply thueMorseAB_ne_repeatPattern p.swap
  funext k
  have hk := congrArg IntertwiningLetter.swap (congrFun h k)
  rw [swap_thueMorseBA, RepeatPattern.swap_toSeq] at hk
  exact hk

theorem thueMorseAB_ne_thueMorseBA : thueMorseAB ≠ thueMorseBA := by
  intro h
  have := congrFun h 0
  simp [thueMorse_zero] at this

/-! ### 3. Occurrence Enumeration and the Intertwining Sequence `I(x)` -/

/-- Predicate holding at position `j` when the slice at `j` equals `x` or `x.bitCompl`. -/
def isOccOrCompl (x : List Bool) (j : ℕ) : Prop :=
  InfiniteWord.infSlice thueMorse j x.length = x ∨
    InfiniteWord.infSlice thueMorse j x.length = x.bitCompl

theorem isOccOrCompl_def (x : List Bool) (j : ℕ) :
    isOccOrCompl x j =
      (InfiniteWord.infSlice thueMorse j x.length = x ∨
        InfiniteWord.infSlice thueMorse j x.length = x.bitCompl) := by rfl

@[simp, grind =]
theorem isOccOrCompl_iff {x : List Bool} {j : ℕ} :
    isOccOrCompl x j ↔
      InfiniteWord.infSlice thueMorse j x.length = x ∨
        InfiniteWord.infSlice thueMorse j x.length = x.bitCompl := by rfl

instance instDecidablePredIsOccOrCompl (x : List Bool) : DecidablePred (isOccOrCompl x) :=
  fun _ ↦ decidable_of_iff _ isOccOrCompl_iff.symm

theorem isOccOrCompl_bitCompl (x : List Bool) (j : ℕ) :
    isOccOrCompl x.bitCompl j ↔ isOccOrCompl x j := by
  simp only [isOccOrCompl_iff, List.length_bitCompl, List.bitCompl_bitCompl, or_comm]

theorem infinite_isOccOrCompl {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse) :
    (Set.ofPred (isOccOrCompl x)).Infinite := by
  have hrec := (isRecurrentOneSided_iff_infinite.1 isRecurrent_thueMorse) x hx
  exact hrec.mono fun j hj ↦ Or.inl hj

/-- Strictly increasing enumeration of the starting positions of `x` and `x.bitCompl` in the
Thue-Morse sequence. -/
noncomputable def occPos (x : List Bool) (m : ℕ) : ℕ :=
  Nat.nth (isOccOrCompl x) m

theorem occPos_def (x : List Bool) (m : ℕ) :
    occPos x m = Nat.nth (isOccOrCompl x) m := by rfl

/-- The intertwining sequence `I(x) : ℕ → IntertwiningLetter` recording `A` at occurrences of `x`
and `B` at occurrences of `x.bitCompl` in increasing order of starting position. -/
noncomputable def intertwiningSeq (x : List Bool) (m : ℕ) : IntertwiningLetter :=
  if InfiniteWord.infSlice thueMorse (occPos x m) x.length = x then .A else .B

theorem intertwiningSeq_def (x : List Bool) (m : ℕ) :
    intertwiningSeq x m =
      if InfiniteWord.infSlice thueMorse (occPos x m) x.length = x then .A else .B := by rfl

theorem occPos_strictMono {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse) :
    StrictMono (occPos x) :=
  Nat.nth_strictMono (infinite_isOccOrCompl hx)

theorem isOccOrCompl_occPos {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse) (m : ℕ) :
    isOccOrCompl x (occPos x m) :=
  Nat.nth_mem_of_infinite (infinite_isOccOrCompl hx) m

theorem exists_occPos_eq {x : List Bool} {j : ℕ} (hj : isOccOrCompl x j) :
    ∃ m : ℕ, occPos x m = j :=
  ⟨Nat.count (isOccOrCompl x) j, Nat.nth_count hj⟩

theorem occPos_zero_eq_iff {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse) {j : ℕ} :
    occPos x 0 = j ↔ isOccOrCompl x j ∧ ∀ k < j, ¬ isOccOrCompl x k := by
  constructor
  · rintro rfl
    refine ⟨isOccOrCompl_occPos hx 0, fun k hk hkc ↦ ?_⟩
    obtain ⟨m, rfl⟩ := exists_occPos_eq hkc
    have hle : occPos x 0 ≤ occPos x m := (occPos_strictMono hx).monotone (Nat.zero_le m)
    omega
  · rintro ⟨hj, hmin⟩
    obtain ⟨m, rfl⟩ := exists_occPos_eq hj
    cases m with
    | zero => rfl
    | succ m =>
      exfalso
      exact hmin (occPos x 0) (occPos_strictMono hx (Nat.zero_lt_succ m)) (isOccOrCompl_occPos hx 0)

theorem consec_occPos_iff {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse) {j k : ℕ} :
    (j < k ∧ isOccOrCompl x j ∧ isOccOrCompl x k ∧ ∀ l, j < l → l < k → ¬ isOccOrCompl x l) ↔
      ∃ m : ℕ, occPos x m = j ∧ occPos x (m + 1) = k := by
  have hsm := occPos_strictMono hx
  constructor
  · rintro ⟨hjk, hj, hk, hmid⟩
    obtain ⟨m, rfl⟩ := exists_occPos_eq hj
    obtain ⟨r, rfl⟩ := exists_occPos_eq hk
    have hmr : m < r := hsm.lt_iff_lt.1 hjk
    refine ⟨m, rfl, ?_⟩
    suffices hmr1 : m + 1 = r by rw [hmr1]
    by_contra hne
    have hlt : m + 1 < r := by omega
    exact hmid (occPos x (m + 1)) (hsm (Nat.lt_add_one m)) (hsm hlt)
      (isOccOrCompl_occPos hx (m + 1))
  · rintro ⟨m, rfl, rfl⟩
    refine ⟨hsm (Nat.lt_add_one m), isOccOrCompl_occPos hx m,
      isOccOrCompl_occPos hx (m + 1), fun l h1 h2 hl ↦ ?_⟩
    obtain ⟨r, rfl⟩ := exists_occPos_eq hl
    have : m < r := hsm.lt_iff_lt.1 h1
    have : r < m + 1 := hsm.lt_iff_lt.1 h2
    omega

@[simp]
theorem intertwiningSeq_eq_A_iff (x : List Bool) (m : ℕ) :
    intertwiningSeq x m = .A ↔ InfiniteWord.infSlice thueMorse (occPos x m) x.length = x := by
  simp [intertwiningSeq_def]

@[simp]
theorem intertwiningSeq_eq_B_iff {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse)
    (hne : x ≠ []) (m : ℕ) :
    intertwiningSeq x m = .B ↔
      InfiniteWord.infSlice thueMorse (occPos x m) x.length = x.bitCompl := by
  rw [intertwiningSeq_def]
  have hne_self : x ≠ x.bitCompl := ne_bitCompl_self hne
  rcases isOccOrCompl_occPos hx m with hA | hB
  · simp [hA, hne_self]
  · simp [hB, hne_self.symm]

@[simp]
theorem occPos_bitCompl (x : List Bool) (m : ℕ) :
    occPos x.bitCompl m = occPos x m := by
  have hp : isOccOrCompl x.bitCompl = isOccOrCompl x := by
    funext j; exact propext (isOccOrCompl_bitCompl x j)
  rw [occPos_def, occPos_def, hp]

@[simp]
theorem intertwiningSeq_bitCompl {x : List Bool} (hx : x ∈ oneSidedWordFactors thueMorse)
    (hne : x ≠ []) (m : ℕ) :
    intertwiningSeq x.bitCompl m = (intertwiningSeq x m).swap := by
  rcases isOccOrCompl_occPos hx m with hA | hB
  · have h1 : intertwiningSeq x m = .A := (intertwiningSeq_eq_A_iff x m).2 hA
    have h2 : intertwiningSeq x.bitCompl m = .B := by
      rw [intertwiningSeq_eq_B_iff (bitCompl_mem_oneSidedWordFactors_thueMorse.2 hx)
        (by simpa [List.bitCompl_def] using hne), occPos_bitCompl, List.length_bitCompl,
        List.bitCompl_bitCompl]
      exact hA
    rw [h1, h2, IntertwiningLetter.swap_A]
  · have h1 : intertwiningSeq x m = .B := (intertwiningSeq_eq_B_iff hx hne m).2 hB
    have h2 : intertwiningSeq x.bitCompl m = .A := by
      rw [intertwiningSeq_eq_A_iff, occPos_bitCompl, List.length_bitCompl]
      exact hB
    rw [h1, h2, IntertwiningLetter.swap_B]

/-- Order-preserving bijection transport for `occPos`: if `φ` is strictly increasing and maps
occurrences of `(y, y.bitCompl)` bijectively onto occurrences of `(x, x.bitCompl)`, then
`occPos x m = φ (occPos y m)`. -/
theorem occPos_eq_of_strictMono_map {x y : List Bool}
    (hx : x ∈ oneSidedWordFactors thueMorse) (hy : y ∈ oneSidedWordFactors thueMorse)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hiff : ∀ j, isOccOrCompl x (φ j) ↔ isOccOrCompl y j)
    (hsurj : ∀ k, isOccOrCompl x k → ∃ j, φ j = k) (m : ℕ) :
    occPos x m = φ (occPos y m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hmem_y : isOccOrCompl x (φ (occPos y m)) := (hiff _).2 (isOccOrCompl_occPos hy m)
    obtain ⟨r, hr⟩ := exists_occPos_eq hmem_y
    suffices hrm : r = m by rw [← hr, hrm]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := ih r hlt
      rw [hr] at this
      have := hφ.injective this
      have := (occPos_strictMono hy).injective this
      omega
    · obtain ⟨j, hj⟩ := hsurj (occPos x m) (isOccOrCompl_occPos hx m)
      have hj_mem : isOccOrCompl y j := (hiff j).1 (by rw [hj]; exact isOccOrCompl_occPos hx m)
      obtain ⟨s, rfl⟩ := exists_occPos_eq hj_mem
      have hlt_φ : φ (occPos y s) < φ (occPos y m) := by
        rw [hj, ← hr]
        exact occPos_strictMono hx hgt
      have hsm : s < m := (occPos_strictMono hy).lt_iff_lt.1 (hφ.lt_iff_lt.1 hlt_φ)
      have hs_eq := ih s hsm
      have h2 := hs_eq.trans hj
      have := (occPos_strictMono hx).injective h2
      omega

/-- Order-preserving bijection transport for `intertwiningSeq`: if `φ` is strictly increasing,
captures all occurrences of `(x, x.bitCompl)`, and preserves `x`-occurrences vs. `y`-occurrences,
then `intertwiningSeq x = intertwiningSeq y`. -/
theorem intertwiningSeq_eq_of_strictMono_map {x y : List Bool}
    (hx : x ∈ oneSidedWordFactors thueMorse) (hy : y ∈ oneSidedWordFactors thueMorse)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hA : ∀ j, InfiniteWord.infSlice thueMorse (φ j) x.length = x ↔
      InfiniteWord.infSlice thueMorse j y.length = y)
    (hB : ∀ j, InfiniteWord.infSlice thueMorse (φ j) x.length = x.bitCompl ↔
      InfiniteWord.infSlice thueMorse j y.length = y.bitCompl)
    (hsurj : ∀ k, isOccOrCompl x k → ∃ j, φ j = k) :
    intertwiningSeq x = intertwiningSeq y := by
  have hiff : ∀ j, isOccOrCompl x (φ j) ↔ isOccOrCompl y j := fun j ↦ by
    simp only [isOccOrCompl_iff, hA j, hB j]
  funext m
  have hpos := occPos_eq_of_strictMono_map hx hy hφ hiff hsurj m
  simp only [intertwiningSeq_def, hpos, hA (occPos y m)]

/-- Doubling transport for `occPos` when each occurrence `j` of `(y, y.bitCompl)` splits into an
adjacent pair `(2 * j, 2 * j + 1)` of occurrences of `(x, x.bitCompl)`. -/
theorem occPos_pair_of_two_mul_iff {x y : List Bool}
    (hx : x ∈ oneSidedWordFactors thueMorse) (hy : y ∈ oneSidedWordFactors thueMorse)
    (heven : ∀ j, isOccOrCompl x (2 * j) ↔ isOccOrCompl y j)
    (hodd : ∀ j, isOccOrCompl x (2 * j + 1) ↔ isOccOrCompl y j) (m : ℕ) :
    occPos x (2 * m) = 2 * occPos y m ∧ occPos x (2 * m + 1) = 2 * occPos y m + 1 := by
  induction m with
  | zero =>
    have h0 : occPos x 0 = 2 * occPos y 0 := by
      rw [occPos_zero_eq_iff hx]
      refine ⟨(heven _).2 (isOccOrCompl_occPos hy 0), fun k hk hkc ↦ ?_⟩
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · have hq : q < occPos y 0 := by omega
        exact ((occPos_zero_eq_iff hy).1 rfl).2 q hq ((heven q).1 hkc)
      · have hq : q < occPos y 0 := by omega
        exact ((occPos_zero_eq_iff hy).1 rfl).2 q hq ((hodd q).1 hkc)
    refine ⟨h0, ?_⟩
    have hconsec : 2 * occPos y 0 < 2 * occPos y 0 + 1 ∧
        isOccOrCompl x (2 * occPos y 0) ∧ isOccOrCompl x (2 * occPos y 0 + 1) ∧
        ∀ l, 2 * occPos y 0 < l → l < 2 * occPos y 0 + 1 → ¬ isOccOrCompl x l :=
      ⟨by omega, (heven _).2 (isOccOrCompl_occPos hy 0),
        (hodd _).2 (isOccOrCompl_occPos hy 0), fun l h1 h2 _ ↦ by omega⟩
    obtain ⟨r, hr0, hr1⟩ := (consec_occPos_iff hx).1 hconsec
    have : r = 0 := (occPos_strictMono hx).injective (hr0.trans h0.symm)
    simpa [this] using hr1
  | succ m ih =>
    have hstep : 2 * occPos y m + 1 < 2 * occPos y (m + 1) ∧
        isOccOrCompl x (2 * occPos y m + 1) ∧ isOccOrCompl x (2 * occPos y (m + 1)) ∧
        ∀ l, 2 * occPos y m + 1 < l → l < 2 * occPos y (m + 1) → ¬ isOccOrCompl x l := by
      refine ⟨by have := occPos_strictMono hy (Nat.lt_add_one m); omega,
        (hodd _).2 (isOccOrCompl_occPos hy m),
        (heven _).2 (isOccOrCompl_occPos hy (m + 1)), fun l h1 h2 hl ↦ ?_⟩
      rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
      · have hqy : isOccOrCompl y q := (heven q).1 hl
        obtain ⟨s, rfl⟩ := exists_occPos_eq hqy
        have : m < s := (occPos_strictMono hy).lt_iff_lt.1 (by omega)
        have : s < m + 1 := (occPos_strictMono hy).lt_iff_lt.1 (by omega)
        omega
      · have hqy : isOccOrCompl y q := (hodd q).1 hl
        obtain ⟨s, rfl⟩ := exists_occPos_eq hqy
        have : m < s := (occPos_strictMono hy).lt_iff_lt.1 (by omega)
        have : s < m + 1 := (occPos_strictMono hy).lt_iff_lt.1 (by omega)
        omega
    obtain ⟨r, hr0, hr1⟩ := (consec_occPos_iff hx).1 hstep
    have hr : r = 2 * m + 1 := (occPos_strictMono hx).injective (hr0.trans ih.2.symm)
    have h2m2 : occPos x (2 * (m + 1)) = 2 * occPos y (m + 1) := by
      have : r + 1 = 2 * (m + 1) := by omega
      simpa [this] using hr1
    refine ⟨h2m2, ?_⟩
    have hpair : 2 * occPos y (m + 1) < 2 * occPos y (m + 1) + 1 ∧
        isOccOrCompl x (2 * occPos y (m + 1)) ∧
        isOccOrCompl x (2 * occPos y (m + 1) + 1) ∧
        ∀ l, 2 * occPos y (m + 1) < l → l < 2 * occPos y (m + 1) + 1 → ¬ isOccOrCompl x l :=
      ⟨by omega, (heven _).2 (isOccOrCompl_occPos hy (m + 1)),
        (hodd _).2 (isOccOrCompl_occPos hy (m + 1)), fun l h1 h2 _ ↦ by omega⟩
    obtain ⟨r', hr'0, hr'1⟩ := (consec_occPos_iff hx).1 hpair
    have hr' : r' = 2 * (m + 1) := (occPos_strictMono hx).injective (hr'0.trans h2m2.symm)
    simpa [hr'] using hr'1

end Papers.arxiv_2203_02917

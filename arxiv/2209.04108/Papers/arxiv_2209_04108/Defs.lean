module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.List.Intervals
public import Mathlib.Order.PiLex

/-!
# Binary Perpendicularity, the Binary Two-Up Sequence, Free Bits, and Atoms

This module formalizes Sections 1–3 and the atomic language definitions of Section 4 of
De Vlieger, Scheuerle, Sigrist, Sloane, and Trump, *The Binary Two-Up Sequence*
(`arXiv:2209.04108v1`).

## Main declarations

* `BinPerp`: binary perpendicularity $u \perp v$ (no common `1`-bits in binary), with
  bitwise conjunction and `Finset.equivBitIndices` disjointness characterizations
  (`binPerp_iff_land_eq_zero`, `binPerp_iff_disjoint_equivBitIndices`).
* `BinaryTwoUp.IsStepAdmissible`, `BinaryTwoUp.binaryTwoUp`: step-admissibility and the Binary
  Two-Up Sequence `A354169` via Definition 4 (`\label{Eq1}`).
* `BinaryTwoUp.binaryTwoUpDef1`, `BinaryTwoUp.binaryTwoUpDef1_eq_binaryTwoUp`: the two-term-per-step
  pairwise-perpendicular construction (Definition 1) and its equality with `binaryTwoUp`.
* `BinaryTwoUp.IsNextPerpSeq`, `BinaryTwoUp.IsPrevHalfPerpSeq`,
  `BinaryTwoUp.eq_binaryTwoUp_iff_isLexEarliest_nextPerp`,
  `BinaryTwoUp.eq_binaryTwoUp_iff_isLexEarliest_prevHalfPerp`: lexicographically earliest
  characterizations under `Pi.Lex` (Definitions 2 and 3).
* `BinaryTwoUp.twoPowPos`, `BinaryTwoUp.strictMono_twoPowPos`,
  `BinaryTwoUp.testBit_eq_false_of_two_pow_at`,
  `BinaryTwoUp.ne_binaryTwoUp_of_two_pow_freed`: power-of-`2` appearance in strictly increasing
  order and the weight-`1` freeing exclusion law (Section 3, Remark 6).
* `BinaryTwoUp.usedBitsUpTo`, `BinaryTwoUp.nextExp`, `BinaryTwoUp.blockedBitsBefore`,
  `BinaryTwoUp.freeBitsAfter`, `BinaryTwoUp.IsNewFreeSum`,
  `BinaryTwoUp.binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum`,
  `BinaryTwoUp.binaryTwoUp_succ_eq_of_isNewFreeSum`: contiguous used-bit range, free-bit
  transition laws, and the Section 3.2 construction theorem.
* `BinaryTwoUp.LogEntry`, `BinaryTwoUp.AtomType`, `BinaryTwoUp.stepLogEntries`,
  `BinaryTwoUp.segmentLogCode`, `BinaryTwoUp.IsAtomEnd`, `BinaryTwoUp.IsAtomAt`,
  `BinaryTwoUp.MatchesAtomWordAt`, `BinaryTwoUp.MatchesAtomWord`,
  `BinaryTwoUp.HasAncestorPropertyAt`: construction-log entries, the five atom types
  `T, U, V, W, X`, atom boundaries, word decomposition, and the Section 4 ancestor property.

## Source correspondence

* Section 1 (`\label{Sec1}`) — `BinPerp`, `binPerp_nine_six`, `Nat.not_binPerp_nine_five`
* Section 2 (`\label{Sec2}`, `\label{Eq1}`) — `BinaryTwoUp.IsStepAdmissible`,
  `BinaryTwoUp.binaryTwoUp`, `BinaryTwoUp.binaryTwoUp_odd_perp`,
  `BinaryTwoUp.binaryTwoUp_even_perp`, `BinaryTwoUp.binaryTwoUpDef1`,
  `BinaryTwoUp.binaryTwoUpDef1_eq_binaryTwoUp`, `BinaryTwoUp.IsNextPerpSeq`,
  `BinaryTwoUp.IsPrevHalfPerpSeq`, `BinaryTwoUp.eq_binaryTwoUp_iff_isLexEarliest_nextPerp`,
  `BinaryTwoUp.eq_binaryTwoUp_iff_isLexEarliest_prevHalfPerp`
* Section 3 (`\label{Sec3}`, `\label{SecLog}`, `\label{SecConstruction}`, `\label{SecAtoms}`,
  `\label{TableCodes}`, `\label{EqAtoms}`, `\label{TableWts}`) —
  `BinaryTwoUp.eq_two_pow_of_first_testBit`, `BinaryTwoUp.twoPowPos`,
  `BinaryTwoUp.strictMono_twoPowPos`, `BinaryTwoUp.testBit_eq_false_of_two_pow_at`,
  `BinaryTwoUp.ne_binaryTwoUp_of_two_pow_freed`, `BinaryTwoUp.usedBitsUpTo`,
  `BinaryTwoUp.nextExp`, `BinaryTwoUp.freeBitsAfter`, `BinaryTwoUp.IsNewFreeSum`,
  `BinaryTwoUp.binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum`,
  `BinaryTwoUp.binaryTwoUp_succ_eq_of_isNewFreeSum`, `BinaryTwoUp.LogEntry`,
  `BinaryTwoUp.AtomType`, `BinaryTwoUp.IsAtomEnd`, `BinaryTwoUp.IsAtomAt`,
  `BinaryTwoUp.MatchesAtomWord`
* Section 4 (`\label{SecMainTh}`, `\label{MainTh}`) — `BinaryTwoUp.HasAncestorPropertyAt`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-- The closed interval list `[a, a + 1, ..., b]` of natural numbers, equal to
`List.Ico a (b + 1)` when `a ≤ b` and `[]` when `b < a`. -/
def listIcc (a b : ℕ) : List ℕ :=
  if a ≤ b then List.Ico a (b + 1) else []

/-- Definitional expansion of `listIcc`. -/
theorem listIcc_def (a b : ℕ) :
    listIcc a b = if a ≤ b then List.Ico a (b + 1) else [] := by rfl

@[simp, grind =]
theorem mem_listIcc {a b x : ℕ} : x ∈ listIcc a b ↔ a ≤ x ∧ x ≤ b := by
  rw [listIcc_def]
  split_ifs with h
  · rw [List.Ico.mem]; omega
  · simp only [List.not_mem_nil, false_iff]; omega

@[simp]
theorem listIcc_eq_nil_of_lt {a b : ℕ} (h : b < a) : listIcc a b = [] := by
  rw [listIcc_def]; split_ifs <;> [omega; rfl]

@[simp]
theorem listIcc_self (a : ℕ) : listIcc a a = [a] := by
  rw [listIcc_def]; simp

theorem listIcc_eq_ico_succ {a b : ℕ} (h : a ≤ b) : listIcc a b = List.Ico a (b + 1) := by
  rw [listIcc_def]; simp [h]

theorem listIcc_eq_cons {a b : ℕ} (h : a ≤ b) : listIcc a b = a :: listIcc (a + 1) b := by
  rw [listIcc_eq_ico_succ h, List.Ico.eq_cons (by omega), listIcc_def]
  split_ifs with h'
  · rfl
  · rw [List.Ico.eq_nil_of_le (by omega)]

theorem listIcc_append_singleton {a b : ℕ} (h : a ≤ b + 1) :
    listIcc a (b + 1) = listIcc a b ++ [b + 1] := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [listIcc_self, listIcc_eq_nil_of_lt (by omega), List.nil_append]
  · rw [listIcc_eq_ico_succ (by omega), listIcc_eq_ico_succ (by omega),
      List.Ico.succ_top (by omega)]

@[simp]
theorem length_listIcc (a b : ℕ) : (listIcc a b).length = if a ≤ b then b + 1 - a else 0 := by
  rw [listIcc_def]; split_ifs <;> simp


/-! ### Binary perpendicularity -/

/-- Two natural numbers `u` and `v` are *binary perpendicular* (`u ⊥ v` in the source) if their
binary expansions share no `1`-bit at the same position. -/
def BinPerp (u v : ℕ) : Prop :=
  ∀ i : ℕ, u.testBit i = false ∨ v.testBit i = false

/-- Definitional expansion of `BinPerp`. -/
theorem binPerp_def (u v : ℕ) :
    BinPerp u v = ∀ i : ℕ, u.testBit i = false ∨ v.testBit i = false := by rfl

/-- Binary perpendicularity is equivalent to vanishing bitwise conjunction `u &&& v = 0`. -/
@[simp, grind =]
theorem binPerp_iff_land_eq_zero {u v : ℕ} : BinPerp u v ↔ u &&& v = 0 := by
  rw [binPerp_def, Nat.eq_iff_testBit_eq]
  refine forall_congr' fun i ↦ ?_
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases u.testBit i <;> cases v.testBit i <;> decide

/-- Decidability of `BinPerp`. -/
instance instDecidableRelBinPerp : DecidableRel BinPerp :=
  fun u v ↦ decidable_of_iff' (u &&& v = 0) binPerp_iff_land_eq_zero

/-- Binary perpendicularity is equivalent to disjointness of the `1`-bit index sets
`Finset.equivBitIndices u` and `Finset.equivBitIndices v`. -/
theorem binPerp_iff_disjoint_equivBitIndices {u v : ℕ} :
    BinPerp u v ↔ Disjoint (Finset.equivBitIndices u) (Finset.equivBitIndices v) := by
  rw [binPerp_iff_land_eq_zero, Nat.disjoint_equivBitIndices_iff]

/-- Symmetry of binary perpendicularity. -/
@[symm]
theorem BinPerp.symm {u v : ℕ} (h : BinPerp u v) : BinPerp v u := by
  rw [binPerp_iff_land_eq_zero, Nat.land_comm]
  exact binPerp_iff_land_eq_zero.mp h

/-- Commutativity of binary perpendicularity. -/
theorem binPerp_comm {u v : ℕ} : BinPerp u v ↔ BinPerp v u :=
  ⟨BinPerp.symm, BinPerp.symm⟩

/-- Zero is binary perpendicular to every natural number on the left. -/
@[grind ←]
theorem binPerp_zero_left (v : ℕ) : BinPerp (0 : ℕ) v := by simp

/-- Every natural number is binary perpendicular to zero on the right. -/
@[grind ←]
theorem binPerp_zero_right (u : ℕ) : BinPerp u 0 := by simp

/-- A natural number is binary perpendicular to itself if and only if it is zero. -/
@[grind =]
theorem binPerp_self {u : ℕ} : BinPerp u u ↔ u = 0 := by simp

/-- A power of `2` is binary perpendicular to `v` if and only if bit `e` of `v` is `false`. -/
@[grind =]
theorem binPerp_two_pow_left {e v : ℕ} : BinPerp (2 ^ e) v ↔ v.testBit e = false := by
  rw [binPerp_iff_land_eq_zero, Nat.two_pow_and, mul_eq_zero]
  have hpow : 2 ^ e ≠ 0 := by positivity
  simp only [hpow, false_or]
  cases v.testBit e <;> simp

/-- A natural number `u` is binary perpendicular to `2 ^ e` if and only if bit `e` of `u` is
`false`. -/
@[grind =]
theorem binPerp_two_pow_right {u e : ℕ} : BinPerp u (2 ^ e) ↔ u.testBit e = false := by
  rw [binPerp_comm, binPerp_two_pow_left]

/-- Two powers of `2` are binary perpendicular if and only if their exponents are distinct. -/
theorem binPerp_two_pow_two_pow {e f : ℕ} : BinPerp (2 ^ e) (2 ^ f) ↔ e ≠ f := by
  rw [binPerp_two_pow_left, Nat.testBit_two_pow]
  cases Decidable.eq_or_ne e f with
  | inl h => subst h; simp
  | inr h => simp [h, h.symm]

/-- Benchmark example from Section 1: `9 = 1001₂` and `6 = 110₂` are binary perpendicular. -/
theorem binPerp_nine_six : BinPerp (9 : ℕ) 6 := by decide

/-- Negative benchmark example from Section 1: `9 = 1001₂` and `5 = 101₂` are not binary
perpendicular. -/
theorem not_binPerp_nine_five : ¬ BinPerp (9 : ℕ) 5 := by decide


/-! ### Definition 4 (`binaryTwoUp`) and step-admissibility -/

/-- Step-admissibility of a candidate `m` at index `n` with respect to a sequence `a`:
`m` has not appeared at any index `i < n` and is binary perpendicular to `a k` for every `k` with
`(n + 1) / 2 ≤ k < n` (`⌈n / 2⌉ ≤ k < n`). -/
def IsStepAdmissible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  (∀ i < n, m ≠ a i) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → BinPerp m (a k)

/-- Definitional expansion of `BinaryTwoUp.IsStepAdmissible`. -/
theorem isStepAdmissible_def (a : ℕ → ℕ) (n m : ℕ) :
    IsStepAdmissible a n m =
      ((∀ i < n, m ≠ a i) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → BinPerp m (a k)) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsStepAdmissible`. -/
@[simp, grind =]
theorem isStepAdmissible_iff {a : ℕ → ℕ} {n m : ℕ} :
    IsStepAdmissible a n m ↔
      (∀ i < n, m ≠ a i) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → BinPerp m (a k) := by rfl

/-- Decidability of `BinaryTwoUp.IsStepAdmissible a n`. -/
instance instDecidablePredIsStepAdmissible (a : ℕ → ℕ) (n : ℕ) :
    DecidablePred (IsStepAdmissible a n) := fun m ↦
  decidable_of_iff
    ((∀ i : Fin n, m ≠ a i.1) ∧ ∀ k : Fin n, (n + 1) / 2 ≤ k.1 → BinPerp m (a k.1))
    (by
      rw [isStepAdmissible_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, fun k hlo hk ↦ h2 ⟨k, hk⟩ hlo⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, fun k hlo ↦ h2 k.1 hlo k.2⟩⟩)

/-- `IsStepAdmissible a n m` depends only on the values of `a` strictly below `n`. -/
theorem isStepAdmissible_congr {a b : ℕ → ℕ} {n m : ℕ} (h : ∀ i < n, a i = b i) :
    IsStepAdmissible a n m ↔ IsStepAdmissible b n m := by
  rw [isStepAdmissible_iff, isStepAdmissible_iff]
  refine and_congr (forall₂_congr fun i hi ↦ by rw [h i hi]) ?_
  exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun hk ↦ by rw [h k hk]

private theorem exists_two_pow_gt_prefix :
    ∀ (n : ℕ) (f : ∀ i, i < n → ℕ), ∃ e : ℕ, ∀ i (hi : i < n), f i hi < 2 ^ e
  | 0, _ => ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | d + 1, f => by
    obtain ⟨e, he⟩ := exists_two_pow_gt_prefix d (fun i hi ↦ f i (Nat.lt_succ_of_lt hi))
    refine ⟨max e (f d (Nat.lt_succ_self d) + 1), fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact lt_of_lt_of_le (f i (Nat.lt_succ_self i)).lt_two_pow_self
        (Nat.pow_le_pow_right (by omega) ((Nat.le_succ _).trans (le_max_right _ _)))
    · exact (he i hlt).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

private theorem exists_stepAdmissible_prefix (n : ℕ) (f : ∀ i, i < n → ℕ) :
    ∃ m : ℕ, (∀ i (hi : i < n), m ≠ f i hi) ∧
      ∀ k, (n + 1) / 2 ≤ k → (hk : k < n) → BinPerp m (f k hk) := by
  obtain ⟨e, he⟩ := exists_two_pow_gt_prefix n f
  refine ⟨2 ^ e, fun i hi hEq ↦ (he i hi).ne hEq.symm, fun k _ hk ↦ ?_⟩
  rw [binPerp_two_pow_left]
  exact Nat.testBit_eq_false_of_lt (he k hk)

/-- For any sequence `a` and index `n`, there exists a step-admissible candidate `m`. -/
theorem exists_isStepAdmissible (a : ℕ → ℕ) (n : ℕ) : ∃ m : ℕ, IsStepAdmissible a n m := by
  obtain ⟨m, hne, hperp⟩ := exists_stepAdmissible_prefix n (fun i _ ↦ a i)
  exact ⟨m, isStepAdmissible_iff.mpr ⟨hne, fun k hlo hhi ↦ hperp k hlo hhi⟩⟩

private instance instDecidablePrefixStep (n : ℕ) (f : ∀ i, i < n → ℕ) :
    DecidablePred (fun m : ℕ ↦
      (∀ i (hi : i < n), m ≠ f i hi) ∧
        ∀ k, (n + 1) / 2 ≤ k → (hk : k < n) → BinPerp m (f k hk)) := fun m ↦
  decidable_of_iff
    ((∀ i : Fin n, m ≠ f i.1 i.2) ∧
      ∀ k : Fin n, (n + 1) / 2 ≤ k.1 → BinPerp m (f k.1 k.2))
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, fun k hlo hk ↦ h2 ⟨k, hk⟩ hlo⟩,
     fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, fun k hlo ↦ h2 k.1 hlo k.2⟩⟩

/-- **The Binary Two-Up Sequence** (`A354169`, Definition 4): for each `n ≥ 0`, `binaryTwoUp n` is
the least natural number not among `binaryTwoUp 0, ..., binaryTwoUp (n - 1)` that is binary
perpendicular to `binaryTwoUp k` for every `(n + 1) / 2 ≤ k < n`. -/
noncomputable def binaryTwoUp (n : ℕ) : ℕ :=
  Nat.find (exists_stepAdmissible_prefix n (fun i _ ↦ binaryTwoUp i))
termination_by n

/-- Every term `binaryTwoUp n` is step-admissible at index `n`. -/
theorem binaryTwoUp_isStepAdmissible (n : ℕ) :
    IsStepAdmissible binaryTwoUp n (binaryTwoUp n) := by
  have hdef : binaryTwoUp n =
      Nat.find (exists_stepAdmissible_prefix n (fun i _ ↦ binaryTwoUp i)) := by rw [binaryTwoUp]
  have hspec := Nat.find_spec (exists_stepAdmissible_prefix n (fun i _ ↦ binaryTwoUp i))
  rw [← hdef] at hspec
  exact isStepAdmissible_iff.mpr hspec

/-- Minimality of `binaryTwoUp n` among step-admissible candidates at index `n`. -/
theorem binaryTwoUp_le_of_isStepAdmissible {n m : ℕ}
    (hm : IsStepAdmissible binaryTwoUp n m) : binaryTwoUp n ≤ m := by
  rw [binaryTwoUp]
  exact Nat.find_min' _ ⟨fun i hi ↦ hm.1 i hi, fun k hlo hk ↦ hm.2 k hlo hk⟩

/-- Exact characterization of `binaryTwoUp n = m` as step-admissibility plus minimality. -/
theorem binaryTwoUp_eq_iff {n m : ℕ} :
    binaryTwoUp n = m ↔
      IsStepAdmissible binaryTwoUp n m ∧ ∀ m' < m, ¬ IsStepAdmissible binaryTwoUp n m' := by
  constructor
  · rintro rfl
    exact ⟨binaryTwoUp_isStepAdmissible n,
      fun _ hm' hAdm ↦ hm'.not_ge (binaryTwoUp_le_of_isStepAdmissible hAdm)⟩
  · rintro ⟨hm, hmin⟩
    refine le_antisymm (binaryTwoUp_le_of_isStepAdmissible hm) ?_
    by_contra! hlt
    exact hmin (binaryTwoUp n) hlt (binaryTwoUp_isStepAdmissible n)

/-- The Binary Two-Up Sequence has pairwise distinct terms (`Function.Injective binaryTwoUp`). -/
theorem binaryTwoUp_injective : Function.Injective binaryTwoUp := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij.symm ((binaryTwoUp_isStepAdmissible j).1 i hlt)
  · rfl
  · exact absurd hij ((binaryTwoUp_isStepAdmissible i).1 j hgt)

/-- Perpendicularity property of `binaryTwoUp`: for `(n + 1) / 2 ≤ k < n`, `binaryTwoUp n` is
binary perpendicular to `binaryTwoUp k`. -/
theorem binaryTwoUp_perp {n k : ℕ} (hlo : (n + 1) / 2 ≤ k) (hhi : k < n) :
    BinPerp (binaryTwoUp n) (binaryTwoUp k) :=
  (binaryTwoUp_isStepAdmissible n).2 k hlo hhi

@[simp, grind =]
theorem binaryTwoUp_zero : binaryTwoUp 0 = 0 := by
  rw [binaryTwoUp_eq_iff]
  exact ⟨⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    fun _ _ hhi ↦ absurd hhi (Nat.not_lt_zero _)⟩,
    fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩

/-- Every term `binaryTwoUp n` with `0 < n` is strictly positive. -/
theorem binaryTwoUp_pos {n : ℕ} (hn : 0 < n) : 0 < binaryTwoUp n := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  exact (binaryTwoUp_isStepAdmissible n).1 0 hn (h0.trans binaryTwoUp_zero.symm)

@[simp, grind =]
theorem binaryTwoUp_one : binaryTwoUp 1 = 1 := by
  rw [binaryTwoUp_eq_iff]
  refine ⟨⟨fun i hi ↦ ?_, fun k hlo hhi ↦ by omega⟩, fun m' hm' hAdm ↦ ?_⟩
  · obtain rfl : i = 0 := by omega
    simp
  · obtain rfl : m' = 0 := by omega
    exact hAdm.1 0 (by omega) binaryTwoUp_zero.symm

@[simp, grind =]
theorem binaryTwoUp_two : binaryTwoUp 2 = 2 := by
  rw [binaryTwoUp_eq_iff]
  refine ⟨⟨fun i hi ↦ ?_, fun k hlo hhi ↦ ?_⟩, fun m' hm' hAdm ↦ ?_⟩
  · interval_cases i <;> simp
  · obtain rfl : k = 1 := by omega
    rw [binaryTwoUp_one]; decide
  · interval_cases m'
    · exact hAdm.1 0 (by omega) binaryTwoUp_zero.symm
    · exact hAdm.1 1 (by omega) binaryTwoUp_one.symm

/-- Odd-index perpendicularity window (Remark 2.1): for `2 ≤ k` and `k ≤ j ≤ 2 * k - 2`,
`binaryTwoUp (2 * k - 1)` is binary perpendicular to `binaryTwoUp j`. -/
theorem binaryTwoUp_odd_perp {k j : ℕ} (hk : 2 ≤ k) (hlo : k ≤ j) (hhi : j ≤ 2 * k - 2) :
    BinPerp (binaryTwoUp (2 * k - 1)) (binaryTwoUp j) :=
  binaryTwoUp_perp (by omega) (by omega)

/-- Even-index perpendicularity window (Remark 2.1): for `1 ≤ k` and `k ≤ j ≤ 2 * k - 1`,
`binaryTwoUp (2 * k)` is binary perpendicular to `binaryTwoUp j`. -/
theorem binaryTwoUp_even_perp {k j : ℕ} (hk : 1 ≤ k) (hlo : k ≤ j) (hhi : j ≤ 2 * k - 1) :
    BinPerp (binaryTwoUp (2 * k)) (binaryTwoUp j) :=
  binaryTwoUp_perp (by omega) (by omega)

/-! ### Definition 1 (`binaryTwoUpDef1`) and equivalence with Definition 4 -/

/-- Step admissibility in Definition 1: for step `k` and upper index `u` (`2 * k - 2` for the odd
term `a₁ (2 * k - 1)`, `2 * k - 1` for the even term `a₁ (2 * k)`), `m` does not appear among
`a₁ 0, ..., a₁ k` and the list `m :: (listIcc k u).map a₁` is `List.Pairwise BinPerp`. -/
def IsDef1StepAdmissible (a : ℕ → ℕ) (k u m : ℕ) : Prop :=
  (∀ i ≤ k, m ≠ a i) ∧ (m :: (listIcc k u).map a).Pairwise BinPerp

/-- Definitional expansion of `BinaryTwoUp.IsDef1StepAdmissible`. -/
theorem isDef1StepAdmissible_def (a : ℕ → ℕ) (k u m : ℕ) :
    IsDef1StepAdmissible a k u m =
      ((∀ i ≤ k, m ≠ a i) ∧ (m :: (listIcc k u).map a).Pairwise BinPerp) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsDef1StepAdmissible`. -/
@[simp, grind =]
theorem isDef1StepAdmissible_iff {a : ℕ → ℕ} {k u m : ℕ} :
    IsDef1StepAdmissible a k u m ↔
      (∀ i ≤ k, m ≠ a i) ∧ (m :: (listIcc k u).map a).Pairwise BinPerp := by rfl

/-- Decidability of `BinaryTwoUp.IsDef1StepAdmissible a k u`. -/
instance instDecidablePredIsDef1StepAdmissible (a : ℕ → ℕ) (k u : ℕ) :
    DecidablePred (IsDef1StepAdmissible a k u) := fun m ↦
  decidable_of_iff
    ((∀ i : Fin (k + 1), m ≠ a i.1) ∧ (m :: (listIcc k u).map a).Pairwise BinPerp)
    (by
      rw [isDef1StepAdmissible_iff]
      exact and_congr ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩,
        fun h i ↦ h i.1 (Nat.le_of_lt_succ i.2)⟩ Iff.rfl)

private theorem pairwise_binPerp_map_icc {a : ℕ → ℕ} {k u : ℕ} (hku : k ≤ u)
    (hperp : ∀ x y, k ≤ x → x < y → y ≤ u → BinPerp (a y) (a x)) :
    ((listIcc k u).map a).Pairwise BinPerp := by
  have hlt : (listIcc k u).Pairwise (· < ·) := by
    rw [listIcc_eq_ico_succ hku]; exact List.Ico.pairwise_lt _ _
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hlt
  intro x y hx hy hxy
  exact (hperp x y (mem_listIcc.mp hx).1 hxy (mem_listIcc.mp hy).2).symm

private theorem exists_isDef1StepAdmissible {a : ℕ → ℕ} {k u : ℕ} (hku : k ≤ u)
    (hwin : ((listIcc k u).map a).Pairwise BinPerp) :
    ∃ m : ℕ, IsDef1StepAdmissible a k u m := by
  obtain ⟨e, he⟩ := exists_two_pow_gt_prefix (u + 1) (fun i _ ↦ a i)
  refine ⟨2 ^ e, isDef1StepAdmissible_iff.mpr ⟨fun i hi hEq ↦ (he i (by omega)).ne hEq.symm,
    List.pairwise_cons.mpr ⟨?_, hwin⟩⟩⟩
  intro v hv
  rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
  rw [binPerp_two_pow_left]
  exact Nat.testBit_eq_false_of_lt (he j (by have := (mem_listIcc.mp hj).2; omega))

private noncomputable def binaryTwoUpDef1PrefixAux :
    ∀ k : ℕ, { a : ℕ → ℕ //
      ∀ i j, i ≤ 2 * k → (i + 1) / 2 ≤ j → j < i → BinPerp (a i) (a j) }
  | 0 => ⟨fun _ ↦ 0, fun _ _ hi _ hji ↦ by omega⟩
  | 1 => ⟨fun i ↦ i, fun i j hi hlo hji ↦ by
      obtain rfl : i = 2 := by omega
      obtain rfl : j = 1 := by omega
      decide⟩
  | k + 2 =>
    let K := k + 2
    let a₀ := (binaryTwoUpDef1PrefixAux (k + 1)).1
    have ha₀ := (binaryTwoUpDef1PrefixAux (k + 1)).2
    have hex₁ := exists_isDef1StepAdmissible (a := a₀) (k := K) (u := 2 * K - 2) (by omega)
      (pairwise_binPerp_map_icc (by omega) fun x y hx hxy hy ↦ ha₀ y x (by omega) (by omega) hxy)
    let m₁ := Nat.find hex₁
    let a₁ : ℕ → ℕ := fun i ↦ if i < 2 * K - 1 then a₀ i else m₁
    have ha₁ : ∀ i j, i ≤ 2 * K - 1 → (i + 1) / 2 ≤ j → j < i → BinPerp (a₁ i) (a₁ j) := by
      intro i j hi hlo hji
      have hjlt : j < 2 * K - 1 := by omega
      by_cases hilt : i < 2 * K - 1
      · simp only [a₁, hilt, hjlt, ↓reduceIte]
        exact ha₀ i j (by omega) hlo hji
      · simp only [a₁, hilt, hjlt, ↓reduceIte]
        have hj_mem : a₀ j ∈ (listIcc K (2 * K - 2)).map a₀ :=
          List.mem_map.mpr ⟨j, mem_listIcc.mpr ⟨by omega, by omega⟩, rfl⟩
        exact (List.pairwise_cons.mp (isDef1StepAdmissible_iff.mp (Nat.find_spec hex₁)).2).1
          _ hj_mem
    have hex₂ := exists_isDef1StepAdmissible (a := a₁) (k := K) (u := 2 * K - 1) (by omega)
      (pairwise_binPerp_map_icc (by omega) fun x y hx hxy hy ↦ ha₁ y x (by omega) (by omega) hxy)
    let m₂ := Nat.find hex₂
    ⟨fun i ↦ if i < 2 * K then a₁ i else m₂, by
      intro i j hi hlo hji
      have hjlt : j < 2 * K := by omega
      by_cases hilt : i < 2 * K
      · simp only [hilt, hjlt, ↓reduceIte]
        exact ha₁ i j (by omega) hlo hji
      · simp only [hilt, hjlt, ↓reduceIte]
        have hj_mem : a₁ j ∈ (listIcc K (2 * K - 1)).map a₁ :=
          List.mem_map.mpr ⟨j, mem_listIcc.mpr ⟨by omega, by omega⟩, rfl⟩
        exact (List.pairwise_cons.mp (isDef1StepAdmissible_iff.mp (Nat.find_spec hex₂)).2).1
          _ hj_mem⟩

private theorem binaryTwoUpDef1PrefixAux_agree :
    ∀ {k₁ k₂ : ℕ} (_ : k₁ ≤ k₂) {i : ℕ} (_ : i ≤ 2 * k₁),
      (binaryTwoUpDef1PrefixAux k₂).1 i = (binaryTwoUpDef1PrefixAux k₁).1 i := by
  intro k₁ k₂ hk
  induction hk with
  | refl => intro _ _; rfl
  | @step m hm ih =>
    intro i hi
    have hle : k₁ ≤ m := hm
    rcases m with _ | m
    · obtain rfl : k₁ = 0 := by omega
      obtain rfl : i = 0 := by omega
      rfl
    · have hilt1 : i < 2 * (m + 2) - 1 := by omega
      have hilt2 : i < 2 * (m + 2) := by omega
      calc
        (binaryTwoUpDef1PrefixAux (m + 2)).1 i
          = (binaryTwoUpDef1PrefixAux (m + 1)).1 i := by
            simp [binaryTwoUpDef1PrefixAux, hilt2, hilt1]
        _ = (binaryTwoUpDef1PrefixAux k₁).1 i := ih hi

/-- **Definition 1** of the Binary Two-Up Sequence (`A354169`, two-term-per-step version):
`a₁(0) = 0, a₁(1) = 1, a₁(2) = 2`, and for each `k ≥ 2`, `a₁(2k - 1)` is the smallest `m ≥ 0`
not among `a₁(0), ..., a₁(k)` such that `m :: (listIcc k (2 * k - 2)).map a₁` is
`List.Pairwise BinPerp`, and `a₁(2k)` is the smallest `m' ≥ 0` not among `a₁(0), ..., a₁(k)`
such that `m' :: (listIcc k (2 * k - 1)).map a₁` is `List.Pairwise BinPerp`. -/
noncomputable def binaryTwoUpDef1 (n : ℕ) : ℕ :=
  (binaryTwoUpDef1PrefixAux ((n + 1) / 2)).1 n

private theorem binaryTwoUpDef1_eq_prefixAux {k i : ℕ} (hi : i ≤ 2 * k) :
    binaryTwoUpDef1 i = (binaryTwoUpDef1PrefixAux k).1 i :=
  (binaryTwoUpDef1PrefixAux_agree (by omega : (i + 1) / 2 ≤ k) (by omega)).symm

@[simp, grind =] theorem binaryTwoUpDef1_zero : binaryTwoUpDef1 0 = 0 := by rfl
@[simp, grind =] theorem binaryTwoUpDef1_one : binaryTwoUpDef1 1 = 1 := by rfl
@[simp, grind =] theorem binaryTwoUpDef1_two : binaryTwoUpDef1 2 = 2 := by rfl

private theorem isDef1StepAdmissible_congr {a b : ℕ → ℕ} {k u m : ℕ}
    (hk : ∀ i ≤ max k u, a i = b i) :
    IsDef1StepAdmissible a k u m ↔ IsDef1StepAdmissible b k u m := by
  rw [isDef1StepAdmissible_iff, isDef1StepAdmissible_iff]
  have hmap : (listIcc k u).map a = (listIcc k u).map b :=
    List.map_congr_left fun j hj ↦ hk j ((mem_listIcc.mp hj).2.trans (le_max_right k u))
  exact and_congr (forall₂_congr fun i hi ↦ by rw [hk i (hi.trans (le_max_left k u))])
    (by rw [hmap])

/-- Odd-step characterization of `binaryTwoUpDef1 (2 * k - 1)` for `2 ≤ k`. -/
theorem binaryTwoUpDef1_odd_eq_iff {k m : ℕ} (hk : 2 ≤ k) :
    binaryTwoUpDef1 (2 * k - 1) = m ↔
      IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 2) m ∧
        ∀ m' < m, ¬ IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 2) m' := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [binaryTwoUpDef1_eq_prefixAux (k := k' + 2) (by omega)]
  have hlt2 : 2 * (k' + 2) - 1 < 2 * (k' + 2) := by omega
  have hlt1 : ¬ (2 * (k' + 2) - 1 < 2 * (k' + 2) - 1) := by omega
  simp only [binaryTwoUpDef1PrefixAux, hlt2, hlt1, ↓reduceIte, Nat.find_eq_iff]
  have hcongr : ∀ x : ℕ,
      IsDef1StepAdmissible (binaryTwoUpDef1PrefixAux (k' + 1)).1 (k' + 2) (2 * (k' + 2) - 2) x ↔
        IsDef1StepAdmissible binaryTwoUpDef1 (k' + 2) (2 * (k' + 2) - 2) x := fun _ ↦
    isDef1StepAdmissible_congr fun _ _ ↦
      (binaryTwoUpDef1_eq_prefixAux (k := k' + 1) (by omega)).symm
  simp only [hcongr]

/-- Even-step characterization of `binaryTwoUpDef1 (2 * k)` for `2 ≤ k`. -/
theorem binaryTwoUpDef1_even_eq_iff {k m : ℕ} (hk : 2 ≤ k) :
    binaryTwoUpDef1 (2 * k) = m ↔
      IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 1) m ∧
        ∀ m' < m, ¬ IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 1) m' := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [binaryTwoUpDef1_eq_prefixAux (k := k' + 2) (by omega)]
  have hnot : ¬ (2 * (k' + 2) < 2 * (k' + 2)) := by omega
  simp only [binaryTwoUpDef1PrefixAux, hnot, ↓reduceIte, Nat.find_eq_iff]
  refine and_congr ?_ (forall₂_congr fun _ _ ↦ not_congr ?_) <;>
  · apply isDef1StepAdmissible_congr
    intro i hi
    have hilt2 : i < 2 * (k' + 2) := by omega
    rw [binaryTwoUpDef1_eq_prefixAux (k := k' + 2) (by omega)]
    simp [binaryTwoUpDef1PrefixAux, hilt2]

private theorem isDef1StepAdmissible_iff_isStepAdmissible_binaryTwoUp {k u m : ℕ}
    (hk : 2 ≤ k) (hu : u = 2 * k - 2 ∨ u = 2 * k - 1) :
    IsDef1StepAdmissible binaryTwoUp k u m ↔ IsStepAdmissible binaryTwoUp (u + 1) m := by
  rw [isDef1StepAdmissible_iff, isStepAdmissible_iff, show (u + 1 + 1) / 2 = k by omega]
  have htail : ((listIcc k u).map binaryTwoUp).Pairwise BinPerp :=
    pairwise_binPerp_map_icc (by omega) fun x y hx hxy hy ↦ binaryTwoUp_perp (by omega) hxy
  rw [List.pairwise_cons, and_iff_left htail]
  constructor
  · rintro ⟨hlo, hperp⟩
    refine ⟨fun i hi ↦ ?_, fun j hjlo hjhi ↦
      hperp _ (List.mem_map.mpr ⟨j, mem_listIcc.mpr ⟨hjlo, by omega⟩, rfl⟩)⟩
    by_cases hik : i ≤ k
    · exact hlo i hik
    · intro hEq
      have hi_mem : binaryTwoUp i ∈ (listIcc k u).map binaryTwoUp :=
        List.mem_map.mpr ⟨i, mem_listIcc.mpr ⟨by omega, by omega⟩, rfl⟩
      have hm0 : m = 0 := binPerp_self.mp (hEq ▸ hperp (binaryTwoUp i) hi_mem)
      exact hlo 0 (by omega) (hm0.trans binaryTwoUp_zero.symm)
  · rintro ⟨hne, hperp⟩
    refine ⟨fun i hi ↦ hne i (by omega), fun v hv ↦ ?_⟩
    rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
    exact hperp j (mem_listIcc.mp hj).1 (by have := (mem_listIcc.mp hj).2; omega)

/-- **Equivalence of Definitions 1 and 4**: for every `n : ℕ`,
`binaryTwoUpDef1 n = binaryTwoUp n`. -/
theorem binaryTwoUpDef1_eq_binaryTwoUp (n : ℕ) : binaryTwoUpDef1 n = binaryTwoUp n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | n'
    · simp
    · simp
    · simp
    · set m := n' + 3
      by_cases hpar : m % 2 = 1
      · let k := (m + 1) / 2
        have hk : 2 ≤ k := by omega
        have hm_eq : m = 2 * k - 1 := by omega
        rw [hm_eq, binaryTwoUpDef1_odd_eq_iff hk]
        have hcongr : ∀ x : ℕ,
            IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 2) x ↔
              IsStepAdmissible binaryTwoUp (2 * k - 1) x := fun x ↦ by
          rw [isDef1StepAdmissible_congr fun i hi ↦ ih i (by omega),
            isDef1StepAdmissible_iff_isStepAdmissible_binaryTwoUp hk (Or.inl rfl),
            show 2 * k - 2 + 1 = 2 * k - 1 by omega]
        simp only [hcongr]
        exact binaryTwoUp_eq_iff.mp rfl
      · let k := m / 2
        have hk : 2 ≤ k := by omega
        have hm_eq : m = 2 * k := by omega
        rw [hm_eq, binaryTwoUpDef1_even_eq_iff hk]
        have hcongr : ∀ x : ℕ,
            IsDef1StepAdmissible binaryTwoUpDef1 k (2 * k - 1) x ↔
              IsStepAdmissible binaryTwoUp (2 * k) x := fun x ↦ by
          rw [isDef1StepAdmissible_congr fun i hi ↦ ih i (by omega),
            isDef1StepAdmissible_iff_isStepAdmissible_binaryTwoUp hk (Or.inr rfl),
            show 2 * k - 1 + 1 = 2 * k by omega]
        simp only [hcongr]
        exact binaryTwoUp_eq_iff.mp rfl

/-! ### Definitions 2 and 3 (`IsNextPerpSeq`, `IsPrevHalfPerpSeq`, `Pi.Lex`) -/

/-- Property in Definition 2: `B` is an injective sequence of natural numbers such that `B n` is
binary perpendicular to each of the next `n` terms `B (n + 1), ..., B (2 * n)`. -/
def IsNextPerpSeq (B : ℕ → ℕ) : Prop :=
  Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n → BinPerp (B n) (B (n + j))

/-- Definitional expansion of `BinaryTwoUp.IsNextPerpSeq`. -/
theorem isNextPerpSeq_def (B : ℕ → ℕ) :
    IsNextPerpSeq B =
      (Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n → BinPerp (B n) (B (n + j))) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsNextPerpSeq`. -/
@[simp, grind =]
theorem isNextPerpSeq_iff {B : ℕ → ℕ} :
    IsNextPerpSeq B ↔
      Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n → BinPerp (B n) (B (n + j)) := by rfl

/-- Property in Definition 3: `B` is an injective sequence of natural numbers such that `B n` is
binary perpendicular to each of the previous `⌊n / 2⌋` terms `B (n - 1), ..., B (n - n / 2)`. -/
def IsPrevHalfPerpSeq (B : ℕ → ℕ) : Prop :=
  Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n / 2 → BinPerp (B n) (B (n - j))

/-- Definitional expansion of `BinaryTwoUp.IsPrevHalfPerpSeq`. -/
theorem isPrevHalfPerpSeq_def (B : ℕ → ℕ) :
    IsPrevHalfPerpSeq B =
      (Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n / 2 → BinPerp (B n) (B (n - j))) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsPrevHalfPerpSeq`. -/
@[simp, grind =]
theorem isPrevHalfPerpSeq_iff {B : ℕ → ℕ} :
    IsPrevHalfPerpSeq B ↔
      Function.Injective B ∧ ∀ n j, 1 ≤ j → j ≤ n / 2 → BinPerp (B n) (B (n - j)) := by rfl

/-- Equivalence of the sequence properties in Definitions 2 and 3. -/
theorem isNextPerpSeq_iff_isPrevHalfPerpSeq {B : ℕ → ℕ} :
    IsNextPerpSeq B ↔ IsPrevHalfPerpSeq B := by
  rw [isNextPerpSeq_iff, isPrevHalfPerpSeq_iff]
  refine and_congr Iff.rfl ⟨fun h n j hj1 hj2 ↦ ?_, fun h n j hj1 hj2 ↦ ?_⟩
  · have h' := h (n - j) j hj1 (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h'
    exact h'.symm
  · have h' := h (n + j) j hj1 (by omega)
    rw [Nat.add_sub_cancel] at h'
    exact h'.symm

/-- The Binary Two-Up Sequence satisfies `IsPrevHalfPerpSeq`. -/
theorem isPrevHalfPerpSeq_binaryTwoUp : IsPrevHalfPerpSeq binaryTwoUp :=
  ⟨binaryTwoUp_injective, fun _ _ hj1 hj2 ↦ binaryTwoUp_perp (by omega) (by omega)⟩

/-- The Binary Two-Up Sequence satisfies `IsNextPerpSeq`. -/
theorem isNextPerpSeq_binaryTwoUp : IsNextPerpSeq binaryTwoUp :=
  isNextPerpSeq_iff_isPrevHalfPerpSeq.mpr isPrevHalfPerpSeq_binaryTwoUp

/-- Lexicographical earliness of `binaryTwoUp` among sequences satisfying `IsPrevHalfPerpSeq`
(Definition 3). -/
theorem piLex_binaryTwoUp_of_isPrevHalfPerpSeq {B : ℕ → ℕ}
    (hB : IsPrevHalfPerpSeq B) (hne : B ≠ binaryTwoUp) :
    Pi.Lex (· < ·) (· < ·) binaryTwoUp B := by
  classical
  have hex : ∃ n, B n ≠ binaryTwoUp n := Function.ne_iff.mp hne
  let n₀ := Nat.find hex
  have hn₀_ne : B n₀ ≠ binaryTwoUp n₀ := Nat.find_spec hex
  have hn₀_eq : ∀ i < n₀, binaryTwoUp i = B i := fun i hi ↦
    (Decidable.not_not.mp (Nat.find_min hex hi)).symm
  refine ⟨n₀, hn₀_eq, ?_⟩
  have hAdmB : IsStepAdmissible B n₀ (B n₀) := by
    refine ⟨fun i hi hEq ↦ hi.ne' (hB.1 hEq), fun k hlo hhi ↦ ?_⟩
    have h' := hB.2 n₀ (n₀ - k) (by omega) (by omega)
    rwa [Nat.sub_sub_self (by omega)] at h'
  exact lt_of_le_of_ne
    (binaryTwoUp_le_of_isStepAdmissible ((isStepAdmissible_congr hn₀_eq).mpr hAdmB)) hn₀_ne.symm

/-- Lexicographical earliness of `binaryTwoUp` among sequences satisfying `IsNextPerpSeq`
(Definition 2). -/
theorem piLex_binaryTwoUp_of_isNextPerpSeq {B : ℕ → ℕ}
    (hB : IsNextPerpSeq B) (hne : B ≠ binaryTwoUp) :
    Pi.Lex (· < ·) (· < ·) binaryTwoUp B :=
  piLex_binaryTwoUp_of_isPrevHalfPerpSeq (isNextPerpSeq_iff_isPrevHalfPerpSeq.mp hB) hne

/-- **Definition 2** (uniqueness equivalence): `B = binaryTwoUp` if and only if `B` satisfies
`IsNextPerpSeq` and precedes every distinct `C` satisfying `IsNextPerpSeq` under `Pi.Lex`. -/
theorem eq_binaryTwoUp_iff_isLexEarliest_nextPerp {B : ℕ → ℕ} :
    B = binaryTwoUp ↔
      IsNextPerpSeq B ∧ ∀ C, IsNextPerpSeq C → C ≠ B → Pi.Lex (· < ·) (· < ·) B C := by
  constructor
  · rintro rfl
    exact ⟨isNextPerpSeq_binaryTwoUp, fun C hC hne ↦ piLex_binaryTwoUp_of_isNextPerpSeq hC hne⟩
  · rintro ⟨hB, hmin⟩
    by_contra hne
    have h1 : toLex B < toLex binaryTwoUp :=
      hmin binaryTwoUp isNextPerpSeq_binaryTwoUp (Ne.symm hne)
    have h2 : toLex binaryTwoUp < toLex B := piLex_binaryTwoUp_of_isNextPerpSeq hB hne
    exact lt_asymm h1 h2

/-- **Definition 3** (uniqueness equivalence): `B = binaryTwoUp` if and only if `B` satisfies
`IsPrevHalfPerpSeq` and precedes every distinct `C` satisfying `IsPrevHalfPerpSeq` under
`Pi.Lex`. -/
theorem eq_binaryTwoUp_iff_isLexEarliest_prevHalfPerp {B : ℕ → ℕ} :
    B = binaryTwoUp ↔
      IsPrevHalfPerpSeq B ∧
        ∀ C, IsPrevHalfPerpSeq C → C ≠ B → Pi.Lex (· < ·) (· < ·) B C := by
  simp only [← isNextPerpSeq_iff_isPrevHalfPerpSeq]
  exact eq_binaryTwoUp_iff_isLexEarliest_nextPerp

/-! ### Section 3: Power-of-`2` appearance in order and Remark 6 -/

private theorem two_pow_isStepAdmissible_of_forall_testBit_false {n e : ℕ}
    (hfirst : ∀ k < n, (binaryTwoUp k).testBit e = false) :
    IsStepAdmissible binaryTwoUp n (2 ^ e) := by
  refine ⟨fun i hi hEq ↦ ?_, fun k _ hhi ↦ ?_⟩
  · have ht : (binaryTwoUp i).testBit e = true := by rw [← hEq]; simp
    exact Bool.false_ne_true ((hfirst i hi).symm.trans ht)
  · rw [binPerp_two_pow_left]; exact hfirst k hhi

/-- The first time bit `e` is `true` in `binaryTwoUp`, the term equals `2 ^ e` (Section 3). -/
theorem eq_two_pow_of_first_testBit {n e : ℕ}
    (he : (binaryTwoUp n).testBit e = true)
    (hfirst : ∀ k < n, (binaryTwoUp k).testBit e = false) :
    binaryTwoUp n = 2 ^ e :=
  le_antisymm
    (binaryTwoUp_le_of_isStepAdmissible (two_pow_isStepAdmissible_of_forall_testBit_false hfirst))
    (Nat.ge_two_pow_of_testBit he)

private theorem exists_le_eq_two_pow_of_testBit {k e : ℕ}
    (hb : (binaryTwoUp k).testBit e = true) :
    ∃ m ≤ k, binaryTwoUp m = 2 ^ e := by
  classical
  have hex : ∃ m, (binaryTwoUp m).testBit e = true := ⟨k, hb⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hb, eq_two_pow_of_first_testBit (Nat.find_spec hex) ?_⟩
  intro j hj
  exact Bool.eq_false_iff.mpr (Nat.find_min hex hj)

/-- Every power of `2` appears at a unique index in `binaryTwoUp` (Section 3, `A354767`). -/
theorem existsUnique_binaryTwoUp_eq_two_pow (e : ℕ) : ∃! n : ℕ, binaryTwoUp n = 2 ^ e := by
  have hex_bit : ∃ n : ℕ, (binaryTwoUp n).testBit e = true := by
    by_contra! hall
    have hlt_pow : ∀ n ≤ 2 ^ (e + 1), binaryTwoUp n < 2 ^ (e + 1) := fun n _ ↦
      lt_of_le_of_lt
        (binaryTwoUp_le_of_isStepAdmissible
          (two_pow_isStepAdmissible_of_forall_testBit_false fun k _ ↦
            Bool.eq_false_iff.mpr (hall k)))
        (Nat.pow_lt_pow_right (by omega) (by omega))
    let f : Fin (2 ^ (e + 1) + 1) → Fin (2 ^ (e + 1)) := fun i ↦
      ⟨binaryTwoUp i.1, hlt_pow i.1 (Nat.le_of_lt_succ i.2)⟩
    have hinj : Function.Injective f := fun _ _ hij ↦
      Fin.ext (binaryTwoUp_injective (congrArg Fin.val hij))
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rcases hex_bit with ⟨k, hk⟩
  rcases exists_le_eq_two_pow_of_testBit hk with ⟨m₀, _, hm₀⟩
  exact ⟨m₀, hm₀, fun m hm ↦ binaryTwoUp_injective (hm.trans hm₀.symm)⟩

/-- The unique index `n` at which `binaryTwoUp n = 2 ^ e` (`A354767`). -/
noncomputable def twoPowPos (e : ℕ) : ℕ :=
  Classical.choose (existsUnique_binaryTwoUp_eq_two_pow e).exists

/-- Definitional expansion of `BinaryTwoUp.twoPowPos`. -/
theorem twoPowPos_def (e : ℕ) :
    twoPowPos e = Classical.choose (existsUnique_binaryTwoUp_eq_two_pow e).exists := by rfl

@[simp]
theorem binaryTwoUp_twoPowPos (e : ℕ) : binaryTwoUp (twoPowPos e) = 2 ^ e :=
  Classical.choose_spec (existsUnique_binaryTwoUp_eq_two_pow e).exists

/-- Uniqueness characterization of `twoPowPos e`. -/
theorem eq_twoPowPos_of_eq_two_pow {n e : ℕ} (h : binaryTwoUp n = 2 ^ e) :
    n = twoPowPos e :=
  binaryTwoUp_injective (h.trans (binaryTwoUp_twoPowPos e).symm)

/-- Every power of `2` occurs at a strictly positive index (`0 < twoPowPos e`). -/
theorem twoPowPos_pos (e : ℕ) : 0 < twoPowPos e := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have h := binaryTwoUp_twoPowPos e
  rw [h0, binaryTwoUp_zero] at h
  have hpos : 0 < 2 ^ e := by positivity
  omega

/-- Powers of `2` appear in strictly increasing order in `binaryTwoUp` (`StrictMono twoPowPos`). -/
theorem strictMono_twoPowPos : StrictMono twoPowPos := by
  refine strictMono_nat_of_lt_succ fun e ↦ ?_
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h := congrArg binaryTwoUp heq
    rw [binaryTwoUp_twoPowPos, binaryTwoUp_twoPowPos] at h
    have hlt_pow : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · have hfirst : ∀ k < twoPowPos (e + 1), (binaryTwoUp k).testBit e = false := by
      intro k hk
      cases hb : (binaryTwoUp k).testBit e
      · rfl
      · rcases exists_le_eq_two_pow_of_testBit hb with ⟨m₀, hm₀_le, hm₀_eq⟩
        have hm₀_pos := eq_twoPowPos_of_eq_two_pow hm₀_eq
        omega
    have hle_val : binaryTwoUp (twoPowPos (e + 1)) ≤ 2 ^ e :=
      binaryTwoUp_le_of_isStepAdmissible (two_pow_isStepAdmissible_of_forall_testBit_false hfirst)
    rw [binaryTwoUp_twoPowPos] at hle_val
    have hlt_pow : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-- **Remark 6 (Part 1)**: if `binaryTwoUp t = 2 ^ e`, then no other term at index `m ≤ 2 * t`
contains bit `e` in its binary expansion. -/
theorem testBit_eq_false_of_two_pow_at {t m e : ℕ}
    (ht : binaryTwoUp t = 2 ^ e) (hm : m ≤ 2 * t) (hne : m ≠ t) :
    (binaryTwoUp m).testBit e = false := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · cases hb : (binaryTwoUp m).testBit e
    · rfl
    · rcases exists_le_eq_two_pow_of_testBit hb with ⟨m₀, hm₀_le, hm₀_eq⟩
      have hm₀_t : m₀ = t := binaryTwoUp_injective (hm₀_eq.trans ht.symm)
      omega
  · have hperp : BinPerp (binaryTwoUp m) (binaryTwoUp t) := binaryTwoUp_perp (by omega) hgt
    rwa [ht, binPerp_two_pow_right] at hperp

/-- **Remark 6 (Part 2)**: if `binaryTwoUp t = 2 ^ e` is freed after step `2 * t` and bit `e`
remains unused on `(2 * t, r]`, then for every `b ≠ e` and `m ≤ r`, `2 ^ b + 2 ^ e ≠ binaryTwoUp m`.
-/
theorem ne_binaryTwoUp_of_two_pow_freed {t r m b e : ℕ}
    (ht : binaryTwoUp t = 2 ^ e) (hb : b ≠ e)
    (hclear : ∀ j, 2 * t < j → j ≤ r → (binaryTwoUp j).testBit e = false)
    (hm : m ≤ r) :
    2 ^ b + 2 ^ e ≠ binaryTwoUp m := by
  intro hEq
  have hsum : ∑ i ∈ ({b, e} : Finset ℕ), 2 ^ i = 2 ^ b + 2 ^ e := Finset.sum_pair hb
  have hbit : (binaryTwoUp m).testBit e = true := by
    rw [← hEq, ← hsum, Nat.testBit_sum_two_pow]; simp
  by_cases hmt : m = t
  · subst hmt
    rw [ht] at hEq
    have hpos : 0 < 2 ^ b := by positivity
    omega
  · by_cases hm2t : m ≤ 2 * t
    · exact Bool.false_ne_true ((testBit_eq_false_of_two_pow_at ht hm2t hmt).symm.trans hbit)
    · exact Bool.false_ne_true ((hclear m (by omega) hm).symm.trans hbit)

/-! ### Free bits and the Section 3.2 construction theorem -/

/-- The finite set of `1`-bit exponents that have appeared in `binaryTwoUp 1, ..., binaryTwoUp n`.
-/
noncomputable def usedBitsUpTo (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).biUnion fun k ↦ Finset.equivBitIndices (binaryTwoUp k)

/-- Definitional expansion of `BinaryTwoUp.usedBitsUpTo`. -/
theorem usedBitsUpTo_def (n : ℕ) :
    usedBitsUpTo n = (Finset.Icc 1 n).biUnion fun k ↦ Finset.equivBitIndices (binaryTwoUp k) := by
  rfl

@[simp, grind =]
theorem mem_usedBitsUpTo {n b : ℕ} :
    b ∈ usedBitsUpTo n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ (binaryTwoUp k).testBit b = true := by
  rw [usedBitsUpTo_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hb⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact ⟨k, hk1, hkn, by simpa [Finset.equivBitIndices_apply] using hb⟩
  · rintro ⟨k, hk1, hkn, hb⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, by simp [hb]⟩

@[simp]
theorem usedBitsUpTo_zero : usedBitsUpTo 0 = ∅ := by ext; simp

theorem usedBitsUpTo_succ (n : ℕ) :
    usedBitsUpTo (n + 1) = usedBitsUpTo n ∪ Finset.equivBitIndices (binaryTwoUp (n + 1)) := by
  ext b
  simp only [mem_usedBitsUpTo, Finset.mem_union, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices]
  constructor
  · rintro ⟨k, hk1, hkle, hb⟩
    rcases eq_or_lt_of_le hkle with rfl | hlt
    · exact Or.inr hb
    · exact Or.inl ⟨k, hk1, by omega, hb⟩
  · rintro (⟨k, hk1, hkle, hb⟩ | hb)
    · exact ⟨k, hk1, by omega, hb⟩
    · exact ⟨n + 1, by omega, le_rfl, hb⟩

/-- The number of distinct `1`-bit exponents used up to index `n` (which equals the next unused
power-of-`2` exponent). -/
noncomputable def nextExp (n : ℕ) : ℕ :=
  (usedBitsUpTo n).card

/-- Definitional expansion of `BinaryTwoUp.nextExp`. -/
theorem nextExp_def (n : ℕ) : nextExp n = (usedBitsUpTo n).card := by rfl

@[simp]
theorem nextExp_zero : nextExp 0 = 0 := by
  rw [nextExp_def, usedBitsUpTo_zero, Finset.card_empty]

/-- Because powers of `2` appear in strictly increasing order without gaps, the set of bit
exponents used up to index `n` is the contiguous initial segment `Finset.range (nextExp n)`. -/
theorem usedBitsUpTo_eq_range_nextExp (n : ℕ) : usedBitsUpTo n = Finset.range (nextExp n) := by
  have hclosed : ∀ b ∈ usedBitsUpTo n, ∀ a < b, a ∈ usedBitsUpTo n := by
    intro b hb a hab
    rcases mem_usedBitsUpTo.mp hb with ⟨k, _, hkn, hkb⟩
    rcases exists_le_eq_two_pow_of_testBit hkb with ⟨m₀, hm₀_le, hm₀_eq⟩
    have hm₀_pos := eq_twoPowPos_of_eq_two_pow hm₀_eq
    have ha_lt : twoPowPos a < twoPowPos b := strictMono_twoPowPos hab
    refine mem_usedBitsUpTo.mpr ⟨twoPowPos a, twoPowPos_pos a, by omega, ?_⟩
    rw [binaryTwoUp_twoPowPos, Nat.testBit_two_pow]; simp
  have hsub : usedBitsUpTo n ⊆ Finset.range (nextExp n) := by
    intro b hb
    rw [Finset.mem_range]
    by_contra! hle
    have hrange_sub : Finset.range (b + 1) ⊆ usedBitsUpTo n := fun a ha ↦ by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) with rfl | hlt
      · exact hb
      · exact hclosed b hb a hlt
    have hcard := Finset.card_le_card hrange_sub
    rw [Finset.card_range, ← nextExp_def] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, nextExp_def])

private theorem forall_lt_succ_testBit_false_of_notMem_usedBitsUpTo {n e : ℕ}
    (hnot : e ∉ usedBitsUpTo n) : ∀ k < n + 1, (binaryTwoUp k).testBit e = false := by
  intro k hk
  rcases k with _ | k
  · simp
  · cases hb : (binaryTwoUp (k + 1)).testBit e
    · rfl
    · exact absurd (mem_usedBitsUpTo.mpr ⟨k + 1, by omega, by omega, hb⟩) hnot

private theorem subset_usedBitsUpTo_of_two_le_popcount {n : ℕ}
    (hw : 2 ≤ (binaryTwoUp (n + 1)).popcount) :
    Finset.equivBitIndices (binaryTwoUp (n + 1)) ⊆ usedBitsUpTo n := by
  intro e he
  by_contra hnot
  have he_bit : (binaryTwoUp (n + 1)).testBit e = true := by
    simpa [Finset.equivBitIndices_apply] using he
  have hpow := eq_two_pow_of_first_testBit he_bit
    (forall_lt_succ_testBit_false_of_notMem_usedBitsUpTo hnot)
  rw [hpow, Nat.popcount_two_pow] at hw
  omega

/-- Every weight-`1` term `binaryTwoUp (n + 1)` equals `2 ^ (nextExp n)`. -/
theorem binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one {n : ℕ}
    (hw : (binaryTwoUp (n + 1)).popcount = 1) :
    binaryTwoUp (n + 1) = 2 ^ nextExp n := by
  rcases Nat.popcount_eq_one_iff.mp hw with ⟨e, he⟩
  have he_not : e ∉ usedBitsUpTo n := by
    intro hmem
    rcases mem_usedBitsUpTo.mp hmem with ⟨k, _, hkn, hkb⟩
    rcases exists_le_eq_two_pow_of_testBit hkb with ⟨m₀, hm₀_le, hm₀_eq⟩
    have hm₀_eq' : m₀ = n + 1 := binaryTwoUp_injective (hm₀_eq.trans he.symm)
    omega
  have he_ge : nextExp n ≤ e := by
    rwa [usedBitsUpTo_eq_range_nextExp, Finset.mem_range, not_lt] at he_not
  have hnext_not : nextExp n ∉ usedBitsUpTo n := by rw [usedBitsUpTo_eq_range_nextExp]; simp
  have hle_pow : binaryTwoUp (n + 1) ≤ 2 ^ nextExp n :=
    binaryTwoUp_le_of_isStepAdmissible
      (two_pow_isStepAdmissible_of_forall_testBit_false
        (forall_lt_succ_testBit_false_of_notMem_usedBitsUpTo hnext_not))
  rw [he] at hle_pow ⊢
  obtain rfl : e = nextExp n :=
    le_antisymm ((Nat.pow_le_pow_iff_right (by omega)).mp hle_pow) he_ge
  rfl

/-- At a weight-`1` step `n + 1`, `nextExp` increments by `1`. -/
theorem nextExp_succ_of_popcount_eq_one {n : ℕ}
    (hw : (binaryTwoUp (n + 1)).popcount = 1) :
    nextExp (n + 1) = nextExp n + 1 := by
  have hpow := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one hw
  have heq : Finset.equivBitIndices (binaryTwoUp (n + 1)) = {nextExp n} := by
    rw [hpow]; ext; simp
  rw [nextExp_def, usedBitsUpTo_succ, heq, usedBitsUpTo_eq_range_nextExp]
  have hmem : nextExp n ∉ Finset.range (nextExp n) := by simp
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hmem, Finset.card_range]

/-- At a step `n + 1` of weight at least `2`, no new bit exponent is introduced, so
`nextExp (n + 1) = nextExp n`. -/
theorem nextExp_succ_of_two_le_popcount {n : ℕ}
    (hw : 2 ≤ (binaryTwoUp (n + 1)).popcount) :
    nextExp (n + 1) = nextExp n := by
  rw [nextExp_def, usedBitsUpTo_succ,
    Finset.union_eq_left.mpr (subset_usedBitsUpTo_of_two_le_popcount hw), ← nextExp_def]

/-- `nextExp n` equals the number of weight-`1` terms among `binaryTwoUp 1, ..., binaryTwoUp n`. -/
theorem nextExp_eq_card_filter_popcount_one (n : ℕ) :
    nextExp n = ((Finset.Icc 1 n).filter fun k ↦ (binaryTwoUp k).popcount = 1).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.filter_insert]
    have hpos : 1 ≤ (binaryTwoUp (n + 1)).popcount :=
      Nat.succ_le_of_lt (Nat.popcount_pos_iff.mpr (binaryTwoUp_pos (by omega)))
    rcases eq_or_lt_of_le hpos with hw1 | hw2
    · simp only [hw1.symm, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), ← ih]
      exact nextExp_succ_of_popcount_eq_one hw1.symm
    · have hne1 : (binaryTwoUp (n + 1)).popcount ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, ← ih]
      exact nextExp_succ_of_two_le_popcount hw2

/-- The finite set of bit exponents blocked at step `m`, coming from `binaryTwoUp k` for
`(m + 1) / 2 ≤ k < m`. -/
noncomputable def blockedBitsBefore (m : ℕ) : Finset ℕ :=
  (Finset.Ico ((m + 1) / 2) m).biUnion fun k ↦ Finset.equivBitIndices (binaryTwoUp k)

/-- Definitional expansion of `BinaryTwoUp.blockedBitsBefore`. -/
theorem blockedBitsBefore_def (m : ℕ) :
    blockedBitsBefore m =
      (Finset.Ico ((m + 1) / 2) m).biUnion fun k ↦ Finset.equivBitIndices (binaryTwoUp k) := by
  rfl

@[simp, grind =]
theorem mem_blockedBitsBefore {m b : ℕ} :
    b ∈ blockedBitsBefore m ↔
      ∃ k, (m + 1) / 2 ≤ k ∧ k < m ∧ (binaryTwoUp k).testBit b = true := by
  rw [blockedBitsBefore_def, Finset.mem_biUnion]
  exact ⟨fun ⟨k, hk, hb⟩ ↦ ⟨k, (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2,
      by simpa [Finset.equivBitIndices_apply] using hb⟩,
    fun ⟨k, hklo, hkhi, hb⟩ ↦ ⟨k, Finset.mem_Ico.mpr ⟨hklo, hkhi⟩, by simp [hb]⟩⟩

/-- The finite set of *free* `1`-bit exponents available after `binaryTwoUp n` has been chosen
(i.e. ready to be combined at step `n + 1`). -/
noncomputable def freeBitsAfter (n : ℕ) : Finset ℕ :=
  usedBitsUpTo n \ blockedBitsBefore (n + 1)

/-- Definitional expansion of `BinaryTwoUp.freeBitsAfter`. -/
theorem freeBitsAfter_def (n : ℕ) :
    freeBitsAfter n = usedBitsUpTo n \ blockedBitsBefore (n + 1) := by rfl

@[simp]
theorem freeBitsAfter_zero : freeBitsAfter 0 = ∅ := by
  rw [freeBitsAfter_def, usedBitsUpTo_zero, Finset.empty_sdiff]

private theorem blockedBitsBefore_two_mul_add_two (t : ℕ) :
    blockedBitsBefore (2 * t + 2) =
      blockedBitsBefore (2 * t + 1) ∪ Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) := by
  ext b
  simp only [mem_blockedBitsBefore, Finset.mem_union, Finset.equivBitIndices_apply,
    List.mem_toFinset, Nat.mem_bitIndices,
    show (2 * t + 2 + 1) / 2 = t + 1 by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega]
  refine ⟨fun ⟨k, hklo, hkhi, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkhi) with rfl | hlt
    · exact Or.inr hb
    · exact Or.inl ⟨k, hklo, hlt, hb⟩
  · rcases h with ⟨k, hklo, _, hb⟩ | hb
    · exact ⟨k, hklo, by omega, hb⟩
    · exact ⟨2 * t + 1, by omega, by omega, hb⟩

/-- Odd-step transition for `freeBitsAfter` when `binaryTwoUp (2 * t + 1)` is the new power of `2`:
the free-bit set is unchanged. -/
theorem freeBitsAfter_two_mul_add_one_of_two_pow {t : ℕ}
    (h : binaryTwoUp (2 * t + 1) = 2 ^ nextExp (2 * t)) :
    freeBitsAfter (2 * t + 1) = freeBitsAfter (2 * t) := by
  have heq : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) = {nextExp (2 * t)} := by
    rw [h]; ext; simp
  have hnot_used : nextExp (2 * t) ∉ usedBitsUpTo (2 * t) := by
    rw [usedBitsUpTo_eq_range_nextExp]; simp
  rw [freeBitsAfter_def, freeBitsAfter_def, usedBitsUpTo_succ, blockedBitsBefore_two_mul_add_two,
    heq]
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨hbu, hnb⟩ ↦ ⟨hbu.resolve_right fun hEq ↦ hnb (Or.inr hEq),
      fun hbb ↦ hnb (Or.inl hbb)⟩,
    fun ⟨hbu, hnb⟩ ↦ ⟨Or.inl hbu, fun h' ↦ h'.elim hnb fun hEq ↦ hnot_used (hEq ▸ hbu)⟩⟩

/-- Odd-step transition for `freeBitsAfter` when `binaryTwoUp (2 * t + 1)` combines a subset of
`freeBitsAfter (2 * t)`: those bits are removed from the free set. -/
theorem freeBitsAfter_two_mul_add_one_of_subset {t : ℕ}
    (h : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) ⊆ freeBitsAfter (2 * t)) :
    freeBitsAfter (2 * t + 1) =
      freeBitsAfter (2 * t) \ Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) := by
  have hsub_used : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) ⊆ usedBitsUpTo (2 * t) :=
    fun b hb ↦ (Finset.mem_sdiff.mp (h hb)).1
  rw [freeBitsAfter_def, freeBitsAfter_def, usedBitsUpTo_succ, blockedBitsBefore_two_mul_add_two,
    Finset.union_eq_left.mpr hsub_used, sdiff_sdiff_left]

/-- Even-step transition for `freeBitsAfter` (`1 ≤ t`) when `binaryTwoUp (2 * t)` is the new power
of `2`: the bits of `binaryTwoUp t` are freed and adjoined to `freeBitsAfter (2 * t - 1)`. -/
theorem freeBitsAfter_two_mul_of_two_pow {t : ℕ} (ht : 1 ≤ t)
    (h : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1)) :
    freeBitsAfter (2 * t) =
      freeBitsAfter (2 * t - 1) ∪ Finset.equivBitIndices (binaryTwoUp t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have heq : Finset.equivBitIndices (binaryTwoUp (2 * t)) = {nextExp (2 * t - 1)} := by
    rw [h]; ext; simp
  have hnot_used : nextExp (2 * t - 1) ∉ usedBitsUpTo (2 * t - 1) := by
    rw [usedBitsUpTo_eq_range_nextExp]; simp
  have ht_used : Finset.equivBitIndices (binaryTwoUp t) ⊆ usedBitsUpTo (2 * t - 1) := fun b hb ↦
    mem_usedBitsUpTo.mpr ⟨t, ht, by omega, by simpa [Finset.equivBitIndices_apply] using hb⟩
  ext b
  rw [freeBitsAfter_def, Finset.mem_union, freeBitsAfter_def,
    show usedBitsUpTo (2 * t) = usedBitsUpTo (2 * t - 1) ∪ {nextExp (2 * t - 1)} by
      rw [← hsucc, usedBitsUpTo_succ, hsucc, heq], hsucc]
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, mem_blockedBitsBefore,
    show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1) / 2 = t by omega]
  constructor
  · rintro ⟨hb_u | rfl, hb_nb⟩
    · by_cases hbt : b ∈ Finset.equivBitIndices (binaryTwoUp t)
      · exact Or.inr hbt
      · refine Or.inl ⟨hb_u, fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le hklo with rfl | hgt
        · exact hbt (by simpa [Finset.equivBitIndices_apply] using hbk)
        · exact hb_nb ⟨k, by omega, by omega, hbk⟩
    · exact False.elim (hb_nb ⟨2 * t, by omega, by omega, by rw [h]; simp⟩)
  · rintro (⟨hb_u, hb_nb⟩ | hbt)
    · refine ⟨Or.inl hb_u, fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkhi) with rfl | hlt
      · rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at hbk
        exact hnot_used (hbk ▸ hb_u)
      · exact hb_nb ⟨k, by omega, hlt, hbk⟩
    · refine ⟨Or.inl (ht_used hbt), fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkhi) with rfl | hlt
      · rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at hbk
        exact hnot_used (hbk ▸ ht_used hbt)
      · have hperp_kt : BinPerp (binaryTwoUp k) (binaryTwoUp t) :=
          binaryTwoUp_perp (n := k) (k := t) (by omega) (by omega)
        have hdisj := binPerp_iff_disjoint_equivBitIndices.mp hperp_kt.symm
        exact Finset.disjoint_left.mp hdisj hbt (by simpa [Finset.equivBitIndices_apply] using hbk)

/-- A nonempty subset `S` of `freeBitsAfter n` whose binary sum `∑ b ∈ S, 2 ^ b` has not yet
appeared among `binaryTwoUp 0, ..., binaryTwoUp n` (Section 3.2). -/
def IsNewFreeSum (n : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ freeBitsAfter n ∧ (∑ b ∈ S, 2 ^ b) ∉ (Finset.Iic n).image binaryTwoUp

/-- Definitional expansion of `BinaryTwoUp.IsNewFreeSum`. -/
theorem isNewFreeSum_def (n : ℕ) (S : Finset ℕ) :
    IsNewFreeSum n S =
      (S.Nonempty ∧ S ⊆ freeBitsAfter n ∧
        (∑ b ∈ S, 2 ^ b) ∉ (Finset.Iic n).image binaryTwoUp) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsNewFreeSum`. -/
@[simp, grind =]
theorem isNewFreeSum_iff {n : ℕ} {S : Finset ℕ} :
    IsNewFreeSum n S ↔
      S.Nonempty ∧ S ⊆ freeBitsAfter n ∧
        (∑ b ∈ S, 2 ^ b) ∉ (Finset.Iic n).image binaryTwoUp := by rfl

/-- Every `IsNewFreeSum n S` has cardinality at least `2` (Remark 3 in Section 3.2). -/
theorem two_le_card_of_isNewFreeSum {n : ℕ} {S : Finset ℕ} (hS : IsNewFreeSum n S) :
    2 ≤ S.card := by
  rcases hS with ⟨hne, hsub, hnot_img⟩
  have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hne
  by_contra! hlt
  rcases Finset.card_eq_one.mp (by omega : S.card = 1) with ⟨b, rfl⟩
  have hb_used : b ∈ usedBitsUpTo n := (Finset.mem_sdiff.mp (hsub (by simp))).1
  rcases mem_usedBitsUpTo.mp hb_used with ⟨k, _, hkn, hkb⟩
  rcases exists_le_eq_two_pow_of_testBit hkb with ⟨m₀, hm₀_le, hm₀_eq⟩
  exact hnot_img (Finset.mem_image.mpr ⟨m₀, Finset.mem_Iic.mpr (by omega), by simp [hm₀_eq]⟩)

private theorem isStepAdmissible_sum_of_isNewFreeSum {n : ℕ} {S : Finset ℕ}
    (hS : IsNewFreeSum n S) :
    IsStepAdmissible binaryTwoUp (n + 1) (∑ b ∈ S, 2 ^ b) := by
  rcases hS with ⟨_, hsub, hnot_img⟩
  refine ⟨fun i hi hEq ↦
      hnot_img (Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr (by omega), hEq.symm⟩),
    fun k hklo hkhi ↦ ?_⟩
  rw [binPerp_def]
  intro b
  by_cases hbS : b ∈ S
  · right
    cases hbk : (binaryTwoUp k).testBit b
    · rfl
    · exact absurd (mem_blockedBitsBefore.mpr ⟨k, hklo, hkhi, hbk⟩)
        (Finset.mem_sdiff.mp (hsub hbS)).2
  · left; rw [Nat.testBit_sum_two_pow]; simp [hbS]

private theorem isNewFreeSum_equivBitIndices_of_two_le_popcount {n : ℕ}
    (hw : 2 ≤ (binaryTwoUp (n + 1)).popcount) :
    IsNewFreeSum n (Finset.equivBitIndices (binaryTwoUp (n + 1))) := by
  have hsum : ∑ b ∈ Finset.equivBitIndices (binaryTwoUp (n + 1)), 2 ^ b = binaryTwoUp (n + 1) :=
    Finset.equivBitIndices.symm_apply_apply (binaryTwoUp (n + 1))
  refine ⟨by rw [← Finset.card_pos, ← Nat.popcount_def]; omega, fun b hb ↦ ?_, ?_⟩
  · rw [freeBitsAfter_def, Finset.mem_sdiff]
    refine ⟨subset_usedBitsUpTo_of_two_le_popcount hw hb, fun hblk ↦ ?_⟩
    rcases mem_blockedBitsBefore.mp hblk with ⟨k, hklo, hkhi, hbk⟩
    have hb1 : (binaryTwoUp (n + 1)).testBit b = true := by
      simpa [Finset.equivBitIndices_apply] using hb
    rcases binaryTwoUp_perp hklo hkhi b with h1 | h2
    · exact Bool.false_ne_true (h1.symm.trans hb1)
    · exact Bool.false_ne_true (h2.symm.trans hbk)
  · rw [hsum, Finset.mem_image]
    rintro ⟨i, hi, hEq⟩
    exact (binaryTwoUp_isStepAdmissible (n + 1)).1 i
      (by have := Finset.mem_Iic.mp hi; omega) hEq.symm

/-- **Section 3.2 Construction Theorem (Power-of-`2` case)**: if no subset of `freeBitsAfter n`
forms a new sum, then `binaryTwoUp (n + 1) = 2 ^ nextExp n`. -/
theorem binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum {n : ℕ}
    (h : ∀ S, ¬ IsNewFreeSum n S) :
    binaryTwoUp (n + 1) = 2 ^ nextExp n := by
  have hpos : 1 ≤ (binaryTwoUp (n + 1)).popcount :=
    Nat.succ_le_of_lt (Nat.popcount_pos_iff.mpr (binaryTwoUp_pos (by omega)))
  rcases eq_or_lt_of_le hpos with hw1 | hw2
  · exact binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one hw1.symm
  · exact absurd (isNewFreeSum_equivBitIndices_of_two_le_popcount hw2) (h _)

/-- Corollary of the Section 3.2 construction theorem: if at most one bit is free after step `n`,
then `binaryTwoUp (n + 1) = 2 ^ nextExp n`. -/
theorem binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one {n : ℕ}
    (h : (freeBitsAfter n).card ≤ 1) :
    binaryTwoUp (n + 1) = 2 ^ nextExp n :=
  binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum fun _ hS ↦
    not_le_of_gt (lt_of_le_of_lt ((Finset.card_le_card hS.2.1).trans h) (by omega))
      (two_le_card_of_isNewFreeSum hS)

/-- **Section 3.2 Construction Theorem (Free-sum case)**: if `S` is a new free sum after step `n`
with minimal value `∑ b ∈ S, 2 ^ b`, then `binaryTwoUp (n + 1) = ∑ b ∈ S, 2 ^ b`. -/
theorem binaryTwoUp_succ_eq_of_isNewFreeSum {n : ℕ} {S : Finset ℕ}
    (hS : IsNewFreeSum n S)
    (hmin : ∀ T, IsNewFreeSum n T → (∑ b ∈ S, 2 ^ b) ≤ ∑ b ∈ T, 2 ^ b) :
    binaryTwoUp (n + 1) = ∑ b ∈ S, 2 ^ b := by
  have hle : binaryTwoUp (n + 1) ≤ ∑ b ∈ S, 2 ^ b :=
    binaryTwoUp_le_of_isStepAdmissible (isStepAdmissible_sum_of_isNewFreeSum hS)
  have hsum_lt_next : (∑ b ∈ S, 2 ^ b) < 2 ^ nextExp n := by
    have hS_range : S ⊆ Finset.range (nextExp n) := fun b hb ↦ by
      rw [← usedBitsUpTo_eq_range_nextExp]
      exact (Finset.mem_sdiff.mp (hS.2.1 hb)).1
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hS_range)
      (Nat.geomSum_lt (by omega) (by simp))
  have hpos : 1 ≤ (binaryTwoUp (n + 1)).popcount :=
    Nat.succ_le_of_lt (Nat.popcount_pos_iff.mpr (binaryTwoUp_pos (by omega)))
  rcases eq_or_lt_of_le hpos with hw1 | hw2
  · have hpow := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one hw1.symm
    omega
  · have hge := hmin _ (isNewFreeSum_equivBitIndices_of_two_le_popcount hw2)
    rw [show (∑ b ∈ Finset.equivBitIndices (binaryTwoUp (n + 1)), 2 ^ b) = binaryTwoUp (n + 1) from
      Finset.equivBitIndices.symm_apply_apply _] at hge
    exact le_antisymm hle hge

/-- Corollary at the end of an atom: when `(freeBitsAfter n).card = 2` and `freeBitsAfter n` forms
a new free sum, the next term `binaryTwoUp (n + 1)` combines both free bits. -/
theorem binaryTwoUp_succ_eq_of_card_freeBitsAfter_eq_two {n : ℕ}
    (hcard : (freeBitsAfter n).card = 2) (hnew : IsNewFreeSum n (freeBitsAfter n)) :
    binaryTwoUp (n + 1) = ∑ b ∈ freeBitsAfter n, 2 ^ b :=
  binaryTwoUp_succ_eq_of_isNewFreeSum hnew fun T hT ↦ by
    have h2 := two_le_card_of_isNewFreeSum hT
    rw [Finset.eq_of_subset_of_card_le hT.2.1 (by omega)]

/-! ### Section 3.3 & Section 4: Construction log, atoms, words, and ancestor property -/

/-- Entry in the Section 3.1 construction log (`Aw` for a created term of weight `w`, `Fw` for a
freed earlier term of weight `w`). -/
inductive LogEntry : Type
  | added (w : ℕ)
  | freed (w : ℕ)
  deriving DecidableEq, Repr

/-- The five atom types `T, U, V, W, X` occurring in the decomposition of `binaryTwoUp`
(Section 3.3). -/
inductive AtomType : Type
  | T | U | V | W | X
  deriving DecidableEq, Repr

/-- The construction-log code of each atom type (`\label{TableCodes}`, `\label{EqAtoms}`). -/
def AtomType.code : AtomType → List LogEntry
  | .T => [.added 1, .added 1, .freed 1, .added 1, .added 1, .freed 1]
  | .U => [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 1]
  | .V => [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1, .added 2, .added 1, .freed 1]
  | .W => [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 2, .added 2, .added 1, .freed 1]
  | .X => [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1,
      .added 2, .added 1, .freed 2, .added 2, .added 1, .freed 1]

@[simp] theorem AtomType.code_T :
    AtomType.T.code = [.added 1, .added 1, .freed 1, .added 1, .added 1, .freed 1] := by rfl

@[simp] theorem AtomType.code_U :
    AtomType.U.code = [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 1] := by rfl

@[simp] theorem AtomType.code_V :
    AtomType.V.code =
      [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1,
        .added 2, .added 1, .freed 1] := by rfl

@[simp] theorem AtomType.code_W :
    AtomType.W.code =
      [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 2,
        .added 2, .added 1, .freed 1] := by rfl

@[simp] theorem AtomType.code_X :
    AtomType.X.code =
      [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1,
        .added 2, .added 1, .freed 2, .added 2, .added 1, .freed 1] := by rfl

/-- Number of sequence terms in an atom of each type (`4, 4, 6, 6, 8`; Table 5 `\label{TableWts}`).
-/
def AtomType.termLength : AtomType → ℕ
  | .T => 4 | .U => 4 | .V => 6 | .W => 6 | .X => 8

@[simp] theorem AtomType.termLength_T : AtomType.T.termLength = 4 := by rfl
@[simp] theorem AtomType.termLength_U : AtomType.U.termLength = 4 := by rfl
@[simp] theorem AtomType.termLength_V : AtomType.V.termLength = 6 := by rfl
@[simp] theorem AtomType.termLength_W : AtomType.W.termLength = 6 := by rfl
@[simp] theorem AtomType.termLength_X : AtomType.X.termLength = 8 := by rfl

/-- Successive Hamming weights of the terms in each atom type (Table 5 `\label{TableWts}`). -/
def AtomType.weights : AtomType → List ℕ
  | .T => [1, 1, 1, 1]
  | .U => [2, 1, 1, 1]
  | .V => [2, 1, 1, 1, 2, 1]
  | .W => [2, 1, 1, 1, 2, 1]
  | .X => [2, 1, 1, 1, 2, 1, 2, 1]

@[simp] theorem AtomType.weights_T : AtomType.T.weights = [1, 1, 1, 1] := by rfl
@[simp] theorem AtomType.weights_U : AtomType.U.weights = [2, 1, 1, 1] := by rfl
@[simp] theorem AtomType.weights_V : AtomType.V.weights = [2, 1, 1, 1, 2, 1] := by rfl
@[simp] theorem AtomType.weights_W : AtomType.W.weights = [2, 1, 1, 1, 2, 1] := by rfl
@[simp] theorem AtomType.weights_X : AtomType.X.weights = [2, 1, 1, 1, 2, 1, 2, 1] := by rfl

@[simp]
theorem AtomType.length_weights (α : AtomType) : α.weights.length = α.termLength := by
  cases α <;> rfl

/-- Log entries recorded at step `n` of `binaryTwoUp`: `[Aw, Fw']` when `n` is even (recording
`binaryTwoUp n` and freeing `binaryTwoUp (n / 2)`), and `[Aw]` when `n` is odd. -/
noncomputable def stepLogEntries (n : ℕ) : List LogEntry :=
  if n % 2 = 0 then
    [.added (binaryTwoUp n).popcount, .freed (binaryTwoUp (n / 2)).popcount]
  else
    [.added (binaryTwoUp n).popcount]

/-- Definitional expansion of `BinaryTwoUp.stepLogEntries`. -/
theorem stepLogEntries_def (n : ℕ) :
    stepLogEntries n =
      if n % 2 = 0 then
        [.added (binaryTwoUp n).popcount, .freed (binaryTwoUp (n / 2)).popcount]
      else
        [.added (binaryTwoUp n).popcount] := by rfl

/-- Concatenated construction-log code over the closed index interval `[s, e]`. -/
noncomputable def segmentLogCode (s e : ℕ) : List LogEntry :=
  (listIcc s e).flatMap stepLogEntries

/-- Definitional expansion of `BinaryTwoUp.segmentLogCode`. -/
theorem segmentLogCode_def (s e : ℕ) :
    segmentLogCode s e = (listIcc s e).flatMap stepLogEntries := by rfl

/-- An atom ends at index `m` (`1 ≤ m`, `Even m`) when there are exactly two free `1`-bits after
step `m` whose sum has not yet appeared in `binaryTwoUp 0, ..., binaryTwoUp m` (Section 3.3). -/
def IsAtomEnd (m : ℕ) : Prop :=
  1 ≤ m ∧ Even m ∧ (freeBitsAfter m).card = 2 ∧
    (∑ b ∈ freeBitsAfter m, 2 ^ b) ∉ (Finset.Iic m).image binaryTwoUp

/-- Definitional expansion of `BinaryTwoUp.IsAtomEnd`. -/
theorem isAtomEnd_def (m : ℕ) :
    IsAtomEnd m =
      (1 ≤ m ∧ Even m ∧ (freeBitsAfter m).card = 2 ∧
        (∑ b ∈ freeBitsAfter m, 2 ^ b) ∉ (Finset.Iic m).image binaryTwoUp) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsAtomEnd`. -/
@[simp, grind =]
theorem isAtomEnd_iff {m : ℕ} :
    IsAtomEnd m ↔
      1 ≤ m ∧ Even m ∧ (freeBitsAfter m).card = 2 ∧
        (∑ b ∈ freeBitsAfter m, 2 ^ b) ∉ (Finset.Iic m).image binaryTwoUp := by rfl

/-- An atom of type `α` occurs starting at odd index `s ≥ 1` when the log over
`[s, s + α.termLength - 1]` equals `α.code`, the atom-end condition holds at
`s + α.termLength - 1`, and no earlier index in `[s, s + α.termLength - 1)` is an atom end. -/
def IsAtomAt (α : AtomType) (s : ℕ) : Prop :=
  1 ≤ s ∧ Odd s ∧ segmentLogCode s (s + α.termLength - 1) = α.code ∧
    IsAtomEnd (s + α.termLength - 1) ∧
    ∀ m ∈ Finset.Ico s (s + α.termLength - 1), ¬ IsAtomEnd m

/-- Definitional expansion of `BinaryTwoUp.IsAtomAt`. -/
theorem isAtomAt_def (α : AtomType) (s : ℕ) :
    IsAtomAt α s =
      (1 ≤ s ∧ Odd s ∧ segmentLogCode s (s + α.termLength - 1) = α.code ∧
        IsAtomEnd (s + α.termLength - 1) ∧
        ∀ m ∈ Finset.Ico s (s + α.termLength - 1), ¬ IsAtomEnd m) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsAtomAt`. -/
@[simp, grind =]
theorem isAtomAt_iff {α : AtomType} {s : ℕ} :
    IsAtomAt α s ↔
      1 ≤ s ∧ Odd s ∧ segmentLogCode s (s + α.termLength - 1) = α.code ∧
        IsAtomEnd (s + α.termLength - 1) ∧
        ∀ m ∈ Finset.Ico s (s + α.termLength - 1), ¬ IsAtomEnd m := by rfl

private def logEntryAddedWeight? : LogEntry → Option ℕ
  | .added w => some w
  | .freed _ => none

private theorem filterMap_addedWeight_stepLogEntries (n : ℕ) :
    (stepLogEntries n).filterMap logEntryAddedWeight? = [(binaryTwoUp n).popcount] := by
  rw [stepLogEntries_def]; split_ifs <;> rfl

private theorem filterMap_addedWeight_flatMap :
    ∀ L : List ℕ, (L.flatMap stepLogEntries).filterMap logEntryAddedWeight? =
      L.map fun n ↦ (binaryTwoUp n).popcount
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, List.filterMap_append, filterMap_addedWeight_stepLogEntries,
      filterMap_addedWeight_flatMap L, List.singleton_append, List.map_cons]

/-- The Hamming weights of the terms in an atom `IsAtomAt α s` match `α.weights` (Table 5). -/
theorem popcount_eq_of_isAtomAt {α : AtomType} {s : ℕ} (h : IsAtomAt α s) :
    ((listIcc s (s + α.termLength - 1)).map fun n ↦ (binaryTwoUp n).popcount) = α.weights := by
  rw [← filterMap_addedWeight_flatMap, ← segmentLogCode_def, h.2.2.1]
  cases α <;> rfl

/-- Total number of sequence terms spanned by a word `W : List AtomType`. -/
def wordTermLength (W : List AtomType) : ℕ :=
  (W.map AtomType.termLength).sum

/-- Definitional expansion of `BinaryTwoUp.wordTermLength`. -/
theorem wordTermLength_def (W : List AtomType) :
    wordTermLength W = (W.map AtomType.termLength).sum := by rfl

@[simp]
theorem wordTermLength_nil : wordTermLength [] = 0 := by rfl

@[simp]
theorem wordTermLength_cons (α : AtomType) (W : List AtomType) :
    wordTermLength (α :: W) = α.termLength + wordTermLength W := by
  simp [wordTermLength_def]

@[simp]
theorem wordTermLength_append (W₁ W₂ : List AtomType) :
    wordTermLength (W₁ ++ W₂) = wordTermLength W₁ + wordTermLength W₂ := by
  simp [wordTermLength_def]

/-- Sequential matching of a word `W : List AtomType` starting at index `s` in `binaryTwoUp`. -/
def MatchesAtomWordAt (s : ℕ) : List AtomType → Prop
  | [] => True
  | α :: W => IsAtomAt α s ∧ MatchesAtomWordAt (s + α.termLength) W

@[simp]
theorem matchesAtomWordAt_nil (s : ℕ) : MatchesAtomWordAt s [] ↔ True := by rfl

@[simp]
theorem matchesAtomWordAt_cons (s : ℕ) (α : AtomType) (W : List AtomType) :
    MatchesAtomWordAt s (α :: W) ↔ IsAtomAt α s ∧ MatchesAtomWordAt (s + α.termLength) W := by rfl

@[simp]
theorem matchesAtomWordAt_append (s : ℕ) (W₁ W₂ : List AtomType) :
    MatchesAtomWordAt s (W₁ ++ W₂) ↔
      MatchesAtomWordAt s W₁ ∧ MatchesAtomWordAt (s + wordTermLength W₁) W₂ := by
  induction W₁ generalizing s with
  | nil => simp
  | cons α W₁ ih =>
    simp only [List.cons_append, matchesAtomWordAt_cons, wordTermLength_cons, ih, ← add_assoc,
      and_assoc]

/-- Prefix matching of a word `W : List AtomType` from the start of the atom decomposition
(`s = 1`). -/
def MatchesAtomWord (W : List AtomType) : Prop :=
  MatchesAtomWordAt 1 W

/-- Definitional expansion of `BinaryTwoUp.MatchesAtomWord`. -/
theorem matchesAtomWord_def (W : List AtomType) :
    MatchesAtomWord W = MatchesAtomWordAt 1 W := by rfl

/-- The Section 4 **ancestor property** (`\label{MainTh}`) at index `p`: `p` starts the final pair
of terms of an `X` atom (`IsAtomAt .X (p - 6)`) followed immediately by a `U` atom
(`IsAtomAt .U (p + 2)`), where the six terms `binaryTwoUp p, ..., binaryTwoUp (p + 5)` have binary
expansions `2 ^ t + 2 ^ u`, `2 ^ y`, `2 ^ v + 2 ^ w`, `2 ^ (y + 1)`, `2 ^ (y + 2)`, `2 ^ (y + 3)`
with `t < u`, `v < w`, `u < w`, a common ancestor `binaryTwoUp m = 2 ^ u + 2 ^ v` at some `m < p`,
and `2 ^ u + 2 ^ w` has not yet appeared in `binaryTwoUp 0, ..., binaryTwoUp (p + 5)`. -/
def HasAncestorPropertyAt (p : ℕ) : Prop :=
  IsAtomAt .X (p - 6) ∧ IsAtomAt .U (p + 2) ∧ 7 ≤ p ∧
    ∃ t u v w y m : ℕ,
      t < u ∧ v < w ∧ u < w ∧ m < p ∧
      binaryTwoUp p = 2 ^ t + 2 ^ u ∧ binaryTwoUp (p + 1) = 2 ^ y ∧
      binaryTwoUp (p + 2) = 2 ^ v + 2 ^ w ∧ binaryTwoUp (p + 3) = 2 ^ (y + 1) ∧
      binaryTwoUp (p + 4) = 2 ^ (y + 2) ∧ binaryTwoUp (p + 5) = 2 ^ (y + 3) ∧
      binaryTwoUp m = 2 ^ u + 2 ^ v ∧ 2 ^ u + 2 ^ w ∉ (Finset.Iic (p + 5)).image binaryTwoUp

/-- Definitional expansion of `BinaryTwoUp.HasAncestorPropertyAt`. -/
theorem hasAncestorPropertyAt_def (p : ℕ) :
    HasAncestorPropertyAt p =
      (IsAtomAt .X (p - 6) ∧ IsAtomAt .U (p + 2) ∧ 7 ≤ p ∧
        ∃ t u v w y m : ℕ,
          t < u ∧ v < w ∧ u < w ∧ m < p ∧
          binaryTwoUp p = 2 ^ t + 2 ^ u ∧ binaryTwoUp (p + 1) = 2 ^ y ∧
          binaryTwoUp (p + 2) = 2 ^ v + 2 ^ w ∧ binaryTwoUp (p + 3) = 2 ^ (y + 1) ∧
          binaryTwoUp (p + 4) = 2 ^ (y + 2) ∧ binaryTwoUp (p + 5) = 2 ^ (y + 3) ∧
          binaryTwoUp m = 2 ^ u + 2 ^ v ∧
          2 ^ u + 2 ^ w ∉ (Finset.Iic (p + 5)).image binaryTwoUp) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.HasAncestorPropertyAt`. -/
@[simp, grind =]
theorem hasAncestorPropertyAt_iff {p : ℕ} :
    HasAncestorPropertyAt p ↔
      IsAtomAt .X (p - 6) ∧ IsAtomAt .U (p + 2) ∧ 7 ≤ p ∧
        ∃ t u v w y m : ℕ,
          t < u ∧ v < w ∧ u < w ∧ m < p ∧
          binaryTwoUp p = 2 ^ t + 2 ^ u ∧ binaryTwoUp (p + 1) = 2 ^ y ∧
          binaryTwoUp (p + 2) = 2 ^ v + 2 ^ w ∧ binaryTwoUp (p + 3) = 2 ^ (y + 1) ∧
          binaryTwoUp (p + 4) = 2 ^ (y + 2) ∧ binaryTwoUp (p + 5) = 2 ^ (y + 3) ∧
          binaryTwoUp m = 2 ^ u + 2 ^ v ∧
          2 ^ u + 2 ^ w ∉ (Finset.Iic (p + 5)).image binaryTwoUp := by rfl

end Papers.arxiv_2209_04108.BinaryTwoUp

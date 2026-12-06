module

/- Source paper attribution (adapted work):
   Adapted from: Nathan Nichols, "The Binary Enots Wolley Sequence",
   arXiv:2207.01448 (v2, 2022-10-03), https://arxiv.org/abs/2207.01448.
   Copyright (c) 2022 Nathan Nichols, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original author is implied.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.PNat.Defs

/-!
# The Binary Enots Wolley Sequence: Definition and Greedy Characterization

Formalizes Section 1 of Nathan Nichols, *The Binary Enots Wolley Sequence* (`arXiv:2207.01448v2`),
covering Definitions 1–7 and Theorem 1.

The binary support of a natural number `k` is modeled via the canonical bit-index bijection
`Finset.equivBitIndices k : Finset ℕ`, and its binary weight via `Nat.popcount k`. The Binary
Enots Wolley sequence `Papers.arxiv_2207_01448.binaryEnotsWolley : ℕ → ℕ` (with `1`-based indexing
for `1 ≤ n` and `binaryEnotsWolley 0 = 0`) is constructed greedily and proved to be the unique
lexicographically earliest infinite sequence of distinct positive integers satisfying the
two-step intersection and disjointness rules for all `n > 1` (i.e., `n ≥ 2`).

## Main declarations

* `Papers.arxiv_2207_01448.IsStepCandidate`: step conditions `(i)`, `(ii)`, `(iii)` for the greedy
  recurrence.
* `Papers.arxiv_2207_01448.IsValidSeq`, `Papers.arxiv_2207_01448.IsLexEarlier`: the space of
  valid sequences and its lexicographic order on `1 ≤ n`.
* `Papers.arxiv_2207_01448.exampleSeq`, `Papers.arxiv_2207_01448.isValidSeq_exampleSeq`: the
  explicit witness sequence $e_n = 15 \cdot 4^{n-1}$ proving nonemptiness of the valid sequence
  family.
* `Papers.arxiv_2207_01448.binaryEnotsWolley`: the Binary Enots Wolley sequence (`a(1) = 1`,
  `a(2) = 3`, `a(3) = 6`, `a(4) = 12`, ...).
* `Papers.arxiv_2207_01448.isValidSeq_binaryEnotsWolley`,
  `Papers.arxiv_2207_01448.existsUnique_lexEarliest_isValidSeq`,
  `Papers.arxiv_2207_01448.binaryEnotsWolley_least_candidate`: unique existence and greedy step
  characterization.
* `Papers.arxiv_2207_01448.charFun`, `Papers.arxiv_2207_01448.truthTable`: characteristic function
  and truth table.
* `Papers.arxiv_2207_01448.IsCandidateAt`, `Papers.arxiv_2207_01448.IsFirstBitAt`,
  `Papers.arxiv_2207_01448.IsIntroducedBy`: candidate, first bit appearance, and bit introduction
  predicates.

## Source correspondence

* `main_enots.tex` (Section 1):
  * Definition 1 (`definition1`) — `IsValidSeq`, `IsLexEarlier`, `binaryEnotsWolley`,
    `isValidSeq_binaryEnotsWolley`, `existsUnique_lexEarliest_isValidSeq`
  * Definition 2 (`definition2`) — `Finset.equivBitIndices`, `support_fifteen`, `support_one`
  * Definition 3 (`definition3`) — `charFun`
  * Definition 4 (`definition4`) — `truthTable`
  * Definition 5 (`definition5`) — `Nat.popcount`
  * Theorem 1 (`theorem1`) — `isValidSeq_exampleSeq`, `exists_stepCandidate`,
    `binaryEnotsWolley_isStepCandidate`, `binaryEnotsWolley_min_of_candidate`,
    `binaryEnotsWolley_least_candidate`
  * Definition 6 (`definition6`) — `IsCandidateAt`
  * Definition 7 (`definition7`) — `IsFirstBitAt`, `IsIntroducedBy`
-/

public section

namespace Papers.arxiv_2207_01448

/-! ### Binary support helpers -/

/-- The binary support of `15` is `{0, 1, 2, 3}`. -/
theorem support_fifteen : Finset.equivBitIndices 15 = {0, 1, 2, 3} := by
  decide

/-- The binary support of `1` is `{0}`. -/
theorem support_one : Finset.equivBitIndices 1 = {0} := by
  decide

/-- A natural number has `0 < n` iff its binary support is nonempty. -/
theorem pos_iff_equivBitIndices_nonempty {n : ℕ} :
    0 < n ↔ (Finset.equivBitIndices n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Nat.pos_iff_ne_zero, not_iff_not,
    ← Nat.popcount_eq_zero_iff, Nat.popcount_def, Finset.card_eq_zero]

/-- If `i ∈ Finset.equivBitIndices n`, then `2 ^ i ≤ n`. -/
theorem two_pow_le_of_mem_equivBitIndices {n i : ℕ} (hi : i ∈ Finset.equivBitIndices n) :
    2 ^ i ≤ n := by
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hi
  exact Nat.ge_two_pow_of_testBit hi

/-- If `n < 2 ^ i`, then `i ∉ Finset.equivBitIndices n`. -/
theorem not_mem_equivBitIndices_of_lt_two_pow {n i : ℕ} (hn : n < 2 ^ i) :
    i ∉ Finset.equivBitIndices n :=
  fun hi ↦ (two_pow_le_of_mem_equivBitIndices hi).not_gt hn

/-- The binary support of `2 ^ a + 2 ^ b` for `a ≠ b` is `{a, b}`. -/
theorem equivBitIndices_two_pow_add_two_pow {a b : ℕ} (hab : a ≠ b) :
    Finset.equivBitIndices (2 ^ a + 2 ^ b) = {a, b} := by
  have hsum : 2 ^ a + 2 ^ b = Finset.equivBitIndices.symm ({a, b} : Finset ℕ) := by
    change 2 ^ a + 2 ^ b = ∑ j ∈ ({a, b} : Finset ℕ), 2 ^ j
    rw [Finset.sum_pair hab]
  rw [hsum, Finset.equivBitIndices.apply_symm_apply]

/-- The binary support of `2 ^ v` is `{v}`. -/
theorem equivBitIndices_two_pow (v : ℕ) : Finset.equivBitIndices (2 ^ v) = {v} := by
  ext i
  simp [Finset.equivBitIndices_apply, eq_comm]

/-! ### Step candidates and valid sequences (Definition 1 & Theorem 1) -/

/-- Step candidate conditions for `m` following `(prev2, prev1)`:
`m > 0`, `supp(m) ∩ supp(prev1) ≠ ∅`, `supp(m) ∩ supp(prev2) = ∅`, and
`supp(m) \ supp(prev1) ≠ ∅`. -/
@[expose] def IsStepCandidate (prev2 prev1 m : ℕ) : Prop :=
  0 < m ∧
    ¬ Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev1) ∧
    Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev2) ∧
    (Finset.equivBitIndices m \ Finset.equivBitIndices prev1).Nonempty

/-- Definitional expansion of `IsStepCandidate`. -/
theorem isStepCandidate_def (prev2 prev1 m : ℕ) :
    IsStepCandidate prev2 prev1 m =
      (0 < m ∧
        ¬ Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev1) ∧
        Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev2) ∧
        (Finset.equivBitIndices m \ Finset.equivBitIndices prev1).Nonempty) :=
  rfl

/-- Logical equivalence characterizing `IsStepCandidate`. -/
@[simp, grind =]
theorem isStepCandidate_iff {prev2 prev1 m : ℕ} :
    IsStepCandidate prev2 prev1 m ↔
      (0 < m ∧
        ¬ Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev1) ∧
        Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices prev2) ∧
        (Finset.equivBitIndices m \ Finset.equivBitIndices prev1).Nonempty) :=
  Iff.rfl

/-- Decidability of `IsStepCandidate`. -/
scoped instance instDecidableIsStepCandidate (prev2 prev1 m : ℕ) :
    Decidable (IsStepCandidate prev2 prev1 m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Every step candidate has binary weight at least `2`. -/
theorem two_le_popcount_of_isStepCandidate {prev2 prev1 m : ℕ}
    (hm : IsStepCandidate prev2 prev1 m) : 2 ≤ m.popcount := by
  obtain ⟨_, hndisj, _, x, hx⟩ := hm
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨y, hym, hyp1⟩ := hndisj
  rw [Finset.mem_sdiff] at hx
  have hxy : x ≠ y := fun h ↦ hx.2 (h ▸ hyp1)
  rw [Nat.popcount_def]
  have hsub : {x, y} ⊆ Finset.equivBitIndices m := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx.1
    · exact hym
  calc
    2 = ({x, y} : Finset ℕ).card := (Finset.card_pair hxy).symm
    _ ≤ (Finset.equivBitIndices m).card := Finset.card_le_card hsub

/-- An infinite `1`-indexed sequence `a : ℕ → ℕ` (normalized with `a 0 = 0`) is valid if all
terms for `n ≥ 1` are distinct positive integers and for `n > 1` (i.e., `n ≥ 2`), `supp(a(n))`
intersects `supp(a(n - 1))` and is disjoint from `supp(a(n - 2))`. -/
@[expose] def IsValidSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧
    (∀ n, 1 ≤ n → 0 < a n) ∧
    Set.InjOn a {n | 1 ≤ n} ∧
    ∀ n, 1 < n →
      ¬ Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 1))) ∧
        Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 2)))

/-- Definitional expansion of `IsValidSeq`. -/
theorem isValidSeq_def (a : ℕ → ℕ) :
    IsValidSeq a =
      (a 0 = 0 ∧
        (∀ n, 1 ≤ n → 0 < a n) ∧
        Set.InjOn a {n | 1 ≤ n} ∧
        ∀ n, 1 < n →
          ¬ Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 1))) ∧
            Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 2)))) :=
  rfl

/-- Logical equivalence characterizing `IsValidSeq`. -/
@[simp, grind =]
theorem isValidSeq_iff {a : ℕ → ℕ} :
    IsValidSeq a ↔
      (a 0 = 0 ∧
        (∀ n, 1 ≤ n → 0 < a n) ∧
        Set.InjOn a {n | 1 ≤ n} ∧
        ∀ n, 1 < n →
          ¬ Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 1))) ∧
            Disjoint (Finset.equivBitIndices (a n)) (Finset.equivBitIndices (a (n - 2)))) :=
  Iff.rfl

/-- In any valid sequence `a`, every term `a(n)` with `n ≥ 1` has a bit not present in
`a(n - 1)`. -/
theorem nonempty_sdiff_of_isValidSeq {a : ℕ → ℕ} (ha : IsValidSeq a) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.equivBitIndices (a n) \ Finset.equivBitIndices (a (n - 1))).Nonempty := by
  have hstep := ha.2.2.2 (n + 1) (by omega)
  rw [Finset.not_disjoint_iff] at hstep
  obtain ⟨w, hwn1, hwn⟩ := hstep.1
  have hdisj := hstep.2
  rw [show n + 1 - 1 = n by omega] at hwn
  rw [show n + 1 - 2 = n - 1 by omega] at hdisj
  refine ⟨w, Finset.mem_sdiff.mpr ⟨hwn, fun hwprev ↦ ?_⟩⟩
  exact Finset.disjoint_left.mp hdisj hwn1 hwprev

/-- In any valid sequence `a`, every term `a(n)` with `n > 1` satisfies `IsStepCandidate`
relative to `(a(n - 2), a(n - 1))`. -/
theorem isStepCandidate_of_isValidSeq {a : ℕ → ℕ} (ha : IsValidSeq a) {n : ℕ} (hn : 1 < n) :
    IsStepCandidate (a (n - 2)) (a (n - 1)) (a n) :=
  ⟨ha.2.1 n (by omega), (ha.2.2.2 n hn).1, (ha.2.2.2 n hn).2,
    nonempty_sdiff_of_isValidSeq ha (by omega)⟩

/-- Strict lexicographic order on `1`-indexed sequences: `a` is lexicographically earlier than
`b` if they agree on `1 ≤ i < k` and `a k < b k` at the first index `k ≥ 1` where they differ. -/
@[expose] def IsLexEarlier (a b : ℕ → ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

/-- Definitional expansion of `IsLexEarlier`. -/
theorem isLexEarlier_def (a b : ℕ → ℕ) :
    IsLexEarlier a b = ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k :=
  rfl

/-- Logical equivalence characterizing `IsLexEarlier`. -/
@[simp, grind =]
theorem isLexEarlier_iff {a b : ℕ → ℕ} :
    IsLexEarlier a b ↔ ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k :=
  Iff.rfl

/-- `IsLexEarlier` is irreflexive. -/
theorem isLexEarlier_irrefl (a : ℕ → ℕ) : ¬ IsLexEarlier a a := by
  rintro ⟨k, _, _, hk⟩
  exact Nat.lt_irrefl (a k) hk

/-- `IsLexEarlier` is asymmetric. -/
theorem isLexEarlier_asymm {a b : ℕ → ℕ} (hab : IsLexEarlier a b) : ¬ IsLexEarlier b a := by
  rintro ⟨k₂, hk₂, heq₂, hlt₂⟩
  obtain ⟨k₁, hk₁, heq₁, hlt₁⟩ := hab
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := heq₂ k₁ hk₁ hlt
    omega
  · omega
  · have := heq₁ k₂ hk₂ hgt
    omega

/-! ### Nonemptiness witness `e_i` and the no-dead-ends lemma (Theorem 1) -/

/-- Explicit witness sequence $e_n = 15 \cdot 4^{n-1}$ (`1111_2`, `111100_2`, ...) witnessing
nonemptiness of the valid sequence family `IsValidSeq`. -/
@[expose] def exampleSeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else 15 * 4 ^ (n - 1)

/-- Definitional expansion of `exampleSeq`. -/
theorem exampleSeq_def (n : ℕ) :
    exampleSeq n = if n = 0 then 0 else 15 * 4 ^ (n - 1) :=
  rfl

/-- Evaluation of `exampleSeq` at positive indices. -/
@[simp, grind =]
theorem exampleSeq_pos {n : ℕ} (hn : 1 ≤ n) : exampleSeq n = 15 * 4 ^ (n - 1) := by
  simp [exampleSeq, show n ≠ 0 by omega]

private theorem testBit_exampleSeq {n i : ℕ} (hn : 1 ≤ n) :
    (exampleSeq n).testBit i = decide (2 * (n - 1) ≤ i ∧ i < 2 * (n - 1) + 4) := by
  rw [exampleSeq_pos hn, show (4 : ℕ) ^ (n - 1) = 2 ^ (2 * (n - 1)) by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
  rw [mul_comm 15 _, Nat.testBit_two_pow_mul]
  rcases lt_or_ge i (2 * (n - 1)) with hi | hi
  · have : ¬ (2 * (n - 1) ≤ i ∧ i < 2 * (n - 1) + 4) := by omega
    simp [hi, this]
  · have h15 : ∀ d, (15 : ℕ).testBit d = decide (d < 4) := fun d ↦ by
      rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    rw [h15 (i - 2 * (n - 1))]
    have hiff : i - 2 * (n - 1) < 4 ↔ 2 * (n - 1) ≤ i ∧ i < 2 * (n - 1) + 4 := by omega
    simp [hi, hiff]

private theorem equivBitIndices_exampleSeq {n : ℕ} (hn : 1 ≤ n) :
    Finset.equivBitIndices (exampleSeq n) = Finset.Ico (2 * (n - 1)) (2 * (n - 1) + 4) := by
  ext i
  simp [Finset.equivBitIndices_apply, testBit_exampleSeq hn]

/-- The explicit sequence `exampleSeq` is a valid sequence (`IsValidSeq exampleSeq`), showing the
valid sequence set is nonempty. -/
theorem isValidSeq_exampleSeq : IsValidSeq exampleSeq := by
  refine ⟨by simp [exampleSeq], fun n hn ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · rw [exampleSeq_pos hn]
    positivity
  · intro a ha b hb hab
    rw [Set.mem_ofPred_eq] at ha hb
    rw [exampleSeq_pos ha, exampleSeq_pos hb] at hab
    have hpow : (4 : ℕ) ^ (a - 1) = 4 ^ (b - 1) := Nat.eq_of_mul_eq_mul_left (by omega) hab
    have hinj := Nat.pow_right_injective (by norm_num : 1 < 4) hpow
    omega
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
    · rw [equivBitIndices_exampleSeq (by omega), equivBitIndices_exampleSeq (by omega)]
      simp only [Nat.sub_self, exampleSeq_def, ↓reduceIte]
      have h0 : Finset.equivBitIndices 0 = ∅ := by decide
      rw [h0]
      constructor
      · rw [Finset.not_disjoint_iff]
        refine ⟨2, ?_, ?_⟩ <;> rw [Finset.mem_Ico] <;> omega
      · exact Finset.disjoint_empty_right _
    · rw [equivBitIndices_exampleSeq (by omega), equivBitIndices_exampleSeq (by omega),
        equivBitIndices_exampleSeq (by omega)]
      constructor
      · rw [Finset.not_disjoint_iff]
        refine ⟨2 * (n - 1), ?_, ?_⟩ <;> rw [Finset.mem_Ico] <;> omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1 hx2
        omega

/-- Greedy extension ("no dead ends") lemma: if `prev1` has a bit absent from `prev2`, then for
any finite `used` set of forbidden integers, there exists `m ∉ used` satisfying
`IsStepCandidate prev2 prev1 m`. -/
theorem exists_stepCandidate (used : Finset ℕ) {prev2 prev1 : ℕ}
    (hdiff : (Finset.equivBitIndices prev1 \ Finset.equivBitIndices prev2).Nonempty) :
    ∃ m, m ∉ used ∧ IsStepCandidate prev2 prev1 m := by
  obtain ⟨w, hw⟩ := hdiff
  rw [Finset.mem_sdiff] at hw
  obtain ⟨hw1, hw2⟩ := hw
  let v : ℕ := max (used.sup id + 1) (max prev1 prev2 + 1)
  have hlt_pow : ∀ u ∈ used, u < 2 ^ v := fun u hu ↦ by
    have hle : u ≤ used.sup id := Finset.le_sup (f := id) hu
    have huv : u < v := lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    exact huv.trans Nat.lt_two_pow_self
  have hv1 : prev1 + 1 ≤ v :=
    le_trans (Nat.add_le_add_right (le_max_left prev1 prev2) 1) (le_max_right _ _)
  have hv2 : prev2 + 1 ≤ v :=
    le_trans (Nat.add_le_add_right (le_max_right prev1 prev2) 1) (le_max_right _ _)
  have hp1_lt : prev1 < 2 ^ v := (Nat.lt_of_succ_le hv1).trans Nat.lt_two_pow_self
  have hp2_lt : prev2 < 2 ^ v := (Nat.lt_of_succ_le hv2).trans Nat.lt_two_pow_self
  have hw_le_p1 : 2 ^ w ≤ prev1 := two_pow_le_of_mem_equivBitIndices hw1
  have hw_ne_v : w ≠ v := fun h ↦ (hw_le_p1.trans_lt hp1_lt).ne' (h ▸ rfl)
  have hsupp : Finset.equivBitIndices (2 ^ v + 2 ^ w) = {v, w} :=
    equivBitIndices_two_pow_add_two_pow hw_ne_v.symm
  have hv_not_p1 : v ∉ Finset.equivBitIndices prev1 :=
    not_mem_equivBitIndices_of_lt_two_pow hp1_lt
  have hv_not_p2 : v ∉ Finset.equivBitIndices prev2 :=
    not_mem_equivBitIndices_of_lt_two_pow hp2_lt
  refine ⟨2 ^ v + 2 ^ w, fun hmem ↦ ?_, ?_⟩
  · have hult := hlt_pow _ hmem
    have h2w : 2 ^ v ≤ 2 ^ v + 2 ^ w := Nat.le_add_right _ _
    omega
  · refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [Finset.not_disjoint_iff]
      exact ⟨w, by simp [hsupp], hw1⟩
    · rw [Finset.disjoint_left, hsupp]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv_not_p2
      · exact hw2
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨by simp [hsupp], hv_not_p1⟩⟩

/-! ### Construction of the Binary Enots Wolley sequence -/

private noncomputable def seqPrefix :
    (n : ℕ) → { l : List ℕ // l.length = n + 1 ∧
      ∀ h2 : 2 ≤ n, ∀ hlt1 : n < l.length, ∀ hlt0 : n - 1 < l.length,
        (Finset.equivBitIndices l[n] \ Finset.equivBitIndices l[n - 1]).Nonempty }
  | 0 => ⟨[0], rfl, fun h ↦ by omega⟩
  | 1 => ⟨[0, 1], rfl, fun h ↦ by omega⟩
  | 2 => ⟨[0, 1, 3], rfl, fun _ _ _ ↦ ⟨1, by
      have : (1 : ℕ) ∈ Finset.equivBitIndices 3 \ Finset.equivBitIndices 1 := by decide
      exact this⟩⟩
  | n + 3 => by
    let prev := seqPrefix (n + 2)
    have hlen : prev.1.length = n + 3 := prev.2.1
    have hlt1 : n + 2 < prev.1.length := by omega
    have hlt0 : n + 1 < prev.1.length := by omega
    have hdiff := prev.2.2 (by omega) hlt1 hlt0
    let used : Finset ℕ := (prev.1.drop 1).toFinset
    have hex : ∃ m, m ∉ used ∧ IsStepCandidate (prev.1[n + 1]'hlt0) (prev.1[n + 2]'hlt1) m :=
      exists_stepCandidate used hdiff
    let m := Nat.find hex
    have hm_cand : IsStepCandidate (prev.1[n + 1]'hlt0) (prev.1[n + 2]'hlt1) m :=
      (Nat.find_spec hex).2
    refine ⟨prev.1 ++ [m], by simp [hlen], fun _ hlt_a hlt_b ↦ ?_⟩
    have hi1 : (prev.1 ++ [m])[n + 3]'hlt_a = m := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    have hi0 : (prev.1 ++ [m])[n + 3 - 1]'hlt_b = prev.1[n + 2]'hlt1 := by
      have heq : n + 3 - 1 = n + 2 := rfl
      simp only [heq]
      exact List.getElem_append_left hlt1
    rw [hi1, hi0]
    exact hm_cand.2.2.2

private theorem seqPrefix_list_succ {n : ℕ} (hn : 2 ≤ n) :
    ∃ m, (seqPrefix (n + 1)).1 = (seqPrefix n).1 ++ [m] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨_, rfl⟩

private theorem seqPrefix_getElem_eq_of_le {k n : ℕ} (hkn : k ≤ n) :
    (seqPrefix n).1[k]'(by rw [(seqPrefix n).2.1]; omega) =
      (seqPrefix k).1[k]'(by rw [(seqPrefix k).2.1]; omega) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · rfl
    · have hk_le : k ≤ n := by omega
      have hlen_n : k < (seqPrefix n).1.length := by rw [(seqPrefix n).2.1]; omega
      rcases le_or_gt 2 n with hn2 | hn2
      · obtain ⟨m, hm⟩ := seqPrefix_list_succ hn2
        have hget : (seqPrefix (n + 1)).1[k]'(by rw [(seqPrefix (n + 1)).2.1]; omega) =
            (seqPrefix n).1[k]'hlen_n := by
          simp only [hm]
          exact List.getElem_append_left hlen_n
        exact hget.trans (ih hk_le)
      · interval_cases n
        · obtain rfl : k = 0 := by omega
          rfl
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl <;> rfl

/-- The Binary Enots Wolley sequence $a(n)$ (`binaryEnotsWolley n` for $n \ge 1$, with
`binaryEnotsWolley 0 = 0`), defined as the lexicographically earliest infinite sequence of
distinct positive integers satisfying the two-step intersection and disjointness rules. -/
noncomputable def binaryEnotsWolley (n : ℕ) : ℕ :=
  (seqPrefix n).1[n]'(by rw [(seqPrefix n).2.1]; omega)

private theorem seqPrefix_getElem_eq {k n : ℕ} (hkn : k ≤ n)
    (hk : k < (seqPrefix n).1.length) :
    (seqPrefix n).1[k]'hk = binaryEnotsWolley k :=
  seqPrefix_getElem_eq_of_le hkn

/-- `binaryEnotsWolley 0 = 0` (index normalization convention). -/
@[simp, grind =]
theorem binaryEnotsWolley_zero : binaryEnotsWolley 0 = 0 := by
  unfold binaryEnotsWolley seqPrefix
  rfl

/-- `binaryEnotsWolley 1 = 1`. -/
@[simp, grind =]
theorem binaryEnotsWolley_one : binaryEnotsWolley 1 = 1 := by
  unfold binaryEnotsWolley seqPrefix
  rfl

/-- `binaryEnotsWolley 2 = 3`. -/
@[simp, grind =]
theorem binaryEnotsWolley_two : binaryEnotsWolley 2 = 3 := by
  unfold binaryEnotsWolley seqPrefix
  rfl

private theorem binaryEnotsWolley_succ_find_spec {n : ℕ} (hn : 2 ≤ n) :
    let prev := seqPrefix n
    let hlt1 : n < prev.1.length := by rw [prev.2.1]; omega
    let hlt0 : n - 1 < prev.1.length := by rw [prev.2.1]; omega
    let used : Finset ℕ := (prev.1.drop 1).toFinset
    let hex : ∃ m, m ∉ used ∧ IsStepCandidate (prev.1[n - 1]'hlt0) (prev.1[n]'hlt1) m :=
      exists_stepCandidate used (prev.2.2 hn hlt1 hlt0)
    binaryEnotsWolley (n + 1) = Nat.find hex := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [binaryEnotsWolley]
  simp only [seqPrefix]
  rw [List.getElem_append_right (by rw [(seqPrefix (k + 2)).2.1])]
  simp [(seqPrefix (k + 2)).2.1]

private theorem mem_drop_one_toFinset_iff {n m : ℕ} :
    m ∈ ((seqPrefix n).1.drop 1).toFinset ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ binaryEnotsWolley j = m := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  have hlen : (seqPrefix n).1.length = n + 1 := (seqPrefix n).2.1
  constructor
  · rintro ⟨i, hi, hget⟩
    have hi_lt : 1 + i < (seqPrefix n).1.length := by
      rw [List.length_drop] at hi
      omega
    refine ⟨1 + i, by omega, by omega, ?_⟩
    rw [← seqPrefix_getElem_eq (by omega) hi_lt]
    simpa [List.getElem_drop, Nat.add_comm] using hget
  · rintro ⟨j, hj1, hjn, rfl⟩
    refine ⟨j - 1, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have hj_lt : 1 + (j - 1) < (seqPrefix n).1.length := by omega
    have hj_eq : 1 + (j - 1) = j := by omega
    have h1 := seqPrefix_getElem_eq hjn (by omega : j < (seqPrefix n).1.length)
    simpa [hj_eq] using h1

/-- For every `n > 1`, `binaryEnotsWolley n` is not among `{binaryEnotsWolley j | 1 ≤ j < n}`
and satisfies `IsStepCandidate` relative to
`(binaryEnotsWolley (n - 2), binaryEnotsWolley (n - 1))`. -/
theorem binaryEnotsWolley_isStepCandidate {n : ℕ} (hn : 1 < n) :
    (∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ binaryEnotsWolley n) ∧
      IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1))
        (binaryEnotsWolley n) := by
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
  · refine ⟨fun j hj1 hj2 heq ↦ ?_, ?_⟩
    · obtain rfl : j = 1 := by omega
      rw [binaryEnotsWolley_one, binaryEnotsWolley_two] at heq
      omega
    · rw [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
        binaryEnotsWolley_zero, binaryEnotsWolley_one, binaryEnotsWolley_two]
      decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hk : 2 ≤ k := by omega
    have hlt1 : k < (seqPrefix k).1.length := by rw [(seqPrefix k).2.1]; omega
    have hlt0 : k - 1 < (seqPrefix k).1.length := by rw [(seqPrefix k).2.1]; omega
    have hspec := Nat.find_spec
      (exists_stepCandidate ((seqPrefix k).1.drop 1).toFinset ((seqPrefix k).2.2 hk hlt1 hlt0))
    rw [← binaryEnotsWolley_succ_find_spec hk] at hspec
    have h1 : (seqPrefix k).1[k - 1]'hlt0 = binaryEnotsWolley (k + 1 - 2) :=
      seqPrefix_getElem_eq (by omega) hlt0
    have h2 : (seqPrefix k).1[k]'hlt1 = binaryEnotsWolley (k + 1 - 1) :=
      seqPrefix_getElem_eq (by omega) hlt1
    rw [h1, h2] at hspec
    refine ⟨fun j hj1 hjk heq ↦ hspec.1 ?_, hspec.2⟩
    rw [mem_drop_one_toFinset_iff]
    exact ⟨j, hj1, by omega, heq⟩

/-- Minimality property of the greedy step: for `n > 1`, any unused integer `m` satisfying
`IsStepCandidate` at step `n` satisfies `binaryEnotsWolley n ≤ m`. -/
theorem binaryEnotsWolley_min_of_candidate {n m : ℕ} (hn : 1 < n)
    (hunused : ∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ m)
    (hcand : IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m) :
    binaryEnotsWolley n ≤ m := by
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
  · rw [binaryEnotsWolley_two]
    rw [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      binaryEnotsWolley_zero, binaryEnotsWolley_one] at hcand
    by_contra hlt
    have hm3 : m < 3 := by omega
    interval_cases m
    · exact absurd hcand (by decide)
    · exact hunused 1 le_rfl (by decide) binaryEnotsWolley_one
    · exact absurd hcand (by decide)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hk : 2 ≤ k := by omega
    have hlt1 : k < (seqPrefix k).1.length := by rw [(seqPrefix k).2.1]; omega
    have hlt0 : k - 1 < (seqPrefix k).1.length := by rw [(seqPrefix k).2.1]; omega
    rw [binaryEnotsWolley_succ_find_spec hk]
    apply Nat.find_min'
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · rw [mem_drop_one_toFinset_iff] at hmem
      obtain ⟨j, hj1, hjk, heq⟩ := hmem
      exact hunused j hj1 (by omega) heq
    · have h1 : (seqPrefix k).1[k - 1]'hlt0 = binaryEnotsWolley (k + 1 - 2) :=
        seqPrefix_getElem_eq (by omega) hlt0
      have h2 : (seqPrefix k).1[k]'hlt1 = binaryEnotsWolley (k + 1 - 1) :=
        seqPrefix_getElem_eq (by omega) hlt1
      rwa [h1, h2]

/-- Greedy characterization: for `n > 1`, `binaryEnotsWolley n` is the unique least `m` not yet
appearing among the first `n - 1` positive-indexed terms and satisfying the step candidate
conditions. -/
theorem binaryEnotsWolley_least_candidate {n m : ℕ} (hn : 1 < n) :
    binaryEnotsWolley n = m ↔
      ((∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ m) ∧
        IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m) ∧
      ∀ m', (∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ m') →
        IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m' → m ≤ m' := by
  constructor
  · rintro rfl
    exact ⟨binaryEnotsWolley_isStepCandidate hn,
      fun _ hu hc ↦ binaryEnotsWolley_min_of_candidate hn hu hc⟩
  · rintro ⟨⟨hu, hc⟩, hmin⟩
    exact le_antisymm (binaryEnotsWolley_min_of_candidate hn hu hc)
      (hmin _ (binaryEnotsWolley_isStepCandidate hn).1 (binaryEnotsWolley_isStepCandidate hn).2)

/-- Every term `binaryEnotsWolley n` for `n ≥ 1` is positive. -/
theorem binaryEnotsWolley_pos {n : ℕ} (hn : 1 ≤ n) : 0 < binaryEnotsWolley n := by
  rcases eq_or_lt_of_le hn with rfl | h1lt
  · simp
  · exact (binaryEnotsWolley_isStepCandidate h1lt).2.1

/-- `binaryEnotsWolley` is injective on `{n | 1 ≤ n}`. -/
theorem binaryEnotsWolley_injOn : Set.InjOn binaryEnotsWolley {n | 1 ≤ n} := by
  intro i hi j hj hij
  rw [Set.mem_ofPred_eq] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((binaryEnotsWolley_isStepCandidate (by omega : 1 < j)).1 i hi hlt hij)
  · rfl
  · exact False.elim ((binaryEnotsWolley_isStepCandidate (by omega : 1 < i)).1 j hj hgt hij.symm)

/-- Injectivity of `binaryEnotsWolley` for positive indices. -/
theorem binaryEnotsWolley_injective_of_pos {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : binaryEnotsWolley i = binaryEnotsWolley j) : i = j :=
  binaryEnotsWolley_injOn hi hj hij

/-- `binaryEnotsWolley` belongs to the valid sequence family `IsValidSeq`. -/
theorem isValidSeq_binaryEnotsWolley : IsValidSeq binaryEnotsWolley :=
  ⟨binaryEnotsWolley_zero, fun _ hn ↦ binaryEnotsWolley_pos hn, binaryEnotsWolley_injOn,
    fun _ hn ↦ ⟨(binaryEnotsWolley_isStepCandidate hn).2.2.1,
      (binaryEnotsWolley_isStepCandidate hn).2.2.2.1⟩⟩

/-- For `n > 1`, `supp(a(n))` intersects `supp(a(n - 1))`. -/
theorem binaryEnotsWolley_not_disjoint_sub_one {n : ℕ} (hn : 1 < n) :
    ¬ Disjoint (Finset.equivBitIndices (binaryEnotsWolley n))
      (Finset.equivBitIndices (binaryEnotsWolley (n - 1))) :=
  (binaryEnotsWolley_isStepCandidate hn).2.2.1

/-- For `n > 1`, `supp(a(n))` is disjoint from `supp(a(n - 2))`. -/
theorem binaryEnotsWolley_disjoint_sub_two {n : ℕ} (hn : 1 < n) :
    Disjoint (Finset.equivBitIndices (binaryEnotsWolley n))
      (Finset.equivBitIndices (binaryEnotsWolley (n - 2))) :=
  (binaryEnotsWolley_isStepCandidate hn).2.2.2.1

/-- For `n ≥ 1`, `supp(a(n)) \ supp(a(n - 1))` is nonempty. -/
theorem binaryEnotsWolley_sdiff_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (Finset.equivBitIndices (binaryEnotsWolley n) \
      Finset.equivBitIndices (binaryEnotsWolley (n - 1))).Nonempty :=
  nonempty_sdiff_of_isValidSeq isValidSeq_binaryEnotsWolley hn

/-- For `n > 1`, `binaryEnotsWolley n` has binary weight at least `2`. -/
theorem two_le_popcount_binaryEnotsWolley_of_one_lt {n : ℕ} (hn : 1 < n) :
    2 ≤ (binaryEnotsWolley n).popcount :=
  two_le_popcount_of_isStepCandidate (binaryEnotsWolley_isStepCandidate hn).2

/-- For `n > 2`, `binaryEnotsWolley n` has binary weight at least `2`. -/
theorem two_le_popcount_binaryEnotsWolley_of_two_lt {n : ℕ} (hn : 2 < n) :
    2 ≤ (binaryEnotsWolley n).popcount :=
  two_le_popcount_binaryEnotsWolley_of_one_lt (by omega)

/-- `binaryEnotsWolley` is lexicographically earliest in `IsValidSeq`. -/
theorem binaryEnotsWolley_lex_le {b : ℕ → ℕ} (hb : IsValidSeq b) :
    binaryEnotsWolley = b ∨ IsLexEarlier binaryEnotsWolley b := by
  by_cases heq : ∀ n, 1 ≤ n → binaryEnotsWolley n = b n
  · left
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact binaryEnotsWolley_zero.trans hb.1.symm
    · exact heq n hn
  · right
    push Not at heq
    let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ binaryEnotsWolley n ≠ b n
    classical
    have hex : ∃ n, P n := by
      obtain ⟨n, hn, hne⟩ := heq
      exact ⟨n, hn, hne⟩
    let k := Nat.find hex
    have hk : 1 ≤ k ∧ binaryEnotsWolley k ≠ b k := Nat.find_spec hex
    have hagree : ∀ i, 1 ≤ i → i < k → binaryEnotsWolley i = b i := by
      intro i hi hik
      by_contra hne
      exact Nat.find_min hex hik ⟨hi, hne⟩
    refine ⟨k, hk.1, hagree, ?_⟩
    have hle : binaryEnotsWolley k ≤ b k := by
      rcases eq_or_lt_of_le hk.1 with hk1_eq | hk1
      · rw [← hk1_eq, binaryEnotsWolley_one]
        exact hb.2.1 1 le_rfl
      · refine binaryEnotsWolley_min_of_candidate hk1 (fun j hj1 hjk heq_j ↦ ?_) ?_
        · rw [hagree j hj1 hjk] at heq_j
          have := hb.2.2.1 hj1 hk.1 heq_j
          omega
        · have hcand := isStepCandidate_of_isValidSeq hb hk1
          rcases eq_or_lt_of_le (show 2 ≤ k by omega) with hk2_eq | hk2
          · rw [← hk2_eq] at hcand ⊢
            simpa [binaryEnotsWolley_zero, hb.1, ← hagree 1 le_rfl (by omega)] using hcand
          · rwa [← hagree (k - 2) (by omega) (by omega),
              ← hagree (k - 1) (by omega) (by omega)] at hcand
    exact lt_of_le_of_ne hle hk.2

/-- Existence and uniqueness of the lexicographically earliest valid sequence. -/
theorem existsUnique_lexEarliest_isValidSeq :
    ∃! a : ℕ → ℕ, IsValidSeq a ∧ ∀ b, IsValidSeq b → a = b ∨ IsLexEarlier a b := by
  refine ⟨binaryEnotsWolley, ⟨isValidSeq_binaryEnotsWolley, fun _ hb ↦ binaryEnotsWolley_lex_le hb⟩,
    ?_⟩
  rintro a ⟨ha, hmin⟩
  rcases binaryEnotsWolley_lex_le ha with heq | hlex1
  · exact heq.symm
  · rcases hmin binaryEnotsWolley isValidSeq_binaryEnotsWolley with heq | hlex2
    · exact heq
    · exact absurd hlex2 (isLexEarlier_asymm hlex1)

/-- Concrete initial terms: `a(3) = 6`. -/
theorem binaryEnotsWolley_three : binaryEnotsWolley 3 = 6 := by
  rw [binaryEnotsWolley_least_candidate (by decide : 1 < 3)]
  have hcand6 : IsStepCandidate 1 3 6 := by decide
  refine ⟨⟨fun j hj1 hj3 ↦ by interval_cases j <;> simp, by simpa using hcand6⟩,
    fun m' hu hc ↦ ?_⟩
  by_contra hlt
  have hm' : m' < 6 := by omega
  simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, binaryEnotsWolley_one,
    binaryEnotsWolley_two] at hc
  interval_cases m'
  · exact absurd hc (by decide)
  · exact hu 1 le_rfl (by decide) binaryEnotsWolley_one
  · exact absurd hc (by decide)
  · exact hu 2 (by decide) (by decide) binaryEnotsWolley_two
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-- Concrete initial terms: `a(4) = 12`. -/
theorem binaryEnotsWolley_four : binaryEnotsWolley 4 = 12 := by
  rw [binaryEnotsWolley_least_candidate (by decide : 1 < 4)]
  have ha3 : binaryEnotsWolley 3 = 6 := binaryEnotsWolley_three
  have hcand12 : IsStepCandidate 3 6 12 := by decide
  refine ⟨⟨fun j hj1 hj4 ↦ by interval_cases j <;> simp [ha3], by simpa [ha3] using hcand12⟩,
    fun m' hu hc ↦ ?_⟩
  by_contra hlt
  have hm' : m' < 12 := by omega
  simp only [show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl, binaryEnotsWolley_two, ha3] at hc
  interval_cases m'
  · exact absurd hc (by decide)
  · exact hu 1 le_rfl (by decide) binaryEnotsWolley_one
  · exact absurd hc (by decide)
  · exact hu 2 (by decide) (by decide) binaryEnotsWolley_two
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact hu 3 (by decide) (by decide) ha3
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-! ### Characteristic function, truth table, candidates, and bit introductions (Definitions 3–7) -/

/-- Characteristic function $\mathrm{char}_k(i)$:
`1` if $\mathrm{supp}(k) \cap \mathrm{supp}(a(i)) \neq \emptyset$, and `0` otherwise. -/
@[expose] noncomputable def charFun (k i : ℕ) : ℕ :=
  if Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices (binaryEnotsWolley i)) then 0
  else 1

/-- Definitional expansion of `charFun`. -/
theorem charFun_def (k i : ℕ) :
    charFun k i =
      if Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices (binaryEnotsWolley i))
      then 0 else 1 :=
  rfl

/-- `charFun k i = 1` iff `supp(k)` and `supp(a(i))` are not disjoint. -/
@[simp, grind =]
theorem charFun_eq_one_iff {k i : ℕ} :
    charFun k i = 1 ↔
      ¬ Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices (binaryEnotsWolley i)) := by
  rw [charFun_def]
  split_ifs with h
  · simp only [false_iff]
    exact not_not.mpr h
  · simp only [true_iff]
    exact h

/-- `charFun k i = 0` iff `supp(k)` and `supp(a(i))` are disjoint. -/
@[simp, grind =]
theorem charFun_eq_zero_iff {k i : ℕ} :
    charFun k i = 0 ↔
      Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices (binaryEnotsWolley i)) := by
  rw [charFun_def]
  split_ifs with h
  · simp only [true_iff]
    exact h
  · simp only [false_iff]
    exact h

/-- `charFun k i` takes values in `{0, 1}`. -/
theorem charFun_eq_zero_or_one (k i : ℕ) : charFun k i = 0 ∨ charFun k i = 1 := by
  rw [charFun_def]
  split_ifs <;> simp

/-- `charFun k i < 2`. -/
theorem charFun_lt_two (k i : ℕ) : charFun k i < 2 := by
  rcases charFun_eq_zero_or_one k i with h | h <;> omega

/-- Characteristic function of a power of two `2 ^ m`. -/
theorem charFun_two_pow_eq_one_iff {m i : ℕ} :
    charFun (2 ^ m) i = 1 ↔ m ∈ Finset.equivBitIndices (binaryEnotsWolley i) := by
  simp [charFun_eq_one_iff]

/-- Characteristic function of a power of two equals `0` iff `m ∉ supp(a(i))`. -/
theorem charFun_two_pow_eq_zero_iff {m i : ℕ} :
    charFun (2 ^ m) i = 0 ↔ m ∉ Finset.equivBitIndices (binaryEnotsWolley i) := by
  simp [charFun_eq_zero_iff]

/-- Auxiliary non-sequence-dependent variant `if Disjoint (supp k) (supp i) then 0 else 1`,
used in `Errata.lean` to verify why Definition 3 requires `supp(a(i))`. -/
@[expose] def charFunLiteral (k i : ℕ) : ℕ :=
  if Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices i) then 0 else 1

/-- Definitional expansion of `charFunLiteral`. -/
theorem charFunLiteral_def (k i : ℕ) :
    charFunLiteral k i =
      if Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices i) then 0 else 1 :=
  rfl

/-- Logical characterization of `charFunLiteral k i = 0`. -/
@[simp, grind =]
theorem charFunLiteral_eq_zero_iff {k i : ℕ} :
    charFunLiteral k i = 0 ↔ Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices i) := by
  rw [charFunLiteral_def]
  split_ifs with h
  · simp only [true_iff]
    exact h
  · simp only [false_iff]
    exact h

/-- Logical characterization of `charFunLiteral k i = 1`. -/
@[simp, grind =]
theorem charFunLiteral_eq_one_iff {k i : ℕ} :
    charFunLiteral k i = 1 ↔ ¬ Disjoint (Finset.equivBitIndices k) (Finset.equivBitIndices i) := by
  rw [charFunLiteral_def]
  split_ifs with h
  · simp only [false_iff]
    exact not_not.mpr h
  · simp only [true_iff]
    exact h

/-- Truth table of $\mathrm{char}_k(i)$ over positive integers `i : ℕ+`. -/
@[expose] noncomputable def truthTable (k : ℕ) (i : ℕ+) : ℕ :=
  charFun k i

/-- Definitional expansion of `truthTable`. -/
theorem truthTable_def (k : ℕ) (i : ℕ+) : truthTable k i = charFun k i := rfl

/-- Evaluation of `truthTable` at `i : ℕ+`. -/
@[simp, grind =]
theorem truthTable_apply (k : ℕ) (i : ℕ+) : truthTable k i = charFun k i := rfl

/-- Predicate expressing that `m` is a candidate for the `n`-th term (`n > 2`) of the Binary
Enots Wolley sequence: `n > 2`, `s₂(m) ≥ 2`, and
`IsStepCandidate (a(n - 2)) (a(n - 1)) m`. -/
@[expose] def IsCandidateAt (m n : ℕ) : Prop :=
  2 < n ∧ 2 ≤ m.popcount ∧
    IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m

/-- Definitional expansion of `IsCandidateAt`. -/
theorem isCandidateAt_def (m n : ℕ) :
    IsCandidateAt m n =
      (2 < n ∧ 2 ≤ m.popcount ∧
        IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m) :=
  rfl

/-- Logical equivalence characterizing `IsCandidateAt`. -/
@[simp, grind =]
theorem isCandidateAt_iff {m n : ℕ} :
    IsCandidateAt m n ↔
      (2 < n ∧ 2 ≤ m.popcount ∧
        IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m) :=
  Iff.rfl

/-- `IsStepCandidate` at `(a(n - 2), a(n - 1))` for `n > 2` implies `IsCandidateAt`. -/
theorem isCandidateAt_of_isStepCandidate {m n : ℕ} (hn : 2 < n)
    (h : IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1)) m) :
    IsCandidateAt m n :=
  ⟨hn, two_le_popcount_of_isStepCandidate h, h⟩

/-- `n` is the least positive integer such that `v ∈ supp(a(n))`. -/
@[expose] def IsFirstBitAt (v n : ℕ) : Prop :=
  1 ≤ n ∧
    v ∈ Finset.equivBitIndices (binaryEnotsWolley n) ∧
    ∀ j, 1 ≤ j → j < n → v ∉ Finset.equivBitIndices (binaryEnotsWolley j)

/-- Definitional expansion of `IsFirstBitAt`. -/
theorem isFirstBitAt_def (v n : ℕ) :
    IsFirstBitAt v n =
      (1 ≤ n ∧
        v ∈ Finset.equivBitIndices (binaryEnotsWolley n) ∧
        ∀ j, 1 ≤ j → j < n → v ∉ Finset.equivBitIndices (binaryEnotsWolley j)) :=
  rfl

/-- Logical equivalence characterizing `IsFirstBitAt`. -/
@[simp, grind =]
theorem isFirstBitAt_iff {v n : ℕ} :
    IsFirstBitAt v n ↔
      (1 ≤ n ∧
        v ∈ Finset.equivBitIndices (binaryEnotsWolley n) ∧
        ∀ j, 1 ≤ j → j < n → v ∉ Finset.equivBitIndices (binaryEnotsWolley j)) :=
  Iff.rfl

/-- Uniqueness of the first appearance index `n` of a bit `v`. -/
theorem isFirstBitAt_unique {v n₁ n₂ : ℕ} (h₁ : IsFirstBitAt v n₁) (h₂ : IsFirstBitAt v n₂) :
    n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 n₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 n₂ h₂.1 hgt)

/-- `2^v` is *introduced* by `2^w` if at the first term `a(n)` containing bit `v`,
`a(n) = 2^v + 2^w`. -/
@[expose] def IsIntroducedBy (v w : ℕ) : Prop :=
  ∃ n, IsFirstBitAt v n ∧ binaryEnotsWolley n = 2 ^ v + 2 ^ w

/-- Definitional expansion of `IsIntroducedBy`. -/
theorem isIntroducedBy_def (v w : ℕ) :
    IsIntroducedBy v w = ∃ n, IsFirstBitAt v n ∧ binaryEnotsWolley n = 2 ^ v + 2 ^ w :=
  rfl

/-- Logical equivalence characterizing `IsIntroducedBy`. -/
@[simp, grind =]
theorem isIntroducedBy_iff {v w : ℕ} :
    IsIntroducedBy v w ↔ ∃ n, IsFirstBitAt v n ∧ binaryEnotsWolley n = 2 ^ v + 2 ^ w :=
  Iff.rfl

end Papers.arxiv_2207_01448

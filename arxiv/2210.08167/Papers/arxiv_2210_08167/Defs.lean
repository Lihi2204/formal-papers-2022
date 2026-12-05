module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions: Separation-Free Subsets, Well-Based Sets, and Combs (`arXiv:2210.08167`)

Core combinatorial definitions and basic API for enumerating subsets of
$\mathbb{N}_n = \{1, \dots, n\}$ whose pairwise differences avoid a disallowed set $\mathcal{Q}$,
together with allowed-difference sets, well-based sequences, and one-dimensional
$(w_1, g_1, \dots, g_{t-1}, w_t)$-combs.

## Main declarations

- **Disallowed-separation subsets and counts**: `IsSepFree`, `sepFreeSubsets`, `sepFreeKSubsets`,
  `sepFreeCount`, `sepFreeKCount`, `sepFreeSubsets_mono_board`, `card_sepFreeKSubsets_empty`.
- **Maximum separation and well-based sets**: `maxSep`, `allowedDiffs`, `allowedDiffList`,
  `IsWellBased`, `IsWellBased.one_mem`, `isWellBased_iff_mem_or_sub_mem`,
  `isWellBased_iff_kitaev`.
- **Combs**: `Comb`, `Comb.numTeeth`, `Comb.length`, `Comb.firstTooth`, `Comb.lastTooth`,
  `Comb.omino`, `Comb.cons`, `Comb.uniform`, `Comb.fence`, `Comb.inductionOn`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 1, lines 99–105, 131–145 (`S_n`, `S_{n,k}`, well-based sets, combs, fences):
  `IsSepFree`, `sepFreeSubsets`, `sepFreeKSubsets`, `sepFreeCount`, `sepFreeKCount`, `maxSep`,
  `allowedDiffs`, `allowedDiffList`, `IsWellBased`, `Comb`, `Comb.length`, `Comb.uniform`,
  `Comb.fence`.
- Section 2, lines 231–236 ($\mathcal{Q} = \varnothing$): `card_sepFreeKSubsets_empty`,
  `sepFreeKCount_empty`.
- Section 4, lines 605–618 ($p_1 < \dots < p_a$ and $l, r$): `allowedDiffList`.
- Appendix, lines 1083–1085 (board-size monotonicity): `sepFreeSubsets_mono_board`.

## Formalization Notes

In Section 1 (`Comb_01.tex`, lines 133–136, `arXiv:2210.08167`), the prose summary of Kitaev's
definition of a well-based sequence omits the guard $\Delta \notin \mathcal{Q}$ (equivalently
$\Delta \in \mathcal{Q} \lor q_j - \Delta \in \mathcal{Q}$). The set-difference definition
`IsWellBased` (lines 137–140) and the guarded characterization `isWellBased_iff_kitaev` agree
unconditionally; an explicit counterexample to the unguarded phrasing on $\{1, 2, 4\}$ is proved
in `Papers.arxiv_2210_08167.Errata`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Disallowed-Separation Subsets and Integer-Indexed Counts -/

section SepFree

/-- A finite set `S : Finset ℕ` avoids disallowed separations `Q : Finset ℕ` if every pair of
distinct elements `x, y ∈ S` has absolute difference `|x - y| ∉ Q`. -/
def IsSepFree (Q S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Int.natAbs ((x : ℤ) - y) ∉ Q

/-- Definitional unfolding of `IsSepFree`. -/
theorem isSepFree_def (Q S : Finset ℕ) :
    IsSepFree Q S = (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Int.natAbs ((x : ℤ) - y) ∉ Q) := by rfl

@[simp, grind =]
theorem isSepFree_iff {Q S : Finset ℕ} :
    IsSepFree Q S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Int.natAbs ((x : ℤ) - y) ∉ Q := by rfl

/-- Decidability of `IsSepFree`. -/
instance instDecidableIsSepFree (Q S : Finset ℕ) : Decidable (IsSepFree Q S) :=
  decidable_of_iff' _ isSepFree_iff

/-- Characterization of `IsSepFree Q S` via strictly ordered pairs `x < y` in `S`. -/
theorem isSepFree_iff_forall_lt {Q S : Finset ℕ} :
    IsSepFree Q S ↔ ∀ x ∈ S, ∀ y ∈ S, x < y → y - x ∉ Q := by
  refine ⟨fun h x hx y hy hlt ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · exact (show Int.natAbs ((x : ℤ) - y) = y - x by omega) ▸ h x hx y hy (ne_of_lt hlt)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (show Int.natAbs ((x : ℤ) - y) = y - x by omega) ▸ h x hx y hy hlt
    · exact (show Int.natAbs ((x : ℤ) - y) = x - y by omega) ▸ h y hy x hx hgt

/-- When `0 ∉ Q`, `IsSepFree Q S` is equivalent to avoiding `Q` for all pairs `x, y ∈ S`. -/
theorem isSepFree_iff_forall {Q S : Finset ℕ} (h0 : 0 ∉ Q) :
    IsSepFree Q S ↔ ∀ x ∈ S, ∀ y ∈ S, Int.natAbs ((x : ℤ) - y) ∉ Q := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy _ ↦ h x hx y hy⟩
  by_cases hxy : x = y
  · subst hxy; simpa using h0
  · exact h x hx y hy hxy

/-- The empty set avoids every separation set `Q`. -/
theorem isSepFree_empty (Q : Finset ℕ) : IsSepFree Q ∅ := by simp

/-- Every singleton `{x}` avoids every separation set `Q`. -/
theorem isSepFree_singleton (Q : Finset ℕ) (x : ℕ) : IsSepFree Q {x} := by simp

/-- Every set avoids the empty separation set `∅`. -/
theorem isSepFree_empty_left (S : Finset ℕ) : IsSepFree ∅ S := by simp

/-- `IsSepFree Q` is closed under taking subsets. -/
theorem IsSepFree.subset {Q S T : Finset ℕ} (h : IsSepFree Q T) (hST : S ⊆ T) :
    IsSepFree Q S :=
  fun x hx y hy hne ↦ h x (hST hx) y (hST hy) hne

/-- `IsSepFree` is antitone in the disallowed-separation set `Q`. -/
theorem IsSepFree.anti_left {Q₁ Q₂ S : Finset ℕ} (hQ : Q₁ ⊆ Q₂) (h : IsSepFree Q₂ S) :
    IsSepFree Q₁ S :=
  fun x hx y hy hne hmem ↦ h x hx y hy hne (hQ hmem)

/-- Erasing `0` from `Q` does not change `IsSepFree Q S`. -/
theorem isSepFree_erase_zero {Q S : Finset ℕ} : IsSepFree (Q.erase 0) S ↔ IsSepFree Q S :=
  ⟨fun h x hx y hy hne hmem ↦ h x hx y hy hne (Finset.mem_erase.mpr ⟨by omega, hmem⟩),
    fun h ↦ h.anti_left (Finset.erase_subset 0 Q)⟩

/-- The family of subsets of `{1, …, n}` avoiding disallowed separations `Q`. -/
def sepFreeSubsets (Q : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (IsSepFree Q)

/-- Definitional unfolding of `sepFreeSubsets`. -/
theorem sepFreeSubsets_def (Q : Finset ℕ) (n : ℕ) :
    sepFreeSubsets Q n = (Finset.Icc 1 n).powerset.filter (IsSepFree Q) := by rfl

@[simp, grind =]
theorem mem_sepFreeSubsets {Q : Finset ℕ} {n : ℕ} {S : Finset ℕ} :
    S ∈ sepFreeSubsets Q n ↔ S ⊆ Finset.Icc 1 n ∧ IsSepFree Q S := by
  simp [sepFreeSubsets, isSepFree_iff]

/-- On the empty board `n = 0`, the unique separation-free subset is `∅`. -/
@[simp]
theorem sepFreeSubsets_zero (Q : Finset ℕ) : sepFreeSubsets Q 0 = {∅} := by
  ext S
  simp only [mem_sepFreeSubsets, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.subset_empty,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, isSepFree_empty Q⟩⟩

/-- The empty subset belongs to `sepFreeSubsets Q n` for all `Q` and `n`. -/
theorem empty_mem_sepFreeSubsets (Q : Finset ℕ) (n : ℕ) : ∅ ∈ sepFreeSubsets Q n := by simp

/-- Monotonicity in board size: every `Q`-separation-free subset of `{1, …, n}` is also a
`Q`-separation-free subset of `{1, …, m}` for `n ≤ m`. -/
theorem sepFreeSubsets_mono_board {Q : Finset ℕ} {n m : ℕ} (hnm : n ≤ m) :
    sepFreeSubsets Q n ⊆ sepFreeSubsets Q m := fun _ hS ↦
  mem_sepFreeSubsets.mpr ⟨(mem_sepFreeSubsets.mp hS).1.trans (Finset.Icc_subset_Icc_right hnm),
    (mem_sepFreeSubsets.mp hS).2⟩

/-- The family of `k`-element subsets of `{1, …, n}` avoiding disallowed separations `Q`. -/
def sepFreeKSubsets (Q : Finset ℕ) (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter (IsSepFree Q)

/-- Definitional unfolding of `sepFreeKSubsets`. -/
theorem sepFreeKSubsets_def (Q : Finset ℕ) (n k : ℕ) :
    sepFreeKSubsets Q n k = ((Finset.Icc 1 n).powersetCard k).filter (IsSepFree Q) := by rfl

@[simp, grind =]
theorem mem_sepFreeKSubsets {Q : Finset ℕ} {n k : ℕ} {S : Finset ℕ} :
    S ∈ sepFreeKSubsets Q n k ↔ S ⊆ Finset.Icc 1 n ∧ #S = k ∧ IsSepFree Q S := by
  simp only [sepFreeKSubsets, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- The unique `0`-element `Q`-separation-free subset of `{1, …, n}` is `∅`. -/
@[simp]
theorem sepFreeKSubsets_zero_right (Q : Finset ℕ) (n : ℕ) :
    sepFreeKSubsets Q n 0 = {∅} := by
  ext S
  simp only [mem_sepFreeKSubsets, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; exact ⟨Finset.empty_subset _, rfl, isSepFree_empty Q⟩⟩

/-- There are no `k`-element subsets of `{1, …, n}` when `n < k`. -/
theorem sepFreeKSubsets_of_gt {Q : Finset ℕ} {n k : ℕ} (h : n < k) :
    sepFreeKSubsets Q n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rcases mem_sepFreeKSubsets.mp hS with ⟨hsub, rfl, -⟩
  have hle : #S ≤ n := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Decomposition of `sepFreeSubsets Q n` by subset cardinality `0 ≤ k ≤ n`. -/
theorem sepFreeSubsets_eq_biUnion_sepFreeKSubsets (Q : Finset ℕ) (n : ℕ) :
    sepFreeSubsets Q n = (Finset.range (n + 1)).biUnion (sepFreeKSubsets Q n) := by
  ext S
  simp only [mem_sepFreeSubsets, Finset.mem_biUnion, Finset.mem_range, mem_sepFreeKSubsets]
  refine ⟨fun ⟨hsub, hsep⟩ ↦ ⟨#S, ?_, hsub, rfl, hsep⟩, fun ⟨_, _, hsub, _, hsep⟩ ↦ ⟨hsub, hsep⟩⟩
  have hle : #S ≤ n := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Total count of `Q`-separation-free subsets as the sum over subset sizes `0 ≤ k ≤ n`. -/
theorem card_sepFreeSubsets_eq_sum_card_sepFreeKSubsets (Q : Finset ℕ) (n : ℕ) :
    #(sepFreeSubsets Q n) = ∑ k ∈ Finset.range (n + 1), #(sepFreeKSubsets Q n k) := by
  rw [sepFreeSubsets_eq_biUnion_sepFreeKSubsets, Finset.card_biUnion]
  intro k₁ _ k₂ _ hne
  change Disjoint _ _; rw [Finset.disjoint_left]
  exact fun _ h₁ h₂ ↦
    hne ((mem_sepFreeKSubsets.mp h₁).2.1.symm.trans (mem_sepFreeKSubsets.mp h₂).2.1)

/-- With no disallowed separations (`Q = ∅`), `#(sepFreeKSubsets ∅ n k) = n.choose k`. -/
@[simp]
theorem card_sepFreeKSubsets_empty (n k : ℕ) : #(sepFreeKSubsets ∅ n k) = n.choose k := by
  have heq : sepFreeKSubsets ∅ n k = (Finset.Icc 1 n).powersetCard k := by ext S; simp
  rw [heq, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Integer-indexed count $S_n$ of `Q`-separation-free subsets of `{1, …, n}`, extended by `0`
for `n < 0`. -/
def sepFreeCount (Q : Finset ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then #(sepFreeSubsets Q n.toNat) else 0

/-- Definitional unfolding of `sepFreeCount`. -/
theorem sepFreeCount_def (Q : Finset ℕ) (n : ℤ) :
    sepFreeCount Q n = if 0 ≤ n then #(sepFreeSubsets Q n.toNat) else 0 := by rfl

@[simp, grind =]
theorem sepFreeCount_ofNat (Q : Finset ℕ) (n : ℕ) :
    sepFreeCount Q n = #(sepFreeSubsets Q n) := by simp [sepFreeCount]

/-- `sepFreeCount Q n` vanishes for `n < 0`. -/
theorem sepFreeCount_of_neg {Q : Finset ℕ} {n : ℤ} (hn : n < 0) : sepFreeCount Q n = 0 := by
  simp [sepFreeCount, not_le.mpr hn]

/-- At `n = 0`, `sepFreeCount Q 0 = 1`. -/
@[simp]
theorem sepFreeCount_zero (Q : Finset ℕ) : sepFreeCount Q 0 = 1 := by simp [sepFreeCount]

/-- Integer-indexed count $S_{n,k}$ of `k`-element `Q`-separation-free subsets of `{1, …, n}`,
extended by `0` when `n < 0` or `k < 0`. -/
def sepFreeKCount (Q : Finset ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then #(sepFreeKSubsets Q n.toNat k.toNat) else 0

/-- Definitional unfolding of `sepFreeKCount`. -/
theorem sepFreeKCount_def (Q : Finset ℕ) (n k : ℤ) : sepFreeKCount Q n k =
    if 0 ≤ n ∧ 0 ≤ k then #(sepFreeKSubsets Q n.toNat k.toNat) else 0 := by rfl

@[simp, grind =]
theorem sepFreeKCount_ofNat (Q : Finset ℕ) (n k : ℕ) :
    sepFreeKCount Q n k = #(sepFreeKSubsets Q n k) := by simp [sepFreeKCount]

/-- `sepFreeKCount Q n k` vanishes when `n < 0`. -/
theorem sepFreeKCount_of_neg_left {Q : Finset ℕ} {n k : ℤ} (hn : n < 0) :
    sepFreeKCount Q n k = 0 := by simp [sepFreeKCount, not_le.mpr hn]

/-- `sepFreeKCount Q n k` vanishes when `k < 0`. -/
theorem sepFreeKCount_of_neg_right {Q : Finset ℕ} {n k : ℤ} (hk : k < 0) :
    sepFreeKCount Q n k = 0 := by simp [sepFreeKCount, not_le.mpr hk]

/-- `sepFreeKCount Q n k` vanishes whenever `n < k`. -/
theorem sepFreeKCount_of_lt {Q : Finset ℕ} {n k : ℤ} (h : n < k) : sepFreeKCount Q n k = 0 := by
  rw [sepFreeKCount]; split_ifs with hnk
  · rw [sepFreeKSubsets_of_gt (by omega), Finset.card_empty]
  · rfl

/-- At `(n, k) = (0, 0)`, `sepFreeKCount Q 0 0 = 1`. -/
@[simp]
theorem sepFreeKCount_zero_zero (Q : Finset ℕ) : sepFreeKCount Q 0 0 = 1 := by
  simp [sepFreeKCount]

/-- For every `n ≥ 0`, `sepFreeKCount Q n 0 = 1`. -/
theorem sepFreeKCount_zero_right (Q : Finset ℕ) {n : ℤ} (hn : 0 ≤ n) :
    sepFreeKCount Q n 0 = 1 := by simp [sepFreeKCount, hn]

/-- Decomposition `sepFreeCount Q n = ∑ k ∈ range (n + 1), sepFreeKCount Q n k`. -/
theorem sepFreeCount_eq_sum_sepFreeKCount (Q : Finset ℕ) (n : ℕ) :
    sepFreeCount Q n = ∑ k ∈ Finset.range (n + 1), sepFreeKCount Q n k := by
  simp only [sepFreeCount_ofNat, sepFreeKCount_ofNat,
    card_sepFreeSubsets_eq_sum_card_sepFreeKSubsets]

/-- With `Q = ∅`, `sepFreeKCount ∅ n k = n.choose k` for all `n, k : ℕ`. -/
theorem sepFreeKCount_empty (n k : ℕ) : sepFreeKCount ∅ n k = n.choose k := by simp

end SepFree

/-! ### Maximum Separation, Allowed Differences, and Well-Based Sequences -/

section WellBased

/-- Maximum disallowed separation $q = \max \mathcal{Q}$ (equal to `0` when `Q = ∅`). -/
@[expose] def maxSep (Q : Finset ℕ) : ℕ := Q.sup id

/-- Definitional unfolding of `maxSep`. -/
theorem maxSep_def (Q : Finset ℕ) : maxSep Q = Q.sup id := by rfl

@[simp]
theorem maxSep_empty : maxSep ∅ = 0 := by rfl

/-- Every element of `Q` is bounded above by `maxSep Q`. -/
theorem le_maxSep_of_mem {Q : Finset ℕ} {x : ℕ} (hx : x ∈ Q) : x ≤ maxSep Q :=
  Finset.le_sup (f := id) hx

/-- When `Q` is nonempty, `maxSep Q` agrees with `Q.max' hQ`. -/
theorem maxSep_eq_max' {Q : Finset ℕ} (hQ : Q.Nonempty) : maxSep Q = Q.max' hQ :=
  le_antisymm (Finset.sup_le fun _ hx ↦ Finset.le_max' Q _ hx)
    (le_maxSep_of_mem (Finset.max'_mem Q hQ))

/-- For a nonempty set `Q`, `maxSep Q ∈ Q`. -/
theorem maxSep_mem {Q : Finset ℕ} (hQ : Q.Nonempty) : maxSep Q ∈ Q :=
  maxSep_eq_max' hQ ▸ Finset.max'_mem Q hQ

/-- For a nonempty set `Q` of positive integers, `0 < maxSep Q`. -/
theorem maxSep_pos {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) : 0 < maxSep Q :=
  hpos _ (maxSep_mem hQ)

/-- Set $\mathbb{N}_q \setminus \mathcal{Q}$ of allowed positive differences not exceeding
`maxSep Q`. -/
@[expose] def allowedDiffs (Q : Finset ℕ) : Finset ℕ := Finset.Icc 1 (maxSep Q) \ Q

/-- Definitional unfolding of `allowedDiffs`. -/
theorem allowedDiffs_def (Q : Finset ℕ) : allowedDiffs Q = Finset.Icc 1 (maxSep Q) \ Q := by rfl

@[simp, grind =]
theorem mem_allowedDiffs {Q : Finset ℕ} {d : ℕ} :
    d ∈ allowedDiffs Q ↔ 1 ≤ d ∧ d ≤ maxSep Q ∧ d ∉ Q := by simp [allowedDiffs, and_assoc]

@[simp]
theorem allowedDiffs_empty : allowedDiffs ∅ = ∅ := by simp [allowedDiffs]

/-- Strictly increasing list $p_1 < \dots < p_a$ of allowed differences in `allowedDiffs Q`. -/
def allowedDiffList (Q : Finset ℕ) : List ℕ := (allowedDiffs Q).sort (· ≤ ·)

/-- Definitional unfolding of `allowedDiffList`. -/
theorem allowedDiffList_def (Q : Finset ℕ) :
    allowedDiffList Q = (allowedDiffs Q).sort (· ≤ ·) := by rfl

/-- `allowedDiffList Q` is strictly increasing. -/
theorem allowedDiffList_sorted (Q : Finset ℕ) : (allowedDiffList Q).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (allowedDiffs Q)).pairwise

@[simp]
theorem length_allowedDiffList (Q : Finset ℕ) :
    (allowedDiffList Q).length = #(allowedDiffs Q) := Finset.length_sort (· ≤ ·)

@[simp, grind =]
theorem mem_allowedDiffList {Q : Finset ℕ} {d : ℕ} :
    d ∈ allowedDiffList Q ↔ d ∈ allowedDiffs Q := Finset.mem_sort (· ≤ ·)

/-- A nonempty set `Q` of positive integers forms a well-based sequence if no sum of two (not
necessarily distinct) elements of `allowedDiffs Q` belongs to `Q`. -/
@[expose] def IsWellBased (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∀ x ∈ allowedDiffs Q, ∀ y ∈ allowedDiffs Q, x + y ∉ Q

/-- Definitional unfolding of `IsWellBased`. -/
theorem isWellBased_def (Q : Finset ℕ) : IsWellBased Q =
    (Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∀ x ∈ allowedDiffs Q, ∀ y ∈ allowedDiffs Q, x + y ∉ Q) := by
  rfl

@[simp, grind =]
theorem isWellBased_iff {Q : Finset ℕ} : IsWellBased Q ↔
    Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∀ x ∈ allowedDiffs Q, ∀ y ∈ allowedDiffs Q, x + y ∉ Q := by
  rfl

/-- Decidability of `IsWellBased`. -/
instance instDecidableIsWellBased (Q : Finset ℕ) : Decidable (IsWellBased Q) :=
  decidable_of_iff' _ isWellBased_iff

/-- Every well-based set `Q` contains `1`. -/
theorem IsWellBased.one_mem {Q : Finset ℕ} (h : IsWellBased Q) : 1 ∈ Q := by
  rcases h with ⟨hQ, hpos, hsum⟩
  by_contra h1
  have hall : ∀ m : ℕ, 1 ≤ m → m ≤ maxSep Q → m ∈ allowedDiffs Q := by
    intro m hm1 hmq
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact mem_allowedDiffs.mpr ⟨le_rfl, hmq, h1⟩
      · exact mem_allowedDiffs.mpr ⟨by omega, hmq,
          hsum k (ih (by omega) (by omega)) 1 (mem_allowedDiffs.mpr ⟨le_rfl, by omega, h1⟩)⟩
  exact (mem_allowedDiffs.mp (hall (maxSep Q) (maxSep_pos hQ hpos) le_rfl)).2.2 (maxSep_mem hQ)

/-- Equivalence of `IsWellBased Q` with the condition `1 ∈ Q` and `d ∈ Q ∨ q - d ∈ Q` for every
`q ∈ Q` (`1 < q`) and `d ∈ {1, …, q - 1}`. -/
theorem isWellBased_iff_mem_or_sub_mem {Q : Finset ℕ} :
    IsWellBased Q ↔
      Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ 1 ∈ Q ∧
        ∀ q ∈ Q, 1 < q → ∀ d ∈ Finset.Icc 1 (q - 1), d ∈ Q ∨ q - d ∈ Q := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.one_mem, fun q hq hq1 d hd ↦ ?_⟩,
    fun ⟨hQ, hpos, _, hkit⟩ ↦ ⟨hQ, hpos, fun x hx y hy hxy ↦ ?_⟩⟩
  · by_contra hnor; push Not at hnor
    rcases hnor with ⟨hdQ, hqdQ⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdq⟩
    have hq_le : q ≤ maxSep Q := le_maxSep_of_mem hq
    have hnot := h.2.2 (q - d) (mem_allowedDiffs.mpr ⟨by omega, by omega, hqdQ⟩)
      d (mem_allowedDiffs.mpr ⟨hd1, by omega, hdQ⟩)
    rw [show q - d + d = q by omega] at hnot
    exact hnot hq
  · rcases mem_allowedDiffs.mp hx with ⟨hx1, -, hxQ⟩
    rcases mem_allowedDiffs.mp hy with ⟨hy1, -, hyQ⟩
    rcases hkit (x + y) hxy (by omega) y (Finset.mem_Icc.mpr ⟨hy1, by omega⟩) with
      hy_mem | hx_mem
    · exact hyQ hy_mem
    · rw [Nat.add_sub_cancel] at hx_mem; exact hxQ hx_mem

/-- Guarded Kitaev–Valyuzhenich characterization of `IsWellBased Q`: `1 ∈ Q` and for every `q ∈ Q`
with `1 < q` and every `d ∈ {1, …, q - 1}` with `d ∉ Q`, there exists `q' ∈ Q` such that
`q = q' + d`. -/
theorem isWellBased_iff_kitaev {Q : Finset ℕ} :
    IsWellBased Q ↔
      Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ 1 ∈ Q ∧
        ∀ q ∈ Q, 1 < q → ∀ d ∈ Finset.Icc 1 (q - 1), d ∉ Q → ∃ q' ∈ Q, q = q' + d := by
  rw [isWellBased_iff_mem_or_sub_mem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun d hd ↦ ?_
  have hdq : d ≤ q - 1 := (Finset.mem_Icc.mp hd).2
  refine ⟨fun hor hdQ ↦ ⟨q - d, hor.resolve_left hdQ, by omega⟩, fun h ↦ ?_⟩
  by_cases hdQ : d ∈ Q
  · exact Or.inl hdQ
  · rcases h hdQ with ⟨q', hq', rfl⟩
    exact Or.inr (by simpa using hq')

end WellBased

/-! ### One-Dimensional Combs -/

section Combs

/-- A `(w₁, g₁, w₂, …, g_{t-1}, w_t)`-comb: a nonempty list of positive tooth widths `teeth`
separated by positive gap widths `gaps` with `gaps.length + 1 = teeth.length`. -/
@[ext]
structure Comb where
  /-- Widths `w₁, …, w_t` of the teeth from left to right. -/
  teeth : List ℕ
  /-- Widths `g₁, …, g_{t-1}` of the gaps separating consecutive teeth. -/
  gaps : List ℕ
  /-- Every comb has at least one tooth. -/
  teeth_ne_nil : teeth ≠ []
  /-- The number of gaps is one less than the number of teeth. -/
  gaps_length : gaps.length + 1 = teeth.length
  /-- Every tooth has positive width. -/
  teeth_pos : ∀ w ∈ teeth, 0 < w
  /-- Every gap has positive width. -/
  gaps_pos : ∀ g ∈ gaps, 0 < g

/-- Decidable equality on `Comb`. -/
instance instDecidableEqComb : DecidableEq Comb := fun C₁ C₂ ↦
  decidable_of_iff (C₁.teeth = C₂.teeth ∧ C₁.gaps = C₂.gaps) Comb.ext_iff.symm

namespace Comb

/-- Number of teeth `t` in a comb `C`. -/
def numTeeth (C : Comb) : ℕ := C.teeth.length

/-- Definitional unfolding of `Comb.numTeeth`. -/
theorem numTeeth_def (C : Comb) : C.numTeeth = C.teeth.length := by rfl

/-- Every comb has `0 < C.numTeeth`. -/
theorem numTeeth_pos (C : Comb) : 0 < C.numTeeth := List.length_pos_of_ne_nil C.teeth_ne_nil

/-- Total cell span `C.teeth.sum + C.gaps.sum` of a comb `C`. -/
def length (C : Comb) : ℕ := C.teeth.sum + C.gaps.sum

/-- Definitional unfolding of `Comb.length`. -/
theorem length_def (C : Comb) : C.length = C.teeth.sum + C.gaps.sum := by rfl

/-- Leftmost tooth width $l = w_1$ of a comb `C`. -/
def firstTooth (C : Comb) : ℕ := C.teeth.head C.teeth_ne_nil

/-- Definitional unfolding of `Comb.firstTooth`. -/
theorem firstTooth_def (C : Comb) : C.firstTooth = C.teeth.head C.teeth_ne_nil := by rfl

/-- The leftmost tooth has positive width (`0 < C.firstTooth`). -/
theorem firstTooth_pos (C : Comb) : 0 < C.firstTooth :=
  C.teeth_pos _ (List.head_mem C.teeth_ne_nil)

/-- Rightmost tooth width $r = w_t$ of a comb `C`. -/
def lastTooth (C : Comb) : ℕ := C.teeth.getLast C.teeth_ne_nil

/-- Definitional unfolding of `Comb.lastTooth`. -/
theorem lastTooth_def (C : Comb) : C.lastTooth = C.teeth.getLast C.teeth_ne_nil := by rfl

/-- The rightmost tooth has positive width (`0 < C.lastTooth`). -/
theorem lastTooth_pos (C : Comb) : 0 < C.lastTooth :=
  C.teeth_pos _ (List.getLast_mem C.teeth_ne_nil)

/-- Every comb has positive total length (`0 < C.length`). -/
theorem length_pos (C : Comb) : 0 < C.length := by
  have hteeth : 0 < C.teeth.sum := by
    cases hs : C.teeth with
    | nil => exact (C.teeth_ne_nil hs).elim
    | cons w ws =>
      have hw : 0 < w := C.teeth_pos w (hs ▸ List.mem_cons_self ..)
      rw [List.sum_cons]; omega
  rw [length_def]; omega

private lemma sum_zipWith_add {u v : List ℕ} (h : u.length = v.length) :
    (List.zipWith (· + ·) u v).sum = u.sum + v.sum := by
  induction u generalizing v with
  | nil => cases v <;> simp at h ⊢
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, List.sum_cons, ih h]; omega

/-- Comb length expressed as $\sum_{i=1}^{t-1}(w_i + g_i) + w_t$. -/
theorem length_eq_sum_zipWith (C : Comb) :
    C.length = (List.zipWith (· + ·) C.teeth.dropLast C.gaps).sum +
      C.teeth.getLast C.teeth_ne_nil := by
  have hlen : C.teeth.dropLast.length = C.gaps.length := by
    rw [List.length_dropLast]; have := C.gaps_length; omega
  have hsplit : C.teeth.dropLast.sum + C.teeth.getLast C.teeth_ne_nil = C.teeth.sum := by
    simpa using congrArg List.sum (List.dropLast_append_getLast C.teeth_ne_nil)
  rw [sum_zipWith_add hlen, length_def]; omega

/-- A gapless `w`-omino (`(w)`-comb) with a single tooth of width `w > 0`. -/
def omino (w : ℕ) (hw : 0 < w) : Comb :=
  ⟨[w], [], List.cons_ne_nil _ _, rfl, by simp [hw], by simp⟩

@[simp] theorem omino_teeth (w : ℕ) (hw : 0 < w) : (omino w hw).teeth = [w] := by rfl
@[simp] theorem omino_gaps (w : ℕ) (hw : 0 < w) : (omino w hw).gaps = [] := by rfl
@[simp] theorem omino_numTeeth (w : ℕ) (hw : 0 < w) : (omino w hw).numTeeth = 1 := by rfl
@[simp] theorem omino_length (w : ℕ) (hw : 0 < w) : (omino w hw).length = w := by simp [length]
@[simp] theorem omino_firstTooth (w : ℕ) (hw : 0 < w) : (omino w hw).firstTooth = w := by rfl
@[simp] theorem omino_lastTooth (w : ℕ) (hw : 0 < w) : (omino w hw).lastTooth = w := by rfl

/-- Prepend a leading tooth of width `w > 0` and gap of width `g > 0` to an existing comb `C`. -/
def cons (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) : Comb :=
  ⟨w :: C.teeth, g :: C.gaps, List.cons_ne_nil _ _, by simp [C.gaps_length],
    fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hw) (C.teeth_pos x),
    fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hg) (C.gaps_pos x)⟩

@[simp] theorem cons_teeth (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).teeth = w :: C.teeth := by rfl
@[simp] theorem cons_gaps (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).gaps = g :: C.gaps := by rfl
@[simp] theorem cons_length (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).length = w + g + C.length := by
  simp only [length, cons_teeth, cons_gaps, List.sum_cons]; omega
@[simp] theorem cons_firstTooth (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).firstTooth = w := by rfl
@[simp] theorem cons_lastTooth (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).lastTooth = C.lastTooth := by
  rw [lastTooth_def, lastTooth_def]; exact List.getLast_cons C.teeth_ne_nil

/-- Uniform `(w, g; t)`-comb with `t > 0` teeth of width `w > 0` and `t - 1` gaps of width
`g > 0`. -/
def uniform (w g t : ℕ) (hw : 0 < w) (hg : 0 < g) (ht : 0 < t) : Comb :=
  ⟨List.replicate t w, List.replicate (t - 1) g, by cases t with | zero => omega | succ _ => simp,
    by simp; omega, fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ hw,
    fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ hg⟩

@[simp] theorem uniform_teeth (w g t : ℕ) (hw : 0 < w) (hg : 0 < g) (ht : 0 < t) :
    (uniform w g t hw hg ht).teeth = List.replicate t w := by rfl
@[simp] theorem uniform_gaps (w g t : ℕ) (hw : 0 < w) (hg : 0 < g) (ht : 0 < t) :
    (uniform w g t hw hg ht).gaps = List.replicate (t - 1) g := by rfl
@[simp] theorem uniform_numTeeth (w g t : ℕ) (hw : 0 < w) (hg : 0 < g) (ht : 0 < t) :
    (uniform w g t hw hg ht).numTeeth = t := by simp [numTeeth]
@[simp] theorem uniform_length (w g t : ℕ) (hw : 0 < w) (hg : 0 < g) (ht : 0 < t) :
    (uniform w g t hw hg ht).length = t * w + (t - 1) * g := by simp [length]

/-- A `(w, g)`-fence, defined as the two-tooth uniform `(w, g; 2)`-comb. -/
def fence (w g : ℕ) (hw : 0 < w) (hg : 0 < g) : Comb :=
  uniform w g 2 hw hg (by decide)

@[simp] theorem fence_teeth (w g : ℕ) (hw : 0 < w) (hg : 0 < g) :
    (fence w g hw hg).teeth = [w, w] := by rfl
@[simp] theorem fence_gaps (w g : ℕ) (hw : 0 < w) (hg : 0 < g) :
    (fence w g hw hg).gaps = [g] := by rfl
@[simp] theorem fence_length (w g : ℕ) (hw : 0 < w) (hg : 0 < g) :
    (fence w g hw hg).length = 2 * w + g := by simp [fence]

/-- Structural induction principle decomposing every `Comb` into `Comb.omino` and `Comb.cons`. -/
theorem inductionOn {motive : Comb → Prop} (C : Comb)
    (omino : ∀ (w : ℕ) (hw : 0 < w), motive (Comb.omino w hw))
    (cons : ∀ (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C' : Comb),
      motive C' → motive (Comb.cons w g hw hg C')) :
    motive C := by
  suffices ∀ (n : ℕ) (D : Comb), D.teeth.length = n → motive D from this C.teeth.length C rfl
  intro n; induction n with
  | zero => intro D h; exact (D.teeth_ne_nil (List.eq_nil_of_length_eq_zero h)).elim
  | succ k ih =>
    rintro ⟨ws, gs, hne, hlen, hwpos, hgpos⟩ hws
    rcases ws with _ | ⟨w, _ | ⟨w', ws''⟩⟩
    · exact (hne rfl).elim
    · rcases gs with _ | ⟨_, _⟩
      · exact omino w (hwpos w (by simp))
      · simp at hlen
    · rcases gs with _ | ⟨g, gs'⟩
      · simp at hlen
      · let C' : Comb := ⟨w' :: ws'', gs', List.cons_ne_nil _ _, by simpa using hlen,
          fun x hx ↦ hwpos x (List.mem_cons_of_mem w hx),
          fun x hx ↦ hgpos x (List.mem_cons_of_mem g hx)⟩
        have hlen' : C'.teeth.length = k := by simp [C'] at hws ⊢; omega
        exact cons w g (hwpos w (by simp)) (hgpos g (by simp)) C' (ih C' hlen')

end Comb

end Combs

end Papers.arxiv_2210_08167

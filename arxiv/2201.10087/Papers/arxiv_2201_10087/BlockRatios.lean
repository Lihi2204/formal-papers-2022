module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Lin Li, Yan-Xia Chang, Chi Zhang,
   "Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
   Multiple Mining Pools", arXiv:2201.10087 (v1), https://arxiv.org/abs/2201.10087. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_10087.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Classification, Uncle/Nephew Design, and Key Blockchain Ratios

This module formalizes Section 2 `(7)`, Section 4, and the single-round ratios of Section 6 of
Quan-Lin Li, Yan-Xia Chang, and Chi Zhang, *"Tree Representation, Growth Rate of Blockchain and
Reward Allocation in Ethereum with Multiple Mining Pools"* (`arXiv:2201.10087v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.10087».TerminatedRound`: a terminated round of mining competition recording
  the underlying `BranchTree`, the winning `MiningPool`, and (when a dishonest pool `i` wins) the
  number `φ_i` (`peggedDishonest`) of dishonest blocks pegged onto the blockchain.
- `Papers.«arxiv-2201.10087».TerminatedRound.observableBlocks`,
  `Papers.«arxiv-2201.10087».TerminatedRound.regularBlocks`,
  `Papers.«arxiv-2201.10087».TerminatedRound.orphanBlocks`,
  `Papers.«arxiv-2201.10087».TerminatedRound.uncleBlocks`,
  `Papers.«arxiv-2201.10087».TerminatedRound.staleBlocks`,
  `Papers.«arxiv-2201.10087».TerminatedRound.reservedBlocks`: the five-way block classification of
  Section 4 and Figure 11.
- `Papers.«arxiv-2201.10087».uncleDistanceReward`,
  `Papers.«arxiv-2201.10087».nephewReferenceReward`: Table 1 uncle reward `(8 - l) / 8`
  (`1 ≤ l ≤ 6`) and nephew reference reward `N_U / 32`.
- `Papers.«arxiv-2201.10087».TerminatedRound.chainQuality`,
  `Papers.«arxiv-2201.10087».TerminatedRound.mainChainRatio`,
  `Papers.«arxiv-2201.10087».TerminatedRound.orphanBlockRatio`,
  `Papers.«arxiv-2201.10087».TerminatedRound.uncleBlockRatio`,
  `Papers.«arxiv-2201.10087».TerminatedRound.staleBlockRatio`: Definitions 1 and 2, closed-form
  formulas `(O-1)`, `(O-2)`, `(U-1)`, `(U-2)`, and identities `r_M + r_O = 1` and
  `r_O = r_U + r_S`.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-2:model}` `(7-a)`–`(7-b)` (lines 451–474),
  `\label{Sec-4:uncle}` (lines 672–796, Figure 11, Table 1), and `\label{Sec-6:ratios}`
  Definitions 1–2 and Equations `(O-1)`, `(O-2)`, `(U-1)`, `(U-2)` (lines 901–1048).

## Formalization notes

When dishonest pool `i` sets up the main chain (`LiC-Tree-2022-0130.tex`, lines 439–442, 468–470,
944–956, 993–1002), `φ_i` counts the pegged dishonest blocks `D_{k_i, 1}^{(i)}, ...,
D_{k_i, φ_i}^{(i)}`, so the pegged main chain has length `k_i + φ_i` bounded by
`ω_2 + 2 ≤ k_i + φ_i ≤ ω_1` (`φ_i ≤ l_i`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_10087

/-! ### Terminated rounds and regular block rewards (`Section 2 (7)`) -/

/-- Outcome of a terminated round of PoW Ethereum mining competition:
either `.honest` wins by an exact two-block lead (`peggedDishonest = 0`), or `.dishonest i`
wins by leading all other sub-chains by at least `2` blocks and pegs `peggedDishonest = φ_i`
of its `l_i` dishonest blocks so the pegged main chain of length `k_i + φ_i` remains at least
`2` blocks ahead of `ω_2`. -/
@[ext]
structure TerminatedRound (m : ℕ) : Type where
  /-- Round tree `L = {L_0, L_1, ..., L_m}` at termination. -/
  tree : BranchTree m
  /-- Mining pool that sets up the main chain in this round. -/
  winner : MiningPool m
  /-- Number `φ_i` of dishonest blocks pegged onto the blockchain when `winner = .dishonest i`
  (`0` when `winner = .honest`). -/
  peggedDishonest : ℕ
  /-- The winning pool satisfies the two-block leading termination criterion. -/
  winner_terminates :
    match winner with
    | .honest => HonestTerminates tree
    | .dishonest i => DishonestCanTerminate tree i
  /-- No dishonest blocks are pegged when `.honest` sets up the main chain. -/
  pegged_honest : winner = .honest → peggedDishonest = 0
  /-- When `.dishonest i` wins, the pegged main chain `k_i + φ_i` leads `ω_2` by at least `2`
  blocks and uses at most `l_i` dishonest blocks (`ω_2 + 2 ≤ k_i + φ_i ≤ ω_1`). -/
  pegged_dishonest_bounds :
    ∀ i : Fin m, winner = .dishonest i →
      tree.secondLongestLen + 2 ≤ tree.forkPos i + peggedDishonest ∧
        peggedDishonest ≤ tree.dishonestLen i
  deriving DecidableEq

/-- Construct a `TerminatedRound` won by the honest mining pool. -/
def TerminatedRound.ofHonest {m : ℕ} (T : BranchTree m) (h : HonestTerminates T) :
    TerminatedRound m where
  tree := T
  winner := .honest
  peggedDishonest := 0
  winner_terminates := h
  pegged_honest _ := rfl
  pegged_dishonest_bounds _ hd := by cases hd

/-- Construct a `TerminatedRound` won by dishonest pool `i` with `φ` pegged dishonest blocks. -/
def TerminatedRound.ofDishonest {m : ℕ} (T : BranchTree m) (i : Fin m) (φ : ℕ)
    (h : DishonestCanTerminate T i)
    (hlead : T.secondLongestLen + 2 ≤ T.forkPos i + φ)
    (hle : φ ≤ T.dishonestLen i) : TerminatedRound m where
  tree := T
  winner := .dishonest i
  peggedDishonest := φ
  winner_terminates := h
  pegged_honest hh := by cases hh
  pegged_dishonest_bounds _ hd := by injection hd with hji; subst hji; exact ⟨hlead, hle⟩

/-- Canonical two-block-honest round (`v = 2`, no dishonest blocks), witnessing inhabitation of
`TerminatedRound m`. -/
def TerminatedRound.defaultHonest (m : ℕ) : TerminatedRound m :=
  TerminatedRound.ofHonest
    { honestLen := 2
      forkPos := 0
      dishonestLen := 0
      forkPos_le := fun _ ↦ Nat.zero_le 2
      forkPos_eq_zero_of_dishonestLen_eq_zero := fun _ _ ↦ rfl }
    (by
      rw [honestTerminates_iff, BranchTree.maxDishonestSubchainLen_def]
      simp)

instance instInhabitedTerminatedRound (m : ℕ) : Inhabited (TerminatedRound m) :=
  ⟨TerminatedRound.defaultHonest m⟩

@[simp]
theorem TerminatedRound.ofHonest_tree {m : ℕ} (T : BranchTree m) (h : HonestTerminates T) :
    (TerminatedRound.ofHonest T h).tree = T := by rfl

@[simp]
theorem TerminatedRound.ofHonest_winner {m : ℕ} (T : BranchTree m) (h : HonestTerminates T) :
    (TerminatedRound.ofHonest T h).winner = .honest := by rfl

@[simp]
theorem TerminatedRound.ofHonest_peggedDishonest {m : ℕ} (T : BranchTree m)
    (h : HonestTerminates T) : (TerminatedRound.ofHonest T h).peggedDishonest = 0 := by rfl

@[simp]
theorem TerminatedRound.ofDishonest_tree {m : ℕ} (T : BranchTree m) (i : Fin m) (φ : ℕ)
    (h : DishonestCanTerminate T i) (hlead : T.secondLongestLen + 2 ≤ T.forkPos i + φ)
    (hle : φ ≤ T.dishonestLen i) :
    (TerminatedRound.ofDishonest T i φ h hlead hle).tree = T := by rfl

@[simp]
theorem TerminatedRound.ofDishonest_winner {m : ℕ} (T : BranchTree m) (i : Fin m) (φ : ℕ)
    (h : DishonestCanTerminate T i) (hlead : T.secondLongestLen + 2 ≤ T.forkPos i + φ)
    (hle : φ ≤ T.dishonestLen i) :
    (TerminatedRound.ofDishonest T i φ h hlead hle).winner = .dishonest i := by rfl

@[simp]
theorem TerminatedRound.ofDishonest_peggedDishonest {m : ℕ} (T : BranchTree m) (i : Fin m)
    (φ : ℕ) (h : DishonestCanTerminate T i) (hlead : T.secondLongestLen + 2 ≤ T.forkPos i + φ)
    (hle : φ ≤ T.dishonestLen i) :
    (TerminatedRound.ofDishonest T i φ h hlead hle).peggedDishonest = φ := by rfl

@[simp]
theorem TerminatedRound.defaultHonest_winner (m : ℕ) :
    (TerminatedRound.defaultHonest m).winner = .honest := by rfl

instance instCountableTerminatedRound (m : ℕ) : Countable (TerminatedRound m) := by
  have hinj : Function.Injective
      (fun R : TerminatedRound m ↦ (R.tree, R.winner, R.peggedDishonest)) := by
    intro R₁ R₂ h
    simp only [Prod.mk.injEq] at h
    exact TerminatedRound.ext h.1 h.2.1 h.2.2
  exact hinj.countable

instance instMeasurableSpaceTerminatedRound (m : ℕ) : MeasurableSpace (TerminatedRound m) := ⊤

instance instDiscreteMeasurableSpaceTerminatedRound (m : ℕ) :
    DiscreteMeasurableSpace (TerminatedRound m) := ⟨fun _ ↦ trivial⟩

theorem TerminatedRound.two_le_peggedDishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) : 2 ≤ R.peggedDishonest := by
  have hterm : DishonestCanTerminate R.tree i := by
    have := R.winner_terminates; rwa [hw] at this
  have h2 := R.tree.secondLongestLen_eq_sup_erase hterm.subchainLen_eq
  have hmem : (MiningPool.honest : MiningPool m) ∈ Finset.univ.erase (.dishonest i) := by simp
  have hhon_le : R.tree.honestLen ≤ R.tree.secondLongestLen := by
    rw [h2, ← R.tree.subchainLen_honest]
    exact Finset.le_sup hmem
  have hfk := R.tree.forkPos_le i
  have hbd := (R.pegged_dishonest_bounds i hw).1
  omega

/-- Number `M` of blocks pegged onto the main chain in `R`: `v` when `.honest` wins and
`k_i + φ_i` when `.dishonest i` wins. -/
def TerminatedRound.mainChainLen {m : ℕ} (R : TerminatedRound m) : ℕ :=
  match R.winner with
  | .honest => R.tree.honestLen
  | .dishonest i => R.tree.forkPos i + R.peggedDishonest

@[simp]
theorem TerminatedRound.mainChainLen_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.mainChainLen = R.tree.honestLen := by
  simp [TerminatedRound.mainChainLen, hw]

@[simp]
theorem TerminatedRound.mainChainLen_of_dishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) :
    R.mainChainLen = R.tree.forkPos i + R.peggedDishonest := by
  simp [TerminatedRound.mainChainLen, hw]

theorem TerminatedRound.two_le_mainChainLen {m : ℕ} (R : TerminatedRound m) :
    2 ≤ R.mainChainLen := by
  cases hw : R.winner with
  | honest =>
    have hterm : HonestTerminates R.tree := by have := R.winner_terminates; rwa [hw] at this
    rw [R.mainChainLen_of_honest hw]
    exact honestLen_ge_two_of_honestTerminates hterm
  | dishonest i =>
    have h2 := R.two_le_peggedDishonest hw
    rw [R.mainChainLen_of_dishonest hw]
    omega

theorem TerminatedRound.mainChainLen_pos {m : ℕ} (R : TerminatedRound m) :
    0 < R.mainChainLen := by
  have := R.two_le_mainChainLen; omega

/-- Number of honest blocks on the pegged main chain: `v` when `.honest` wins and `k_i` when
`.dishonest i` wins. -/
def TerminatedRound.honestMainChainLen {m : ℕ} (R : TerminatedRound m) : ℕ :=
  match R.winner with
  | .honest => R.tree.honestLen
  | .dishonest i => R.tree.forkPos i

@[simp]
theorem TerminatedRound.honestMainChainLen_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.honestMainChainLen = R.tree.honestLen := by
  simp [TerminatedRound.honestMainChainLen, hw]

@[simp]
theorem TerminatedRound.honestMainChainLen_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.honestMainChainLen = R.tree.forkPos i := by
  simp [TerminatedRound.honestMainChainLen, hw]

/-- Regular block reward (in block units) earned by pool `p` from main-chain blocks in `R`. -/
def TerminatedRound.regularBlockReward {m : ℕ} (R : TerminatedRound m) (p : MiningPool m) : ℕ :=
  match R.winner, p with
  | .honest, .honest => R.tree.honestLen
  | .honest, .dishonest _ => 0
  | .dishonest i, .honest => R.tree.forkPos i
  | .dishonest i, .dishonest j => if j = i then R.peggedDishonest else 0

@[simp]
theorem TerminatedRound.regularBlockReward_honest_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.regularBlockReward .honest = R.tree.honestLen := by
  simp [TerminatedRound.regularBlockReward, hw]

@[simp]
theorem TerminatedRound.regularBlockReward_dishonest_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) (j : Fin m) : R.regularBlockReward (.dishonest j) = 0 := by
  simp [TerminatedRound.regularBlockReward, hw]

@[simp]
theorem TerminatedRound.regularBlockReward_honest_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.regularBlockReward .honest = R.tree.forkPos i := by
  simp [TerminatedRound.regularBlockReward, hw]

@[simp]
theorem TerminatedRound.regularBlockReward_dishonest_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) (j : Fin m) :
    R.regularBlockReward (.dishonest j) = if j = i then R.peggedDishonest else 0 := by
  simp [TerminatedRound.regularBlockReward, hw]

theorem TerminatedRound.sum_regularBlockReward {m : ℕ} (R : TerminatedRound m) :
    (∑ p : MiningPool m, R.regularBlockReward p) = R.mainChainLen := by
  rw [sum_miningPool]
  cases hw : R.winner with
  | honest => simp [TerminatedRound.regularBlockReward, TerminatedRound.mainChainLen, hw]
  | dishonest i =>
    simp [TerminatedRound.regularBlockReward, TerminatedRound.mainChainLen, hw,
      Finset.sum_ite_eq']

/-! ### Five-way block classification (`Section 4`, Figure 11) -/

private def honestPrefixSet {m : ℕ} (n : ℕ) : Finset (TreeBlock m) :=
  (Finset.range n).image fun j ↦ TreeBlock.honest (j + 1)

private def dishonestPrefixSet {m : ℕ} (i : Fin m) (k n : ℕ) : Finset (TreeBlock m) :=
  (Finset.range n).image fun j ↦ TreeBlock.dishonest i k (j + 1)

private lemma card_honestPrefixSet (m n : ℕ) :
    (honestPrefixSet n : Finset (TreeBlock m)).card = n := by
  unfold honestPrefixSet
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h; omega), Finset.card_range]

private lemma card_dishonestPrefixSet {m : ℕ} (i : Fin m) (k n : ℕ) :
    (dishonestPrefixSet i k n).card = n := by
  unfold dishonestPrefixSet
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h; omega), Finset.card_range]

/-- Finite set of blocks observable on the P2P network in round `R`: all `treeBlocks` when
`.honest` wins, and all `treeBlocks` excluding the `l_i - φ_i` withheld blocks of pool `i` when
`.dishonest i` wins. -/
def TerminatedRound.observableBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  match R.winner with
  | .honest => R.tree.treeBlocks
  | .dishonest i =>
    R.tree.honestBlockSet ∪ dishonestPrefixSet i (R.tree.forkPos i) R.peggedDishonest ∪
      (Finset.univ.erase i).biUnion R.tree.dishonestBlockSet

/-- Regular blocks pegged onto the main chain in round `R`: `{H_1, ..., H_v}` when `.honest` wins,
and `{H_1, ..., H_{k_i}, D_{k_i, 1}^{(i)}, ..., D_{k_i, φ_i}^{(i)}}` when `.dishonest i` wins. -/
def TerminatedRound.regularBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  match R.winner with
  | .honest => R.tree.honestBlockSet
  | .dishonest i =>
    honestPrefixSet (R.tree.forkPos i) ∪ dishonestPrefixSet i (R.tree.forkPos i) R.peggedDishonest

/-- Orphan blocks on the observable tree of round `R`. -/
def TerminatedRound.orphanBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  R.observableBlocks \ R.regularBlocks

/-- Blocks reserved (withheld) by the winning dishonest pool for the next round (`∅` when `.honest`
wins or `φ_i = l_i`). -/
def TerminatedRound.reservedBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  R.tree.treeBlocks \ R.observableBlocks

/-- When a winning dishonest pool `i` reserves `l_i - φ_i > 0` blocks, the first reserved block
`D_{k_i, φ_i + 1}^{(i)}` serves as the nephew block opening the next round. -/
def TerminatedRound.reservedNephewBlock {m : ℕ} (R : TerminatedRound m) : Option (TreeBlock m) :=
  match R.winner with
  | .honest => none
  | .dishonest i =>
    if R.peggedDishonest < R.tree.dishonestLen i then
      some (.dishonest i (R.tree.forkPos i) (R.peggedDishonest + 1))
    else
      none

private lemma honestPrefixSet_subset_honestBlockSet {m : ℕ} (T : BranchTree m) {n : ℕ}
    (hn : n ≤ T.honestLen) : (honestPrefixSet n : Finset (TreeBlock m)) ⊆ T.honestBlockSet := by
  intro b hb
  simp only [honestPrefixSet, Finset.mem_image, Finset.mem_range] at hb
  rcases hb with ⟨j, hj, rfl⟩
  rw [BranchTree.mem_honestBlockSet_iff]
  exact ⟨j + 1, by omega, by omega, rfl⟩

private lemma dishonestPrefixSet_subset_dishonestBlockSet {m : ℕ} (T : BranchTree m) (i : Fin m)
    {n : ℕ} (hn : n ≤ T.dishonestLen i) :
    dishonestPrefixSet i (T.forkPos i) n ⊆ T.dishonestBlockSet i := by
  intro b hb
  simp only [dishonestPrefixSet, Finset.mem_image, Finset.mem_range] at hb
  rcases hb with ⟨j, hj, rfl⟩
  rw [BranchTree.mem_dishonestBlockSet_iff]
  exact ⟨j + 1, by omega, by omega, rfl⟩

theorem TerminatedRound.observableBlocks_subset_treeBlocks {m : ℕ} (R : TerminatedRound m) :
    R.observableBlocks ⊆ R.tree.treeBlocks := by
  unfold TerminatedRound.observableBlocks
  cases hw : R.winner with
  | honest => exact Finset.Subset.rfl
  | dishonest i =>
    have hbd := (R.pegged_dishonest_bounds i hw).2
    intro b hb
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true] at hb
    rcases hb with (hh | hp) | ⟨j, _, hj⟩
    · exact R.tree.honestBlockSet_subset_treeBlocks hh
    · exact R.tree.dishonestBlockSet_subset_treeBlocks i
        (dishonestPrefixSet_subset_dishonestBlockSet R.tree i hbd hp)
    · exact R.tree.dishonestBlockSet_subset_treeBlocks j hj

theorem TerminatedRound.regularBlocks_subset_observableBlocks {m : ℕ} (R : TerminatedRound m) :
    R.regularBlocks ⊆ R.observableBlocks := by
  unfold TerminatedRound.regularBlocks TerminatedRound.observableBlocks
  cases hw : R.winner with
  | honest => exact R.tree.honestBlockSet_subset_treeBlocks
  | dishonest i =>
    intro b hb
    simp only [Finset.mem_union] at hb ⊢
    rcases hb with hh | hp
    · exact Or.inl (Or.inl (honestPrefixSet_subset_honestBlockSet R.tree (R.tree.forkPos_le i) hh))
    · exact Or.inl (Or.inr hp)

@[simp]
theorem TerminatedRound.disjoint_regular_orphan {m : ℕ} (R : TerminatedRound m) :
    Disjoint R.regularBlocks R.orphanBlocks :=
  disjoint_sdiff_self_right

@[simp]
theorem TerminatedRound.regularBlocks_union_orphanBlocks {m : ℕ} (R : TerminatedRound m) :
    R.regularBlocks ∪ R.orphanBlocks = R.observableBlocks :=
  Finset.union_sdiff_of_subset R.regularBlocks_subset_observableBlocks

@[simp]
theorem TerminatedRound.card_regularBlocks {m : ℕ} (R : TerminatedRound m) :
    R.regularBlocks.card = R.mainChainLen := by
  unfold TerminatedRound.regularBlocks TerminatedRound.mainChainLen
  cases hw : R.winner with
  | honest => simp
  | dishonest i =>
    have hdisj : Disjoint (honestPrefixSet (R.tree.forkPos i) : Finset (TreeBlock m))
        (dishonestPrefixSet i (R.tree.forkPos i) R.peggedDishonest) := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [honestPrefixSet, dishonestPrefixSet, Finset.mem_image, Finset.mem_range] at hb₁ hb₂
      rcases hb₁ with ⟨_, _, rfl⟩
      rcases hb₂ with ⟨_, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisj, card_honestPrefixSet, card_dishonestPrefixSet]

@[simp]
theorem TerminatedRound.card_observableBlocks_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) :
    R.observableBlocks.card = R.tree.honestLen + ∑ i : Fin m, R.tree.dishonestLen i := by
  simp [TerminatedRound.observableBlocks, hw]

@[simp]
theorem TerminatedRound.card_observableBlocks_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.observableBlocks.card =
      R.tree.honestLen + R.peggedDishonest +
        ∑ j ∈ Finset.univ.erase i, R.tree.dishonestLen j := by
  unfold TerminatedRound.observableBlocks
  simp only [hw]
  have hd1 : Disjoint R.tree.honestBlockSet
      (dishonestPrefixSet i (R.tree.forkPos i) R.peggedDishonest) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [BranchTree.mem_honestBlockSet_iff] at hb₁
    simp only [dishonestPrefixSet, Finset.mem_image, Finset.mem_range] at hb₂
    rcases hb₁ with ⟨_, _, _, rfl⟩
    rcases hb₂ with ⟨_, _, h⟩
    cases h
  have hd2 : Disjoint
      (R.tree.honestBlockSet ∪ dishonestPrefixSet i (R.tree.forkPos i) R.peggedDishonest)
      ((Finset.univ.erase i).biUnion R.tree.dishonestBlockSet) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      rw [BranchTree.mem_honestBlockSet_iff] at hb₁
      rw [BranchTree.mem_dishonestBlockSet_iff] at hb₂
      rcases hb₁ with ⟨_, _, _, rfl⟩
      rcases hb₂ with ⟨_, _, _, h⟩
      cases h
    · rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [dishonestPrefixSet, Finset.mem_image, Finset.mem_range] at hb₁
      rw [BranchTree.mem_dishonestBlockSet_iff] at hb₂
      rcases hb₁ with ⟨_, _, rfl⟩
      rcases hb₂ with ⟨_, _, _, h⟩
      injection h with hpool
      exact hji hpool.symm
  have hpw : (↑(Finset.univ.erase i) : Set (Fin m)).PairwiseDisjoint R.tree.dishonestBlockSet := by
    intro j₁ _ j₂ _ hne
    change Disjoint (R.tree.dishonestBlockSet j₁) (R.tree.dishonestBlockSet j₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [BranchTree.mem_dishonestBlockSet_iff] at hb₁ hb₂
    rcases hb₁ with ⟨_, _, _, rfl⟩
    rcases hb₂ with ⟨_, _, _, h⟩
    injection h with hpool
    exact hne hpool
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_biUnion hpw, BranchTree.card_honestBlockSet, card_dishonestPrefixSet]
  simp

theorem TerminatedRound.two_le_card_observableBlocks {m : ℕ} (R : TerminatedRound m) :
    2 ≤ R.observableBlocks.card :=
  R.two_le_mainChainLen.trans
    (R.card_regularBlocks ▸ Finset.card_le_card R.regularBlocks_subset_observableBlocks)

theorem TerminatedRound.card_observableBlocks_pos {m : ℕ} (R : TerminatedRound m) :
    0 < R.observableBlocks.card := by
  have := R.two_le_card_observableBlocks; omega

@[simp]
theorem TerminatedRound.card_orphanBlocks_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) :
    R.orphanBlocks.card = ∑ i : Fin m, R.tree.dishonestLen i := by
  have hunion := congrArg Finset.card R.regularBlocks_union_orphanBlocks
  rw [Finset.card_union_of_disjoint R.disjoint_regular_orphan, R.card_regularBlocks,
    R.mainChainLen_of_honest hw, R.card_observableBlocks_of_honest hw] at hunion
  omega

@[simp]
theorem TerminatedRound.card_orphanBlocks_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.orphanBlocks.card =
      (R.tree.honestLen - R.tree.forkPos i) +
        ∑ j ∈ Finset.univ.erase i, R.tree.dishonestLen j := by
  have hunion := congrArg Finset.card R.regularBlocks_union_orphanBlocks
  have hfk := R.tree.forkPos_le i
  rw [Finset.card_union_of_disjoint R.disjoint_regular_orphan, R.card_regularBlocks,
    R.mainChainLen_of_dishonest hw, R.card_observableBlocks_of_dishonest hw] at hunion
  omega

/-! ### Uncle blocks, stale blocks, Table 1 rewards, and nephew reference rewards (`Section 4`) -/

/-- Height (generation index within `R`) of the nephew block that closes round `R`:
`mainChainLen + 1`. -/
def TerminatedRound.nephewHeight {m : ℕ} (R : TerminatedRound m) : ℕ :=
  R.mainChainLen + 1

/-- Uncle block reward `(8 - d) / 8` for distance `1 ≤ d ≤ 6` (`0` outside `1..6`). -/
noncomputable def uncleDistanceReward (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ 6 then (8 - (d : ℝ)) / 8 else 0

@[simp]
theorem uncleDistanceReward_of_mem {d : ℕ} (h1 : 1 ≤ d) (h6 : d ≤ 6) :
    uncleDistanceReward d = (8 - (d : ℝ)) / 8 := by
  simp [uncleDistanceReward, h1, h6]

theorem uncleDistanceReward_nonneg (d : ℕ) : 0 ≤ uncleDistanceReward d := by
  unfold uncleDistanceReward
  split_ifs with h
  · have hd : (d : ℝ) ≤ 6 := by exact_mod_cast h.2
    linarith
  · exact le_rfl

theorem uncleDistanceReward_le_seven_eighths (d : ℕ) : uncleDistanceReward d ≤ 7 / 8 := by
  unfold uncleDistanceReward
  split_ifs with h
  · have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h.1
    linarith
  · norm_num

/-- Nephew reference reward `N_U / 32` for referencing `uncleCount` uncle blocks. -/
noncomputable def nephewReferenceReward (uncleCount : ℕ) : ℝ :=
  (uncleCount : ℝ) / 32

@[simp]
theorem nephewReferenceReward_apply (n : ℕ) : nephewReferenceReward n = (n : ℝ) / 32 := by rfl

theorem nephewReferenceReward_nonneg (n : ℕ) : 0 ≤ nephewReferenceReward n := by
  unfold nephewReferenceReward; positivity

/-- Unique uncle block (if any) contributed by pool `p` in round `R`:
- When `.honest` wins: pool `.dishonest j` has uncle block `D_{k_j, 1}^{(j)}` iff `l_j ≥ 1` and its
  distance `v - k_j` to the nephew block does not exceed `6`.
- When `.dishonest i` wins: `.honest` has uncle block `H_{k_i + 1}` iff `k_i + 1 ≤ v` and
  `φ_i ≤ 6`; `.dishonest j` (`j ≠ i`) has uncle block `D_{k_j, 1}^{(j)}` iff `l_j ≥ 1`, `H_{k_j}`
  lies on the main chain (`k_j ≤ k_i`), and `(k_i - k_j) + φ_i ≤ 6`. -/
def TerminatedRound.poolUncleBlock {m : ℕ} (R : TerminatedRound m) (p : MiningPool m) :
    Option (TreeBlock m) :=
  match R.winner, p with
  | .honest, .honest => none
  | .honest, .dishonest j =>
    if 1 ≤ R.tree.dishonestLen j ∧ R.tree.honestLen - R.tree.forkPos j ≤ 6 then
      some (.dishonest j (R.tree.forkPos j) 1)
    else
      none
  | .dishonest i, .honest =>
    if R.tree.forkPos i + 1 ≤ R.tree.honestLen ∧ R.peggedDishonest ≤ 6 then
      some (.honest (R.tree.forkPos i + 1))
    else
      none
  | .dishonest i, .dishonest j =>
    if j ≠ i ∧ 1 ≤ R.tree.dishonestLen j ∧ R.tree.forkPos j ≤ R.tree.forkPos i ∧
        (R.tree.forkPos i - R.tree.forkPos j) + R.peggedDishonest ≤ 6 then
      some (.dishonest j (R.tree.forkPos j) 1)
    else
      none

/-- When dishonest pool `i` sets up the main chain, any dishonest pool `j ≠ i` that forks at
`k_j ≥ k_i + 1` (off the orphaned suffix of `L_0`) cannot have an uncle block. -/
theorem TerminatedRound.poolUncleBlock_eq_none_of_forkPos_gt {m : ℕ} (R : TerminatedRound m)
    {i j : Fin m} (hw : R.winner = .dishonest i) (hk : R.tree.forkPos i + 1 ≤ R.tree.forkPos j) :
    R.poolUncleBlock (.dishonest j) = none := by
  unfold TerminatedRound.poolUncleBlock
  simp only [hw]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- Uncle block reward earned by pool `p` in round `R`. -/
noncomputable def TerminatedRound.poolUncleReward {m : ℕ} (R : TerminatedRound m)
    (p : MiningPool m) : ℝ :=
  match R.poolUncleBlock p with
  | none => 0
  | some b => uncleDistanceReward (R.nephewHeight - b.height)

@[simp]
theorem TerminatedRound.nephewHeight_def {m : ℕ} (R : TerminatedRound m) :
    R.nephewHeight = R.mainChainLen + 1 := by rfl

theorem uncleDistanceReward_apply (d : ℕ) :
    uncleDistanceReward d = if 1 ≤ d ∧ d ≤ 6 then (8 - (d : ℝ)) / 8 else 0 := by rfl

@[simp]
theorem TerminatedRound.reservedNephewBlock_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.reservedNephewBlock = none := by
  simp [TerminatedRound.reservedNephewBlock, hw]

@[simp]
theorem TerminatedRound.reservedNephewBlock_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.reservedNephewBlock =
      if R.peggedDishonest < R.tree.dishonestLen i then
        some (.dishonest i (R.tree.forkPos i) (R.peggedDishonest + 1))
      else
        none := by
  simp [TerminatedRound.reservedNephewBlock, hw]

@[simp]
theorem TerminatedRound.poolUncleBlock_honest_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.poolUncleBlock .honest = none := by
  simp [TerminatedRound.poolUncleBlock, hw]

@[simp]
theorem TerminatedRound.poolUncleBlock_dishonest_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) (j : Fin m) :
    R.poolUncleBlock (.dishonest j) =
      if 1 ≤ R.tree.dishonestLen j ∧ R.tree.honestLen - R.tree.forkPos j ≤ 6 then
        some (.dishonest j (R.tree.forkPos j) 1)
      else
        none := by
  simp [TerminatedRound.poolUncleBlock, hw]

@[simp]
theorem TerminatedRound.poolUncleBlock_honest_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) :
    R.poolUncleBlock .honest =
      if R.tree.forkPos i + 1 ≤ R.tree.honestLen ∧ R.peggedDishonest ≤ 6 then
        some (.honest (R.tree.forkPos i + 1))
      else
        none := by
  simp [TerminatedRound.poolUncleBlock, hw]

@[simp]
theorem TerminatedRound.poolUncleBlock_dishonest_of_dishonest {m : ℕ} (R : TerminatedRound m)
    {i : Fin m} (hw : R.winner = .dishonest i) (j : Fin m) :
    R.poolUncleBlock (.dishonest j) =
      if j ≠ i ∧ 1 ≤ R.tree.dishonestLen j ∧ R.tree.forkPos j ≤ R.tree.forkPos i ∧
          (R.tree.forkPos i - R.tree.forkPos j) + R.peggedDishonest ≤ 6 then
        some (.dishonest j (R.tree.forkPos j) 1)
      else
        none := by
  simp [TerminatedRound.poolUncleBlock, hw]

theorem TerminatedRound.poolUncleReward_apply {m : ℕ} (R : TerminatedRound m)
    (p : MiningPool m) :
    R.poolUncleReward p =
      match R.poolUncleBlock p with
      | none => 0
      | some b => uncleDistanceReward (R.nephewHeight - b.height) := by rfl

theorem TerminatedRound.poolUncleReward_nonneg {m : ℕ} (R : TerminatedRound m)
    (p : MiningPool m) : 0 ≤ R.poolUncleReward p := by
  unfold TerminatedRound.poolUncleReward
  cases R.poolUncleBlock p with
  | none => exact le_rfl
  | some b => exact uncleDistanceReward_nonneg _

theorem TerminatedRound.poolUncleReward_le_seven_eighths {m : ℕ} (R : TerminatedRound m)
    (p : MiningPool m) : R.poolUncleReward p ≤ 7 / 8 := by
  unfold TerminatedRound.poolUncleReward
  cases R.poolUncleBlock p with
  | none => norm_num
  | some b => exact uncleDistanceReward_le_seven_eighths _

theorem TerminatedRound.poolUncleReward_winner_eq_zero {m : ℕ} (R : TerminatedRound m) :
    R.poolUncleReward R.winner = 0 := by
  unfold TerminatedRound.poolUncleReward TerminatedRound.poolUncleBlock
  cases hw : R.winner <;> simp

private lemma poolUncleBlock_mem_orphanBlocks {m : ℕ} (R : TerminatedRound m) (p : MiningPool m)
    {b : TreeBlock m} (hb : R.poolUncleBlock p = some b) : b ∈ R.orphanBlocks := by
  unfold TerminatedRound.poolUncleBlock at hb
  unfold TerminatedRound.orphanBlocks TerminatedRound.observableBlocks TerminatedRound.regularBlocks
  cases hw : R.winner with
  | honest =>
    rw [hw] at hb
    cases p with
    | honest => simp at hb
    | dishonest j =>
      simp only at hb
      split_ifs at hb with h
      simp only [Option.some.injEq] at hb
      subst hb
      rw [Finset.mem_sdiff, BranchTree.mem_honestBlockSet_iff]
      refine ⟨R.tree.dishonestBlockSet_subset_treeBlocks j ?_, ?_⟩
      · rw [BranchTree.mem_dishonestBlockSet_iff]
        exact ⟨1, le_rfl, h.1, rfl⟩
      · rintro ⟨_, _, _, h⟩; cases h
  | dishonest i =>
    rw [hw] at hb
    cases p with
    | honest =>
      simp only at hb
      split_ifs at hb with h
      simp only [Option.some.injEq] at hb
      subst hb
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_union]
        refine Or.inl (Or.inl ?_)
        rw [BranchTree.mem_honestBlockSet_iff]
        exact ⟨R.tree.forkPos i + 1, by omega, h.1, rfl⟩
      · simp only [Finset.mem_union, honestPrefixSet, dishonestPrefixSet, Finset.mem_image,
          Finset.mem_range]
        rintro (⟨idx, hlt, heq⟩ | ⟨idx, _, heq⟩)
        · injection heq; omega
        · cases heq
    | dishonest j =>
      simp only at hb
      split_ifs at hb with h
      simp only [Option.some.injEq] at hb
      subst hb
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
          and_true]
        refine Or.inr ⟨j, h.1, ?_⟩
        rw [BranchTree.mem_dishonestBlockSet_iff]
        exact ⟨1, le_rfl, h.2.1, rfl⟩
      · simp only [Finset.mem_union, honestPrefixSet, dishonestPrefixSet, Finset.mem_image,
          Finset.mem_range]
        rintro (⟨_, _, heq⟩ | ⟨_, _, heq⟩)
        · cases heq
        · injection heq with hpool
          exact h.1 hpool.symm

private lemma poolUncleBlock_injective {m : ℕ} (R : TerminatedRound m) {p₁ p₂ : MiningPool m}
    {b : TreeBlock m} (h₁ : R.poolUncleBlock p₁ = some b) (h₂ : R.poolUncleBlock p₂ = some b) :
    p₁ = p₂ := by
  unfold TerminatedRound.poolUncleBlock at h₁ h₂
  cases hw : R.winner with
  | honest =>
    rw [hw] at h₁ h₂
    cases p₁ <;> cases p₂ <;> simp only at h₁ h₂
    · simp at h₁
    · simp at h₁
    · simp at h₂
    · split_ifs at h₁ h₂
      simp only [Option.some.injEq] at h₁ h₂
      rw [← h₂] at h₁
      injection h₁ with hpool
      rw [hpool]
  | dishonest i =>
    rw [hw] at h₁ h₂
    cases p₁ with
    | honest =>
      cases p₂ with
      | honest => rfl
      | dishonest j =>
        simp only at h₁ h₂
        split_ifs at h₁ h₂
        simp only [Option.some.injEq] at h₁ h₂
        rw [← h₂] at h₁
        cases h₁
    | dishonest j₁ =>
      cases p₂ with
      | honest =>
        simp only at h₁ h₂
        split_ifs at h₁ h₂
        simp only [Option.some.injEq] at h₁ h₂
        rw [← h₂] at h₁
        cases h₁
      | dishonest j₂ =>
        simp only at h₁ h₂
        split_ifs at h₁ h₂
        simp only [Option.some.injEq] at h₁ h₂
        rw [← h₂] at h₁
        injection h₁ with hpool
        rw [hpool]

private def optionToFinset {α : Type*} : Option α → Finset α
  | none => ∅
  | some b => {b}

/-- Finite set of uncle blocks in round `R`. -/
def TerminatedRound.uncleBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  (Finset.univ : Finset (MiningPool m)).biUnion fun p ↦ optionToFinset (R.poolUncleBlock p)

/-- Stale blocks in round `R`: all orphan blocks that do not become uncle blocks. -/
def TerminatedRound.staleBlocks {m : ℕ} (R : TerminatedRound m) : Finset (TreeBlock m) :=
  R.orphanBlocks \ R.uncleBlocks

/-- Number `N_U` of uncle blocks in round `R`. -/
def TerminatedRound.uncleCount {m : ℕ} (R : TerminatedRound m) : ℕ :=
  R.uncleBlocks.card

@[simp]
theorem TerminatedRound.mem_uncleBlocks_iff {m : ℕ} (R : TerminatedRound m) (b : TreeBlock m) :
    b ∈ R.uncleBlocks ↔ ∃ p : MiningPool m, R.poolUncleBlock p = some b := by
  unfold TerminatedRound.uncleBlocks
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : R.poolUncleBlock p with
    | none => simp [optionToFinset, h] at hp
    | some b' =>
      rw [h] at hp
      simp only [optionToFinset, Finset.mem_singleton] at hp
      exact ⟨p, hp ▸ h⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, by simp [optionToFinset, hp]⟩

theorem TerminatedRound.uncleBlocks_subset_orphanBlocks {m : ℕ} (R : TerminatedRound m) :
    R.uncleBlocks ⊆ R.orphanBlocks := by
  intro b hb
  obtain ⟨p, hp⟩ := (R.mem_uncleBlocks_iff b).1 hb
  exact poolUncleBlock_mem_orphanBlocks R p hp

@[simp]
theorem TerminatedRound.disjoint_uncle_stale {m : ℕ} (R : TerminatedRound m) :
    Disjoint R.uncleBlocks R.staleBlocks :=
  disjoint_sdiff_self_right

@[simp]
theorem TerminatedRound.uncleBlocks_union_staleBlocks {m : ℕ} (R : TerminatedRound m) :
    R.uncleBlocks ∪ R.staleBlocks = R.orphanBlocks :=
  Finset.union_sdiff_of_subset R.uncleBlocks_subset_orphanBlocks

theorem TerminatedRound.uncleCount_le_m {m : ℕ} (R : TerminatedRound m) :
    R.uncleCount ≤ m := by
  unfold TerminatedRound.uncleCount TerminatedRound.uncleBlocks
  have hnot_win : optionToFinset (R.poolUncleBlock R.winner) = ∅ := by
    unfold TerminatedRound.poolUncleBlock
    cases R.winner <;> simp [optionToFinset]
  have hsub : ((Finset.univ : Finset (MiningPool m)).biUnion fun p ↦
      optionToFinset (R.poolUncleBlock p)) =
      ((Finset.univ.erase R.winner).biUnion fun p ↦ optionToFinset (R.poolUncleBlock p)) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    constructor
    · rintro ⟨p, hp⟩
      by_cases hpw : p = R.winner
      · subst hpw; rw [hnot_win] at hp; simp at hp
      · exact ⟨p, hpw, hp⟩
    · rintro ⟨p, _, hp⟩
      exact ⟨p, hp⟩
  rw [hsub]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ p ∈ Finset.univ.erase R.winner, (optionToFinset (R.poolUncleBlock p)).card
      ≤ ∑ _p ∈ Finset.univ.erase R.winner, 1 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        cases R.poolUncleBlock p <;> simp [optionToFinset]
    _ = (Finset.univ.erase R.winner).card := by simp
    _ = m := by simp [card_miningPool]

theorem TerminatedRound.card_uncleBlocks_eq_filter_isSome {m : ℕ} (R : TerminatedRound m) :
    R.uncleCount =
      ((Finset.univ : Finset (MiningPool m)).filter fun p ↦ (R.poolUncleBlock p).isSome).card := by
  unfold TerminatedRound.uncleCount TerminatedRound.uncleBlocks
  have hpw :
      (↑(Finset.univ : Finset (MiningPool m)) : Set (MiningPool m)).PairwiseDisjoint
        (fun p ↦ optionToFinset (R.poolUncleBlock p)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    dsimp only at hb₁ hb₂
    cases h₁ : R.poolUncleBlock p₁ with
    | none => simp [optionToFinset, h₁] at hb₁
    | some b₁ =>
      cases h₂ : R.poolUncleBlock p₂ with
      | none => simp [optionToFinset, h₂] at hb₂
      | some b₂ =>
        rw [h₁] at hb₁
        rw [h₂] at hb₂
        simp only [optionToFinset, Finset.mem_singleton] at hb₁ hb₂
        subst hb₁; subst hb₂
        exact hne (poolUncleBlock_injective R h₁ h₂)
  rw [Finset.card_biUnion hpw, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases R.poolUncleBlock p <;> simp [optionToFinset]

/-! ### Key single-round ratios of Ethereum (`Section 6`, Definitions 1 & 2) -/

/-- Chain quality `c_Q`, the fraction of main-chain blocks mined by the honest mining pool. -/
noncomputable def TerminatedRound.chainQuality {m : ℕ} (R : TerminatedRound m) : ℝ :=
  (R.honestMainChainLen : ℝ) / (R.regularBlocks.card : ℝ)

/-- Main chain length ratio `r_M`, the ratio of the number of main-chain blocks to the number of
observable blocks on the tree. -/
noncomputable def TerminatedRound.mainChainRatio {m : ℕ} (R : TerminatedRound m) : ℝ :=
  (R.regularBlocks.card : ℝ) / (R.observableBlocks.card : ℝ)

/-- Orphan block ratio `r_O`, the ratio of the number of orphan blocks to the number of observable
blocks on the tree. -/
noncomputable def TerminatedRound.orphanBlockRatio {m : ℕ} (R : TerminatedRound m) : ℝ :=
  (R.orphanBlocks.card : ℝ) / (R.observableBlocks.card : ℝ)

/-- Uncle block ratio `r_U`, the ratio of the number of uncle blocks to the number of observable
blocks on the tree. -/
noncomputable def TerminatedRound.uncleBlockRatio {m : ℕ} (R : TerminatedRound m) : ℝ :=
  (R.uncleBlocks.card : ℝ) / (R.observableBlocks.card : ℝ)

/-- Stale block ratio `r_S`, the ratio of the number of stale blocks to the number of observable
blocks on the tree. -/
noncomputable def TerminatedRound.staleBlockRatio {m : ℕ} (R : TerminatedRound m) : ℝ :=
  (R.staleBlocks.card : ℝ) / (R.observableBlocks.card : ℝ)

/-- Closed-form chain quality `c_{Q, H} = 1` when the honest mining pool sets up the main chain. -/
theorem TerminatedRound.chainQuality_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) : R.chainQuality = 1 := by
  unfold TerminatedRound.chainQuality
  have hpos : (0 : ℝ) < (R.tree.honestLen : ℝ) := by
    have := R.mainChainLen_pos
    rw [R.mainChainLen_of_honest hw] at this
    exact_mod_cast this
  rw [R.honestMainChainLen_of_honest hw, R.card_regularBlocks, R.mainChainLen_of_honest hw]
  exact div_self hpos.ne'

/-- Closed-form main-chain length ratio `r_{M, H} = v / (v + ∑_i l_i)` when the honest pool wins.
-/
theorem TerminatedRound.mainChainRatio_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) :
    R.mainChainRatio =
      (R.tree.honestLen : ℝ) / (R.tree.honestLen + ∑ i : Fin m, (R.tree.dishonestLen i : ℝ)) := by
  unfold TerminatedRound.mainChainRatio
  rw [R.card_regularBlocks, R.mainChainLen_of_honest hw, R.card_observableBlocks_of_honest hw]
  push_cast
  rfl

/-- Closed-form chain quality `c_{Q, i} = k_i / (k_i + φ_i)` when dishonest pool `i` sets up the
main chain. -/
theorem TerminatedRound.chainQuality_of_dishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) :
    R.chainQuality = (R.tree.forkPos i : ℝ) / (R.tree.forkPos i + R.peggedDishonest) := by
  unfold TerminatedRound.chainQuality
  rw [R.honestMainChainLen_of_dishonest hw, R.card_regularBlocks, R.mainChainLen_of_dishonest hw]
  push_cast
  rfl

/-- Closed-form main-chain length ratio
`r_{M, i} = (φ_i + k_i) / (v + φ_i + ∑_{j ≠ i} l_j)` when dishonest pool `i` sets up the main
chain. -/
theorem TerminatedRound.mainChainRatio_of_dishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) :
    R.mainChainRatio =
      ((R.peggedDishonest : ℝ) + R.tree.forkPos i) /
        (R.tree.honestLen + R.peggedDishonest +
          ∑ j ∈ Finset.univ.erase i, (R.tree.dishonestLen j : ℝ)) := by
  unfold TerminatedRound.mainChainRatio
  rw [R.card_regularBlocks, R.mainChainLen_of_dishonest hw,
    R.card_observableBlocks_of_dishonest hw]
  push_cast
  ring

/-- Closed-form orphan block ratio when the honest mining pool sets up the main chain. -/
theorem TerminatedRound.orphanBlockRatio_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) :
    R.orphanBlockRatio =
      (∑ i : Fin m, (R.tree.dishonestLen i : ℝ)) /
        (R.tree.honestLen + ∑ i : Fin m, (R.tree.dishonestLen i : ℝ)) := by
  unfold TerminatedRound.orphanBlockRatio
  rw [R.card_orphanBlocks_of_honest hw, R.card_observableBlocks_of_honest hw]
  push_cast
  rfl

/-- Closed-form orphan block ratio when dishonest pool `i` sets up the main chain. -/
theorem TerminatedRound.orphanBlockRatio_of_dishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) :
    R.orphanBlockRatio =
      (((R.tree.honestLen : ℝ) - R.tree.forkPos i) +
          ∑ j ∈ Finset.univ.erase i, (R.tree.dishonestLen j : ℝ)) /
        (R.tree.honestLen + R.peggedDishonest +
          ∑ j ∈ Finset.univ.erase i, (R.tree.dishonestLen j : ℝ)) := by
  unfold TerminatedRound.orphanBlockRatio
  have hfk := R.tree.forkPos_le i
  rw [R.card_orphanBlocks_of_dishonest hw, R.card_observableBlocks_of_dishonest hw]
  push_cast [hfk]
  rfl

/-- Closed-form uncle block ratio when the honest mining pool sets up the main chain. -/
theorem TerminatedRound.uncleBlockRatio_of_honest {m : ℕ} (R : TerminatedRound m)
    (hw : R.winner = .honest) :
    R.uncleBlockRatio =
      (R.uncleCount : ℝ) / (R.tree.honestLen + ∑ i : Fin m, (R.tree.dishonestLen i : ℝ)) := by
  unfold TerminatedRound.uncleBlockRatio TerminatedRound.uncleCount
  rw [R.card_observableBlocks_of_honest hw]
  push_cast
  rfl

/-- Closed-form uncle block ratio when dishonest pool `i` sets up the main chain. -/
theorem TerminatedRound.uncleBlockRatio_of_dishonest {m : ℕ} (R : TerminatedRound m) {i : Fin m}
    (hw : R.winner = .dishonest i) :
    R.uncleBlockRatio =
      (R.uncleCount : ℝ) /
        (R.tree.honestLen + R.peggedDishonest +
          ∑ j ∈ Finset.univ.erase i, (R.tree.dishonestLen j : ℝ)) := by
  unfold TerminatedRound.uncleBlockRatio TerminatedRound.uncleCount
  rw [R.card_observableBlocks_of_dishonest hw]
  push_cast
  rfl

/-- Exact partition identity `r_M + r_O = 1` for single-round observable block ratios. -/
@[simp]
theorem TerminatedRound.mainChainRatio_add_orphanBlockRatio {m : ℕ} (R : TerminatedRound m) :
    R.mainChainRatio + R.orphanBlockRatio = 1 := by
  unfold TerminatedRound.mainChainRatio TerminatedRound.orphanBlockRatio
  have hpos : (0 : ℝ) < (R.observableBlocks.card : ℝ) := by
    exact_mod_cast R.card_observableBlocks_pos
  have hunion := congrArg Finset.card R.regularBlocks_union_orphanBlocks
  rw [Finset.card_union_of_disjoint R.disjoint_regular_orphan] at hunion
  rw [← add_div, ← Nat.cast_add, hunion, div_self hpos.ne']

/-- Exact partition identity `r_O = r_U + r_S` splitting orphan blocks into uncle and stale
blocks. -/
theorem TerminatedRound.orphanBlockRatio_eq_uncle_add_stale {m : ℕ} (R : TerminatedRound m) :
    R.orphanBlockRatio = R.uncleBlockRatio + R.staleBlockRatio := by
  unfold TerminatedRound.orphanBlockRatio TerminatedRound.uncleBlockRatio
    TerminatedRound.staleBlockRatio
  have hunion := congrArg Finset.card R.uncleBlocks_union_staleBlocks
  rw [Finset.card_union_of_disjoint R.disjoint_uncle_stale] at hunion
  rw [← add_div, ← Nat.cast_add, hunion]

theorem TerminatedRound.chainQuality_nonneg {m : ℕ} (R : TerminatedRound m) :
    0 ≤ R.chainQuality := by
  unfold TerminatedRound.chainQuality; positivity

theorem TerminatedRound.chainQuality_le_one {m : ℕ} (R : TerminatedRound m) :
    R.chainQuality ≤ 1 := by
  unfold TerminatedRound.chainQuality
  rw [R.card_regularBlocks]
  refine div_le_one_of_le₀ ?_ (by positivity)
  cases hw : R.winner with
  | honest => simp [hw]
  | dishonest i =>
    rw [R.honestMainChainLen_of_dishonest hw, R.mainChainLen_of_dishonest hw]
    exact_mod_cast Nat.le_add_right _ _

theorem TerminatedRound.mainChainRatio_nonneg {m : ℕ} (R : TerminatedRound m) :
    0 ≤ R.mainChainRatio := by
  unfold TerminatedRound.mainChainRatio; positivity

theorem TerminatedRound.mainChainRatio_le_one {m : ℕ} (R : TerminatedRound m) :
    R.mainChainRatio ≤ 1 := by
  have h := R.mainChainRatio_add_orphanBlockRatio
  have ho : 0 ≤ R.orphanBlockRatio := by unfold TerminatedRound.orphanBlockRatio; positivity
  linarith

theorem TerminatedRound.orphanBlockRatio_nonneg {m : ℕ} (R : TerminatedRound m) :
    0 ≤ R.orphanBlockRatio := by
  unfold TerminatedRound.orphanBlockRatio; positivity

theorem TerminatedRound.orphanBlockRatio_le_one {m : ℕ} (R : TerminatedRound m) :
    R.orphanBlockRatio ≤ 1 := by
  have h := R.mainChainRatio_add_orphanBlockRatio
  have hm := R.mainChainRatio_nonneg
  linarith

theorem TerminatedRound.uncleBlockRatio_nonneg {m : ℕ} (R : TerminatedRound m) :
    0 ≤ R.uncleBlockRatio := by
  unfold TerminatedRound.uncleBlockRatio; positivity

theorem TerminatedRound.staleBlockRatio_nonneg {m : ℕ} (R : TerminatedRound m) :
    0 ≤ R.staleBlockRatio := by
  unfold TerminatedRound.staleBlockRatio; positivity

theorem TerminatedRound.uncleBlockRatio_le_one {m : ℕ} (R : TerminatedRound m) :
    R.uncleBlockRatio ≤ 1 := by
  have h1 := R.orphanBlockRatio_eq_uncle_add_stale
  have h2 := R.staleBlockRatio_nonneg
  have h3 := R.orphanBlockRatio_le_one
  linarith

theorem TerminatedRound.staleBlockRatio_le_one {m : ℕ} (R : TerminatedRound m) :
    R.staleBlockRatio ≤ 1 := by
  have h1 := R.orphanBlockRatio_eq_uncle_add_stale
  have h2 := R.uncleBlockRatio_nonneg
  have h3 := R.orphanBlockRatio_le_one
  linarith

end Papers.arxiv_2201_10087

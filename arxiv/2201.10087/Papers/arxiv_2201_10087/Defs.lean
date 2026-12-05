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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Sort

/-!
# Tree Representation and Two-Block Leading Criterion in Multi-Pool PoW Ethereum

This module formalizes Section 2 of Quan-Lin Li, Yan-Xia Chang, and Chi Zhang,
*"Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
Multiple Mining Pools"* (`arXiv:2201.10087v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.10087».MiningPool`: the `m + 1` mining pools (`honest` and `dishonest i`
  for `i : Fin m`).
- `Papers.«arxiv-2201.10087».TreeBlock`: concrete blocks `H_l` and `D_{k_i, l}^{(i)}` in a round
  tree.
- `Papers.«arxiv-2201.10087».BranchTree`: the `(m + 1)`-branch tree representation
  `L = {L_0, L_1, ..., L_m}` with sub-chains `honestSubchain`, `dishonestSubchain`, finite block
  set `treeBlocks`, generalized sub-chain lengths `subchainLen`, descending sorted lengths
  `sortedLengths` (`ω_1 ≥ ω_2 ≥ ... ≥ ω_{m+1}`), `longestLen` (`ω_1`), and `secondLongestLen`
  (`ω_2`).
- `Papers.«arxiv-2201.10087».HonestTerminates`,
  `Papers.«arxiv-2201.10087».DishonestCanTerminate`,
  `Papers.«arxiv-2201.10087».CannotTerminate`: the two-block leading competitive termination
  rules `(6-a)`, `(6-b)`, and `(6-c)` and their exhaustive trichotomy.
- `Papers.«arxiv-2201.10087».MiningAction`, `Papers.«arxiv-2201.10087».stepBranchTree`,
  `Papers.«arxiv-2201.10087».ReachableBranchTree`,
  `Papers.«arxiv-2201.10087».IsFirstForkedSubchain`: step-by-step block-mining transitions in a
  round of competition under immediate `(4-a)`/`(6-a)` honest termination.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-2:model}` (lines 274–475): model description `(1)`–`(7)`,
  tree representation `L = {L_0, L_1, ..., L_m}`, sorted generalized lengths `S`, and termination
  rules `(6-a)`, `(6-b)`, `(6-c)`.

## Formalization notes

In `(6-b)` and `(7-b)` (`LiC-Tree-2022-0130.tex`, lines 439–442 and 468–470), `φ_i` denotes the
number of dishonest blocks `D_{k_i, 1}^{(i)}, ..., D_{k_i, φ_i}^{(i)}` pegged after `H_{k_i}`
(matching Figure 11, Section 6 lines 950–955 and 1032, Section 7 line 1232, and Section 8 line
1391), so the pegged main chain has total length `k_i + φ_i` satisfying
`ω_2 + 2 ≤ k_i + φ_i ≤ ω_1` (`φ_i ≤ l_i`) rather than `ω_2 + 2 ≤ φ_i ≤ ω_1` when `k_i ≥ 1`; see
`README.md#formalization-notes` and `Papers/arxiv-2201.10087/Errata.lean`.
-/

public section

namespace Papers.arxiv_2201_10087

/-! ### Mining pools (`1` honest pool and `m` dishonest pools) -/

/-- The `m + 1` mining pools in the PoW Ethereum competition: one `honest` mining pool and `m`
`dishonest` mining pools indexed by `Fin m`. -/
inductive MiningPool (m : ℕ) : Type
  /-- The single honest mining pool (`L_0`). -/
  | honest
  /-- The `i`-th dishonest mining pool (`L_i` for `i : Fin m`). -/
  | dishonest (pool : Fin m)
  deriving DecidableEq

/-- Canonical bijection between `MiningPool m` and `Option (Fin m)`. -/
def miningPoolEquivOption (m : ℕ) : MiningPool m ≃ Option (Fin m) where
  toFun
    | .honest => none
    | .dishonest i => some i
  invFun
    | none => .honest
    | some i => .dishonest i
  left_inv p := by cases p <;> rfl
  right_inv o := by cases o <;> rfl

@[simp]
theorem miningPoolEquivOption_honest (m : ℕ) :
    miningPoolEquivOption m .honest = none := by rfl

@[simp]
theorem miningPoolEquivOption_dishonest (m : ℕ) (i : Fin m) :
    miningPoolEquivOption m (.dishonest i) = some i := by rfl

/-- `MiningPool m` is finite with `m + 1` elements. -/
instance instFintypeMiningPool (m : ℕ) : Fintype (MiningPool m) :=
  Fintype.ofEquiv (Option (Fin m)) (miningPoolEquivOption m).symm

/-- `MiningPool m` is inhabited by the honest mining pool. -/
instance instInhabitedMiningPool (m : ℕ) : Inhabited (MiningPool m) := ⟨.honest⟩

/-- `MiningPool m` is countable. -/
instance instCountableMiningPool (m : ℕ) : Countable (MiningPool m) :=
  (miningPoolEquivOption m).injective.countable

/-- Discrete measurable space structure on `MiningPool m`. -/
instance instMeasurableSpaceMiningPool (m : ℕ) : MeasurableSpace (MiningPool m) := ⊤

/-- Every subset of `MiningPool m` is measurable. -/
instance instDiscreteMeasurableSpaceMiningPool (m : ℕ) :
    DiscreteMeasurableSpace (MiningPool m) := ⟨fun _ ↦ trivial⟩

@[simp]
theorem card_miningPool (m : ℕ) : Fintype.card (MiningPool m) = m + 1 := by
  rw [Fintype.card_congr (miningPoolEquivOption m), Fintype.card_option, Fintype.card_fin]

/-- Summation over all `m + 1` mining pools splits into the honest pool plus the `m` dishonest
pools. -/
@[simp]
theorem sum_miningPool {M : Type*} [AddCommMonoid M] (m : ℕ) (f : MiningPool m → M) :
    (∑ p : MiningPool m, f p) = f .honest + ∑ i : Fin m, f (.dishonest i) := by
  rw [← (miningPoolEquivOption m).symm.sum_comp]
  simp [miningPoolEquivOption]

@[simp]
theorem univ_erase_honest_image_dishonest (m : ℕ) :
    (Finset.univ : Finset (Fin m)).image MiningPool.dishonest =
      (Finset.univ : Finset (MiningPool m)).erase .honest := by
  ext p
  cases p <;> simp

/-! ### Concrete blocks and the `(m + 1)`-branch tree representation -/

/-- A concrete block in the round tree `L = {L_0, L_1, ..., L_m}`: either the `idx`-th honest block
`H_{idx}` (`1 ≤ idx ≤ v`) or the `idx`-th dishonest block `D_{forkPos, idx}^{(pool)}` mined by
dishonest pool `pool` after forking at `H_{forkPos}`. -/
inductive TreeBlock (m : ℕ) : Type
  /-- Honest block `H_{idx}` at height `idx` on `L_0`. -/
  | honest (idx : ℕ)
  /-- Dishonest block `D_{forkPos, idx}^{(pool)}` mined by `pool` after `H_{forkPos}`. -/
  | dishonest (pool : Fin m) (forkPos : ℕ) (idx : ℕ)
  deriving DecidableEq

/-- Block height (generation index within the round) of a `TreeBlock`: `idx` for `H_{idx}` and
`forkPos + idx` for `D_{forkPos, idx}^{(pool)}`. -/
def TreeBlock.height {m : ℕ} : TreeBlock m → ℕ
  | .honest idx => idx
  | .dishonest _ forkPos idx => forkPos + idx

@[simp]
theorem TreeBlock.height_honest {m : ℕ} (idx : ℕ) :
    (TreeBlock.honest idx : TreeBlock m).height = idx := by rfl

@[simp]
theorem TreeBlock.height_dishonest {m : ℕ} (i : Fin m) (k idx : ℕ) :
    (TreeBlock.dishonest i k idx).height = k + idx := by rfl

/-- `TreeBlock m` is countable. -/
instance instCountableTreeBlock (m : ℕ) : Countable (TreeBlock m) := by
  let f : TreeBlock m → ℕ ⊕ (Fin m × ℕ × ℕ)
    | .honest idx => Sum.inl idx
    | .dishonest i k idx => Sum.inr (i, k, idx)
  have hf : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> intro h
    · injection h with h; exact congrArg _ h
    · cases h
    · cases h
    · injection h with h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h2 with ⟨h2, h3⟩
      rw [h1, h2, h3]
  exact hf.countable

/-- Mathematical representation of the general tree `L = {L_0, L_1, ..., L_m}` in a round of PoW
Ethereum mining competition with `1` honest mining pool and `m` dishonest mining pools. -/
@[ext]
structure BranchTree (m : ℕ) : Type where
  /-- Length `v` of the honest sub-chain `L_0 = {H_1, ..., H_v}`. -/
  honestLen : ℕ
  /-- Fork position `k_i` on `L_0` after which dishonest pool `i` forks. -/
  forkPos : Fin m → ℕ
  /-- Number `l_i` of blocks mined by dishonest pool `i` after `H_{k_i}`. -/
  dishonestLen : Fin m → ℕ
  /-- Every fork position `k_i` lies on the honest sub-chain (`k_i ≤ v`). -/
  forkPos_le : ∀ i : Fin m, forkPos i ≤ honestLen
  /-- An un-forked dishonest pool (`l_i = 0`) has fork position `k_i = 0`. -/
  forkPos_eq_zero_of_dishonestLen_eq_zero : ∀ i : Fin m, dishonestLen i = 0 → forkPos i = 0
  deriving DecidableEq

/-- Empty tree at the start of a fresh round (`v = 0`, `k = 0`, `l = 0`). -/
def BranchTree.empty (m : ℕ) : BranchTree m where
  honestLen := 0
  forkPos := 0
  dishonestLen := 0
  forkPos_le _ := Nat.zero_le 0
  forkPos_eq_zero_of_dishonestLen_eq_zero _ _ := rfl

/-- `BranchTree m` is inhabited by `BranchTree.empty m`. -/
instance instInhabitedBranchTree (m : ℕ) : Inhabited (BranchTree m) := ⟨BranchTree.empty m⟩

@[simp]
theorem BranchTree.empty_honestLen (m : ℕ) : (BranchTree.empty m).honestLen = 0 := by rfl

@[simp]
theorem BranchTree.empty_forkPos (m : ℕ) (i : Fin m) : (BranchTree.empty m).forkPos i = 0 := by rfl

@[simp]
theorem BranchTree.empty_dishonestLen (m : ℕ) (i : Fin m) :
    (BranchTree.empty m).dishonestLen i = 0 := by rfl

/-- `BranchTree m` is countable. -/
instance instCountableBranchTree (m : ℕ) : Countable (BranchTree m) := by
  have hinj : Function.Injective
      (fun T : BranchTree m ↦ (T.honestLen, T.forkPos, T.dishonestLen)) := by
    intro T₁ T₂ h
    simp only [Prod.mk.injEq] at h
    exact BranchTree.ext h.1 h.2.1 h.2.2
  exact hinj.countable

/-- Discrete measurable space structure on `BranchTree m`. -/
instance instMeasurableSpaceBranchTree (m : ℕ) : MeasurableSpace (BranchTree m) := ⊤

/-- Every subset of `BranchTree m` is measurable. -/
instance instDiscreteMeasurableSpaceBranchTree (m : ℕ) :
    DiscreteMeasurableSpace (BranchTree m) := ⟨fun _ ↦ trivial⟩

/-- The honest sub-chain `L_0 = [H_1, ..., H_v]` as an ordered list of blocks. -/
def BranchTree.honestSubchain {m : ℕ} (T : BranchTree m) : List (TreeBlock m) :=
  (List.range T.honestLen).map fun j ↦ TreeBlock.honest (j + 1)

/-- The shared honest prefix `[H_1, ..., H_{k_i}]` of dishonest sub-chain `L_i`. -/
def BranchTree.dishonestPrefix {m : ℕ} (T : BranchTree m) (i : Fin m) : List (TreeBlock m) :=
  (List.range (T.forkPos i)).map fun j ↦ TreeBlock.honest (j + 1)

/-- The forked dishonest suffix `[D_{k_i, 1}^{(i)}, ..., D_{k_i, l_i}^{(i)}]` of `L_i`. -/
def BranchTree.dishonestSuffix {m : ℕ} (T : BranchTree m) (i : Fin m) : List (TreeBlock m) :=
  (List.range (T.dishonestLen i)).map fun j ↦ TreeBlock.dishonest i (T.forkPos i) (j + 1)

/-- The generalized dishonest sub-chain
`L_i = [H_1, ..., H_{k_i}, D_{k_i, 1}^{(i)}, ..., D_{k_i, l_i}^{(i)}]`. -/
def BranchTree.dishonestSubchain {m : ℕ} (T : BranchTree m) (i : Fin m) : List (TreeBlock m) :=
  T.dishonestPrefix i ++ T.dishonestSuffix i

@[simp]
theorem BranchTree.length_honestSubchain {m : ℕ} (T : BranchTree m) :
    T.honestSubchain.length = T.honestLen := by
  simp [BranchTree.honestSubchain]

@[simp]
theorem BranchTree.length_dishonestPrefix {m : ℕ} (T : BranchTree m) (i : Fin m) :
    (T.dishonestPrefix i).length = T.forkPos i := by
  simp [BranchTree.dishonestPrefix]

@[simp]
theorem BranchTree.length_dishonestSuffix {m : ℕ} (T : BranchTree m) (i : Fin m) :
    (T.dishonestSuffix i).length = T.dishonestLen i := by
  simp [BranchTree.dishonestSuffix]

@[simp]
theorem BranchTree.length_dishonestSubchain {m : ℕ} (T : BranchTree m) (i : Fin m) :
    (T.dishonestSubchain i).length = T.forkPos i + T.dishonestLen i := by
  simp [BranchTree.dishonestSubchain]

/-- Finite set `{H_1, ..., H_v}` of honest blocks in `T`. -/
def BranchTree.honestBlockSet {m : ℕ} (T : BranchTree m) : Finset (TreeBlock m) :=
  (Finset.range T.honestLen).image fun j ↦ TreeBlock.honest (j + 1)

/-- Finite set `{D_{k_i, 1}^{(i)}, ..., D_{k_i, l_i}^{(i)}}` of blocks mined by dishonest pool `i`.
-/
def BranchTree.dishonestBlockSet {m : ℕ} (T : BranchTree m) (i : Fin m) : Finset (TreeBlock m) :=
  (Finset.range (T.dishonestLen i)).image fun j ↦ TreeBlock.dishonest i (T.forkPos i) (j + 1)

/-- Finite set of all blocks in the tree `L = {L_0, L_1, ..., L_m}`. -/
def BranchTree.treeBlocks {m : ℕ} (T : BranchTree m) : Finset (TreeBlock m) :=
  T.honestBlockSet ∪ Finset.univ.biUnion T.dishonestBlockSet

theorem BranchTree.treeBlocks_def {m : ℕ} (T : BranchTree m) :
    T.treeBlocks = T.honestBlockSet ∪ Finset.univ.biUnion T.dishonestBlockSet := by rfl

theorem BranchTree.honestBlockSet_subset_treeBlocks {m : ℕ} (T : BranchTree m) :
    T.honestBlockSet ⊆ T.treeBlocks := by
  rw [T.treeBlocks_def]
  exact Finset.subset_union_left

theorem BranchTree.dishonestBlockSet_subset_treeBlocks {m : ℕ} (T : BranchTree m) (i : Fin m) :
    T.dishonestBlockSet i ⊆ T.treeBlocks := by
  rw [T.treeBlocks_def]
  exact (Finset.subset_biUnion_of_mem T.dishonestBlockSet (Finset.mem_univ i)).trans
    Finset.subset_union_right

@[simp]
theorem BranchTree.mem_honestBlockSet_iff {m : ℕ} (T : BranchTree m) (b : TreeBlock m) :
    b ∈ T.honestBlockSet ↔ ∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ T.honestLen ∧ b = .honest idx := by
  simp only [BranchTree.honestBlockSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨idx, h1, hle, rfl⟩
    exact ⟨idx - 1, by omega, by congr 1; omega⟩

@[simp]
theorem BranchTree.mem_dishonestBlockSet_iff {m : ℕ} (T : BranchTree m) (i : Fin m)
    (b : TreeBlock m) :
    b ∈ T.dishonestBlockSet i ↔
      ∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ T.dishonestLen i ∧ b = .dishonest i (T.forkPos i) idx := by
  simp only [BranchTree.dishonestBlockSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨idx, h1, hle, rfl⟩
    exact ⟨idx - 1, by omega, by congr 1; omega⟩

@[simp]
theorem BranchTree.card_honestBlockSet {m : ℕ} (T : BranchTree m) :
    T.honestBlockSet.card = T.honestLen := by
  unfold BranchTree.honestBlockSet
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h; omega), Finset.card_range]

@[simp]
theorem BranchTree.card_dishonestBlockSet {m : ℕ} (T : BranchTree m) (i : Fin m) :
    (T.dishonestBlockSet i).card = T.dishonestLen i := by
  unfold BranchTree.dishonestBlockSet
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h; omega), Finset.card_range]

private lemma disjoint_honest_dishonestBlockSet {m : ℕ} (T : BranchTree m) (i : Fin m) :
    Disjoint T.honestBlockSet (T.dishonestBlockSet i) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rw [BranchTree.mem_honestBlockSet_iff] at hb₁
  rw [BranchTree.mem_dishonestBlockSet_iff] at hb₂
  rcases hb₁ with ⟨_, _, _, rfl⟩
  rcases hb₂ with ⟨_, _, _, h⟩
  cases h

private lemma pairwiseDisjoint_dishonestBlockSet {m : ℕ} (T : BranchTree m) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint T.dishonestBlockSet := by
  intro i _ j _ hij
  change Disjoint (T.dishonestBlockSet i) (T.dishonestBlockSet j)
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rw [BranchTree.mem_dishonestBlockSet_iff] at hb₁ hb₂
  rcases hb₁ with ⟨_, _, _, rfl⟩
  rcases hb₂ with ⟨_, _, _, h⟩
  cases h
  exact hij rfl

/-- Total number of distinct blocks in the tree `L = {L_0, L_1, ..., L_m}` equals
`v + ∑_{i=1}^m l_i`. -/
@[simp]
theorem BranchTree.card_treeBlocks {m : ℕ} (T : BranchTree m) :
    T.treeBlocks.card = T.honestLen + ∑ i : Fin m, T.dishonestLen i := by
  unfold BranchTree.treeBlocks
  have hdisj : Disjoint T.honestBlockSet (Finset.univ.biUnion T.dishonestBlockSet) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact disjoint_honest_dishonestBlockSet T i
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion (pairwiseDisjoint_dishonestBlockSet T)]
  simp

/-- A block lies in `T.treeBlocks` iff it lies in `L_0` or in one of the generalized sub-chains
`L_i`. -/
theorem BranchTree.mem_treeBlocks_iff_subchain {m : ℕ} (T : BranchTree m) (b : TreeBlock m) :
    b ∈ T.treeBlocks ↔
      b ∈ T.honestSubchain ∨ ∃ i : Fin m, b ∈ T.dishonestSubchain i := by
  simp only [BranchTree.treeBlocks, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, BranchTree.mem_honestBlockSet_iff, BranchTree.mem_dishonestBlockSet_iff,
    BranchTree.honestSubchain, BranchTree.dishonestSubchain, BranchTree.dishonestPrefix,
    BranchTree.dishonestSuffix, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨idx, h1, hle, rfl⟩ | ⟨i, idx, h1, hle, rfl⟩)
    · exact Or.inl ⟨idx - 1, by omega, by congr 1; omega⟩
    · exact Or.inr ⟨i, Or.inr ⟨idx - 1, by omega, by congr 1; omega⟩⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩)
    · exact Or.inl ⟨j + 1, by omega, by omega, rfl⟩
    · have hle := T.forkPos_le i
      exact Or.inl ⟨j + 1, by omega, by omega, rfl⟩
    · exact Or.inr ⟨i, j + 1, by omega, by omega, rfl⟩

/-! ### Generalized sub-chain lengths, descending sort, and termination rules `(6-a..c)` -/

/-- Generalized sub-chain length of pool `p` in `T`: `v` for `.honest` and `k_i + l_i` for
`.dishonest i`. -/
def BranchTree.subchainLen {m : ℕ} (T : BranchTree m) : MiningPool m → ℕ
  | .honest => T.honestLen
  | .dishonest i => T.forkPos i + T.dishonestLen i

theorem BranchTree.subchainLen_def {m : ℕ} (T : BranchTree m) :
    T.subchainLen = fun p ↦ match p with
      | .honest => T.honestLen
      | .dishonest i => T.forkPos i + T.dishonestLen i := by rfl

@[simp]
theorem BranchTree.subchainLen_honest {m : ℕ} (T : BranchTree m) :
    T.subchainLen .honest = T.honestLen := by rfl

@[simp]
theorem BranchTree.subchainLen_dishonest {m : ℕ} (T : BranchTree m) (i : Fin m) :
    T.subchainLen (.dishonest i) = T.forkPos i + T.dishonestLen i := by rfl

theorem BranchTree.subchainLen_eq_zero_of_dishonestLen_eq_zero {m : ℕ} (T : BranchTree m)
    {i : Fin m} (hi : T.dishonestLen i = 0) :
    T.subchainLen (.dishonest i) = 0 := by
  simp [T.forkPos_eq_zero_of_dishonestLen_eq_zero i hi, hi]

/-- Multiset `S = {v, k_1 + l_1, ..., k_m + l_m}` of all `m + 1` generalized sub-chain lengths,
sorted from largest to smallest `ω_1 ≥ ω_2 ≥ ... ≥ ω_{m+1}`. -/
def BranchTree.sortedLengths {m : ℕ} (T : BranchTree m) : List ℕ :=
  ((Finset.univ : Finset (MiningPool m)).val.map T.subchainLen).sort (· ≥ ·)

/-- Largest generalized sub-chain length `ω_1` in `S`. -/
def BranchTree.longestLen {m : ℕ} (T : BranchTree m) : ℕ :=
  T.sortedLengths.headD 0

/-- Second-largest generalized sub-chain length `ω_2` in `S` (`0` when `m = 0`). -/
def BranchTree.secondLongestLen {m : ℕ} (T : BranchTree m) : ℕ :=
  (T.sortedLengths.drop 1).headD 0

@[simp]
theorem BranchTree.length_sortedLengths {m : ℕ} (T : BranchTree m) :
    T.sortedLengths.length = m + 1 := by
  simp [BranchTree.sortedLengths, card_miningPool]

theorem BranchTree.pairwise_ge_sortedLengths {m : ℕ} (T : BranchTree m) :
    T.sortedLengths.Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

private lemma mem_sortedLengths_iff {m : ℕ} (T : BranchTree m) (x : ℕ) :
    x ∈ T.sortedLengths ↔ ∃ p : MiningPool m, T.subchainLen p = x := by
  simp [BranchTree.sortedLengths, Multiset.mem_sort]

/-- `ω_1` equals the supremum `Finset.univ.sup T.subchainLen` of all generalized sub-chain lengths.
-/
theorem BranchTree.longestLen_eq_sup {m : ℕ} (T : BranchTree m) :
    T.longestLen = Finset.univ.sup T.subchainLen := by
  unfold BranchTree.longestLen
  have hlen : T.sortedLengths ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hlen
  have hpw := T.pairwise_ge_sortedLengths
  rw [hal] at hpw ⊢
  simp only [List.headD_cons]
  rw [List.pairwise_cons] at hpw
  apply le_antisymm
  · have ha_mem : a ∈ T.sortedLengths := by simp [hal]
    obtain ⟨p, rfl⟩ := (mem_sortedLengths_iff T a).1 ha_mem
    exact Finset.le_sup (Finset.mem_univ p)
  · refine Finset.sup_le fun p _ ↦ ?_
    have hp_mem : T.subchainLen p ∈ a :: l := hal ▸ (mem_sortedLengths_iff T _).2 ⟨p, rfl⟩
    rcases List.mem_cons.1 hp_mem with rfl | htl
    · exact le_rfl
    · exact hpw.1 _ htl

theorem BranchTree.subchainLen_le_longestLen {m : ℕ} (T : BranchTree m) (p : MiningPool m) :
    T.subchainLen p ≤ T.longestLen := by
  rw [T.longestLen_eq_sup]
  exact Finset.le_sup (Finset.mem_univ p)

theorem BranchTree.exists_subchainLen_eq_longestLen {m : ℕ} (T : BranchTree m) :
    ∃ p : MiningPool m, T.subchainLen p = T.longestLen := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨.honest, Finset.mem_univ _⟩
    T.subchainLen
  rw [← T.longestLen_eq_sup] at hp
  exact ⟨p, hp.symm⟩

theorem BranchTree.secondLongestLen_le_longestLen {m : ℕ} (T : BranchTree m) :
    T.secondLongestLen ≤ T.longestLen := by
  unfold BranchTree.secondLongestLen BranchTree.longestLen
  have hpw := T.pairwise_ge_sortedLengths
  match h : T.sortedLengths with
  | [] => simp
  | [a] => simp
  | a :: b :: rest =>
    rw [h] at hpw
    rw [List.pairwise_cons] at hpw
    exact hpw.1 b (List.mem_cons_self ..)

/-- Whenever pool `p` achieves `ω_1` (`T.subchainLen p = T.longestLen`), the second-largest sorted
element `ω_2` equals the maximum generalized sub-chain length among all remaining pools `q ≠ p`. -/
theorem BranchTree.secondLongestLen_eq_sup_erase {m : ℕ} (T : BranchTree m) {p : MiningPool m}
    (hp : T.subchainLen p = T.longestLen) :
    T.secondLongestLen = (Finset.univ.erase p).sup T.subchainLen := by
  unfold BranchTree.secondLongestLen
  have hsort_perm : Multiset.ofList T.sortedLengths =
      (Finset.univ : Finset (MiningPool m)).val.map T.subchainLen :=
    Multiset.sort_eq _ _
  have hlen : T.sortedLengths ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hlen
  have ha : a = T.longestLen := by
    unfold BranchTree.longestLen; simp [hal]
  have hl_mset : Multiset.ofList l = ((Finset.univ.erase p).val.map T.subchainLen) := by
    have h1 : (a ::ₘ Multiset.ofList l) = Multiset.ofList T.sortedLengths := by simp [hal]
    have h2 : (Finset.univ : Finset (MiningPool m)).val = p ::ₘ (Finset.univ.erase p).val := by
      rw [Finset.erase_val]
      exact (Multiset.cons_erase (Finset.mem_univ p)).symm
    rw [h2, Multiset.map_cons, hp, ← ha, ← h1] at hsort_perm
    exact Multiset.cons_inj_right a |>.1 hsort_perm
  have hpw := T.pairwise_ge_sortedLengths
  rw [hal, List.pairwise_cons] at hpw
  match l with
  | [] =>
    have hempty : (Finset.univ.erase p) = ∅ := by
      rw [← Finset.val_eq_zero, ← Multiset.map_eq_zero (f := T.subchainLen), ← hl_mset]
      rfl
    simp [hal, hempty]
  | b :: rest =>
    simp only [hal, List.drop_succ_cons, List.drop_zero, List.headD_cons]
    have hpw_l := hpw.2
    rw [List.pairwise_cons] at hpw_l
    apply le_antisymm
    · have hb : b ∈ Multiset.ofList (b :: rest) := Multiset.mem_cons_self b rest
      rw [hl_mset, Multiset.mem_map] at hb
      rcases hb with ⟨q, hq, rfl⟩
      exact Finset.le_sup hq
    · refine Finset.sup_le fun q hq ↦ ?_
      have hq_mem : T.subchainLen q ∈ Multiset.ofList (b :: rest) := by
        rw [hl_mset]
        exact Multiset.mem_map_of_mem T.subchainLen hq
      rcases List.mem_cons.1 hq_mem with rfl | hrest
      · exact le_rfl
      · exact hpw_l.1 _ hrest

/-- Maximum generalized sub-chain length among all `m` dishonest pools. -/
def BranchTree.maxDishonestSubchainLen {m : ℕ} (T : BranchTree m) : ℕ :=
  (Finset.univ : Finset (Fin m)).sup fun i ↦ T.forkPos i + T.dishonestLen i

theorem BranchTree.maxDishonestSubchainLen_def {m : ℕ} (T : BranchTree m) :
    T.maxDishonestSubchainLen =
      (Finset.univ : Finset (Fin m)).sup fun i ↦ T.forkPos i + T.dishonestLen i := by rfl

@[simp]
theorem BranchTree.sup_erase_honest_eq_maxDishonestSubchainLen {m : ℕ} (T : BranchTree m) :
    ((Finset.univ : Finset (MiningPool m)).erase .honest).sup T.subchainLen =
      T.maxDishonestSubchainLen := by
  rw [← univ_erase_honest_image_dishonest, Finset.sup_image]
  rfl

/-- Honest two-block leading termination criterion: `ω_1` comes from the honest mining pool and
`ω_1 - ω_2 = 2` (`ω_2 + 2 = ω_1`), immediately terminating the round with `L_0` as the main chain.
-/
def HonestTerminates {m : ℕ} (T : BranchTree m) : Prop :=
  T.honestLen = T.longestLen ∧ T.secondLongestLen + 2 = T.longestLen

/-- Dishonest two-block leading termination criterion: `ω_1` comes from the `i`-th dishonest
mining pool and `ω_1 - ω_2 ≥ 2` (`ω_2 + 2 ≤ ω_1`), allowing the `i`-th dishonest pool to set up
the main chain. -/
def DishonestCanTerminate {m : ℕ} (T : BranchTree m) (i : Fin m) : Prop :=
  T.subchainLen (.dishonest i) = T.longestLen ∧ T.secondLongestLen + 2 ≤ T.longestLen

theorem DishonestCanTerminate.subchainLen_eq {m : ℕ} {T : BranchTree m} {i : Fin m}
    (h : DishonestCanTerminate T i) : T.subchainLen (.dishonest i) = T.longestLen :=
  h.1

/-- Non-termination regime: `0 ≤ ω_1 - ω_2 ≤ 1` (`ω_1 ≤ ω_2 + 1`), so the round of mining
competition cannot terminate yet. -/
def CannotTerminate {m : ℕ} (T : BranchTree m) : Prop :=
  T.longestLen ≤ T.secondLongestLen + 1

theorem honestTerminates_def {m : ℕ} (T : BranchTree m) :
    HonestTerminates T ↔ T.honestLen = T.longestLen ∧ T.secondLongestLen + 2 = T.longestLen := by
  rfl

theorem dishonestCanTerminate_def {m : ℕ} (T : BranchTree m) (i : Fin m) :
    DishonestCanTerminate T i ↔
      T.subchainLen (.dishonest i) = T.longestLen ∧ T.secondLongestLen + 2 ≤ T.longestLen := by
  rfl

theorem cannotTerminate_def {m : ℕ} (T : BranchTree m) :
    CannotTerminate T ↔ T.longestLen ≤ T.secondLongestLen + 1 := by
  rfl

instance instDecidableHonestTerminates {m : ℕ} (T : BranchTree m) :
    Decidable (HonestTerminates T) :=
  decidable_of_iff (T.honestLen = T.longestLen ∧ T.secondLongestLen + 2 = T.longestLen)
    (by unfold HonestTerminates; rfl)

instance instDecidableDishonestCanTerminate {m : ℕ} (T : BranchTree m) (i : Fin m) :
    Decidable (DishonestCanTerminate T i) :=
  decidable_of_iff (T.subchainLen (.dishonest i) = T.longestLen ∧
      T.secondLongestLen + 2 ≤ T.longestLen)
    (by unfold DishonestCanTerminate; rfl)

instance instDecidableCannotTerminate {m : ℕ} (T : BranchTree m) :
    Decidable (CannotTerminate T) :=
  decidable_of_iff (T.longestLen ≤ T.secondLongestLen + 1)
    (by unfold CannotTerminate; rfl)

@[simp]
theorem honestTerminates_iff {m : ℕ} (T : BranchTree m) :
    HonestTerminates T ↔ T.maxDishonestSubchainLen + 2 = T.honestLen := by
  constructor
  · rintro ⟨hhon, hgap⟩
    have h2 := T.secondLongestLen_eq_sup_erase (p := .honest) hhon
    rw [T.sup_erase_honest_eq_maxDishonestSubchainLen] at h2
    omega
  · intro h
    have hhon : T.honestLen = T.longestLen := by
      apply le_antisymm (T.subchainLen_le_longestLen .honest)
      rw [T.longestLen_eq_sup]
      refine Finset.sup_le fun p _ ↦ ?_
      cases p with
      | honest => exact le_rfl
      | dishonest i =>
        have hi : T.forkPos i + T.dishonestLen i ≤ T.maxDishonestSubchainLen :=
          Finset.le_sup (f := fun j ↦ T.forkPos j + T.dishonestLen j) (Finset.mem_univ i)
        simp only [BranchTree.subchainLen_dishonest, BranchTree.subchainLen_honest]
        omega
    refine ⟨hhon, ?_⟩
    have h2 := T.secondLongestLen_eq_sup_erase (p := .honest) hhon
    rw [T.sup_erase_honest_eq_maxDishonestSubchainLen] at h2
    omega

theorem honestTerminates_iff_sub {m : ℕ} (T : BranchTree m) :
    HonestTerminates T ↔ T.honestLen = T.longestLen ∧ T.longestLen - T.secondLongestLen = 2 := by
  unfold HonestTerminates
  have hle := T.secondLongestLen_le_longestLen
  omega

theorem honestLen_ge_two_of_honestTerminates {m : ℕ} {T : BranchTree m} (h : HonestTerminates T) :
    2 ≤ T.honestLen := by
  rw [honestTerminates_iff] at h
  omega

/-- Explicit characterization of dishonest termination: dishonest pool `i` can terminate the round
iff its generalized sub-chain length `k_i + l_i` leads `v` and every other dishonest `k_j + l_j` by
at least `2` blocks. -/
theorem dishonestCanTerminate_iff {m : ℕ} (T : BranchTree m) (i : Fin m) :
    DishonestCanTerminate T i ↔
      T.honestLen + 2 ≤ T.forkPos i + T.dishonestLen i ∧
        ∀ j : Fin m, j ≠ i →
          T.forkPos j + T.dishonestLen j + 2 ≤ T.forkPos i + T.dishonestLen i := by
  constructor
  · rintro ⟨hi, hgap⟩
    have h2 := T.secondLongestLen_eq_sup_erase (p := .dishonest i) hi
    simp only [BranchTree.subchainLen_dishonest] at hi
    constructor
    · have hmem : (MiningPool.honest : MiningPool m) ∈ Finset.univ.erase (.dishonest i) := by simp
      have hh : T.honestLen ≤ T.secondLongestLen := by
        rw [h2, ← T.subchainLen_honest]
        exact Finset.le_sup hmem
      omega
    · intro j hj
      have hmem : MiningPool.dishonest j ∈ Finset.univ.erase (.dishonest i) := by simp [hj]
      have hj_le : T.forkPos j + T.dishonestLen j ≤ T.secondLongestLen := by
        rw [h2, ← T.subchainLen_dishonest]
        exact Finset.le_sup hmem
      omega
  · rintro ⟨hh, hother⟩
    have hi : T.subchainLen (.dishonest i) = T.longestLen := by
      apply le_antisymm (T.subchainLen_le_longestLen (.dishonest i))
      rw [T.longestLen_eq_sup]
      refine Finset.sup_le fun p _ ↦ ?_
      cases p with
      | honest => simp only [BranchTree.subchainLen_honest, BranchTree.subchainLen_dishonest]; omega
      | dishonest j =>
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · have := hother j hji
          simp only [BranchTree.subchainLen_dishonest]; omega
    refine ⟨hi, ?_⟩
    have h2 := T.secondLongestLen_eq_sup_erase (p := .dishonest i) hi
    have hsup : T.secondLongestLen + 2 ≤ T.forkPos i + T.dishonestLen i := by
      rw [h2]
      have hbound : ((Finset.univ : Finset (MiningPool m)).erase (.dishonest i)).sup T.subchainLen
          ≤ T.forkPos i + T.dishonestLen i - 2 := by
        refine Finset.sup_le fun p hp ↦ ?_
        cases p with
        | honest => simp only [BranchTree.subchainLen_honest]; omega
        | dishonest j =>
          have hji : j ≠ i := by simpa using hp
          have := hother j hji
          simp only [BranchTree.subchainLen_dishonest]; omega
      omega
    simp only [BranchTree.subchainLen_dishonest] at hi
    omega

theorem dishonestLen_ge_two_of_dishonestCanTerminate {m : ℕ} {T : BranchTree m} {i : Fin m}
    (h : DishonestCanTerminate T i) : 2 ≤ T.dishonestLen i := by
  have hh := (dishonestCanTerminate_iff T i).1 h |>.1
  have hfk := T.forkPos_le i
  omega

theorem not_dishonestCanTerminate_of_honestTerminates {m : ℕ} {T : BranchTree m}
    (hh : HonestTerminates T) (i : Fin m) : ¬ DishonestCanTerminate T i := by
  intro hd
  have h1 := (honestTerminates_iff T).1 hh
  have h2 := (dishonestCanTerminate_iff T i).1 hd |>.1
  have hi : T.forkPos i + T.dishonestLen i ≤ T.maxDishonestSubchainLen :=
    Finset.le_sup (f := fun j ↦ T.forkPos j + T.dishonestLen j) (Finset.mem_univ i)
  omega

theorem dishonestCanTerminate_unique {m : ℕ} {T : BranchTree m} {i j : Fin m}
    (hi : DishonestCanTerminate T i) (hj : DishonestCanTerminate T j) : i = j := by
  by_contra hij
  have h1 := (dishonestCanTerminate_iff T i).1 hi |>.2 j (Ne.symm hij)
  have h2 := (dishonestCanTerminate_iff T j).1 hj |>.2 i hij
  omega

theorem not_cannotTerminate_of_honestTerminates {m : ℕ} {T : BranchTree m}
    (h : HonestTerminates T) : ¬ CannotTerminate T := by
  unfold HonestTerminates CannotTerminate at *; omega

theorem not_cannotTerminate_of_dishonestCanTerminate {m : ℕ} {T : BranchTree m} {i : Fin m}
    (h : DishonestCanTerminate T i) : ¬ CannotTerminate T := by
  unfold DishonestCanTerminate CannotTerminate at *; omega

/-- Exhaustive termination partition: every tree `T` either satisfies `CannotTerminate T`, has the
honest pool leading by at least `2` blocks (`HonestTerminates` when equal to `2`), or satisfies
`DishonestCanTerminate T i` for a unique dishonest pool `i`. -/
theorem termination_trichotomy {m : ℕ} (T : BranchTree m) :
    CannotTerminate T ∨
      (T.honestLen = T.longestLen ∧ T.secondLongestLen + 2 ≤ T.longestLen) ∨
      ∃ i : Fin m, DishonestCanTerminate T i := by
  by_cases hc : T.longestLen ≤ T.secondLongestLen + 1
  · exact Or.inl hc
  · obtain ⟨p, hp⟩ := T.exists_subchainLen_eq_longestLen
    cases p with
    | honest => exact Or.inr (Or.inl ⟨hp, by omega⟩)
    | dishonest i => exact Or.inr (Or.inr ⟨i, hp, by omega⟩)

/-! ### Dynamic mining steps, reachable round trees, and first-forked sub-chains -/

/-- Initial tree of a round when optional reserved blocks `res = some (i, r)` (`r > 0`) are carried
over at `k_i = 0` by dishonest pool `i` from the previous round (`res = none` for a fresh round). -/
def BranchTree.initialWithReserved (m : ℕ) : Option (Fin m × ℕ) → BranchTree m
  | none => BranchTree.empty m
  | some (i, r) =>
    { honestLen := 0
      forkPos := 0
      dishonestLen := fun j ↦ if j = i then r else 0
      forkPos_le := fun _ ↦ Nat.zero_le 0
      forkPos_eq_zero_of_dishonestLen_eq_zero := fun _ _ ↦ rfl }

@[simp]
theorem BranchTree.initialWithReserved_none (m : ℕ) :
    BranchTree.initialWithReserved m none = BranchTree.empty m := by rfl

@[simp]
theorem BranchTree.initialWithReserved_some_honestLen (m : ℕ) (i : Fin m) (r : ℕ) :
    (BranchTree.initialWithReserved m (some (i, r))).honestLen = 0 := by rfl

@[simp]
theorem BranchTree.initialWithReserved_some_forkPos (m : ℕ) (i j : Fin m) (r : ℕ) :
    (BranchTree.initialWithReserved m (some (i, r))).forkPos j = 0 := by rfl

@[simp]
theorem BranchTree.initialWithReserved_some_dishonestLen (m : ℕ) (i j : Fin m) (r : ℕ) :
    (BranchTree.initialWithReserved m (some (i, r))).dishonestLen j = if j = i then r else 0 := by
  rfl

/-- Single-block mining event in a round of PoW competition. -/
inductive MiningAction (m : ℕ) : Type
  /-- The honest mining pool mines the next block `H_{v + 1}` on `L_0`. -/
  | mineHonest
  /-- Dishonest pool `pool` mines a block, forking after `H_{forkAt}` if `l_{pool} = 0` or
  appending to `L_{pool}` if `l_{pool} > 0`. -/
  | mineDishonest (pool : Fin m) (forkAt : ℕ)
  deriving DecidableEq

/-- Transition function for one block-mining event under the two-block leading competitive
criterion: once `HonestTerminates T` holds, the round terminates immediately and no further blocks
can be mined in that round. -/
def stepBranchTree {m : ℕ} (T : BranchTree m) (a : MiningAction m) : Option (BranchTree m) :=
  if HonestTerminates T then
    none
  else
    match a with
    | .mineHonest =>
      some
        { honestLen := T.honestLen + 1
          forkPos := T.forkPos
          dishonestLen := T.dishonestLen
          forkPos_le := fun i ↦ Nat.le_succ_of_le (T.forkPos_le i)
          forkPos_eq_zero_of_dishonestLen_eq_zero := T.forkPos_eq_zero_of_dishonestLen_eq_zero }
    | .mineDishonest i k =>
      if _ : T.dishonestLen i = 0 then
        if hk : k ≤ T.honestLen then
          some
            { honestLen := T.honestLen
              forkPos := Function.update T.forkPos i k
              dishonestLen := Function.update T.dishonestLen i 1
              forkPos_le := fun j ↦ by
                by_cases hji : j = i
                · subst hji; simp [hk]
                · simp [hji, T.forkPos_le j]
              forkPos_eq_zero_of_dishonestLen_eq_zero := fun j hj ↦ by
                by_cases hji : j = i
                · subst hji; simp at hj
                · simp only [Function.update_of_ne hji] at hj ⊢
                  exact T.forkPos_eq_zero_of_dishonestLen_eq_zero j hj }
        else
          none
      else
        if _ : k = T.forkPos i then
          some
            { honestLen := T.honestLen
              forkPos := T.forkPos
              dishonestLen := Function.update T.dishonestLen i (T.dishonestLen i + 1)
              forkPos_le := T.forkPos_le
              forkPos_eq_zero_of_dishonestLen_eq_zero := fun j hj ↦ by
                by_cases hji : j = i
                · subst hji; simp at hj
                · simp only [Function.update_of_ne hji] at hj
                  exact T.forkPos_eq_zero_of_dishonestLen_eq_zero j hj }
        else
          none

theorem stepBranchTree_of_honestTerminates {m : ℕ} {T : BranchTree m} (h : HonestTerminates T)
    (a : MiningAction m) : stepBranchTree T a = none := by
  simp only [stepBranchTree, h, ↓reduceIte]

/-- Public transition characterization of `stepBranchTree T a = some T'`. -/
theorem stepBranchTree_eq_some_iff {m : ℕ} {T T' : BranchTree m} {a : MiningAction m} :
    stepBranchTree T a = some T' ↔
      ¬ HonestTerminates T ∧
        match a with
        | .mineHonest =>
          T'.honestLen = T.honestLen + 1 ∧ T'.forkPos = T.forkPos ∧
            T'.dishonestLen = T.dishonestLen
        | .mineDishonest i k =>
          (T.dishonestLen i = 0 ∧ k ≤ T.honestLen ∧ T'.honestLen = T.honestLen ∧
              T'.forkPos = Function.update T.forkPos i k ∧
              T'.dishonestLen = Function.update T.dishonestLen i 1) ∨
            (T.dishonestLen i ≠ 0 ∧ k = T.forkPos i ∧ T'.honestLen = T.honestLen ∧
              T'.forkPos = T.forkPos ∧
              T'.dishonestLen = Function.update T.dishonestLen i (T.dishonestLen i + 1)) := by
  unfold stepBranchTree
  by_cases hterm : HonestTerminates T
  · simp only [hterm, ↓reduceIte, not_true_eq_false, false_and, reduceCtorEq]
  · simp only [hterm, ↓reduceIte, not_false_eq_true, true_and]
    cases a with
    | mineHonest =>
      simp only [Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h1, h2, h3⟩; exact BranchTree.ext h1.symm h2.symm h3.symm
    | mineDishonest i k =>
      dsimp only
      by_cases h0 : T.dishonestLen i = 0
      · by_cases hk : k ≤ T.honestLen
        · simp only [h0, hk, ↓reduceDIte, Option.some.injEq, true_and, ne_eq, not_true_eq_false,
            false_and, or_false]
          constructor
          · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          · rintro ⟨h1, h2, h3⟩; exact BranchTree.ext h1.symm h2.symm h3.symm
        · simp [h0, hk]
      · by_cases hk : k = T.forkPos i
        · simp only [h0, hk, ↓reduceDIte, Option.some.injEq, false_and, ne_eq, not_false_eq_true,
            true_and, false_or]
          constructor
          · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          · rintro ⟨h1, h2, h3⟩; exact BranchTree.ext h1.symm h2.symm h3.symm
        · simp [h0, hk]

/-- Trees reachable during a round of PoW Ethereum mining competition under the two-block leading
competitive criterion. -/
inductive ReachableBranchTree {m : ℕ} : BranchTree m → Prop
  /-- Start of a round (either empty or carrying reserved blocks at `k_i = 0`). -/
  | init (res : Option (Fin m × ℕ)) : ReachableBranchTree (BranchTree.initialWithReserved m res)
  /-- Valid single-block mining step prior to honest termination. -/
  | step {T T' : BranchTree m} (a : MiningAction m) :
      ReachableBranchTree T → stepBranchTree T a = some T' → ReachableBranchTree T'

theorem ReachableBranchTree.empty (m : ℕ) : ReachableBranchTree (BranchTree.empty m) :=
  ReachableBranchTree.init none

/-- Dishonest pool `i` has forked (`l_i > 0`) and its fork position `k_i` is earliest along `L_0`
among all forked dishonest sub-chains. -/
def IsFirstForkedSubchain {m : ℕ} (T : BranchTree m) (i : Fin m) : Prop :=
  0 < T.dishonestLen i ∧ ∀ j : Fin m, 0 < T.dishonestLen j → T.forkPos i ≤ T.forkPos j

@[simp]
theorem isFirstForkedSubchain_iff {m : ℕ} (T : BranchTree m) (i : Fin m) :
    IsFirstForkedSubchain T i ↔
      0 < T.dishonestLen i ∧ ∀ j : Fin m, 0 < T.dishonestLen j → T.forkPos i ≤ T.forkPos j := by
  rfl

/-- Every reachable round tree keeps `v ≤ maxDishonestSubchainLen + 2` because the honest pool
terminates the round immediately upon reaching a two-block lead. -/
theorem ReachableBranchTree.honestLen_le_maxDishonest_add_two {m : ℕ} {T : BranchTree m}
    (hT : ReachableBranchTree T) : T.honestLen ≤ T.maxDishonestSubchainLen + 2 := by
  induction hT with
  | init res =>
    cases res <;> simp [BranchTree.initialWithReserved]
  | @step S S' a _ hstep ih =>
    unfold stepBranchTree at hstep
    split_ifs at hstep with hterm
    cases a with
    | mineHonest =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      rw [honestTerminates_iff] at hterm
      change S.honestLen + 1 ≤ S.maxDishonestSubchainLen + 2
      omega
    | mineDishonest i k =>
      dsimp only at hstep
      split_ifs at hstep with h0 hk hk2
      · simp only [Option.some.injEq] at hstep
        subst hstep
        refine ih.trans (Nat.add_le_add_right (Finset.sup_mono_fun fun j _ ↦ ?_) 2)
        by_cases hji : j = i
        · subst hji; simp [h0, S.forkPos_eq_zero_of_dishonestLen_eq_zero j h0]
        · simp [hji]
      · simp only [Option.some.injEq] at hstep
        subst hstep
        refine ih.trans (Nat.add_le_add_right (Finset.sup_mono_fun fun j _ ↦ ?_) 2)
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]

end Papers.arxiv_2201_10087

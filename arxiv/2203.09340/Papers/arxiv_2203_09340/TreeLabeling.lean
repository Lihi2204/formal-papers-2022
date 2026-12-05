module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.Skeleton

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Pre-Order Labeling `T^{(s)}`, Leaf-Counting Function `L_{T,s}(n)`, and Pruning Bijections

Lean 4 formalization of the labeled skeleton `T^{(s)}`, the leaf-counting function `L_{T,s}(n)`,
slowness of `(L_{T,s}(n))_{n ≥ 1}`, and the type-`ℓ` leaf-counting pruning bijections from
Subsection 1.1 (`TreeStuff.tex`, lines 224–250 and 325–327) and Section 3 (`TreeStuff.tex`,
lines 509–536) of Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear
Recurrent Sequences* (`arXiv:2203.09340v1`).

## Main declarations

* `SkeletonNode.nodeWeight`, `SkeletonNode.cumWeight`,
  `SkeletonNode.nonleafCumWeight`: pre-order weight and labeling `T^{(s)}`.
* `leafCount`, `leafCount_init`,
  `leafCount_s_add_two`, `leafCount_isSlowSeq`,
  `leafCount_conolly_checks`: leaf-counting function `L_{T,s}(n)`, slowness of
  `(L_{T,s}(n))_{n ≥ 1}`, and concrete Conolly checks (`L_{T,2}(8) = 3`, `L_{T,2}(30) = 12`).
* `leafCountOfType`, `leafCount_eq_sum_leafCountOfType`,
  `SkeletonNode.cumWeight_unpruneNode`, `zeroRunLeafCount`,
  `prune_zeroRunLeaf_card`, `leafCountOfType_zero`,
  `leafCountOfType_eq_zeroRunLeafCount`: type-`ℓ` leaf-counting decomposition and
  pruning bijections.

## Source correspondence

* Subsection 1.1 (`ss:tree`, lines 224–250): `SkeletonNode.cumWeight`,
  `leafCount`, `leafCount_isSlowSeq`,
  `leafCount_conolly_checks`.
* Section 3 (`TreeStuff.tex`, lines 509–536): `leafCountOfType`,
  `leafCount_eq_sum_leafCountOfType`,
  `prune_zeroRunLeaf_card`, `leafCountOfType_zero`,
  `leafCountOfType_eq_zeroRunLeafCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

open SkeletonNode

/-! ### 1. Labeling `T^{(s)}`, Leaf-Counting Function `L_{T,s}(n)`, and Slowness -/

section Labeling

variable {a : LinearRecSpec}

/-- Number of labels placed at node `v` in `T^{(s)}`: `s` if `v` is a supernode, `1` otherwise. -/
def SkeletonNode.nodeWeight (s : ℕ) (v : SkeletonNode a) : ℕ :=
  if v.isSupernode then s else 1

@[simp]
theorem nodeWeight_supernode (s m : ℕ) :
    (supernode m : SkeletonNode a).nodeWeight s = s := by
  simp [SkeletonNode.nodeWeight]

@[simp]
theorem nodeWeight_of_not_isSupernode (s : ℕ) {v : SkeletonNode a} (hv : ¬ v.isSupernode) :
    v.nodeWeight s = 1 := by
  simp [SkeletonNode.nodeWeight, hv]

/-- Finite set of all nodes `u ≤ v` in `T[a]`. -/
def SkeletonNode.nodesBelow (a : LinearRecSpec) (v : SkeletonNode a) : Finset (SkeletonNode a) :=
  (prefixNodes a v.subskeletonIndex).toFinset.filter (· ≤ v)

@[simp]
theorem mem_nodesBelow (u v : SkeletonNode a) : u ∈ v.nodesBelow a ↔ u ≤ v := by
  simp only [SkeletonNode.nodesBelow, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨subskeletonIndex_le_of_le h, h⟩⟩

/-- Finite set of all nodes `u < v` in `T[a]`. -/
def SkeletonNode.nodesLt (a : LinearRecSpec) (v : SkeletonNode a) : Finset (SkeletonNode a) :=
  (v.nodesBelow a).erase v

@[simp]
theorem mem_nodesLt (u v : SkeletonNode a) : u ∈ v.nodesLt a ↔ u < v := by
  simp only [SkeletonNode.nodesLt, Finset.mem_erase, mem_nodesBelow]
  exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.ne, hlt.le⟩⟩

/-- Finite set of all leaves strictly preceding `v` in pre-order. -/
def SkeletonNode.leavesLt (a : LinearRecSpec) (v : SkeletonNode a) : Finset (SkeletonNode a) :=
  (v.nodesLt a).filter (fun u ↦ u.isLeaf)

@[simp]
theorem mem_leavesLt (u v : SkeletonNode a) : u ∈ v.leavesLt a ↔ u < v ∧ u.isLeaf := by
  simp only [SkeletonNode.leavesLt, Finset.mem_filter, mem_nodesLt]

/-- Total number of labels placed up to and including `v` in `T^{(s)}` (the unique label of `v`
whenever `v` is a leaf or regular node). -/
def SkeletonNode.cumWeight (a : LinearRecSpec) (s : ℕ) (v : SkeletonNode a) : ℕ :=
  ∑ u ∈ v.nodesBelow a, u.nodeWeight s

/-- Total weight of all non-leaf nodes `≤ v` in `T^{(s)}`. -/
def SkeletonNode.nonleafCumWeight (a : LinearRecSpec) (s : ℕ) (v : SkeletonNode a) : ℕ :=
  ∑ u ∈ (v.nodesBelow a).filter (fun u ↦ ¬ u.isLeaf), u.nodeWeight s

/-- `cumWeight` is monotone in pre-order `u ≤ v`. -/
theorem cumWeight_mono (a : LinearRecSpec) (s : ℕ) {u v : SkeletonNode a} (h : u ≤ v) :
    u.cumWeight a s ≤ v.cumWeight a s := by
  refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
  rw [mem_nodesBelow] at hx ⊢
  exact hx.trans h

/-- If `u < v` and `¬ v.isSupernode` (in particular, if `v` is a leaf or regular node), then
`u.cumWeight a s < v.cumWeight a s`. -/
theorem cumWeight_lt_of_lt_of_not_isSupernode (a : LinearRecSpec) (s : ℕ) {u v : SkeletonNode a}
    (h : u < v) (hv : ¬ v.isSupernode) : u.cumWeight a s < v.cumWeight a s := by
  have hsub : insert v (u.nodesBelow a) ⊆ v.nodesBelow a := by
    intro x hx
    rw [Finset.mem_insert, mem_nodesBelow] at hx
    rw [mem_nodesBelow]
    rcases hx with rfl | hx
    · exact le_rfl
    · exact hx.trans h.le
  have hnot : v ∉ u.nodesBelow a := by
    rw [mem_nodesBelow, not_le]
    exact h
  have hsum : ∑ x ∈ insert v (u.nodesBelow a), x.nodeWeight s ≤ v.cumWeight a s :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnot, nodeWeight_of_not_isSupernode s hv] at hsum
  change 1 + u.cumWeight a s ≤ v.cumWeight a s at hsum
  omega

private theorem exists_leaf_in_subskeleton (a : LinearRecSpec) (i : ℕ) :
    ∃ w : SkeletonNode a, w.subskeletonIndex = i ∧ w.isLeaf := by
  cases i with
  | zero => exact ⟨.leaf0, rfl, trivial⟩
  | succ m =>
    have h0 : 0 < a.totalLambda - 1 := Nat.sub_pos_of_lt a.two_le_totalLambda
    have hsp := subtreeAt?_finiteSpine_replicate_zero a m (t := m) le_rfl
    have hp : IsPath (finiteTree a m) (List.replicate m 0) := by
      rw [isPath_def, finiteTree_def, hsp]; rfl
    exact ⟨.copy m ⟨0, h0⟩ (List.replicate m 0) hp, rfl, by simp⟩

/-- Every node `v` satisfies `v.subskeletonIndex ≤ v.cumWeight a s`. -/
theorem subskeletonIndex_le_cumWeight (a : LinearRecSpec) (s : ℕ) (v : SkeletonNode a) :
    v.subskeletonIndex ≤ v.cumWeight a s := by
  have hinj : ∀ i ∈ Finset.range v.subskeletonIndex,
      ∃ w ∈ v.nodesBelow a, w.subskeletonIndex = i ∧ w.nodeWeight s = 1 := by
    intro i hi
    obtain ⟨w, hwi, hwl⟩ := exists_leaf_in_subskeleton a i
    have hns : ¬ w.isSupernode := by
      cases w <;> simp at hwl ⊢
    refine ⟨w, (mem_nodesBelow w v).mpr (lt_of_subskeletonIndex_lt ?_).le, hwi,
      nodeWeight_of_not_isSupernode s hns⟩
    rw [hwi]
    exact Finset.mem_range.mp hi
  choose f hf_mem hf_idx hf_wt using hinj
  let img := (Finset.range v.subskeletonIndex).attach.image (fun i ↦ f i.1 i.2)
  have hcard : v.subskeletonIndex ≤ img.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have hx := hf_idx x.1 x.2
      have hy := hf_idx y.1 y.2
      exact Subtype.ext (hx.symm.trans ((congrArg subskeletonIndex hxy).trans hy))
  have hsub : img ⊆ v.nodesBelow a := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact hf_mem i.1 i.2
  have heq : ∑ w ∈ img, w.nodeWeight s = ∑ _ ∈ img, 1 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact hf_wt i.1 i.2
  have hsum : img.card ≤ ∑ w ∈ img, w.nodeWeight s := by
    rw [heq]; simp
  exact hcard.trans (hsum.trans (Finset.sum_le_sum_of_subset hsub))

@[simp]
theorem cumWeight_leaf0 (a : LinearRecSpec) (s : ℕ) :
    (leaf0 : SkeletonNode a).cumWeight a s = 1 := by
  have hset : (leaf0 : SkeletonNode a).nodesBelow a = {.leaf0} := by
    ext u
    rw [mem_nodesBelow, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm h (leaf0_le u), fun h ↦ h ▸ le_rfl⟩
  rw [SkeletonNode.cumWeight, hset, Finset.sum_singleton,
    nodeWeight_of_not_isSupernode s (by simp)]

@[simp]
theorem cumWeight_supernode_zero (a : LinearRecSpec) (s : ℕ) :
    (supernode 0 : SkeletonNode a).cumWeight a s = 1 + s := by
  have hset : (supernode 0 : SkeletonNode a).nodesBelow a = {.leaf0, .supernode 0} := by
    ext u
    rw [mem_nodesBelow, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      have hidx := subskeletonIndex_le_of_le hu
      cases u with
      | leaf0 => exact Or.inl rfl
      | supernode m =>
        simp only [subskeletonIndex_supernode] at hidx
        have hm : m = 0 := by omega
        exact Or.inr (hm ▸ rfl)
      | copy m r p hp =>
        simp only [subskeletonIndex_copy, subskeletonIndex_supernode] at hidx
        have hm : m = 0 := by omega
        subst hm
        exact absurd hu (not_le_of_gt (supernode_lt_copy 0 r p hp))
    · rintro (rfl | rfl)
      · exact leaf0_le _
      · exact le_rfl
  have hne : (leaf0 : SkeletonNode a) ≠ .supernode 0 := by simp
  rw [SkeletonNode.cumWeight, hset, Finset.sum_pair hne,
    nodeWeight_of_not_isSupernode s (by simp), nodeWeight_supernode]

private def secondLeaf (a : LinearRecSpec) : SkeletonNode a :=
  .copy 0 ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩ [] (isPath_nil _)

private theorem cumWeight_secondLeaf (a : LinearRecSpec) (s : ℕ) :
    (secondLeaf a).cumWeight a s = s + 2 := by
  have hset : (secondLeaf a).nodesBelow a = {.leaf0, .supernode 0, secondLeaf a} := by
    ext u
    rw [mem_nodesBelow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      have hidx := subskeletonIndex_le_of_le hu
      cases u with
      | leaf0 => exact Or.inl rfl
      | supernode m =>
        simp only [subskeletonIndex_supernode, secondLeaf, subskeletonIndex_copy] at hidx
        have hm : m = 0 := by omega
        exact Or.inr (Or.inl (hm ▸ rfl))
      | copy m r p hp =>
        simp only [subskeletonIndex_copy, secondLeaf] at hidx
        have hm : m = 0 := by omega
        subst hm
        have hlen := length_le_height_of_isPath hp
        rw [height_finiteTree] at hlen
        have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp_nil
        have hr0 : r.1 = 0 := by
          by_contra hne
          have hgt : secondLeaf a < copy 0 r [] hp := by
            rw [secondLeaf, lt_copy_iff_of_eq]
            exact Or.inl (Nat.pos_of_ne_zero hne)
          exact not_le_of_gt hgt hu
        have hr : r = ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩ := Fin.ext hr0
        subst hr
        exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact leaf0_le _
      · exact (supernode_lt_copy 0 _ _ _).le
      · exact le_rfl
  rw [SkeletonNode.cumWeight, hset]
  have h1 : (leaf0 : SkeletonNode a) ∉
      ({.supernode 0, secondLeaf a} : Finset (SkeletonNode a)) := by
    simp [secondLeaf]
  have h2 : (.supernode 0 : SkeletonNode a) ≠ secondLeaf a := by simp [secondLeaf]
  rw [Finset.sum_insert h1, Finset.sum_pair h2, nodeWeight_of_not_isSupernode s (by simp),
    nodeWeight_supernode, nodeWeight_of_not_isSupernode s (by simp [secondLeaf])]
  omega

/-- Leaf-counting function `L_{T,s}(n)`: number of leaves in `T^{(s)}` with label at most `n`. -/
def leafCount (a : LinearRecSpec) (s n : ℕ) : ℕ :=
  ((prefixNodes a n).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n)).card

/-- `leafCount a s n` agrees with filtering any prefix `prefixNodes a N` whenever
`n < (special a (N + 1)).cumWeight a s`. -/
theorem leafCount_eq_filter_prefixNodes_of_lt (a : LinearRecSpec) (s : ℕ) {N n : ℕ}
    (hN : n < (special a (N + 1)).cumWeight a s) :
    leafCount a s n =
      ((prefixNodes a N).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n)).card := by
  rw [leafCount]
  congr 1
  ext v
  simp only [Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
  constructor
  · rintro ⟨_, hvl, hvc⟩
    have hlt : v.subskeletonIndex < N + 1 := by
      by_contra hge
      have hsp := cumWeight_mono a s (special_le_of_subskeletonIndex_ge (Nat.le_of_not_gt hge))
      omega
    exact ⟨Nat.lt_succ_iff.mp hlt, hvl, hvc⟩
  · rintro ⟨_, hvl, hvc⟩
    exact ⟨(subskeletonIndex_le_cumWeight a s v).trans hvc, hvl, hvc⟩

/-- Unbounded set-cardinality characterization of `leafCount a s n`. -/
theorem leafCount_eq_ncard (a : LinearRecSpec) (s n : ℕ) :
    leafCount a s n = Set.ncard { v : SkeletonNode a | v.isLeaf ∧ v.cumWeight a s ≤ n } := by
  have hset :
      ({ v : SkeletonNode a | v.isLeaf ∧ v.cumWeight a s ≤ n } : Set (SkeletonNode a)) =
        ↑((prefixNodes a n).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      mem_prefixNodes_iff]
    exact ⟨fun ⟨hl, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s v).trans hc, hl, hc⟩,
      fun ⟨_, hl, hc⟩ ↦ ⟨hl, hc⟩⟩
  rw [leafCount, hset, Set.ncard_coe_finset]

@[simp]
theorem leafCount_zero (a : LinearRecSpec) (s : ℕ) : leafCount a s 0 = 0 := by
  rw [leafCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨_, hc⟩
  have h0 := cumWeight_mono a s (leaf0_le v)
  rw [cumWeight_leaf0] at h0
  omega

/-- Initial plateau of `L_{T,s}(n)`: `L_{T,s}(n) = 1` for `1 ≤ n ≤ s + 1`. -/
theorem leafCount_init (a : LinearRecSpec) (s : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hns : n ≤ s + 1) :
    leafCount a s n = 1 := by
  have hset :
      (prefixNodes a n).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n) = {.leaf0} := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hvl, hvc⟩
      by_contra hne
      have hge : secondLeaf a ≤ v := by
        cases v with
        | leaf0 => exact absurd rfl hne
        | supernode => simp at hvl
        | copy m r p hp =>
          rcases eq_or_lt_of_le (Nat.zero_le m) with hm | hm
          · subst hm
            have hlen := length_le_height_of_isPath hp
            rw [height_finiteTree] at hlen
            have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp_nil
            by_cases hr : r.1 = 0
            · have : r = ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩ := Fin.ext hr
              subst this; exact le_rfl
            · rw [secondLeaf]; exact (lt_copy_iff_of_eq.mpr (Or.inl (Nat.pos_of_ne_zero hr))).le
          · exact (lt_of_subskeletonIndex_lt (by simpa [secondLeaf] using hm)).le
      have hcw := cumWeight_mono a s hge
      rw [cumWeight_secondLeaf] at hcw
      omega
    · rintro rfl
      refine ⟨Nat.zero_le n, trivial, ?_⟩
      rw [cumWeight_leaf0]; exact hn1
  rw [leafCount, hset, Finset.card_singleton]

/-- At `n = s + 2`, `L_{T,s}(s + 2) = 2`. -/
theorem leafCount_s_add_two (a : LinearRecSpec) (s : ℕ) : leafCount a s (s + 2) = 2 := by
  have hset :
      (prefixNodes a (s + 2)).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ s + 2) =
        {.leaf0, secondLeaf a} := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hvl, hvc⟩
      by_cases h0 : v = .leaf0
      · exact Or.inl h0
      · by_cases h1 : v = secondLeaf a
        · exact Or.inr h1
        · exfalso
          have hgt : secondLeaf a < v := by
            cases v with
            | leaf0 => exact absurd rfl h0
            | supernode => simp at hvl
            | copy m r p hp =>
              rcases eq_or_lt_of_le (Nat.zero_le m) with hm | hm
              · subst hm
                have hlen := length_le_height_of_isPath hp
                rw [height_finiteTree] at hlen
                have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hp_nil
                have hr : r.1 ≠ 0 := fun hr0 ↦ h1 (by
                  have : r = ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩ := Fin.ext hr0
                  subst this; rfl)
                rw [secondLeaf]; exact lt_copy_iff_of_eq.mpr (Or.inl (Nat.pos_of_ne_zero hr))
              · exact lt_of_subskeletonIndex_lt (by simpa [secondLeaf] using hm)
          have hns : ¬ v.isSupernode := by cases v <;> simp at hvl ⊢
          have hlt := cumWeight_lt_of_lt_of_not_isSupernode a s hgt hns
          rw [cumWeight_secondLeaf] at hlt
          omega
    · rintro (rfl | rfl)
      · exact ⟨Nat.zero_le _, trivial, by rw [cumWeight_leaf0]; omega⟩
      · exact ⟨by simp [secondLeaf], by simp [secondLeaf], by rw [cumWeight_secondLeaf]⟩
  rw [leafCount, hset, Finset.card_pair (by simp [secondLeaf])]

/-- For every linear recurrence specification `a` and shift `s : ℕ`, the leaf-counting sequence
`n ↦ leafCount a s n` is a slow sequence (`TreeStuff.tex`, line 237). -/
theorem leafCount_isSlowSeq (a : LinearRecSpec) (s : ℕ) : IsSlowSeq (leafCount a s) := by
  refine ⟨leafCount_init a s le_rfl (by omega), fun n _ ↦ ?_⟩
  set S₀ := (prefixNodes a n).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n)
  set S₁ := (prefixNodes a (n + 1)).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n + 1)
  have hsub : S₀ ⊆ S₁ := by
    intro v hv
    simp only [S₀, S₁, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff] at hv ⊢
    exact ⟨hv.1.trans (Nat.le_succ n), hv.2.1, hv.2.2.trans (Nat.le_succ n)⟩
  have hdiff_sub : (S₁ \ S₀).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_sdiff, S₁, S₀, Finset.mem_filter, List.mem_toFinset,
      mem_prefixNodes_iff, not_and] at hu hv
    have hu_eq : u.cumWeight a s = n + 1 := by
      by_contra hne
      have hle : u.cumWeight a s ≤ n := by omega
      exact hu.2 ((subskeletonIndex_le_cumWeight a s u).trans hle) hu.1.2.1 hle
    have hv_eq : v.cumWeight a s = n + 1 := by
      by_contra hne
      have hle : v.cumWeight a s ≤ n := by omega
      exact hv.2 ((subskeletonIndex_le_cumWeight a s v).trans hle) hv.1.2.1 hle
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hns : ¬ v.isSupernode := by cases v <;> simp at hv ⊢
      have := cumWeight_lt_of_lt_of_not_isSupernode a s hlt hns
      omega
    · rfl
    · have hns : ¬ u.isSupernode := by cases u <;> simp at hu ⊢
      have := cumWeight_lt_of_lt_of_not_isSupernode a s hgt hns
      omega
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  change (S₁ \ S₀).card + leafCount a s n = leafCount a s (n + 1) at hcard
  omega

/-- For `n ≥ s + 1`, `leafCount a s n ≤ n - s`. -/
theorem leafCount_le_sub (a : LinearRecSpec) (s : ℕ) {n : ℕ} (hn : s + 1 ≤ n) :
    leafCount a s n ≤ n - s := by
  induction n, hn using Nat.le_induction with
  | base => rw [leafCount_init a s (by omega) le_rfl]; omega
  | succ k hk ih =>
    have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 s) hk
    have hstep := (leafCount_isSlowSeq a s).step hk1
    rcases hstep with h | h
    · rw [h]; exact ih.trans (Nat.sub_le_sub_right (Nat.le_succ k) s)
    · rw [h]
      have h1 : leafCount a s k + 1 ≤ (k - s) + 1 := Nat.add_le_add_right ih 1
      have hk_ge : s ≤ k := Nat.le_trans (Nat.le_succ s) hk
      exact h1.trans_eq (Nat.sub_add_comm hk_ge).symm

private theorem cumWeight_eq_listSum (a : LinearRecSpec) (s : ℕ) (v : SkeletonNode a) :
    v.cumWeight a s =
      (((prefixNodes a v.subskeletonIndex).filter (fun u ↦ decide (u ≤ v))).map
        (nodeWeight s)).sum := by
  have hnd : ((prefixNodes a v.subskeletonIndex).filter (fun u ↦ decide (u ≤ v))).Nodup :=
    (nodup_prefixNodes a v.subskeletonIndex).filter _
  rw [SkeletonNode.cumWeight, SkeletonNode.nodesBelow]
  have hfin : (prefixNodes a v.subskeletonIndex).toFinset.filter (· ≤ v) =
      ((prefixNodes a v.subskeletonIndex).filter (fun u ↦ decide (u ≤ v))).toFinset := by
    ext u; simp
  rw [hfin, List.sum_toFinset _ hnd]

private theorem leafCount_eq_listLength_of_lt (a : LinearRecSpec) (s : ℕ) {N n : ℕ}
    (hN : n < (special a (N + 1)).cumWeight a s) :
    leafCount a s n =
      ((prefixNodes a N).filter (fun v ↦
        decide (v.isLeaf ∧ v.cumWeight a s ≤ n))).length := by
  rw [leafCount_eq_filter_prefixNodes_of_lt a s hN]
  have hnd : ((prefixNodes a N).filter (fun v ↦ decide (v.isLeaf ∧ v.cumWeight a s ≤ n))).Nodup :=
    (nodup_prefixNodes a N).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v; simp

/-- Benchmark checks on `LinearRecSpec.conolly` for `s = 2` (`TreeStuff.tex`, line 237):
`L_{T,2}(8) = 3` and `L_{T,2}(30) = 12`. -/
theorem leafCount_conolly_checks :
    leafCount LinearRecSpec.conolly 2 8 = 3 ∧
      leafCount LinearRecSpec.conolly 2 30 = 12 := by
  have hsp3 : 8 < (special LinearRecSpec.conolly 3).cumWeight LinearRecSpec.conolly 2 := by
    rw [cumWeight_eq_listSum]; decide
  have hsp5 : 30 < (special LinearRecSpec.conolly 5).cumWeight LinearRecSpec.conolly 2 := by
    rw [cumWeight_eq_listSum]; decide
  rw [leafCount_eq_listLength_of_lt LinearRecSpec.conolly 2 hsp3,
    leafCount_eq_listLength_of_lt LinearRecSpec.conolly 2 hsp5]
  simp only [cumWeight_eq_listSum]
  decide

end Labeling

/-! ### 2. Type-`ℓ` Leaf Counting and Pruning Bijections -/

section PruningBijections

variable {a : LinearRecSpec}

/-- Number of Type-`ℓ` leaves in `T^{(s)}` with label at most `n` (`L_{T,s,ℓ}(n)`). -/
def leafCountOfType (a : LinearRecSpec) (s l n : ℕ) : ℕ :=
  ((prefixNodes a n).toFinset.filter
    (fun v ↦ v.isLeaf ∧ v.nodeType = l ∧ v.cumWeight a s ≤ n)).card

/-- Partition identity `L_{T,s}(n) = ∑_{ℓ=0}^{Λ-1} L_{T,s,ℓ}(n)`. -/
theorem leafCount_eq_sum_leafCountOfType (a : LinearRecSpec) (s n : ℕ) :
    leafCount a s n = ∑ l ∈ Finset.range a.totalLambda, leafCountOfType a s l n := by
  rw [leafCount]
  set S := (prefixNodes a n).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ n)
  have hmaps : ∀ v ∈ S, v.nodeType ∈ Finset.range a.totalLambda :=
    fun v _ ↦ Finset.mem_range.mpr (nodeType_lt_totalLambda v)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [leafCountOfType]
  congr 1
  ext v
  simp only [S, Finset.mem_filter, List.mem_toFinset]
  tauto

private theorem cumWeight_eq_nonleaf_add_leavesLt (a : LinearRecSpec) (s : ℕ)
    {u : SkeletonNode a} (hu : ¬ u.isLeaf) :
    u.cumWeight a s = u.nonleafCumWeight a s + (u.leavesLt a).card := by
  have hpart : u.nodesBelow a =
      (u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf) ∪ u.leavesLt a := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, mem_leavesLt, mem_nodesBelow]
    constructor
    · intro hx
      by_cases hxl : x.isLeaf
      · exact Or.inr ⟨lt_of_le_of_ne hx (fun heq ↦ hu (heq ▸ hxl)), hxl⟩
      · exact Or.inl ⟨hx, hxl⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> [exact hx; exact hx.le]
  have hdisj : Disjoint ((u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf)) (u.leavesLt a) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx1).2 ((mem_leavesLt x u).mp hx2).2
  have hsum_l : ∑ x ∈ u.leavesLt a, x.nodeWeight s = (u.leavesLt a).card := by
    have : ∑ x ∈ u.leavesLt a, x.nodeWeight s = ∑ _ ∈ u.leavesLt a, 1 :=
      Finset.sum_congr rfl fun x hx ↦ nodeWeight_of_not_isSupernode s
        (by cases x <;> simp at hx ⊢)
    rw [this]; simp
  rw [SkeletonNode.cumWeight, hpart, Finset.sum_union hdisj, SkeletonNode.nonleafCumWeight, hsum_l]

/-- Weight relation under `unpruneNode` (`TreeStuff.tex`, lines 325 and 521):
`(unpruneNode a w).cumWeight a s + 1 = w.cumWeight a s + s + ((unpruneNode a w).leavesLt a).card`.
-/
theorem cumWeight_unpruneNode (a : LinearRecSpec) (s : ℕ) (w : SkeletonNode a) :
    (unpruneNode a w).cumWeight a s + 1 =
      w.cumWeight a s + s + ((unpruneNode a w).leavesLt a).card := by
  set B := (unpruneNode a w).nodesBelow a
  have hB_part : B = (unpruneNode a w).leavesLt a ∪
      insert (.supernode 0 : SkeletonNode a)
        (B.filter (fun x ↦ ¬ x.isLeaf ∧ x ≠ .supernode 0)) := by
    ext x
    simp only [B, Finset.mem_union, mem_leavesLt, Finset.mem_insert, Finset.mem_filter,
      mem_nodesBelow]
    constructor
    · intro hx
      by_cases hxl : x.isLeaf
      · exact Or.inl ⟨lt_of_le_of_ne hx (fun heq ↦ not_isLeaf_unpruneNode a w (heq ▸ hxl)), hxl⟩
      · by_cases hxs : x = .supernode 0
        · exact Or.inr (Or.inl hxs)
        · exact Or.inr (Or.inr ⟨hx, hxl, hxs⟩)
    · rintro (⟨hlt, _⟩ | rfl | ⟨hx, _, _⟩)
      · exact hlt.le
      · exact (unpruneNode_le_iff .leaf0 w).mpr (leaf0_le w)
      · exact hx
  have hdisj1 : Disjoint ((unpruneNode a w).leavesLt a)
      (insert (.supernode 0 : SkeletonNode a)
        (B.filter (fun x ↦ ¬ x.isLeaf ∧ x ≠ .supernode 0))) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rw [mem_leavesLt] at hx
    rw [Finset.mem_insert, Finset.mem_filter] at hmem
    rcases hmem with rfl | ⟨_, hnl, _⟩
    · simp at hx
    · exact hnl hx.2
  have hnot_sp : (.supernode 0 : SkeletonNode a) ∉
      B.filter (fun x ↦ ¬ x.isLeaf ∧ x ≠ .supernode 0) := by
    simp
  have hsum_leaves :
      ∑ x ∈ (unpruneNode a w).leavesLt a, x.nodeWeight s =
        ((unpruneNode a w).leavesLt a).card := by
    have heq : ∑ x ∈ (unpruneNode a w).leavesLt a, x.nodeWeight s =
        ∑ _ ∈ (unpruneNode a w).leavesLt a, 1 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mem_leavesLt] at hx
      exact nodeWeight_of_not_isSupernode s (by cases x <;> simp at hx ⊢)
    rw [heq]; simp
  have hsum_bij :
      ∑ z ∈ (w.nodesBelow a).erase .leaf0, z.nodeWeight s =
        ∑ x ∈ B.filter (fun x ↦ ¬ x.isLeaf ∧ x ≠ .supernode 0), x.nodeWeight s := by
    refine Finset.sum_bij (fun z _ ↦ unpruneNode a z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_erase, mem_nodesBelow] at hz
      rw [Finset.mem_filter]
      refine ⟨(mem_nodesBelow _ _).mpr ((unpruneNode_le_iff z w).mpr hz.2),
        not_isLeaf_unpruneNode a z, fun heq ↦ ?_⟩
      have h2 := congrArg (pruneNode a) heq
      simp only [pruneNode_unpruneNode, pruneNode_supernode_zero] at h2
      exact hz.1 h2
    · intro z₁ _ z₂ _ h
      have := congrArg (pruneNode a) h
      simpa only [pruneNode_unpruneNode] using this
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨pruneNode a x, Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩, unpruneNode_pruneNode hx.2.1⟩
      · have := congrArg (unpruneNode a) heq
        rw [unpruneNode_pruneNode hx.2.1, unpruneNode_leaf0] at this
        exact hx.2.2 this
      · rw [mem_nodesBelow, ← unpruneNode_le_iff, unpruneNode_pruneNode hx.2.1]
        exact (mem_nodesBelow x (unpruneNode a w)).mp hx.1
    · intro z hz
      have hne : z ≠ .leaf0 := (Finset.mem_erase.mp hz).1
      cases z with
      | leaf0 => exact absurd rfl hne
      | supernode => simp
      | copy => simp
  have hsum_erase :
      ∑ z ∈ (w.nodesBelow a).erase .leaf0, z.nodeWeight s + 1 = w.cumWeight a s := by
    have hmem : (.leaf0 : SkeletonNode a) ∈ w.nodesBelow a :=
      (mem_nodesBelow .leaf0 w).mpr (leaf0_le w)
    have hadd := Finset.add_sum_erase (w.nodesBelow a) (SkeletonNode.nodeWeight s) hmem
    rw [nodeWeight_of_not_isSupernode s (by simp)] at hadd
    change 1 + ∑ z ∈ (w.nodesBelow a).erase .leaf0, z.nodeWeight s = w.cumWeight a s at hadd
    omega
  rw [SkeletonNode.cumWeight]
  change ∑ x ∈ B, x.nodeWeight s + 1 = _
  rw [hB_part, Finset.sum_union hdisj1, Finset.sum_insert hnot_sp, hsum_leaves, ← hsum_bij,
    nodeWeight_supernode]
  omega

private theorem cumWeight_eq_filter_leaf_add_nonleaf (a : LinearRecSpec) (s : ℕ)
    (w : SkeletonNode a) :
    w.cumWeight a s =
      ∑ x ∈ (w.nodesBelow a).filter (fun x ↦ x.isLeaf), x.nodeWeight s +
        ∑ x ∈ (w.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf), x.nodeWeight s := by
  simpa only [SkeletonNode.cumWeight] using
    (Finset.sum_filter_add_sum_filter_not (w.nodesBelow a) (fun x ↦ x.isLeaf)
      (SkeletonNode.nodeWeight s)).symm

private theorem nonleafCumWeight_le_iff_aux (a : LinearRecSpec) (s n : ℕ) (hn : 1 ≤ n)
    {u : SkeletonNode a} (hu : u.isRegular) (hge : n ≤ u.cumWeight a s)
    (hle : u.nonleafCumWeight a s + leafCount a s (n - 1) ≤ n - 1) : False := by
  set A := (prefixNodes a (n - 1)).toFinset.filter (fun w ↦ w.isLeaf ∧ w.cumWeight a s ≤ n - 1)
  have hA_mem : ∀ w, w ∈ A ↔ w.isLeaf ∧ w.cumWeight a s ≤ n - 1 := fun w ↦ by
    simp only [A, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hl, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s w).trans hc, hl, hc⟩⟩
  have hA_card : A.card = leafCount a s (n - 1) := rfl
  have hcw_eq := cumWeight_eq_nonleaf_add_leavesLt a s hu.1
  by_cases hsub : u.leavesLt a ⊆ A
  · have hle_card : (u.leavesLt a).card ≤ A.card := Finset.card_le_card hsub
    have : n ≤ u.nonleafCumWeight a s + A.card := by omega
    omega
  · have hB_ne : ((u.leavesLt a).filter (fun w ↦ n ≤ w.cumWeight a s)).Nonempty := by
      obtain ⟨w, hwu, hwn⟩ := Finset.not_subset.mp hsub
      refine ⟨w, Finset.mem_filter.mpr ⟨hwu, ?_⟩⟩
      have hwl := ((mem_leavesLt w u).mp hwu).2
      by_contra hlt
      exact hwn ((hA_mem w).mpr ⟨hwl, by omega⟩)
    set w₀ := ((u.leavesLt a).filter (fun w ↦ n ≤ w.cumWeight a s)).min' hB_ne
    have hw₀_mem := Finset.min'_mem _ hB_ne
    have hw₀_lt : w₀ < u := ((mem_leavesLt w₀ u).mp (Finset.mem_filter.mp hw₀_mem).1).1
    have hw₀_cw : n ≤ w₀.cumWeight a s := (Finset.mem_filter.mp hw₀_mem).2
    have hw₀_leaf : w₀.isLeaf := ((mem_leavesLt w₀ u).mp (Finset.mem_filter.mp hw₀_mem).1).2
    have hw₀_ns : ¬ w₀.isSupernode := by
      rcases hw₀_eq : w₀ with _ | m | _
      · simp
      · rw [hw₀_eq, isLeaf_supernode] at hw₀_leaf; exact False.elim hw₀_leaf
      · simp
    have hsub_l : (w₀.nodesBelow a).filter (fun x ↦ x.isLeaf) ⊆ insert w₀ A := by
      intro x hx
      rw [Finset.mem_filter, mem_nodesBelow] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [hA_mem]
        refine ⟨hx.2, ?_⟩
        by_contra hge_n
        have hmemB : x ∈ (u.leavesLt a).filter (fun w ↦ n ≤ w.cumWeight a s) :=
          Finset.mem_filter.mpr ⟨(mem_leavesLt x u).mpr ⟨hlt.trans hw₀_lt, hx.2⟩, by omega⟩
        exact not_le_of_gt hlt (Finset.min'_le _ x hmemB)
    have hsub_nl : (w₀.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf) ⊆
        ((u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf)).erase u := by
      intro x hx
      rw [Finset.mem_filter, mem_nodesBelow] at hx
      have hlt_u : x < u := hx.1.trans_lt hw₀_lt
      exact Finset.mem_erase.mpr ⟨hlt_u.ne, Finset.mem_filter.mpr
        ⟨(mem_nodesBelow x u).mpr hlt_u.le, hx.2⟩⟩
    have hsum_l1 :
        ∑ x ∈ (w₀.nodesBelow a).filter (fun x ↦ x.isLeaf), x.nodeWeight s ≤
          ∑ x ∈ insert w₀ A, x.nodeWeight s :=
      Finset.sum_le_sum_of_subset hsub_l
    have hsum_ins : ∑ x ∈ insert w₀ A, x.nodeWeight s ≤ A.card + 1 := by
      have hsum_le : ∑ x ∈ insert w₀ A, x.nodeWeight s = (insert w₀ A).card := by
        have : ∑ x ∈ insert w₀ A, x.nodeWeight s = ∑ _ ∈ insert w₀ A, 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ nodeWeight_of_not_isSupernode s ?_
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact hw₀_ns
          · have hxl := ((hA_mem x).mp hxA).1
            cases x <;> simp at hxl ⊢
        rw [this]; simp
      exact hsum_le.le.trans (Finset.card_insert_le _ _)
    have hsum_nl1 :
        ∑ x ∈ (w₀.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf), x.nodeWeight s ≤
          ∑ x ∈ ((u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf)).erase u, x.nodeWeight s :=
      Finset.sum_le_sum_of_subset hsub_nl
    have hu_mem_nl : u ∈ (u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf) :=
      Finset.mem_filter.mpr ⟨(mem_nodesBelow u u).mpr le_rfl, hu.1⟩
    have hnl_eq := Finset.add_sum_erase ((u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf))
      (SkeletonNode.nodeWeight s) hu_mem_nl
    rw [nodeWeight_of_not_isSupernode s hu.2] at hnl_eq
    have hnl_eq' :
        ∑ x ∈ ((u.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf)).erase u, x.nodeWeight s + 1 =
          u.nonleafCumWeight a s := by
      rw [Nat.add_comm]
      exact hnl_eq
    have hcw_w0 := cumWeight_eq_filter_leaf_add_nonleaf a s w₀
    set sum_l : ℕ := ∑ x ∈ (w₀.nodesBelow a).filter (fun x ↦ x.isLeaf), x.nodeWeight s
    set sum_nl : ℕ := ∑ x ∈ (w₀.nodesBelow a).filter (fun x ↦ ¬ x.isLeaf), x.nodeWeight s
    have hcw_w0' : w₀.cumWeight a s = sum_l + sum_nl := hcw_w0
    have h1 : sum_l ≤ A.card + 1 := hsum_l1.trans hsum_ins
    have h2 : sum_nl + 1 ≤ u.nonleafCumWeight a s :=
      (Nat.add_le_add_right hsum_nl1 1).trans_eq hnl_eq'
    have h3 : n ≤ A.card + u.nonleafCumWeight a s := by
      have : n ≤ sum_l + sum_nl := hw₀_cw.trans_eq hcw_w0'
      omega
    have h4 : u.nonleafCumWeight a s + A.card ≤ n - 1 := by
      rw [hA_card]; exact hle
    omega

/-- Non-leaf cumulative weight invariant for regular nodes `u`:
`u.cumWeight a s ≤ n - 1 ↔ u.nonleafCumWeight a s + leafCount a s (n - 1) ≤ n - 1`. -/
theorem nonleafCumWeight_le_iff_cumWeight_le (a : LinearRecSpec) (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {u : SkeletonNode a} (hu : u.isRegular) :
    u.cumWeight a s ≤ n - 1 ↔ u.nonleafCumWeight a s + leafCount a s (n - 1) ≤ n - 1 := by
  set A := (prefixNodes a (n - 1)).toFinset.filter (fun w ↦ w.isLeaf ∧ w.cumWeight a s ≤ n - 1)
  have hA_mem : ∀ w, w ∈ A ↔ w.isLeaf ∧ w.cumWeight a s ≤ n - 1 := fun w ↦ by
    simp only [A, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hl, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s w).trans hc, hl, hc⟩⟩
  have hA_card : A.card = leafCount a s (n - 1) := rfl
  rw [← hA_card]
  have hcw_eq := cumWeight_eq_nonleaf_add_leavesLt a s hu.1
  set A₁ := A.filter (· < u)
  set A₂ := A.filter (u < ·)
  have hA_part : A = A₁ ∪ A₂ := by
    ext w
    simp only [Finset.mem_union, A₁, A₂, Finset.mem_filter]
    constructor
    · intro hw
      rcases lt_trichotomy w u with hlt | rfl | hgt
      · exact Or.inl ⟨hw, hlt⟩
      · exact absurd ((hA_mem w).mp hw).1 hu.1
      · exact Or.inr ⟨hw, hgt⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA_split : A.card = A₁.card + A₂.card := by
    rw [hA_part, Finset.card_union_of_disjoint hA_disj]
  constructor
  · intro hle
    have hA₁_eq : A₁ = u.leavesLt a := by
      ext w
      simp only [A₁, Finset.mem_filter, hA_mem, mem_leavesLt]
      constructor
      · rintro ⟨⟨hwl, _⟩, hlt⟩; exact ⟨hlt, hwl⟩
      · rintro ⟨hlt, hwl⟩
        exact ⟨⟨hwl, (cumWeight_lt_of_lt_of_not_isSupernode a s hlt hu.2).le.trans hle⟩, hlt⟩
    rw [hA_split, hA₁_eq]
    by_cases hA₂_ne : A₂.Nonempty
    · set wmax := A₂.max' hA₂_ne
      have hwmax_mem : wmax ∈ A₂ := Finset.max'_mem A₂ hA₂_ne
      have hwmax_cw : wmax.cumWeight a s ≤ n - 1 :=
        ((hA_mem wmax).mp (Finset.mem_filter.mp hwmax_mem).1).2
      have hdisj_u : Disjoint (u.nodesBelow a) A₂ := by
        rw [Finset.disjoint_left]
        intro x hxu hx2
        rw [mem_nodesBelow] at hxu
        exact not_le_of_gt (Finset.mem_filter.mp hx2).2 hxu
      have hsub_max : u.nodesBelow a ∪ A₂ ⊆ wmax.nodesBelow a := by
        intro x hx
        rw [mem_nodesBelow]
        rcases Finset.mem_union.mp hx with hxu | hx2
        · exact ((mem_nodesBelow x u).mp hxu).trans (Finset.mem_filter.mp hwmax_mem).2.le
        · exact Finset.le_max' A₂ x hx2
      have hsum_A₂ : ∑ x ∈ A₂, x.nodeWeight s = A₂.card := by
        have : ∑ x ∈ A₂, x.nodeWeight s = ∑ _ ∈ A₂, 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ nodeWeight_of_not_isSupernode s ?_
          have hxl := ((hA_mem x).mp (Finset.mem_filter.mp hx).1).1
          cases x <;> simp at hxl ⊢
        rw [this]; simp
      have hsum_union : ∑ x ∈ u.nodesBelow a ∪ A₂, x.nodeWeight s ≤ wmax.cumWeight a s :=
        Finset.sum_le_sum_of_subset hsub_max
      rw [Finset.sum_union hdisj_u, hsum_A₂] at hsum_union
      change u.cumWeight a s + A₂.card ≤ wmax.cumWeight a s at hsum_union
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA₂_ne, Finset.card_empty]
      omega
  · intro hle
    by_contra hgt
    rw [hA_card] at hle
    exact nonleafCumWeight_le_iff_aux a s n hn hu (by omega) hle

/-- Predicate for leaves preceded by a run of at least `d` Type-`0` ancestors (or `leaf0`). -/
def IsZeroRunLeaf (a : LinearRecSpec) (d : ℕ) (v : SkeletonNode a) : Prop :=
  v.isLeaf ∧ (v = .leaf0 ∨ d ≤ v.nonTypeZeroDist)

/-- Computable decidability of `IsZeroRunLeaf`. -/
instance instDecidablePredIsZeroRunLeaf (a : LinearRecSpec) (d : ℕ) :
    DecidablePred (IsZeroRunLeaf a d) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- Number of leaves `v` satisfying `IsZeroRunLeaf a d v` with label at most `n` in `T^{(s)}`. -/
def zeroRunLeafCount (a : LinearRecSpec) (s d n : ℕ) : ℕ :=
  ((prefixNodes a n).toFinset.filter (fun v ↦ IsZeroRunLeaf a d v ∧ v.cumWeight a s ≤ n)).card

@[simp]
theorem zeroRunLeafCount_zero (a : LinearRecSpec) (s n : ℕ) :
    zeroRunLeafCount a s 0 n = leafCount a s n := by
  simp [zeroRunLeafCount, leafCount, IsZeroRunLeaf]

private theorem no_node_between_copy_and_child (m : ℕ) (r : Fin (a.totalLambda - 1))
    (p : List ℕ) (i : ℕ) (hp : IsPath (finiteTree a m) p)
    (hpi : IsPath (finiteTree a m) (p ++ [i])) :
    ∀ x : SkeletonNode a,
      copy m r p hp < x → x < copy m r (p ++ [i]) hpi →
        ∃ j < i, ∃ q, ∃ hq : IsPath (finiteTree a m) (p ++ [j] ++ q),
          x = copy m r (p ++ [j] ++ q) hq := by
  intro x h1 h2
  have hx_idx : x.subskeletonIndex = m + 1 :=
    le_antisymm (subskeletonIndex_le_of_le h2.le) (subskeletonIndex_le_of_le h1.le)
  cases x with
  | leaf0 => simp at hx_idx
  | supernode m' =>
    have hm : m' = m := by simp at hx_idx; omega
    subst hm
    exact absurd (supernode_lt_copy m' r p hp) (lt_asymm h1)
  | copy m' r' q hq =>
    have hm : m' = m := by simp at hx_idx; omega
    subst hm
    rw [lt_copy_iff_of_eq] at h1 h2
    have hr : r' = r := by
      rcases h1 with hr1 | ⟨rfl, _⟩
      · rcases h2 with hr2 | ⟨rfl, _⟩
        · exact absurd (lt_trans hr1 hr2) (lt_irrefl _)
        · rfl
      · rfl
    subst hr
    have hcp1 : compareList p q = .lt := by
      rcases h1 with hlt | ⟨_, hcp⟩
      · exact absurd hlt (lt_irrefl _)
      · exact hcp
    have hcp2 : compareList q (p ++ [i]) = .lt := by
      rcases h2 with hlt | ⟨_, hcp⟩
      · exact absurd hlt (lt_irrefl _)
      · exact hcp
    have hrec : ∀ (p q : List ℕ), compareList p q = .lt → compareList q (p ++ [i]) = .lt →
        ∃ j < i, ∃ q', q = p ++ [j] ++ q' := by
      intro p q hc1 hc2
      induction p generalizing q with
      | nil =>
        cases q with
        | nil => simp at hc1
        | cons j q' =>
          simp only [List.nil_append, compareList_cons_cons] at hc2
          rcases lt_trichotomy j i with hji | rfl | hji
          · exact ⟨j, hji, q', rfl⟩
          · rw [Nat.compare_eq_eq.mpr rfl] at hc2; cases q' <;> simp at hc2
          · rw [Nat.compare_eq_gt.mpr hji] at hc2; simp at hc2
      | cons a ps ih =>
        cases q with
        | nil => simp at hc1
        | cons b qs =>
          rw [compareList_cons_cons] at hc1
          rw [List.cons_append, compareList_cons_cons] at hc2
          rcases lt_trichotomy a b with hab | rfl | hab
          · rw [Nat.compare_eq_gt.mpr hab] at hc2; simp at hc2
          · rw [Nat.compare_eq_eq.mpr rfl] at hc1 hc2
            obtain ⟨j, hj, q', rfl⟩ := ih qs hc1 hc2
            exact ⟨j, hj, q', rfl⟩
          · rw [Nat.compare_eq_gt.mpr hab] at hc1; simp at hc1
    obtain ⟨j, hj, q', rfl⟩ := hrec p q hcp1 hcp2
    exact ⟨j, hj, q', hq, rfl⟩

private theorem compareList_append_zero (p : List ℕ) : compareList p (p ++ [0]) = .lt := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, compareList_cons_cons, Nat.compare_eq_eq.mpr rfl]
    exact ih

private theorem nodesBelow_copy_append_zero (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) (hp0 : IsPath (finiteTree a m) (p ++ [0])) :
    (copy m r (p ++ [0]) hp0).nodesBelow a =
      insert (copy m r (p ++ [0]) hp0) ((copy m r p hp).nodesBelow a) := by
  ext x
  simp only [Finset.mem_insert, mem_nodesBelow]
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · apply Or.inr
      by_contra hnot
      have hgt : copy m r p hp < x := lt_of_not_ge hnot
      obtain ⟨j, hj, _⟩ := no_node_between_copy_and_child m r p 0 hp hp0 x hgt hlt
      omega
  · rintro (rfl | hx)
    · exact le_rfl
    · exact hx.trans (lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_zero p⟩)).le

private theorem cumWeight_copy_append_zero (a : LinearRecSpec) (s m : ℕ)
    (r : Fin (a.totalLambda - 1)) (p : List ℕ) (hp : IsPath (finiteTree a m) p)
    (hp0 : IsPath (finiteTree a m) (p ++ [0])) :
    (copy m r (p ++ [0]) hp0).cumWeight a s = (copy m r p hp).cumWeight a s + 1 := by
  have hnot : copy m r (p ++ [0]) hp0 ∉ (copy m r p hp).nodesBelow a := by
    rw [mem_nodesBelow, not_le]
    exact lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_zero p⟩)
  rw [SkeletonNode.cumWeight, nodesBelow_copy_append_zero m r p hp hp0, Finset.sum_insert hnot,
    nodeWeight_of_not_isSupernode s (by simp)]
  change 1 + (copy m r p hp).cumWeight a s = _
  omega

/-- One-step pruning bijection for leaves with a run of `d + 1` trailing Type-`0` ancestors
(`TreeStuff.tex`, lines 327 and 527–529). -/
theorem prune_zeroRunLeaf_card (a : LinearRecSpec) (s d : ℕ) {n : ℕ} (hn : s + 2 ≤ n) :
    zeroRunLeafCount a s (d + 1) n =
      zeroRunLeafCount a s d (n - s - leafCount a s (n - 1)) := by
  set n' := n - s - leafCount a s (n - 1)
  have hle_L := leafCount_le_sub a s (n := n - 1) (by omega)
  have hn'1 : 1 ≤ n' := by omega
  set S₁ := (prefixNodes a n).toFinset.filter
    (fun v ↦ IsZeroRunLeaf a (d + 1) v ∧ v.cumWeight a s ≤ n)
  set S₂ := (prefixNodes a n').toFinset.filter
    (fun w ↦ IsZeroRunLeaf a d w ∧ w.cumWeight a s ≤ n')
  have hS₁ : ∀ v, v ∈ S₁ ↔ IsZeroRunLeaf a (d + 1) v ∧ v.cumWeight a s ≤ n := fun v ↦ by
    simp only [S₁, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hz, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s v).trans hc, hz, hc⟩⟩
  have hS₂ : ∀ w, w ∈ S₂ ↔ IsZeroRunLeaf a d w ∧ w.cumWeight a s ≤ n' := fun w ↦ by
    simp only [S₂, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hz, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s w).trans hc, hz, hc⟩⟩
  refine Finset.card_bij (s := S₁) (t := S₂) (fun v _ ↦ pruneNode a (parent a v)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨⟨hvl, hvz⟩, hvc⟩ := (hS₁ v).mp hv
    rw [hS₂]
    rcases hvz with rfl | hvd
    · refine ⟨⟨trivial, Or.inl rfl⟩, ?_⟩
      rw [parent_leaf0, pruneNode_supernode_zero, cumWeight_leaf0]; exact hn'1
    · cases v with
      | leaf0 =>
        refine ⟨⟨trivial, Or.inl rfl⟩, ?_⟩
        rw [parent_leaf0, pruneNode_supernode_zero, cumWeight_leaf0]; exact hn'1
      | supernode => simp at hvl
      | copy m r p hp =>
        induction p using List.reverseRecOn with
        | nil => simp at hvd
        | append_singleton q idx _ =>
          have hidx0 : idx = 0 := by
            by_contra hne
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
            simp at hvd
          subst hidx0
          have hq_path := isPath_prefix hp
          have hlen_p : q.length + 1 = m := by simpa using hvl
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨q.length, hlen_p.symm⟩
          have hq_m' : IsPath (finiteTree a m') q :=
            (isPath_finiteTree_iff_succ_length_lt q).mpr ⟨hq_path, by omega⟩
          have hpar_eq : pruneNode a (parent a (copy (m' + 1) r (q ++ [0]) hp)) =
              copy m' r q hq_m' := by
            rw [parent_copy_append, pruneNode_copy_succ_of_isPath]
          rw [hpar_eq]
          refine ⟨⟨by simp; omega, Or.inr (by simpa using hvd)⟩, ?_⟩
          have hreg : (copy (m' + 1) r q hq_path).isRegular := ⟨by simp; omega, by simp⟩
          have hcw_v := cumWeight_copy_append_zero a s (m' + 1) r q hq_path hp
          have hcw_u : (copy (m' + 1) r q hq_path).cumWeight a s ≤ n - 1 := by omega
          have hnl := (nonleafCumWeight_le_iff_cumWeight_le a s (by omega) hreg).mp hcw_u
          have hpr := cumWeight_unpruneNode a s (copy m' r q hq_m')
          have hunp : unpruneNode a (copy m' r q hq_m') = copy (m' + 1) r q hq_path := rfl
          rw [hunp] at hpr
          have hnl_eq := cumWeight_eq_nonleaf_add_leavesLt a s hreg.1
          omega
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨⟨hl₁, hz₁⟩, _⟩ := (hS₁ v₁).mp hv₁
    obtain ⟨⟨hl₂, hz₂⟩, _⟩ := (hS₁ v₂).mp hv₂
    have hnp₁ : ¬ (parent a v₁).isLeaf := by
      rw [isLeaf_iff_level_eq_zero, level_parent]; omega
    have hnp₂ : ¬ (parent a v₂).isLeaf := by
      rw [isLeaf_iff_level_eq_zero, level_parent]; omega
    have hpar_eq : parent a v₁ = parent a v₂ := by
      have := congrArg (unpruneNode a) heq
      rwa [unpruneNode_pruneNode hnp₁, unpruneNode_pruneNode hnp₂] at this
    have hv₁_type : v₁.nodeType = 0 := by
      rcases hz₁ with rfl | hvd
      · rfl
      · cases v₁ with
        | leaf0 => rfl
        | supernode => simp at hl₁
        | copy => exact (nonTypeZeroDist_spec (by simp)).2 0 (by omega)
    have hv₂_type : v₂.nodeType = 0 := by
      rcases hz₂ with rfl | hvd
      · rfl
      · cases v₂ with
        | leaf0 => rfl
        | supernode => simp at hl₂
        | copy => exact (nonTypeZeroDist_spec (by simp)).2 0 (by omega)
    have h1 := children_getElem_nodeType v₁
    have h2 := children_getElem_nodeType v₂
    rw [hv₁_type] at h1
    rw [hv₂_type, ← hpar_eq] at h2
    exact Option.some.inj (h1.symm.trans h2)
  · intro w hw
    obtain ⟨⟨hwl, hwz⟩, hwc⟩ := (hS₂ w).mp hw
    cases w with
    | leaf0 =>
      refine ⟨.leaf0, (hS₁ .leaf0).mpr ⟨⟨trivial, Or.inl rfl⟩, by rw [cumWeight_leaf0]; omega⟩,
        by rw [parent_leaf0, pruneNode_supernode_zero]⟩
    | supernode => simp at hwl
    | copy m' r p hp' =>
      have hp_succ := isPath_finiteTree_succ hp'
      have hlen_p : p.length = m' := by simpa using hwl
      have hnl : ¬ (subtreeAt (finiteTree a (m' + 1)) p hp_succ).IsLeaf := by
        rw [isLeaf_subtreeAt_finiteTree_iff]; omega
      have hpos : 0 < (subtreeAt (finiteTree a (m' + 1)) p hp_succ).children.length := by
        rw [children_length_subtreeAt_finiteTree]
        · exact a.bigLambda_pos (Nat.succ_pos _)
        · exact hnl
      have hp0 : IsPath (finiteTree a (m' + 1)) (p ++ [0]) := isPath_append_singleton hp_succ hpos
      have hreg : (copy (m' + 1) r p hp_succ).isRegular := ⟨by simp; omega, by simp⟩
      have hpr := cumWeight_unpruneNode a s (copy m' r p hp')
      have hunp : unpruneNode a (copy m' r p hp') = copy (m' + 1) r p hp_succ := rfl
      rw [hunp] at hpr
      have hnl_eq := cumWeight_eq_nonleaf_add_leavesLt a s hreg.1
      have hnl_le : (copy (m' + 1) r p hp_succ).nonleafCumWeight a s + leafCount a s (n - 1) ≤
          n - 1 := by omega
      have hcw_u := (nonleafCumWeight_le_iff_cumWeight_le a s (by omega) hreg).mpr hnl_le
      have hcw_v : (copy (m' + 1) r (p ++ [0]) hp0).cumWeight a s ≤ n := by
        rw [cumWeight_copy_append_zero a s (m' + 1) r p hp_succ hp0]; omega
      have hz_v : IsZeroRunLeaf a (d + 1) (copy (m' + 1) r (p ++ [0]) hp0) := by
        refine ⟨by simp; omega, Or.inr ?_⟩
        rcases hwz with hbad | hwd
        · simp at hbad
        · simpa using hwd
      refine ⟨copy (m' + 1) r (p ++ [0]) hp0, (hS₁ _).mpr ⟨hz_v, hcw_v⟩, ?_⟩
      rw [parent_copy_append, pruneNode_copy_succ_of_isPath]

/-- Type-`0` leaf-count identity after one pruning (`TreeStuff.tex`, lines 327 and 521). -/
theorem leafCountOfType_zero (a : LinearRecSpec) (s : ℕ) {n : ℕ} (hn : s + 2 ≤ n) :
    leafCountOfType a s 0 n = leafCount a s (n - s - leafCount a s (n - 1)) := by
  have heq : leafCountOfType a s 0 n = zeroRunLeafCount a s 1 n := by
    rw [leafCountOfType, zeroRunLeafCount]
    congr 1
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    constructor
    · rintro ⟨hvn, hvl, hvt, hvc⟩
      refine ⟨hvn, ⟨hvl, ?_⟩, hvc⟩
      cases v with
      | leaf0 => exact Or.inl rfl
      | supernode => simp at hvl
      | copy m r p hp =>
        induction p using List.reverseRecOn with
        | nil => simp at hvt
        | append_singleton q idx _ =>
          have hidx0 : idx = 0 := by simpa using hvt
          subst hidx0
          exact Or.inr (by simp)
    · rintro ⟨hvn, ⟨hvl, hz⟩, hvc⟩
      refine ⟨hvn, hvl, ?_, hvc⟩
      rcases hz with rfl | h1
      · rfl
      · cases v with
        | leaf0 => rfl
        | supernode => simp at hvl
        | copy => exact (nonTypeZeroDist_spec (by simp)).2 0 (by omega)
  rw [heq, prune_zeroRunLeaf_card a s 0 hn, zeroRunLeafCount_zero]

private theorem compareList_append_succ (p : List ℕ) (i : ℕ) :
    compareList (p ++ [i]) (p ++ [i + 1]) = .lt := by
  induction p with
  | nil => simp [Nat.compare_eq_lt.mpr (Nat.lt_succ_self i)]
  | cons y ys ih =>
    rw [List.cons_append, List.cons_append, compareList_cons_cons, Nat.compare_eq_eq.mpr rfl]
    exact ih

private theorem compareList_append_lt {p : List ℕ} {j i : ℕ} (hji : j < i) (q : List ℕ) :
    compareList (p ++ [j] ++ q) (p ++ [i]) = .lt := by
  induction p with
  | nil => simp [Nat.compare_eq_lt.mpr hji]
  | cons y ys ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, compareList_cons_cons,
      Nat.compare_eq_eq.mpr rfl]
    exact ih

private theorem compareList_append_self (p : List ℕ) (x : ℕ) :
    compareList p (p ++ [x]) = .lt := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append, compareList_cons_cons, Nat.compare_eq_eq.mpr rfl]
    exact ih

private theorem nodesBelow_copy_append_succ (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (i : ℕ) (hpi : IsPath (finiteTree a m) (p ++ [i]))
    (hpi1 : IsPath (finiteTree a m) (p ++ [i + 1]))
    (hleaf : (p ++ [i]).length = m) :
    (copy m r (p ++ [i + 1]) hpi1).nodesBelow a =
      insert (copy m r (p ++ [i + 1]) hpi1) ((copy m r (p ++ [i]) hpi).nodesBelow a) := by
  ext x
  simp only [Finset.mem_insert, mem_nodesBelow]
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · apply Or.inr
      by_contra hnot
      have hgt : copy m r (p ++ [i]) hpi < x := lt_of_not_ge hnot
      have hpp := isPath_prefix hpi
      have hgt' : copy m r p hpp < x :=
        lt_trans (lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_self p i⟩)) hgt
      obtain ⟨j, hj, q, hq, rfl⟩ := no_node_between_copy_and_child m r p (i + 1) hpp hpi1 x hgt' hlt
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hji | hji
      · have hlt_i : copy m r (p ++ [j] ++ q) hq < copy m r (p ++ [i]) hpi :=
          lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_lt hji q⟩)
        exact not_lt_of_gt hgt hlt_i
      · have hq_len := length_le_height_of_isPath hq
        rw [height_finiteTree, List.length_append, List.length_append, List.length_singleton]
          at hq_len
        have hleaf_len : p.length + 1 = m := by simpa using hleaf
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hne : copy m r (p ++ [j] ++ q) hq = copy m r (p ++ [i]) hpi := by
          congr 1; simp [hji, hq0]
        rw [hne] at hgt
        exact lt_irrefl _ hgt
  · rintro (rfl | hx)
    · exact le_rfl
    · exact hx.trans (lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_succ p i⟩)).le

private theorem cumWeight_copy_append_of_length (a : LinearRecSpec) (s m : ℕ)
    (r : Fin (a.totalLambda - 1)) (p : List ℕ) (hlen : p.length + 1 = m) :
    ∀ (l : ℕ) (hp0 : IsPath (finiteTree a m) (p ++ [0]))
      (hpl : IsPath (finiteTree a m) (p ++ [l])),
      (copy m r (p ++ [l]) hpl).cumWeight a s = (copy m r (p ++ [0]) hp0).cumWeight a s + l
  | 0, hp0, hpl => by
    have : copy m r (p ++ [0]) hpl = copy m r (p ++ [0]) hp0 := rfl
    rw [this]; simp
  | l + 1, hp0, hpl => by
    have hpp := isPath_prefix hpl
    have hlt_c : l + 1 < (subtreeAt (finiteTree a m) p hpp).children.length :=
      (lt_children_length_of_isPath_append_singleton hpl).2
    have hpl' : IsPath (finiteTree a m) (p ++ [l]) :=
      isPath_append_singleton hpp (Nat.lt_of_succ_lt hlt_c)
    have hnot : copy m r (p ++ [l + 1]) hpl ∉ (copy m r (p ++ [l]) hpl').nodesBelow a := by
      rw [mem_nodesBelow, not_le]
      exact lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_append_succ p l⟩)
    rw [SkeletonNode.cumWeight, nodesBelow_copy_append_succ m r p l hpl' hpl (by simp [hlen]),
      Finset.sum_insert hnot, nodeWeight_of_not_isSupernode s (by simp)]
    change 1 + (copy m r (p ++ [l]) hpl').cumWeight a s = _
    rw [cumWeight_copy_append_of_length a s m r p hlen l hp0 hpl']
    omega

private theorem cumWeight_copy_zero_nil_eq (a : LinearRecSpec) (s : ℕ)
    (r : Fin (a.totalLambda - 1)) :
    (copy 0 r [] (isPath_nil _)).cumWeight a s = 1 + s + (r.1 + 1) := by
  induction hk : r.1 generalizing r with
  | zero =>
    have hreq : r = ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩ := Fin.ext hk
    subst hreq
    have hsec := cumWeight_secondLeaf a s
    change (copy 0 ⟨0, _⟩ [] (isPath_nil _)).cumWeight a s = s + 2 at hsec
    omega
  | succ k ih =>
    let r' : Fin (a.totalLambda - 1) := ⟨k, by omega⟩
    have hset : (copy 0 r [] (isPath_nil _)).nodesBelow a =
        insert (copy 0 r [] (isPath_nil _)) ((copy 0 r' [] (isPath_nil _)).nodesBelow a) := by
      ext x
      simp only [Finset.mem_insert, mem_nodesBelow]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact Or.inl rfl
        · apply Or.inr
          have hidx := subskeletonIndex_le_of_le hlt.le
          cases x with
          | leaf0 => exact leaf0_le _
          | supernode m =>
            simp only [subskeletonIndex_supernode, subskeletonIndex_copy] at hidx
            have hm : m = 0 := by omega
            subst hm
            exact (supernode_lt_copy 0 r' [] (isPath_nil _)).le
          | copy m rx px hpx =>
            simp only [subskeletonIndex_copy] at hidx
            have hm : m = 0 := by omega
            subst hm
            have hlen := length_le_height_of_isPath hpx
            rw [height_finiteTree] at hlen
            have hpx_nil : px = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hpx_nil
            rw [lt_copy_iff_of_eq] at hlt
            rcases hlt with hrx | ⟨rfl, hcp⟩
            · rw [hk] at hrx
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrx) with hlt' | heq'
              · exact (lt_copy_iff_of_eq.mpr (Or.inl hlt')).le
              · have : rx = r' := Fin.ext heq'; subst this; exact le_rfl
            · simp at hcp
      · rintro (rfl | hx)
        · exact le_rfl
        · exact hx.trans (lt_copy_iff_of_eq.mpr (Or.inl (by simp [r', hk]))).le
    have hnot : copy 0 r [] (isPath_nil _) ∉ (copy 0 r' [] (isPath_nil _)).nodesBelow a := by
      rw [mem_nodesBelow, not_le]
      exact lt_copy_iff_of_eq.mpr (Or.inl (by simp [r', hk]))
    rw [SkeletonNode.cumWeight, hset, Finset.sum_insert hnot,
      nodeWeight_of_not_isSupernode s (by simp)]
    change 1 + (copy 0 r' [] (isPath_nil _)).cumWeight a s = _
    rw [ih r' rfl]
    omega

private def toZeroLeaf (a : LinearRecSpec) : SkeletonNode a → SkeletonNode a
  | .copy (m' + 1) r p _ =>
    if p.isEmpty then .leaf0
    else if hq0 : IsPath (finiteTree a (m' + 1)) (p.dropLast ++ [0]) then
      .copy (m' + 1) r (p.dropLast ++ [0]) hq0
    else .leaf0
  | _ => .leaf0

private theorem toZeroLeaf_copy_append (a : LinearRecSpec) {m' : ℕ}
    {r : Fin (a.totalLambda - 1)} {q : List ℕ} {idx : ℕ}
    (hp : IsPath (finiteTree a (m' + 1)) (q ++ [idx]))
    (hq0 : IsPath (finiteTree a (m' + 1)) (q ++ [0])) :
    toZeroLeaf a (copy (m' + 1) r (q ++ [idx]) hp) = copy (m' + 1) r (q ++ [0]) hq0 := by
  have hne : (q ++ [idx]).isEmpty = false := by cases q <;> rfl
  simp only [toZeroLeaf, hne, Bool.false_eq_true, ↓reduceIte, List.dropLast_concat, hq0,
    ↓reduceDIte]

/-- Type-`ℓ` leaf-count identity (`1 ≤ ℓ < Λ`) when `1 + s + ℓ ≤ n`:
Type-`ℓ` leaves with label `≤ n` correspond bijectively to `IsZeroRunLeaf a (μ_ℓ)` leaves with
label `≤ n - ℓ` (`TreeStuff.tex`, lines 527–529). -/
theorem leafCountOfType_eq_zeroRunLeafCount (a : LinearRecSpec) (s : ℕ) {l n : ℕ}
    (hl1 : 1 ≤ l) (hl_lt : l < a.totalLambda) (hn : 1 + s + l ≤ n) :
    leafCountOfType a s l n = zeroRunLeafCount a s (a.mu l) (n - l) := by
  set S₁ := (prefixNodes a n).toFinset.filter
    (fun v ↦ v.isLeaf ∧ v.nodeType = l ∧ v.cumWeight a s ≤ n)
  set S₂ := (prefixNodes a (n - l)).toFinset.filter
    (fun w ↦ IsZeroRunLeaf a (a.mu l) w ∧ w.cumWeight a s ≤ n - l)
  have hS₁ : ∀ v, v ∈ S₁ ↔ v.isLeaf ∧ v.nodeType = l ∧ v.cumWeight a s ≤ n := fun v ↦ by
    simp only [S₁, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hl, ht, hc⟩ ↦
      ⟨(subskeletonIndex_le_cumWeight a s v).trans hc, hl, ht, hc⟩⟩
  have hS₂ : ∀ w, w ∈ S₂ ↔ IsZeroRunLeaf a (a.mu l) w ∧ w.cumWeight a s ≤ n - l := fun w ↦ by
    simp only [S₂, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hz, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s w).trans hc, hz, hc⟩⟩
  refine Finset.card_bij (s := S₁) (t := S₂) (fun v _ ↦ toZeroLeaf a v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvl, hvt, hvc⟩ := (hS₁ v).mp hv
    rw [hS₂]
    cases v with
    | leaf0 => simp at hvt; omega
    | supernode => simp at hvl
    | copy m r p hp =>
      cases m with
      | zero =>
        simp only [isLeaf_copy] at hvl
        have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hvl
        subst hp_nil
        simp only [nodeType_copy_nil] at hvt
        have hcw := cumWeight_copy_zero_nil_eq a s r
        have hle_tot : 1 + s + l ≤ n := by omega
        have hto : toZeroLeaf a (copy 0 r [] hp) = .leaf0 := rfl
        refine ⟨⟨trivial, Or.inl rfl⟩, ?_⟩
        rw [hto, cumWeight_leaf0]
        omega
      | succ m' =>
        induction p using List.reverseRecOn with
        | nil => simp at hvl
        | append_singleton q idx _ =>
          have hq_len : q.length + 1 = m' + 1 := by simpa using hvl
          have hidx : idx = l := by simpa using hvt
          have hpp := isPath_prefix hp
          have hpos : 0 < (subtreeAt (finiteTree a (m' + 1)) q hpp).children.length := by
            rw [children_length_subtreeAt_finiteTree a (m' + 1) hpp (by
              rw [isLeaf_subtreeAt_finiteTree_iff]; omega)]
            exact a.bigLambda_pos (Nat.succ_pos _)
          have hq0 : IsPath (finiteTree a (m' + 1)) (q ++ [0]) :=
            isPath_append_singleton hpp hpos
          rw [toZeroLeaf_copy_append a hp hq0]
          have hlt_c := (lt_children_length_of_isPath_append_singleton hp).2
          have hlt_l : l < (subtreeAt (finiteTree a (m' + 1)) q hpp).children.length := by
            simpa [hidx] using hlt_c
          have hreg : (copy (m' + 1) r q hpp).isRegular := ⟨by simp; omega, by simp⟩
          have hlen := regular_children_length hreg
          rw [children_length_copy] at hlen
          have hmu_le : a.mu l ≤ (copy (m' + 1) r q hpp).nonTypeZeroDist + 1 :=
            (a.mu_le_iff hl_lt (Nat.succ_pos _)).mpr (by rw [← hlen]; exact hlt_l)
          have hcw_eq := cumWeight_copy_append_of_length a s (m' + 1) r q hq_len idx hq0 hp
          have hcw_le : (copy (m' + 1) r (q ++ [0]) hq0).cumWeight a s ≤ n - l := by
            omega
          refine ⟨⟨by simp; omega, Or.inr (by simpa using hmu_le)⟩, hcw_le⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨hvl₁, hvt₁, _⟩ := (hS₁ v₁).mp hv₁
    obtain ⟨hvl₂, hvt₂, _⟩ := (hS₁ v₂).mp hv₂
    cases v₁ with
    | leaf0 => simp at hvt₁; omega
    | supernode => simp at hvl₁
    | copy m₁ r₁ p₁ hp₁ =>
      cases v₂ with
      | leaf0 => simp at hvt₂; omega
      | supernode => simp at hvl₂
      | copy m₂ r₂ p₂ hp₂ =>
        cases m₁ with
        | zero =>
          cases m₂ with
          | zero =>
            have hp₁_nil : p₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hvl₁)
            have hp₂_nil : p₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hvl₂)
            subst hp₁_nil hp₂_nil
            have hr₁ : r₁.1 + 1 = l := hvt₁
            have hr₂ : r₂.1 + 1 = l := hvt₂
            congr 1; exact Fin.ext (by omega)
          | succ m₂' =>
            induction p₂ using List.reverseRecOn with
            | nil => simp at hvl₂
            | append_singleton q₂ idx₂ _ =>
              have hq₂0 : IsPath (finiteTree a (m₂' + 1)) (q₂ ++ [0]) :=
                isPath_append_singleton (isPath_prefix hp₂) (by
                  rw [children_length_subtreeAt_finiteTree a (m₂' + 1) _ (by
                    rw [isLeaf_subtreeAt_finiteTree_iff]; simp only [isLeaf_copy,
                      List.length_append, List.length_singleton] at hvl₂; omega)]
                  exact a.bigLambda_pos (Nat.succ_pos _))
              rw [toZeroLeaf_copy_append a hp₂ hq₂0] at heq
              simp only [toZeroLeaf] at heq
              cases heq
        | succ m₁' =>
          cases m₂ with
          | zero =>
            induction p₁ using List.reverseRecOn with
            | nil => simp at hvl₁
            | append_singleton q₁ idx₁ _ =>
              have hq₁0 : IsPath (finiteTree a (m₁' + 1)) (q₁ ++ [0]) :=
                isPath_append_singleton (isPath_prefix hp₁) (by
                  rw [children_length_subtreeAt_finiteTree a (m₁' + 1) _ (by
                    rw [isLeaf_subtreeAt_finiteTree_iff]; simp only [isLeaf_copy,
                      List.length_append, List.length_singleton] at hvl₁; omega)]
                  exact a.bigLambda_pos (Nat.succ_pos _))
              rw [toZeroLeaf_copy_append a hp₁ hq₁0] at heq
              simp only [toZeroLeaf] at heq
              cases heq
          | succ m₂' =>
            induction p₁ using List.reverseRecOn with
            | nil => simp at hvl₁
            | append_singleton q₁ idx₁ _ =>
              induction p₂ using List.reverseRecOn with
              | nil => simp at hvl₂
              | append_singleton q₂ idx₂ _ =>
                have hq₁0 : IsPath (finiteTree a (m₁' + 1)) (q₁ ++ [0]) :=
                  isPath_append_singleton (isPath_prefix hp₁) (by
                    rw [children_length_subtreeAt_finiteTree a (m₁' + 1) _ (by
                      rw [isLeaf_subtreeAt_finiteTree_iff]; simp only [isLeaf_copy,
                        List.length_append, List.length_singleton] at hvl₁; omega)]
                    exact a.bigLambda_pos (Nat.succ_pos _))
                have hq₂0 : IsPath (finiteTree a (m₂' + 1)) (q₂ ++ [0]) :=
                  isPath_append_singleton (isPath_prefix hp₂) (by
                    rw [children_length_subtreeAt_finiteTree a (m₂' + 1) _ (by
                      rw [isLeaf_subtreeAt_finiteTree_iff]; simp only [isLeaf_copy,
                        List.length_append, List.length_singleton] at hvl₂; omega)]
                    exact a.bigLambda_pos (Nat.succ_pos _))
                rw [toZeroLeaf_copy_append a hp₁ hq₁0, toZeroLeaf_copy_append a hp₂ hq₂0] at heq
                injection heq with hm_eq hr_eq hp_eq
                have hm' : m₁' = m₂' := Nat.succ.inj hm_eq
                subst hm'
                have hr' : r₁ = r₂ := hr_eq
                subst hr'
                have hq' : q₁ = q₂ := List.append_cancel_right hp_eq
                subst hq'
                have hidx_eq : idx₁ = idx₂ := by
                  have h1 : idx₁ = l := by simpa using hvt₁
                  have h2 : idx₂ = l := by simpa using hvt₂
                  exact h1.trans h2.symm
                subst hidx_eq
                rfl
  · intro w hw
    obtain ⟨⟨hwl, hwz⟩, hwc⟩ := (hS₂ w).mp hw
    cases w with
    | leaf0 =>
      let r : Fin (a.totalLambda - 1) := ⟨l - 1, by omega⟩
      have hcw_r : (copy 0 r [] (isPath_nil _)).cumWeight a s = 1 + s + l := by
        rw [cumWeight_copy_zero_nil_eq]
        simp only [r]; omega
      refine ⟨copy 0 r [] (isPath_nil _), (hS₁ _).mpr ⟨rfl, by simp [r]; omega,
        by omega⟩, rfl⟩
    | supernode => simp at hwl
    | copy m r p hp =>
      rcases hwz with hbad | hwd
      · simp at hbad
      · have hmu1 : 1 ≤ a.mu l := a.mu_pos l
        induction p using List.reverseRecOn with
        | nil => simp at hwd; omega
        | append_singleton q idx _ =>
          have hidx0 : idx = 0 := by
            by_contra hne
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
            simp at hwd; omega
          subst hidx0
          have hq_len : q.length + 1 = m := by simpa using hwl
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨q.length, hq_len.symm⟩
          have hpp := isPath_prefix hp
          have hreg : (copy (m' + 1) r q hpp).isRegular := ⟨by simp; omega, by simp⟩
          have hlen := regular_children_length hreg
          rw [children_length_copy] at hlen
          have hlt_c : l < (subtreeAt (finiteTree a (m' + 1)) q hpp).children.length := by
            rw [hlen]
            exact (a.mu_le_iff hl_lt (Nat.succ_pos _)).mp (by simpa using hwd)
          have hql : IsPath (finiteTree a (m' + 1)) (q ++ [l]) :=
            isPath_append_singleton hpp hlt_c
          have hcw_eq := cumWeight_copy_append_of_length a s (m' + 1) r q hq_len l hp hql
          refine ⟨copy (m' + 1) r (q ++ [l]) hql, (hS₁ _).mpr
            ⟨by simp; omega, by simp, by omega⟩, toZeroLeaf_copy_append a hql hp⟩

end PruningBijections

end Papers.arxiv_2203_09340

end

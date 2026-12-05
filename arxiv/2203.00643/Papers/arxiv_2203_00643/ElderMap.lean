module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Brendan Mallery, Adélie Garin, and Justin Curry, "A Lattice-Theoretic Perspective on the
Persistence Map", arXiv:2203.00643 (2022-03-01), https://arxiv.org/abs/2203.00643. Original
paper copyright (c) 2022 Brendan Mallery, Adélie Garin, Justin Curry, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Chain.BasedPath
public import Papers.arxiv_2203_00643.Defs

import Mathlib.Data.Finset.Grade

/-!
# The Elder-Rule Subset Map, Canonical Path Lift, and Persistence Map

This module formalizes the Elder-Rule monotone map $H : \mathcal{P}_n \to \Pi_n$
(`elderSubsetMap`), its unique cover-preserving based-path lift
$\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ (`liftElderSubsetMap`), and the
combinatorial Elder-Rule persistence map $\mathcal{PCT}_n \to \mathcal{PCB}_n$
(`persistenceMap`) together with its full-tree specialization `CombMergeTree.persistence`,
establishing that persistence birth sets coincide identically with $H$ on connected-component
leaf partitions (`birthSet_persistenceMap`).

## Main declarations

- `blockNonMin`, `blockNonMin_def`, `mem_blockNonMin_iff`, `mem_blockNonMin_iff_exists_lt`,
  `blockNonMin_empty`, `elderSubsetMap`, `elderSubsetMap_def`, `mem_elderSubsetMap_iff`,
  `elderSubsetMap_bot`, `elderSubsetMap_top`, `card_elderSubsetMap`, `elderSubsetMap_surjective`,
  `one_le_val_max_min'`, `val_max_min'_le`, `notMem_elderSubsetMap_max_min'`,
  `elderSubsetMap_mergeParts`, `elderSubsetMap_covBy`: non-minimal block elements
  $U_i' = U_i \setminus \{\min U_i\}$ and the monotone cover-preserving surjection
  $H : \mathcal{P}_n \to \Pi_n$.
- `liftElderSubsetMap`, `liftElderSubsetMap_def`, `carrier_liftElderSubsetMap`,
  `mem_liftElderSubsetMap_iff`, `endpoint_liftElderSubsetMap`, `liftElderSubsetMap_bot`,
  `card_carrier_liftElderSubsetMap`, `strictMono_liftElderSubsetMap`,
  `eq_liftElderSubsetMap_of_endpoint_eq`: canonical strictly monotone path lift
  $\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ and its global endpoint-lift uniqueness.
- `PartialMergeTree.childMinLeaf`, `PartialMergeTree.childMinLeaf_def`,
  `PartialMergeTree.dyingLeaf`, `PartialMergeTree.dyingLeaf_def`,
  `PartialMergeTree.dyingLeaf_prefixStage`, `PartialMergeTree.dyingLeaf_injective`,
  `PartialMergeTree.dyingLeaf_inj`, `elderSubsetMap_leafPartition_prefixStage_succ`,
  `elderSubsetMap_leafPartition_eq_image_dyingLeaf`: canonical Elder-Rule dying leaf at each
  internal merge node and stage-by-stage agreement with `elderSubsetMap`.
- `persistenceMap`, `persistenceMap_def`, `mem_bars_persistenceMap_iff`, `persistenceMap_bot`,
  `numBars_persistenceMap`, `persistenceMap_prefixStage`, `birthSet_persistenceMap`,
  `CombMergeTree.stageLevel_mk_stage`, `CombMergeTree.persistence`,
  `CombMergeTree.persistence_def`, `CombMergeTree.persistence_symm_apply`,
  `CombMergeTree.persistence_inv_apply`, `CombMergeTree.partialStage_persistence`: Elder-Rule
  persistence map on partial and full combinatorial merge trees.

## Source correspondence

- `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`), Section 2, Theorem 3 and its proof:
  definition of $H((U_1, \dots, U_k)) =
  \bigcup_i (U_i \setminus \{\min U_i\})$, monotonicity, surjectivity, unique path lift
  $\tilde{H}$, Elder-Rule pairing on partial merge trees $\mathcal{PCT}_n \to \mathcal{PCB}_n$,
  and equality of killed-leaf birth sets with $H$ of the leaf connected-component partition.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2203_00643

/-! ### 1. The Elder-Rule monotone map $H : \mathcal{P}_n \to \Pi_n$ -/

section ElderSubsetMap

private def finPosEmb {n : ℕ} : FinPos n ↪ Fin (n + 1) where
  toFun i := ⟨i.1, Nat.lt_succ_of_le i.val_le⟩
  inj' _ _ h := Subtype.ext (Fin.mk.inj h)

@[simp]
private lemma coe_finPosEmb {n : ℕ} (i : FinPos n) :
    (finPosEmb i : Fin (n + 1)) = ⟨i.1, Nat.lt_succ_of_le i.val_le⟩ := rfl

/-- Non-minimal elements $B' = B \setminus \{\min B\} \subseteq [n]$ of a leaf subset
`B : Finset (Fin (n + 1))`, viewed in `SubsetLattice n`. -/
def blockNonMin {n : ℕ} (B : Finset (Fin (n + 1))) : SubsetLattice n :=
  if hB : B.Nonempty then
    univ.filter fun i : FinPos n ↦
      (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) ∈ B.erase (B.min' hB)
  else ∅

/-- Definitional formula for `blockNonMin`. -/
theorem blockNonMin_def {n : ℕ} (B : Finset (Fin (n + 1))) :
    blockNonMin B =
      if hB : B.Nonempty then
        univ.filter fun i : FinPos n ↦
          (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) ∈ B.erase (B.min' hB)
      else ∅ := rfl

/-- An index `i : FinPos n` belongs to `blockNonMin B` iff `B` is nonempty and `i` lies in
`B.erase (B.min' hB)`. -/
@[simp, grind =]
theorem mem_blockNonMin_iff {n : ℕ} {B : Finset (Fin (n + 1))} {i : FinPos n} :
    i ∈ blockNonMin B ↔
      ∃ hB : B.Nonempty,
        (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) ∈ B.erase (B.min' hB) := by
  rw [blockNonMin_def]
  split_ifs with hB
  · simp [hB]
  · simp [hB]

/-- Order-theoretic characterization of `blockNonMin B`: `i ∈ blockNonMin B` iff `i ∈ B` and `B`
contains an element strictly smaller than `i`. -/
theorem mem_blockNonMin_iff_exists_lt {n : ℕ} {B : Finset (Fin (n + 1))} {i : FinPos n} :
    i ∈ blockNonMin B ↔
      (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) ∈ B ∧
        ∃ x ∈ B, x < (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) := by
  rw [mem_blockNonMin_iff]
  constructor
  · rintro ⟨hB, hi⟩
    obtain ⟨hne, hiB⟩ := mem_erase.mp hi
    exact ⟨hiB, B.min' hB, min'_mem B hB, (min'_le B _ hiB).lt_of_ne hne.symm⟩
  · rintro ⟨hiB, x, hxB, hlt⟩
    refine ⟨⟨_, hiB⟩, mem_erase.mpr ⟨?_, hiB⟩⟩
    exact ((min'_le B x hxB).trans_lt hlt).ne'

/-- The non-minimal element set of `∅` is `∅`. -/
@[simp, grind =]
theorem blockNonMin_empty {n : ℕ} : blockNonMin (∅ : Finset (Fin (n + 1))) = ∅ := by
  simp [blockNonMin_def]

private lemma blockNonMin_mono {n : ℕ} : Monotone (blockNonMin (n := n)) := by
  intro B₁ B₂ hsub i hi
  rw [mem_blockNonMin_iff_exists_lt] at hi ⊢
  obtain ⟨hiB₁, x, hxB₁, hlt⟩ := hi
  exact ⟨hsub hiB₁, x, hsub hxB₁, hlt⟩

private lemma map_finPosEmb_blockNonMin {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    (blockNonMin B).map finPosEmb = B.erase (B.min' hB) := by
  ext y
  simp only [mem_map, mem_blockNonMin_iff, coe_finPosEmb]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    exact hi
  · intro hy
    obtain ⟨hne, hyB⟩ := mem_erase.mp hy
    have hlt : B.min' hB < y := (min'_le B y hyB).lt_of_ne hne.symm
    have hy1 : 1 ≤ y.1 := by have := Fin.lt_def.mp hlt; omega
    have hyn : y.1 ≤ n := Nat.lt_succ_iff.mp y.isLt
    exact ⟨FinPos.mkPos y.1 hy1 hyn, ⟨hB, hy⟩, Fin.ext rfl⟩

private lemma card_blockNonMin_add_one {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    #(blockNonMin B) + 1 = #B := by
  rw [← card_map finPosEmb, map_finPosEmb_blockNonMin hB, card_erase_add_one (min'_mem B hB)]

/-- The Elder-Rule monotone map $H : \mathcal{P}_n \to \Pi_n$ sending a partition
$\mathcal{U} = \{U_1, \dots, U_k\}$ of $\mathbf{n}$ to
$\bigcup_{U_i \in \mathcal{U}} (U_i \setminus \{\min U_i\})$. -/
def elderSubsetMap (n : ℕ) : PartitionLattice n →o SubsetLattice n where
  toFun U := U.parts.biUnion blockNonMin
  monotone' U V hUV i hi := by
    obtain ⟨B, hBU, hiB⟩ := mem_biUnion.mp hi
    obtain ⟨C, hCV, hBC⟩ := hUV hBU
    exact mem_biUnion.mpr ⟨C, hCV, blockNonMin_mono hBC hiB⟩

/-- Definitional formula for `elderSubsetMap`. -/
theorem elderSubsetMap_def (n : ℕ) (U : PartitionLattice n) :
    elderSubsetMap n U = U.parts.biUnion blockNonMin := rfl

/-- Membership characterization for `elderSubsetMap`: `i ∈ elderSubsetMap n U` iff `i` is not the
minimum element of its block `U.part ⟨i.1, _⟩`. -/
@[simp, grind =]
theorem mem_elderSubsetMap_iff {n : ℕ} {U : PartitionLattice n} {i : FinPos n} :
    i ∈ elderSubsetMap n U ↔
      ∃ x ∈ U.part ⟨i.1, Nat.lt_succ_of_le i.val_le⟩,
        x < (⟨i.1, Nat.lt_succ_of_le i.val_le⟩ : Fin (n + 1)) := by
  rw [elderSubsetMap_def, mem_biUnion]
  let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_le i.val_le⟩
  constructor
  · rintro ⟨B, hB, hiB⟩
    obtain ⟨hi'B, x, hxB, hlt⟩ := mem_blockNonMin_iff_exists_lt.mp hiB
    rw [← U.part_eq_of_mem hB hi'B] at hxB
    exact ⟨x, hxB, hlt⟩
  · rintro ⟨x, hx, hlt⟩
    exact ⟨U.part i', U.part_mem.mpr (mem_univ i'),
      mem_blockNonMin_iff_exists_lt.mpr ⟨U.mem_part (mem_univ i'), x, hx, hlt⟩⟩

/-- At the discrete partition `⊥`, `elderSubsetMap n ⊥ = ∅`. -/
@[simp, grind =]
theorem elderSubsetMap_bot (n : ℕ) : elderSubsetMap n ⊥ = ∅ := by
  ext i
  simp only [mem_elderSubsetMap_iff, Finpartition.part_bot (mem_univ _), mem_singleton,
    notMem_empty, iff_false, not_exists, not_and]
  intro x hx
  exact hx ▸ lt_irrefl _

/-- At the indiscrete partition `⊤`, `elderSubsetMap n ⊤ = Finset.univ`. -/
@[simp, grind =]
theorem elderSubsetMap_top (n : ℕ) : elderSubsetMap n ⊤ = Finset.univ := by
  ext i
  simp only [mem_elderSubsetMap_iff, mem_univ, iff_true]
  refine ⟨0, ?_, Fin.mk_lt_mk.mpr i.val_pos⟩
  exact ((⊤ : PartitionLattice n).sameBlock_iff_mem_part 0 _).mp
    (Finpartition.sameBlock_top (mem_univ 0) (mem_univ _))

/-- Rank-complement identity `#(elderSubsetMap n U) + #U.parts = n + 1`. -/
theorem card_elderSubsetMap {n : ℕ} (U : PartitionLattice n) :
    #(elderSubsetMap n U) + #U.parts = n + 1 := by
  have hdisj : (U.parts : Set (Finset (Fin (n + 1)))).PairwiseDisjoint blockNonMin := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have hm₁ := (mem_blockNonMin_iff_exists_lt.mp hi₁).1
    have hm₂ := (mem_blockNonMin_iff_exists_lt.mp hi₂).1
    exact disjoint_left.mp (U.disjoint hB₁ hB₂ hne) hm₁ hm₂
  rw [elderSubsetMap_def, card_biUnion hdisj, card_eq_sum_ones U.parts, ← sum_add_distrib]
  have hsum : ∑ x ∈ U.parts, (#(blockNonMin x) + 1) = ∑ x ∈ U.parts, #x :=
    sum_congr rfl fun B hB ↦ card_blockNonMin_add_one (U.nonempty_of_mem_parts hB)
  have hbi : #(U.parts.biUnion id) = ∑ x ∈ U.parts, #x := card_biUnion U.disjoint
  have huniv : U.parts.biUnion id = (univ : Finset (Fin (n + 1))) := by
    rw [← sup_eq_biUnion, U.sup_parts]
  rw [hsum, ← hbi, huniv, card_univ, Fintype.card_fin]

/-- Explicit right-inverse partition of `elderSubsetMap n` merging `{0} ∪ A` into a single block
and leaving all elements of `[n] \ A` as singleton blocks. -/
private def zeroMergedPartition {n : ℕ} (A : SubsetLattice n) : PartitionLattice n :=
  let B₀ : Finset (Fin (n + 1)) := insert 0 (A.map finPosEmb)
  let singletons : Finset (Finset (Fin (n + 1))) := (univ \ A).image fun j ↦ {finPosEmb j}
  Finpartition.ofExistsUnique (insert B₀ singletons) (fun _ _ ↦ subset_univ _)
    (fun x _ ↦ by
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨B₀, ⟨mem_insert_self _ _, mem_insert_self 0 _⟩, ?_⟩
        rintro B ⟨hB, h0B⟩
        rcases mem_insert.mp hB with rfl | hB_sing
        · rfl
        · obtain ⟨j, -, rfl⟩ := mem_image.mp hB_sing
          have hj := j.one_le
          simp only [mem_singleton, Fin.ext_iff, coe_finPosEmb, Fin.val_zero] at h0B
          omega
      · have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
        let ix : FinPos n := FinPos.mkPos x.1 hx1 (Nat.lt_succ_iff.mp x.isLt)
        have hix_eq : finPosEmb ix = x := Fin.ext rfl
        by_cases hixA : ix ∈ A
        · refine ⟨B₀, ⟨mem_insert_self _ _, mem_insert_of_mem (mem_map.mpr ⟨ix, hixA, hix_eq⟩)⟩,
            ?_⟩
          rintro B ⟨hB, hxB⟩
          rcases mem_insert.mp hB with rfl | hB_sing
          · rfl
          · obtain ⟨j, hj_sdiff, rfl⟩ := mem_image.mp hB_sing
            have hj_eq : j = ix := finPosEmb.injective ((mem_singleton.mp hxB).symm.trans hix_eq)
            exact False.elim ((mem_sdiff.mp hj_sdiff).2 (hj_eq ▸ hixA))
        · have hmem_sing : ({x} : Finset (Fin (n + 1))) ∈ singletons :=
            mem_image.mpr ⟨ix, mem_sdiff.mpr ⟨mem_univ ix, hixA⟩, by rw [hix_eq]⟩
          refine ⟨{x}, ⟨mem_insert_of_mem hmem_sing, mem_singleton_self x⟩, ?_⟩
          rintro B ⟨hB, hxB⟩
          rcases mem_insert.mp hB with rfl | hB_sing
          · rcases mem_insert.mp hxB with rfl | hx_map
            · exact False.elim (hx0 rfl)
            · obtain ⟨j, hjA, hj_eq⟩ := mem_map.mp hx_map
              have hji : j = ix := finPosEmb.injective (hj_eq.trans hix_eq.symm)
              exact False.elim (hixA (hji ▸ hjA))
          · obtain ⟨j, -, rfl⟩ := mem_image.mp hB_sing
            rw [mem_singleton.mp hxB]
    )
    (fun hempty ↦ by
      rcases mem_insert.mp hempty with hB₀ | h_sing
      · exact (insert_ne_empty 0 _) hB₀.symm
      · obtain ⟨j, -, hj⟩ := mem_image.mp h_sing
        exact singleton_ne_empty _ hj)

/-- The Elder-Rule subset map $H : \mathcal{P}_n \to \Pi_n$ is surjective. -/
theorem elderSubsetMap_surjective (n : ℕ) : Function.Surjective (elderSubsetMap n) := by
  intro A
  let B₀ : Finset (Fin (n + 1)) := insert 0 (A.map finPosEmb)
  have hparts : (zeroMergedPartition A).parts =
      insert B₀ ((univ \ A).image fun j ↦ {finPosEmb j}) := rfl
  refine ⟨zeroMergedPartition A, ?_⟩
  ext i
  rw [mem_elderSubsetMap_iff]
  let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_le i.val_le⟩
  have hi'_eq : finPosEmb i = i' := rfl
  by_cases hiA : i ∈ A
  · have hB₀_mem : B₀ ∈ (zeroMergedPartition A).parts := by
      rw [hparts]; exact mem_insert_self _ _
    have hi'_B₀ : i' ∈ B₀ := mem_insert_of_mem (mem_map.mpr ⟨i, hiA, hi'_eq⟩)
    rw [(zeroMergedPartition A).part_eq_of_mem hB₀_mem hi'_B₀]
    exact iff_of_true ⟨0, mem_insert_self 0 _, Fin.mk_lt_mk.mpr i.val_pos⟩ hiA
  · have hsing_mem : ({i'} : Finset (Fin (n + 1))) ∈ (zeroMergedPartition A).parts := by
      rw [hparts]
      exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiA⟩, rfl⟩)
    rw [(zeroMergedPartition A).part_eq_of_mem hsing_mem (mem_singleton_self i')]
    refine iff_of_false ?_ hiA
    rintro ⟨x, hx, hlt⟩
    rw [mem_singleton.mp hx] at hlt
    exact lt_irrefl _ hlt

/-- For distinct blocks `I, J ∈ U.parts`, the larger of `min I` and `min J` has value at least `1`.
-/
theorem one_le_val_max_min' {n : ℕ} {U : PartitionLattice n} {I J : Finset (Fin (n + 1))}
    (hI : I ∈ U.parts) (hJ : J ∈ U.parts) (hIJ : I ≠ J) :
    1 ≤ (max (I.min' (U.nonempty_of_mem_parts hI)) (J.min' (U.nonempty_of_mem_parts hJ))).1 := by
  set mI := I.min' (U.nonempty_of_mem_parts hI)
  set mJ := J.min' (U.nonempty_of_mem_parts hJ)
  have hmI : mI ∈ I := min'_mem I _
  have hmJ : mJ ∈ J := min'_mem J _
  have hne : mI ≠ mJ := fun heq ↦ disjoint_left.mp (U.disjoint hI hJ hIJ) hmI (heq ▸ hmJ)
  have hlt : min mI mJ < max mI mJ := by
    rcases lt_or_gt_of_ne hne with h | h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have hval := Fin.lt_def.mp hlt
  omega

/-- For any two blocks `I, J ∈ U.parts`, the larger of `min I` and `min J` has value at most `n`. -/
theorem val_max_min'_le {n : ℕ} {U : PartitionLattice n} {I J : Finset (Fin (n + 1))}
    (hI : I ∈ U.parts) (hJ : J ∈ U.parts) :
    (max (I.min' (U.nonempty_of_mem_parts hI)) (J.min' (U.nonempty_of_mem_parts hJ))).1 ≤ n :=
  Nat.lt_succ_iff.mp
    (max (I.min' (U.nonempty_of_mem_parts hI)) (J.min' (U.nonempty_of_mem_parts hJ))).isLt

/-- For distinct blocks `I, J ∈ U.parts`, `max (min I) (min J)` is a block minimum in `U` and
therefore does not belong to `elderSubsetMap n U`. -/
theorem notMem_elderSubsetMap_max_min' {n : ℕ} (U : PartitionLattice n)
    {I J : Finset (Fin (n + 1))} (hI : I ∈ U.parts) (hJ : J ∈ U.parts) (hIJ : I ≠ J) :
    FinPos.mkPos
      (max (I.min' (U.nonempty_of_mem_parts hI)) (J.min' (U.nonempty_of_mem_parts hJ))).1
      (one_le_val_max_min' hI hJ hIJ) (val_max_min'_le hI hJ) ∉ elderSubsetMap n U := by
  rw [mem_elderSubsetMap_iff]
  rintro ⟨x, hx, hlt⟩
  set mI := I.min' (U.nonempty_of_mem_parts hI)
  set mJ := J.min' (U.nonempty_of_mem_parts hJ)
  change x ∈ U.part (max mI mJ) at hx
  change x < max mI mJ at hlt
  rcases max_choice mI mJ with hm | hm
  · rw [hm] at hx hlt
    rw [U.part_eq_of_mem hI (min'_mem I _)] at hx
    exact hlt.not_ge (min'_le I x hx)
  · rw [hm] at hx hlt
    rw [U.part_eq_of_mem hJ (min'_mem J _)] at hx
    exact hlt.not_ge (min'_le J x hx)

private lemma blockNonMin_union_of_disjoint {n : ℕ} {I J : Finset (Fin (n + 1))}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hdisj : Disjoint I J)
    (hm1 : 1 ≤ (max (I.min' hI) (J.min' hJ)).1) :
    blockNonMin (I ∪ J) =
      insert (FinPos.mkPos (max (I.min' hI) (J.min' hJ)).1 hm1
        (Nat.lt_succ_iff.mp (max (I.min' hI) (J.min' hJ)).isLt))
        (blockNonMin I ∪ blockNonMin J) := by
  set mI := I.min' hI
  set mJ := J.min' hJ
  have hmI : mI ∈ I := min'_mem I hI
  have hmJ : mJ ∈ J := min'_mem J hJ
  have hne : mI ≠ mJ := fun heq ↦ disjoint_left.mp hdisj hmI (heq ▸ hmJ)
  ext i
  simp only [mem_insert, mem_union, mem_blockNonMin_iff_exists_lt, Subtype.ext_iff,
    FinPos.val_mkPos]
  set i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_le i.val_le⟩
  have hi'_eq : i.1 = (max mI mJ).1 ↔ i' = max mI mJ := ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
  rw [hi'_eq]
  constructor
  · rintro ⟨hiIJ, x, hxIJ, hlt⟩
    rcases hiIJ with hiI | hiJ
    · have hmI_le : mI ≤ i' := min'_le I i' hiI
      rcases hmI_le.eq_or_lt with h_eq | h_lt
      · have hmJ_lt : mJ < mI := by
          rw [← h_eq] at hlt
          rcases hxIJ with hxI | hxJ
          · exact False.elim (hlt.not_ge (min'_le I x hxI))
          · exact (min'_le J x hxJ).trans_lt hlt
        exact Or.inl (h_eq.symm.trans (max_eq_left hmJ_lt.le).symm)
      · exact Or.inr (Or.inl ⟨hiI, mI, hmI, h_lt⟩)
    · have hmJ_le : mJ ≤ i' := min'_le J i' hiJ
      rcases hmJ_le.eq_or_lt with h_eq | h_lt
      · have hmI_lt : mI < mJ := by
          rw [← h_eq] at hlt
          rcases hxIJ with hxI | hxJ
          · exact (min'_le I x hxI).trans_lt hlt
          · exact False.elim (hlt.not_ge (min'_le J x hxJ))
        exact Or.inl (h_eq.symm.trans (max_eq_right hmI_lt.le).symm)
      · exact Or.inr (Or.inr ⟨hiJ, mJ, hmJ, h_lt⟩)
  · rintro (hi_max | ⟨hiI, x, hxI, hlt⟩ | ⟨hiJ, x, hxJ, hlt⟩)
    · refine ⟨?_, min mI mJ, ?_, ?_⟩
      · rw [hi_max]
        rcases max_choice mI mJ with hm | hm
        · rw [hm]; exact Or.inl hmI
        · rw [hm]; exact Or.inr hmJ
      · rcases min_choice mI mJ with hm | hm
        · rw [hm]; exact Or.inl hmI
        · rw [hm]; exact Or.inr hmJ
      · rw [hi_max]
        rcases lt_or_gt_of_ne hne with h | h
        · rwa [min_eq_left h.le, max_eq_right h.le]
        · rwa [min_eq_right h.le, max_eq_left h.le]
    · exact ⟨Or.inl hiI, x, Or.inl hxI, hlt⟩
    · exact ⟨Or.inr hiJ, x, Or.inr hxJ, hlt⟩

/-- Merging two distinct blocks `I, J ∈ U.parts` inserts precisely the elder-rule loser
`max (min I) (min J)` into `elderSubsetMap n U`. -/
theorem elderSubsetMap_mergeParts {n : ℕ} (U : PartitionLattice n) {I J : Finset (Fin (n + 1))}
    (hI : I ∈ U.parts) (hJ : J ∈ U.parts) (hIJ : I ≠ J) :
    elderSubsetMap n (U.mergeParts hI hJ) =
      insert (FinPos.mkPos
        (max (I.min' (U.nonempty_of_mem_parts hI)) (J.min' (U.nonempty_of_mem_parts hJ))).1
        (one_le_val_max_min' hI hJ hIJ) (val_max_min'_le hI hJ))
        (elderSubsetMap n U) := by
  have hparts_U : U.parts = insert I (insert J ((U.parts.erase I).erase J)) := by
    rw [insert_erase (mem_erase.mpr ⟨hIJ.symm, hJ⟩), insert_erase hI]
  rw [elderSubsetMap_def, elderSubsetMap_def, U.parts_mergeParts, biUnion_insert,
    blockNonMin_union_of_disjoint (U.nonempty_of_mem_parts hI) (U.nonempty_of_mem_parts hJ)
      (U.disjoint hI hJ hIJ) (one_le_val_max_min' hI hJ hIJ)]
  conv_rhs => rw [hparts_U, biUnion_insert, biUnion_insert]
  rw [insert_union, union_assoc]

/-- The Elder-Rule subset map $H : \mathcal{P}_n \to \Pi_n$ strictly preserves covering relations.
-/
theorem elderSubsetMap_covBy {n : ℕ} {U V : PartitionLattice n} (h : U ⋖ V) :
    elderSubsetMap n U ⋖ elderSubsetMap n V := by
  obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := Finpartition.covBy_iff_exists_mergeParts.mp h
  rw [elderSubsetMap_mergeParts U hI hJ hIJ]
  exact Finset.covBy_insert (notMem_elderSubsetMap_max_min' U hI hJ hIJ)

end ElderSubsetMap

/-! ### 2. The canonical path lift $\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ -/

section LiftElderSubsetMap

/-- Canonical monotone path lift $\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ of
`elderSubsetMap n` on saturated paths anchored at `⊥`. -/
noncomputable def liftElderSubsetMap (n : ℕ) :
    Order.BotPath (PartitionLattice n) →o Order.BotPath (SubsetLattice n) :=
  Order.BasedPath.map (elderSubsetMap n) (elderSubsetMap_bot n)
    (fun _ _ h ↦ Or.inr (elderSubsetMap_covBy h))

/-- Definitional formula for `liftElderSubsetMap`. -/
theorem liftElderSubsetMap_def (n : ℕ) :
    liftElderSubsetMap n =
      Order.BasedPath.map (elderSubsetMap n) (elderSubsetMap_bot n)
        (fun _ _ h ↦ Or.inr (elderSubsetMap_covBy h)) := rfl

/-- The vertex finset of `liftElderSubsetMap n γ` is `γ.carrier.image (elderSubsetMap n)`. -/
@[simp, grind =]
theorem carrier_liftElderSubsetMap {n : ℕ} (γ : Order.BotPath (PartitionLattice n)) :
    (liftElderSubsetMap n γ).carrier = γ.carrier.image (elderSubsetMap n) := by
  rw [liftElderSubsetMap_def, Order.BasedPath.carrier_map]

/-- Membership in `liftElderSubsetMap n γ` is the image of `γ` under `elderSubsetMap n`. -/
@[simp, grind =]
theorem mem_liftElderSubsetMap_iff {n : ℕ} {γ : Order.BotPath (PartitionLattice n)}
    {A : SubsetLattice n} :
    A ∈ liftElderSubsetMap n γ ↔ ∃ U ∈ γ, elderSubsetMap n U = A := by
  rw [liftElderSubsetMap_def, Order.BasedPath.mem_map]

/-- Endpoint compatibility $\pi_{\Pi_n} \circ \tilde{H} = H \circ \pi_{\mathcal{P}_n}$. -/
@[simp, grind =]
theorem endpoint_liftElderSubsetMap {n : ℕ} (γ : Order.BotPath (PartitionLattice n)) :
    (liftElderSubsetMap n γ).endpoint = elderSubsetMap n γ.endpoint := by
  rw [liftElderSubsetMap_def, Order.BasedPath.endpoint_map]

/-- `liftElderSubsetMap n` sends the bottom singleton path `⊥` to `⊥`. -/
@[simp, grind =]
theorem liftElderSubsetMap_bot (n : ℕ) : liftElderSubsetMap n ⊥ = ⊥ := by
  rw [liftElderSubsetMap_def, Order.BasedPath.map_bot]

/-- Since `elderSubsetMap n` strictly preserves covers, `liftElderSubsetMap n` preserves path
cardinality. -/
theorem card_carrier_liftElderSubsetMap {n : ℕ} (γ : Order.BotPath (PartitionLattice n)) :
    #(liftElderSubsetMap n γ).carrier = #γ.carrier := by
  rw [liftElderSubsetMap_def]
  exact Order.BasedPath.card_map (fun _ _ h ↦ elderSubsetMap_covBy h) γ

/-- `liftElderSubsetMap n` is strictly monotone under strict path containment. -/
theorem strictMono_liftElderSubsetMap (n : ℕ) : StrictMono (liftElderSubsetMap n) := by
  rw [liftElderSubsetMap_def]
  exact Order.BasedPath.strictMono_map (fun _ _ h ↦ elderSubsetMap_covBy h)

/-- Global uniqueness of the path lift $\tilde{H}$: any monotone map
`g : Order.BotPath (PartitionLattice n) →o Order.BotPath (SubsetLattice n)` intertwining
endpoints with `elderSubsetMap n` equals `liftElderSubsetMap n`. -/
theorem eq_liftElderSubsetMap_of_endpoint_eq {n : ℕ}
    (g : Order.BotPath (PartitionLattice n) →o Order.BotPath (SubsetLattice n))
    (hg : ∀ γ, (g γ).endpoint = elderSubsetMap n γ.endpoint) :
    g = liftElderSubsetMap n := by
  rw [liftElderSubsetMap_def]
  exact Order.BasedPath.eq_map_of_endpoint_eq _ _ _ g hg

end LiftElderSubsetMap

/-! ### 3. The Elder-Rule persistence map $\mathcal{PCT}_n \to \mathcal{PCB}_n$ -/

namespace PartialMergeTree
section DyingLeaf
variable {n : ℕ}

private lemma prefixStage_prefixStage (H : PartialMergeTree n) (r k : ℕ) :
    (H.prefixStage r).prefixStage k = H.prefixStage (min k r) := by
  have h₁ : (H.prefixStage r).prefixStage k ≤ H :=
    ((H.prefixStage r).prefixStage_le k).trans (H.prefixStage_le r)
  have h₂ : H.prefixStage (min k r) ≤ H := H.prefixStage_le (min k r)
  have hlev : ((H.prefixStage r).prefixStage k).stageLevel =
      (H.prefixStage (min k r)).stageLevel := by
    rw [stageLevel_prefixStage, stageLevel_prefixStage, stageLevel_prefixStage, Nat.min_assoc]
  rw [le_iff_prefix.mp h₁, le_iff_prefix.mp h₂, hlev]

private lemma prefixStage_covBy_prefixStage (H : PartialMergeTree n) {j : FinPos n}
    (hj : j.1 ≤ H.stageLevel) :
    H.prefixStage (j.1 - 1) ⋖ H.prefixStage j.1 := by
  refine (covBy_iff_stageLevel_add_one (H.prefixStage_mono_right (Nat.sub_le j.1 1))).mpr ?_
  rw [stageLevel_prefixStage, stageLevel_prefixStage, min_eq_left (Nat.sub_le j.1 1 |>.trans hj),
    min_eq_left hj]
  have := j.one_le
  omega

/-- Every child of `.inr j` in `H.prefixStage j.1` belongs to
`(H.prefixStage (j.1 - 1)).subgraph.verts`. -/
theorem mem_verts_prefixStage_pred_of_mem_childrenOfInternal (H : PartialMergeTree n)
    {j : FinPos n} (hj : j.1 ≤ H.stageLevel) {u : MergeVertex n}
    (hu : u ∈ (H.prefixStage j.1).childrenOfInternal j) :
    u ∈ (H.prefixStage (j.1 - 1)).subgraph.verts := by
  have hlt : vertexHeight u < j.1 := by
    simpa only [vertexHeight_inr] using
      isLowerVertex_iff_vertexHeight_lt.mp (mem_childrenOfInternal_iff.mp hu).2
  rw [(H.prefixStage (j.1 - 1)).verts_eq_stageVerts, stageLevel_prefixStage,
    min_eq_left ((Nat.sub_le j.1 1).trans hj), mem_stageVerts_iff]
  omega

/-- For `j.1 ≤ H.stageLevel`, `((H.prefixStage j.1).childrenOfInternal j).attach` is nonempty. -/
theorem attach_childrenOfInternal_prefixStage_nonempty (H : PartialMergeTree n) {j : FinPos n}
    (hj : j.1 ≤ H.stageLevel) :
    ((H.prefixStage j.1).childrenOfInternal j).attach.Nonempty := by
  rw [attach_nonempty_iff, ← card_pos, (H.prefixStage j.1).card_childrenOfInternal
    (by rw [stageLevel_prefixStage, min_eq_left hj])]
  omega

/-- Minimum leaf label in the `(j.1 - 1)`-stage connected component of a child `c` of `.inr j`. -/
noncomputable def childMinLeaf (H : PartialMergeTree n) {j : FinPos n} (hj : j.1 ≤ H.stageLevel)
    (c : {u // u ∈ (H.prefixStage j.1).childrenOfInternal j}) : Fin (n + 1) :=
  ((H.prefixStage (j.1 - 1)).leafComponent c.1
    (H.mem_verts_prefixStage_pred_of_mem_childrenOfInternal hj c.2)).min'
    ((H.prefixStage (j.1 - 1)).leafPartition.nonempty_of_mem_parts
      ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts _))

/-- Definitional formula for `PartialMergeTree.childMinLeaf`. -/
theorem childMinLeaf_def (H : PartialMergeTree n) {j : FinPos n} (hj : j.1 ≤ H.stageLevel)
    (c : {u // u ∈ (H.prefixStage j.1).childrenOfInternal j}) :
    H.childMinLeaf hj c =
      ((H.prefixStage (j.1 - 1)).leafComponent c.1
        (H.mem_verts_prefixStage_pred_of_mem_childrenOfInternal hj c.2)).min'
        ((H.prefixStage (j.1 - 1)).leafPartition.nonempty_of_mem_parts
          ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts _)) := rfl

private lemma sup'_childMinLeaf_eq_max_of_pair (H : PartialMergeTree n) {j : FinPos n}
    (hj : j.1 ≤ H.stageLevel) {c₁ c₂ : MergeVertex n}
    (hpair : (H.prefixStage j.1).childrenOfInternal j = {c₁, c₂}) :
    ((H.prefixStage j.1).childrenOfInternal j).attach.sup'
      (H.attach_childrenOfInternal_prefixStage_nonempty hj) (H.childMinLeaf hj) =
      max (H.childMinLeaf hj ⟨c₁, hpair ▸ mem_insert_self _ _⟩)
        (H.childMinLeaf hj ⟨c₂, hpair ▸ mem_insert_of_mem (mem_singleton_self _)⟩) := by
  refine le_antisymm (sup'_le _ _ fun c _ ↦ ?_) (max_le ?_ ?_)
  · have hc : c.1 = c₁ ∨ c.1 = c₂ := by simpa only [hpair, mem_insert, mem_singleton] using c.2
    rcases hc with h | h
    · have hsub : c = ⟨c₁, hpair ▸ mem_insert_self _ _⟩ := Subtype.ext h
      exact hsub ▸ le_max_left _ _
    · have hsub : c = ⟨c₂, hpair ▸ mem_insert_of_mem (mem_singleton_self _)⟩ := Subtype.ext h
      exact hsub ▸ le_max_right _ _
  · exact le_sup' (H.childMinLeaf hj) (mem_attach _ ⟨c₁, hpair ▸ mem_insert_self _ _⟩)
  · exact le_sup' (H.childMinLeaf hj)
      (mem_attach _ ⟨c₂, hpair ▸ mem_insert_of_mem (mem_singleton_self _)⟩)

/-- For `j.1 ≤ H.stageLevel`, the maximum minimum leaf among the children of `.inr j` is at least
`1`. -/
theorem one_le_val_sup'_childMinLeaf (H : PartialMergeTree n) {j : FinPos n}
    (hj : j.1 ≤ H.stageLevel) :
    1 ≤ (((H.prefixStage j.1).childrenOfInternal j).attach.sup'
      (H.attach_childrenOfInternal_prefixStage_nonempty hj) (H.childMinLeaf hj)).1 := by
  have hj_cur : j.1 = (H.prefixStage j.1).stageLevel := by
    rw [stageLevel_prefixStage, min_eq_left hj]
  obtain ⟨c₁, c₂, hne, hpair⟩ := (H.prefixStage j.1).exists_pair_childrenOfInternal hj_cur.le
  obtain ⟨hc₁, hc₂, hcomp_ne, -⟩ :=
    leafPartition_eq_mergeParts_of_covBy (H.prefixStage_covBy_prefixStage hj) hj_cur hne hpair
  rw [H.sup'_childMinLeaf_eq_max_of_pair hj hpair]
  exact one_le_val_max_min' ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₁)
    ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₂) hcomp_ne

/-- Canonical Elder-Rule dying leaf at internal merge node `j` (`j.1 ≤ H.stageLevel`): the larger
of the minimum leaf indices of the two subtrees merging at `.inr j`, defined without ordering
choices via `Finset.sup'`. -/
noncomputable def dyingLeaf (H : PartialMergeTree n) (j : FinPos n)
    (hj : j.1 ≤ H.stageLevel) : FinPos n :=
  let m := ((H.prefixStage j.1).childrenOfInternal j).attach.sup'
    (H.attach_childrenOfInternal_prefixStage_nonempty hj) (H.childMinLeaf hj)
  FinPos.mkPos m.1 (H.one_le_val_sup'_childMinLeaf hj) (Nat.lt_succ_iff.mp m.isLt)

/-- Definitional formula for `PartialMergeTree.dyingLeaf`. -/
theorem dyingLeaf_def (H : PartialMergeTree n) (j : FinPos n) (hj : j.1 ≤ H.stageLevel) :
    H.dyingLeaf j hj =
      let m := ((H.prefixStage j.1).childrenOfInternal j).attach.sup'
        (H.attach_childrenOfInternal_prefixStage_nonempty hj) (H.childMinLeaf hj)
      FinPos.mkPos m.1 (H.one_le_val_sup'_childMinLeaf hj) (Nat.lt_succ_iff.mp m.isLt) := rfl

end DyingLeaf
end PartialMergeTree

section PersistenceMap

/-- Stage-step Elder-Rule transition: advancing from `H.prefixStage (j.1 - 1)` to
`H.prefixStage j.1` inserts the new element `H.dyingLeaf j hj` into `elderSubsetMap n` of the leaf
partition. -/
theorem elderSubsetMap_leafPartition_prefixStage_succ {n : ℕ} (H : PartialMergeTree n)
    (j : FinPos n) (hj : j.1 ≤ H.stageLevel) :
    elderSubsetMap n (H.prefixStage j.1).leafPartition =
      insert (H.dyingLeaf j hj) (elderSubsetMap n (H.prefixStage (j.1 - 1)).leafPartition) ∧
    H.dyingLeaf j hj ∉ elderSubsetMap n (H.prefixStage (j.1 - 1)).leafPartition := by
  have hj_cur : j.1 = (H.prefixStage j.1).stageLevel := by
    rw [H.stageLevel_prefixStage, min_eq_left hj]
  obtain ⟨c₁, c₂, hne, hpair⟩ := (H.prefixStage j.1).exists_pair_childrenOfInternal hj_cur.le
  obtain ⟨hc₁, hc₂, hcomp_ne, hmerge⟩ :=
    PartialMergeTree.leafPartition_eq_mergeParts_of_covBy
      (H.prefixStage_covBy_prefixStage hj) hj_cur hne hpair
  have hdying : H.dyingLeaf j hj =
      FinPos.mkPos
        (max (((H.prefixStage (j.1 - 1)).leafComponent c₁ hc₁).min' _)
          (((H.prefixStage (j.1 - 1)).leafComponent c₂ hc₂).min' _)).1
        (one_le_val_max_min' ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₁)
          ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₂) hcomp_ne)
        (val_max_min'_le ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₁)
          ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₂)) := by
    apply Subtype.ext
    rw [H.dyingLeaf_def, FinPos.val_mkPos, FinPos.val_mkPos,
      H.sup'_childMinLeaf_eq_max_of_pair hj hpair]
    rfl
  rw [hdying, hmerge, elderSubsetMap_mergeParts _
      ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₁)
      ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₂) hcomp_ne]
  exact ⟨rfl, notMem_elderSubsetMap_max_min' _
    ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₁)
    ((H.prefixStage (j.1 - 1)).leafComponent_mem_parts hc₂) hcomp_ne⟩

namespace PartialMergeTree
section DyingLeafProps
variable {n : ℕ}

/-- Prefix-stage invariance of `dyingLeaf`: truncating `H` to `H.prefixStage r` preserves
`dyingLeaf` at every internal node `j` remaining in `H.prefixStage r`. -/
@[simp, grind =]
theorem dyingLeaf_prefixStage (H : PartialMergeTree n) (r : ℕ) (j : FinPos n)
    (hj' : j.1 ≤ (H.prefixStage r).stageLevel) :
    (H.prefixStage r).dyingLeaf j hj' =
      H.dyingLeaf j
        ((H.stageLevel_prefixStage r ▸ hj').trans (Nat.min_le_right r H.stageLevel)) := by
  have hmin : j.1 ≤ min r H.stageLevel := H.stageLevel_prefixStage r ▸ hj'
  have hjr : j.1 ≤ r := hmin.trans (Nat.min_le_left r H.stageLevel)
  have hj : j.1 ≤ H.stageLevel := hmin.trans (Nat.min_le_right r H.stageLevel)
  obtain ⟨hins₁, hnot₁⟩ := elderSubsetMap_leafPartition_prefixStage_succ (H.prefixStage r) j hj'
  obtain ⟨hins₂, _⟩ := elderSubsetMap_leafPartition_prefixStage_succ H j hj
  rw [H.prefixStage_prefixStage r j.1, min_eq_left hjr,
    H.prefixStage_prefixStage r (j.1 - 1), min_eq_left ((Nat.sub_le j.1 1).trans hjr)] at hins₁
  rw [H.prefixStage_prefixStage r (j.1 - 1), min_eq_left ((Nat.sub_le j.1 1).trans hjr)] at hnot₁
  have hmem : (H.prefixStage r).dyingLeaf j hj' ∈
      insert (H.dyingLeaf j hj) (elderSubsetMap n (H.prefixStage (j.1 - 1)).leafPartition) := by
    rw [← hins₂, hins₁]
    exact mem_insert_self _ _
  exact (mem_insert.mp hmem).resolve_right hnot₁

/-- Distinct internal merge nodes of `H` kill distinct leaves. -/
theorem dyingLeaf_injective (H : PartialMergeTree n) {j₁ j₂ : FinPos n}
    {hj₁ : j₁.1 ≤ H.stageLevel} {hj₂ : j₂.1 ≤ H.stageLevel}
    (h : H.dyingLeaf j₁ hj₁ = H.dyingLeaf j₂ hj₂) : j₁ = j₂ := by
  have hlt_imp {a b : FinPos n} {ha : a.1 ≤ H.stageLevel} {hb : b.1 ≤ H.stageLevel}
      (hab : a < b) : H.dyingLeaf a ha ≠ H.dyingLeaf b hb := by
    intro heq
    have hab_le : a.1 ≤ b.1 - 1 := by have := Subtype.coe_lt_coe.mpr hab; omega
    have hmem_a : H.dyingLeaf a ha ∈ elderSubsetMap n (H.prefixStage a.1).leafPartition := by
      rw [(elderSubsetMap_leafPartition_prefixStage_succ H a ha).1]
      exact mem_insert_self _ _
    have hsub : elderSubsetMap n (H.prefixStage a.1).leafPartition ⊆
        elderSubsetMap n (H.prefixStage (b.1 - 1)).leafPartition :=
      (elderSubsetMap n).monotone (leafPartition_mono (H.prefixStage_mono_right hab_le))
    exact (elderSubsetMap_leafPartition_prefixStage_succ H b hb).2 (heq ▸ hsub hmem_a)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim (hlt_imp hlt h)
  · rfl
  · exact False.elim (hlt_imp hgt h.symm)

/-- Two internal merge nodes of `H` have the same `dyingLeaf` iff they are equal. -/
@[simp, grind =]
theorem dyingLeaf_inj (H : PartialMergeTree n) {j₁ j₂ : FinPos n}
    {hj₁ : j₁.1 ≤ H.stageLevel} {hj₂ : j₂.1 ≤ H.stageLevel} :
    H.dyingLeaf j₁ hj₁ = H.dyingLeaf j₂ hj₂ ↔ j₁ = j₂ :=
  ⟨H.dyingLeaf_injective, fun h ↦ by subst h; rfl⟩

end DyingLeafProps
end PartialMergeTree

private lemma val_le_of_mem_filter_val_le {n r : ℕ}
    {j : {j : FinPos n // j ∈ univ.filter fun k : FinPos n ↦ k.1 ≤ r}} : j.1.1 ≤ r :=
  ((mem_filter (s := univ)).mp j.2).2

private lemma elderSubsetMap_leafPartition_prefixStage_eq_image {n : ℕ} (H : PartialMergeTree n) :
    ∀ r (hr : r ≤ H.stageLevel),
      elderSubsetMap n (H.prefixStage r).leafPartition =
        (univ.filter fun j : FinPos n ↦ j.1 ≤ r).attach.image
          fun j ↦ H.dyingLeaf j.1 (val_le_of_mem_filter_val_le.trans hr)
  | 0, _ => by
      rw [H.leafPartition_prefixStage_zero, elderSubsetMap_bot]
      ext i
      simp only [notMem_empty, mem_image, mem_attach, true_and, false_iff, not_exists]
      rintro ⟨j, hj⟩ _
      have hle : j.1 ≤ 0 := ((mem_filter (s := univ)).mp hj).2
      have := j.one_le
      omega
  | r + 1, hr => by
      let jStar : FinPos n := FinPos.mkPos (r + 1) (Nat.le_add_left 1 r) (hr.trans H.stageLevel_le)
      have hjStar_succ := elderSubsetMap_leafPartition_prefixStage_succ H jStar hr
      change elderSubsetMap n (H.prefixStage (r + 1)).leafPartition =
        insert (H.dyingLeaf jStar hr) (elderSubsetMap n (H.prefixStage r).leafPartition) ∧ _
        at hjStar_succ
      rw [hjStar_succ.1,
        elderSubsetMap_leafPartition_prefixStage_eq_image H r (Nat.le_of_succ_le hr)]
      ext i
      simp only [mem_insert, mem_image, mem_attach, true_and]
      constructor
      · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
        · exact ⟨⟨jStar, (mem_filter (s := univ)).mpr ⟨mem_univ _, le_rfl⟩⟩, rfl⟩
        · have hjr : j.1 ≤ r := ((mem_filter (s := univ)).mp hj).2
          exact ⟨⟨j, (mem_filter (s := univ)).mpr ⟨mem_univ _, Nat.le_succ_of_le hjr⟩⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        have hjr1 : j.1 ≤ r + 1 := ((mem_filter (s := univ)).mp hj).2
        rcases Nat.eq_or_lt_of_le hjr1 with heq | hlt
        · have hj_eq : j = jStar := Subtype.ext heq
          subst hj_eq
          exact Or.inl rfl
        · exact Or.inr ⟨⟨j, (mem_filter (s := univ)).mpr ⟨mem_univ _, Nat.lt_succ_iff.mp hlt⟩⟩,
            rfl⟩

/-- `elderSubsetMap n H.leafPartition` equals the image of `{j : FinPos n | j.1 ≤ H.stageLevel}`
under `H.dyingLeaf`. -/
theorem elderSubsetMap_leafPartition_eq_image_dyingLeaf {n : ℕ} (H : PartialMergeTree n) :
    elderSubsetMap n H.leafPartition =
      (univ.filter fun j : FinPos n ↦ j.1 ≤ H.stageLevel).attach.image
        fun j ↦ H.dyingLeaf j.1 ((mem_filter (a := j.1)).mp j.2).2 := by
  simpa only [H.prefixStage_stageLevel] using
    elderSubsetMap_leafPartition_prefixStage_eq_image H H.stageLevel le_rfl

/-- The Elder-Rule persistence map $\mathcal{PCT}_n \to \mathcal{PCB}_n$ sending a partial merge
tree `H` to the partial barcode `{(H.dyingLeaf j hj, j) | j.1 ≤ H.stageLevel}`. -/
noncomputable def persistenceMap (n : ℕ) : PartialMergeTree n →o PartialBarcode n where
  toFun H :=
    { bars := (univ.filter fun j : FinPos n ↦ j.1 ≤ H.stageLevel).attach.image
        fun j ↦ (H.dyingLeaf j.1 ((mem_filter (a := j.1)).mp j.2).2, j.1)
      injOn_fst p₁ hp₁ p₂ hp₂ hfst := by
        simp only [mem_coe, mem_image, mem_attach, true_and] at hp₁ hp₂
        obtain ⟨⟨j₁, hj₁⟩, rfl⟩ := hp₁
        obtain ⟨⟨j₂, hj₂⟩, rfl⟩ := hp₂
        obtain rfl : j₁ = j₂ := H.dyingLeaf_injective hfst
        rfl
      injOn_snd p₁ hp₁ p₂ hp₂ hsnd := by
        simp only [mem_coe, mem_image, mem_attach, true_and] at hp₁ hp₂
        obtain ⟨⟨j₁, hj₁⟩, rfl⟩ := hp₁
        obtain ⟨⟨j₂, hj₂⟩, rfl⟩ := hp₂
        obtain rfl : j₁ = j₂ := hsnd
        rfl
      downward_closed p hp j hj := by
        simp only [mem_image, mem_attach, true_and] at hp ⊢
        obtain ⟨⟨j₀, hj₀⟩, rfl⟩ := hp
        have hj₀_le : j₀.1 ≤ H.stageLevel := ((mem_filter (a := j₀)).mp hj₀).2
        have hj_le : j.1 ≤ H.stageLevel := (Subtype.coe_lt_coe.mpr hj).le.trans hj₀_le
        exact ⟨H.dyingLeaf j hj_le, ⟨j, (mem_filter (a := j)).mpr ⟨mem_univ _, hj_le⟩⟩, rfl⟩ }
  monotone' H₁ H₂ hle p hp := by
    simp only [mem_image, mem_attach, true_and] at hp ⊢
    obtain ⟨⟨j, hj₁⟩, rfl⟩ := hp
    have hj₁_le : j.1 ≤ H₁.stageLevel := ((mem_filter (a := j)).mp hj₁).2
    have h₁_eq : H₁ = H₂.prefixStage H₁.stageLevel := PartialMergeTree.le_iff_prefix.mp hle
    have hj₂_le : j.1 ≤ H₂.stageLevel := hj₁_le.trans (PartialMergeTree.stageLevel_mono hle)
    have hdying_eq : ∀ {H' : PartialMergeTree n} (heq : H' = H₂.prefixStage H₁.stageLevel)
        (hj' : j.1 ≤ H'.stageLevel), H'.dyingLeaf j hj' = H₂.dyingLeaf j hj₂_le := by
      intro H' heq hj'
      subst heq
      exact H₂.dyingLeaf_prefixStage H₁.stageLevel j hj'
    refine ⟨⟨j, (mem_filter (a := j)).mpr ⟨mem_univ _, hj₂_le⟩⟩, Prod.ext ?_ rfl⟩
    exact (hdying_eq h₁_eq hj₁_le).symm

/-- Definitional formula for `(persistenceMap n H).bars`. -/
theorem persistenceMap_def (n : ℕ) (H : PartialMergeTree n) :
    (persistenceMap n H).bars =
      (univ.filter fun j : FinPos n ↦ j.1 ≤ H.stageLevel).attach.image
        fun j ↦ (H.dyingLeaf j.1 ((mem_filter (a := j.1)).mp j.2).2, j.1) := rfl

/-- Membership characterization for `(persistenceMap n H).bars`. -/
@[simp, grind =]
theorem mem_bars_persistenceMap_iff {n : ℕ} {H : PartialMergeTree n} {p : FinPos n × FinPos n} :
    p ∈ (persistenceMap n H).bars ↔
      ∃ hj : p.2.1 ≤ H.stageLevel, p.1 = H.dyingLeaf p.2 hj := by
  rw [persistenceMap_def]
  simp only [mem_image, mem_attach, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, h₁, h₂⟩
    subst h₂
    exact ⟨((mem_filter (a := p.2)).mp hj).2, h₁.symm⟩
  · rintro ⟨hj, h₁⟩
    exact ⟨⟨p.2, (mem_filter (a := p.2)).mpr ⟨mem_univ _, hj⟩⟩, h₁.symm, rfl⟩

/-- At the leaf-only merge tree `⊥`, `persistenceMap n ⊥ = ⊥`. -/
@[simp, grind =]
theorem persistenceMap_bot (n : ℕ) : persistenceMap n ⊥ = ⊥ := by
  ext p
  simp only [mem_bars_persistenceMap_iff, PartialBarcode.bars_bot, notMem_empty, iff_false,
    not_exists, PartialMergeTree.stageLevel_bot]
  intro hj
  have := p.2.one_le
  omega

/-- The number of bars in `persistenceMap n H` equals `H.stageLevel`. -/
@[simp, grind =]
theorem numBars_persistenceMap {n : ℕ} (H : PartialMergeTree n) :
    (persistenceMap n H).numBars = H.stageLevel := by
  have hfilt : @Finset.filter (FinPos n) (fun j ↦ (.inr j : MergeVertex n) ∈ H.subgraph.verts)
      (Classical.decPred _) univ = univ.filter fun j : FinPos n ↦ j.1 ≤ H.stageLevel := by
    ext j
    simp [H.inr_mem_verts_iff]
  rw [PartialBarcode.numBars_def, persistenceMap_def,
    card_image_of_injective _ (fun j₁ j₂ h ↦ Subtype.ext (Prod.mk.inj h).2),
    card_attach, ← hfilt, ← H.stageLevel_def]

/-- `persistenceMap n` commutes with `prefixStage` for all `r : ℕ`. -/
@[simp, grind =]
theorem persistenceMap_prefixStage {n : ℕ} (H : PartialMergeTree n) (r : ℕ) :
    (persistenceMap n H).prefixStage r = persistenceMap n (H.prefixStage r) := by
  ext ⟨i, j⟩
  simp only [PartialBarcode.mem_bars_prefixStage_iff, mem_bars_persistenceMap_iff]
  constructor
  · rintro ⟨⟨hj, hi⟩, hjr⟩
    have hj' : j.1 ≤ (H.prefixStage r).stageLevel := by
      rw [H.stageLevel_prefixStage]
      exact le_min hjr hj
    exact ⟨hj', hi.trans (H.dyingLeaf_prefixStage r j hj').symm⟩
  · rintro ⟨hj', hi⟩
    have hmin : j.1 ≤ min r H.stageLevel := H.stageLevel_prefixStage r ▸ hj'
    exact ⟨⟨hmin.trans (Nat.min_le_right r H.stageLevel),
      hi.trans (H.dyingLeaf_prefixStage r j hj')⟩,
      hmin.trans (Nat.min_le_left r H.stageLevel)⟩

/-- Key Elder-Rule bridge: the paired birth set of `persistenceMap n H` coincides identically with
`elderSubsetMap n H.leafPartition`. -/
@[simp, grind =]
theorem birthSet_persistenceMap {n : ℕ} (H : PartialMergeTree n) :
    (persistenceMap n H).birthSet = elderSubsetMap n H.leafPartition := by
  ext i
  rw [PartialBarcode.mem_birthSet_iff, elderSubsetMap_leafPartition_eq_image_dyingLeaf]
  simp only [mem_bars_persistenceMap_iff, mem_image, mem_attach, true_and]
  exact ⟨fun ⟨j, hj, hi⟩ ↦ ⟨⟨j, (mem_filter (s := univ)).mpr ⟨mem_univ _, hj⟩⟩, hi.symm⟩,
    fun ⟨⟨j, hj⟩, hi⟩ ↦ ⟨j, ((mem_filter (s := univ)).mp hj).2, hi.symm⟩⟩

end PersistenceMap

/-! ### 4. Full-tree persistence specialization -/

namespace CombMergeTree
section Persistence
variable {n : ℕ}

/-- Stage level of the `PartialMergeTree` induced by `T.stage k` (`k ≤ n`) equals `k`. -/
@[simp, grind =]
theorem stageLevel_mk_stage (T : CombMergeTree n) {k : ℕ} (hk : k ≤ n) :
    (⟨T.stage k, ⟨T, k, hk, rfl⟩⟩ : PartialMergeTree n).stageLevel = k := by
  set Hk : PartialMergeTree n := ⟨T.stage k, ⟨T, k, hk, rfl⟩⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · let j : FinPos n := FinPos.mkPos k (by omega) hk
    have hj : j.1 ≤ Hk.stageLevel :=
      Hk.inr_mem_verts_iff.mp (by rw [T.verts_stage, inr_mem_stageVerts_iff]; exact le_rfl)
    simp only [j, FinPos.val_mkPos] at hj
    omega
  · let j : FinPos n := FinPos.mkPos Hk.stageLevel (by omega) Hk.stageLevel_le
    have hj : j.1 ≤ k := by
      have hm : (.inr j : MergeVertex n) ∈ Hk.subgraph.verts := Hk.inr_mem_verts_iff.mpr le_rfl
      rwa [T.verts_stage, inr_mem_stageVerts_iff] at hm
    simp only [j, FinPos.val_mkPos] at hj
    omega

/-- Full-tree Elder-Rule persistence map sending a combinatorial merge tree `T : CombMergeTree n`
to its combinatorial barcode `T.persistence : CombBarcode n`, whose inverse maps each death index
`j : FinPos n` to its Elder-Rule dying leaf. -/
noncomputable def persistence (T : CombMergeTree n) : CombBarcode n :=
  let Hn : PartialMergeTree n := ⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩
  let d : FinPos n → FinPos n := fun j ↦
    Hn.dyingLeaf j (by rw [T.stageLevel_mk_stage le_rfl]; exact j.val_le)
  have hd_inj : Function.Injective d := fun _ _ h ↦ Hn.dyingLeaf_injective h
  (Equiv.ofBijective d (Finite.injective_iff_bijective.mp hd_inj)).symm

/-- Definitional formula for `CombMergeTree.persistence`. -/
theorem persistence_def (T : CombMergeTree n) :
    T.persistence =
      let Hn : PartialMergeTree n := ⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩
      let d : FinPos n → FinPos n := fun j ↦
        Hn.dyingLeaf j (by rw [T.stageLevel_mk_stage le_rfl]; exact j.val_le)
      (Equiv.ofBijective d
        (Finite.injective_iff_bijective.mp fun _ _ h ↦ Hn.dyingLeaf_injective h)).symm := rfl

/-- `T.persistence.symm` sends each death index `j` to the Elder-Rule dying leaf of `T.stage n`. -/
@[simp, grind =]
theorem persistence_symm_apply (T : CombMergeTree n) (j : FinPos n) :
    T.persistence.symm j =
      (⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩ : PartialMergeTree n).dyingLeaf j
        (by rw [T.stageLevel_mk_stage le_rfl]; exact j.val_le) := rfl

/-- `(T.persistence)⁻¹` sends each death index `j` to the Elder-Rule dying leaf of `T.stage n`. -/
theorem persistence_inv_apply (T : CombMergeTree n) (j : FinPos n) :
    (T.persistence)⁻¹ j =
      (⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩ : PartialMergeTree n).dyingLeaf j
        (by rw [T.stageLevel_mk_stage le_rfl]; exact j.val_le) := rfl

/-- For every `k ≤ n`, the `k`-th partial barcode stage `(T.persistence).partialStage k` agrees
with `persistenceMap n` applied to `T.stage k`. -/
theorem partialStage_persistence (T : CombMergeTree n) {k : ℕ} (hk : k ≤ n) :
    T.persistence.partialStage k = persistenceMap n ⟨T.stage k, ⟨T, k, hk, rfl⟩⟩ := by
  let Hn : PartialMergeTree n := ⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩
  let Hk : PartialMergeTree n := ⟨T.stage k, ⟨T, k, hk, rfl⟩⟩
  have hle : Hk ≤ Hn := T.stage_mono hk
  have hHk_eq : Hk = Hn.prefixStage k := by
    rw [PartialMergeTree.le_iff_prefix.mp hle, T.stageLevel_mk_stage hk]
  ext ⟨i, j⟩
  rw [CombBarcode.mem_bars_partialStage_iff]
  change _ ↔ (i, j) ∈ (persistenceMap n Hk).bars
  rw [hHk_eq, ← persistenceMap_prefixStage, PartialBarcode.mem_bars_prefixStage_iff,
    mem_bars_persistenceMap_iff]
  constructor
  · rintro ⟨hσ, hjk⟩
    have hsymm : T.persistence.symm j = i := T.persistence.symm_apply_eq.mpr hσ.symm
    exact ⟨⟨by rw [T.stageLevel_mk_stage le_rfl]; exact j.val_le, hsymm.symm⟩, hjk⟩
  · rintro ⟨⟨hjn, hi⟩, hjk⟩
    have hsymm : i = T.persistence.symm j := by
      simpa only [persistence_symm_apply] using hi
    exact ⟨T.persistence.eq_symm_apply.mp hsymm, hjk⟩

end Persistence
end CombMergeTree

end Papers.arxiv_2203_00643

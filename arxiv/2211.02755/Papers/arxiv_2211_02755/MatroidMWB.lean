/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Maximum-Weight Bases and Matroid Preliminaries

This module formalizes Section 2 ("Preliminaries") of Simon Park,
*Extension of Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`), building
directly on `Mathlib.Combinatorics.Matroid`, `PaperLib.Combinatorics.Matroid.Rank`, and
`CslibFrontier.Algorithms.Lean.Matroid.Greedy`.

## Main definitions

* `Papers.arxiv_2211_02755.mwb`: the greedy maximum-weight basis `MWB(M)` of a matroid `M`
  with respect to a weight function `v : α → ℝ`.
* `Papers.arxiv_2211_02755.mwbOn`: the maximum-weight basis `MWB(S) = MWB(M ↾ S)` of a
  subset `S ⊆ M.E`.

## Main results

* `Papers.arxiv_2211_02755.lemma_greedyAlgo_basis_iff_card`,
  `Papers.arxiv_2211_02755.lemma_greedyAlgo_rk_submod`,
  `Papers.arxiv_2211_02755.lemma_greedyAlgo_rk_insert`,
  `Papers.arxiv_2211_02755.lemma_greedyAlgo_closure_mono`,
  `Papers.arxiv_2211_02755.lemma_greedyAlgo_mwb_eq_greedyMaxBasis`,
  `Papers.arxiv_2211_02755.lemma_greedyAlgo_mem_mwb_iff`: all six parts of
  `\label{lemma:GreedyAlgo}` and Algorithm `\label{algo:Greedy}`.
* `Papers.arxiv_2211_02755.lemma_spanTheSame`: `\label{lemma:SpanTheSame}`.
* `Papers.arxiv_2211_02755.lemma_mwbInSubset`,
  `Papers.arxiv_2211_02755.lemma_mwbInSubset_top`: `\label{lemma:MWBInSubset}`.
* `Papers.arxiv_2211_02755.lemma_mwbKickOutOne`: `\label{lemma:MWBKickOutOne}`.
* `Papers.arxiv_2211_02755.prop_mwbIsMWBofMWB`: `\label{prop:MWBisMWBofMWB}`.
-/

public section

open Set Matroid
open scoped BigOperators

namespace Papers.arxiv_2211_02755

section MWBDefinitions

variable {α : Type*}

/-- The maximum-weight basis `MWB(M)` of a matroid `M` with respect to a weight function
`v : α → ℝ`, characterized by the greedy acceptance criterion: an element `u ∈ M.E` belongs to
`mwb M v` iff it is not spanned by the strictly heavier elements of `M.E`. When `M` is finite and
`v` is injective on `M.E`, this is the unique maximum-weight basis of `M` and agrees with
`Cslib.Algorithms.Lean.Matroid.greedyMaxBasis`. -/
def mwb (M : Matroid α) (v : α → ℝ) : Set α :=
  {u ∈ M.E | u ∉ M.closure {x ∈ M.E | v u < v x}}

/-- The maximum-weight basis `MWB(S) = MWB(M ↾ S)` of a subset `S` in `M`. -/
def mwbOn (M : Matroid α) (v : α → ℝ) (S : Set α) : Set α :=
  mwb (M ↾ S) v

/-- Membership characterization of `mwb M v` (`\label{lemma:GreedyAlgo}`, part 6). -/
theorem mem_mwb_iff (M : Matroid α) (v : α → ℝ) {u : α} :
    u ∈ mwb M v ↔ u ∈ M.E ∧ u ∉ M.closure {x ∈ M.E | v u < v x} := by
  rw [mwb]
  rfl

/-- Every element of `mwb M v` lies in the ground set `M.E`. -/
theorem mwb_subset_ground (M : Matroid α) (v : α → ℝ) : mwb M v ⊆ M.E :=
  fun _ hu => (mem_mwb_iff M v).mp hu |>.1

/-- `mwbOn M v S` is a subset of `S`. -/
theorem mwbOn_subset (M : Matroid α) (v : α → ℝ) (S : Set α) : mwbOn M v S ⊆ S :=
  fun _ hu => (mem_mwb_iff (M ↾ S) v).mp hu |>.1

/-- `mwbOn M v S` equals `mwb (M ↾ S) v`. -/
theorem mwbOn_eq_mwb_restrict (M : Matroid α) (v : α → ℝ) (S : Set α) :
    mwbOn M v S = mwb (M ↾ S) v := by
  rw [mwbOn]

/-- Membership characterization of `mwbOn M v S` when `S ⊆ M.E`. -/
theorem mem_mwbOn_iff {M : Matroid α} {v : α → ℝ} {S : Set α} (hS : S ⊆ M.E) {u : α} :
    u ∈ mwbOn M v S ↔ u ∈ S ∧ u ∉ M.closure {x ∈ S | v u < v x} := by
  rw [mwbOn, mem_mwb_iff, restrict_ground_eq, restrict_closure_eq']
  have hsub : {x ∈ S | v u < v x} ∩ S = {x ∈ S | v u < v x} :=
    inter_eq_left.mpr fun _ hx => hx.1
  rw [hsub]
  constructor
  · rintro ⟨huS, hnot⟩
    refine ⟨huS, fun hcl => hnot (Or.inl ⟨hcl, huS⟩)⟩
  · rintro ⟨huS, hnot⟩
    refine ⟨huS, fun h => ?_⟩
    rcases h with ⟨hcl, _⟩ | huS'
    · exact hnot hcl
    · exact huS'.2 (hS huS)

/-- `mwbOn M v M.E` agrees with `mwb M v`. -/
theorem mwbOn_ground (M : Matroid α) (v : α → ℝ) : mwbOn M v M.E = mwb M v := by
  ext u
  rw [mem_mwbOn_iff Subset.rfl, mem_mwb_iff]

/-- Restricting `M` to `S ⊆ M.E` and taking `mwbOn` on `T ⊆ S` agrees with `mwbOn M v T`. -/
theorem mwbOn_restrict {M : Matroid α} {v : α → ℝ} {S T : Set α}
    (hTS : T ⊆ S) : mwbOn (M ↾ S) v T = mwbOn M v T := by
  rw [mwbOn, mwbOn, restrict_restrict_eq M hTS]

end MWBDefinitions

section MWBProperties

variable {α : Type*}

private theorem indep_of_subset_mwb {M : Matroid α} {v : α → ℝ} (hv : Set.InjOn v M.E) :
    ∀ {F : Finset α}, (F : Set α) ⊆ mwb M v → M.Indep (F : Set α) := by
  classical
  intro F
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    intro hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨u, huF, humin⟩ := F.exists_min_image v hne
      have hu_mwb : u ∈ mwb M v := hF huF
      have hcard : (F.erase u).card < n := by
        rw [Finset.card_erase_of_mem huF, ← hn]
        exact Nat.sub_lt (Finset.card_pos.mpr hne) Nat.zero_lt_one
      have hFsub : ((F.erase u : Finset α) : Set α) ⊆ mwb M v :=
        (Finset.coe_subset.mpr (Finset.erase_subset u F)).trans hF
      have hind_erase : M.Indep ((F.erase u : Finset α) : Set α) :=
        ih (F.erase u).card hcard rfl hFsub
      have hsub_heavy : ((F.erase u : Finset α) : Set α) ⊆ {x ∈ M.E | v u < v x} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        have hxE : x ∈ M.E := (hF hx.2).1
        have hle : v u ≤ v x := humin x hx.2
        have hne_v : v u ≠ v x := fun h => hx.1 (hv hu_mwb.1 hxE h).symm
        exact ⟨hxE, lt_of_le_of_ne hle hne_v⟩
      have hu_not_cl : u ∉ M.closure ((F.erase u : Finset α) : Set α) :=
        fun h => hu_mwb.2 (M.closure_subset_closure hsub_heavy h)
      have hins : insert u ((F.erase u : Finset α) : Set α) = (F : Set α) := by
        rw [← Finset.coe_insert, Finset.insert_erase huF]
      rw [← hins]
      exact (hind_erase.insert_indep_iff_of_notMem (by simp)).mpr ⟨hu_mwb.1, hu_not_cl⟩

/-- For a finite matroid with distinct weights on `M.E`, `mwb M v` is independent. -/
theorem mwb_indep {M : Matroid α} [M.Finite] {v : α → ℝ} (hv : Set.InjOn v M.E) :
    M.Indep (mwb M v) := by
  have hfin : (mwb M v).Finite := M.ground_finite.subset (mwb_subset_ground M v)
  rw [← hfin.coe_toFinset]
  exact indep_of_subset_mwb hv (by simp)

private theorem mem_closure_mwb_inter_heavy {M : Matroid α} [M.Finite] {v : α → ℝ} :
    ∀ (k : ℕ) {u : α}, u ∈ M.E → ({x ∈ M.E | v u < v x}).ncard = k →
      u ∈ M.closure (mwb M v ∩ {x ∈ M.E | v u ≤ v x}) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u huE hcard
    by_cases hu_cl : u ∈ M.closure {x ∈ M.E | v u < v x}
    · have hsub : {x ∈ M.E | v u < v x} ⊆ M.closure (mwb M v ∩ {x ∈ M.E | v u ≤ v x}) := by
        intro x hx
        have hstrict : {y ∈ M.E | v x < v y} ⊂ {y ∈ M.E | v u < v y} := by
          refine ⟨fun y hy => ⟨hy.1, lt_trans hx.2 hy.2⟩, fun h => ?_⟩
          have hx' := h hx
          exact lt_irrefl (v x) hx'.2
        have hlt : ({y ∈ M.E | v x < v y}).ncard < k := by
          rw [← hcard]
          exact Set.ncard_lt_ncard hstrict (M.ground_finite.subset fun _ hy => hy.1)
        have hmem := ih ({y ∈ M.E | v x < v y}).ncard hlt hx.1 rfl
        refine M.closure_subset_closure ?_ hmem
        intro y hy
        exact ⟨hy.1, hy.2.1, le_trans (le_of_lt hx.2) hy.2.2⟩
      exact M.closure_subset_closure_of_subset_closure hsub hu_cl
    · exact M.subset_closure _ (inter_subset_left.trans (mwb_subset_ground M v))
        ⟨⟨huE, hu_cl⟩, huE, le_rfl⟩

/-- For any `u ∈ M.E` not in `mwb M v`, `u` lies in the closure of the elements of `mwb M v`
strictly heavier than `u`. -/
theorem mem_closure_mwb_gt {M : Matroid α} [M.Finite] {v : α → ℝ} {u : α}
    (huE : u ∈ M.E) (hu : u ∉ mwb M v) :
    u ∈ M.closure (mwb M v ∩ {x ∈ M.E | v u < v x}) := by
  have hu_cl : u ∈ M.closure {x ∈ M.E | v u < v x} := by
    by_contra h
    exact hu ⟨huE, h⟩
  have hsub : {x ∈ M.E | v u < v x} ⊆ M.closure (mwb M v ∩ {x ∈ M.E | v u < v x}) := by
    intro x hx
    have hmem := mem_closure_mwb_inter_heavy ({y ∈ M.E | v x < v y}).ncard hx.1 rfl
    refine M.closure_subset_closure ?_ hmem
    intro y hy
    exact ⟨hy.1, hy.2.1, lt_of_lt_of_le hx.2 hy.2.2⟩
  exact M.closure_subset_closure_of_subset_closure hsub hu_cl

private theorem isBase_of_indep_of_ground_subset_closure {M : Matroid α} {B : Set α}
    (hB : M.Indep B) (hspan : M.E ⊆ M.closure B) : M.IsBase B := by
  rw [isBase_iff_maximal_indep]
  refine ⟨hB, fun I hI hBI => ?_⟩
  intro e heI
  by_contra heB
  have heE : e ∈ M.E := hI.subset_ground heI
  have hins : M.Indep (insert e B) := hI.subset (insert_subset heI hBI)
  exact ((hB.insert_indep_iff_of_notMem heB).mp hins).2 (hspan heE)

private theorem isBase_of_indep_of_ncard_eq_rank {M : Matroid α} [M.RankFinite] {B : Set α}
    (hB : M.Indep B) (hcard : B.ncard = M.rank) : M.IsBase B := by
  obtain ⟨B', hB', hBB'⟩ := hB.exists_isBase_superset
  have heq : B = B' := Set.eq_of_subset_of_ncard_le hBB'
    (by rw [hB'.ncard_eq_rank, hcard]) hB'.finite
  exact heq ▸ hB'

/-- For a finite matroid with distinct weights on `M.E`, `mwb M v` is a basis of `M`. -/
theorem mwb_isBase {M : Matroid α} [M.Finite] {v : α → ℝ} (hv : Set.InjOn v M.E) :
    M.IsBase (mwb M v) := by
  refine isBase_of_indep_of_ground_subset_closure (mwb_indep hv) fun u huE => ?_
  have hmem := mem_closure_mwb_inter_heavy ({x ∈ M.E | v u < v x}).ncard huE rfl
  exact M.closure_subset_closure inter_subset_left hmem

/-- `mwbOn M v S` is a basis of `S` in `M` whenever `S ⊆ M.E` is finite and `v` is injective
on `S`. -/
theorem mwbOn_isBasis {M : Matroid α} {v : α → ℝ} {S : Set α}
    (hS : S ⊆ M.E) (hSfin : S.Finite) (hv : Set.InjOn v S) :
    M.IsBasis (mwbOn M v S) S := by
  have : (M ↾ S).Finite := ⟨by simpa using hSfin⟩
  have hb : (M ↾ S).IsBase (mwb (M ↾ S) v) := mwb_isBase (M := M ↾ S) (by simpa using hv)
  rwa [isBase_restrict_iff hS] at hb

/-- `mwbOn M v S` is independent in `M`. -/
theorem mwbOn_indep {M : Matroid α} {v : α → ℝ} {S : Set α}
    (hS : S ⊆ M.E) (hSfin : S.Finite) (hv : Set.InjOn v S) :
    M.Indep (mwbOn M v S) :=
  (mwbOn_isBasis hS hSfin hv).indep

/-- Strict uniqueness of the maximum-weight basis: for any basis `B` of a finite matroid `M`
with injective weights `v` on `M.E`, `∑ x ∈ B, v x ≤ ∑ x ∈ mwb M v, v x`, with strict inequality
whenever `B ≠ mwb M v`. -/
theorem sum_le_mwb_and_lt_of_ne {M : Matroid α} [M.Finite] {v : α → ℝ}
    (hv : Set.InjOn v M.E) :
    ∀ {B : Finset α}, M.IsBase (B : Set α) →
      ∑ x ∈ B, v x ≤ ∑ x ∈ (M.ground_finite.subset (mwb_subset_ground M v)).toFinset, v x ∧
      ((B : Set α) ≠ mwb M v →
        ∑ x ∈ B, v x < ∑ x ∈ (M.ground_finite.subset (mwb_subset_ground M v)).toFinset, v x) := by
  classical
  set Gfin : Finset α := (M.ground_finite.subset (mwb_subset_ground M v)).toFinset
  have hGcoe : (Gfin : Set α) = mwb M v := Set.Finite.coe_toFinset _
  have hGbase : M.IsBase (Gfin : Set α) := hGcoe.symm ▸ mwb_isBase hv
  intro B
  induction hn : (B \ Gfin).card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    intro hB
    by_cases hBG : (B \ Gfin).card = 0
    · have hsub : B ⊆ Gfin := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hBG)
      have heq_set : (B : Set α) = (Gfin : Set α) :=
        hB.eq_of_subset_indep hGbase.indep (Finset.coe_subset.mpr hsub)
      have heq : B = Gfin := Finset.coe_injective heq_set
      subst heq
      exact ⟨le_rfl, fun hne => absurd hGcoe hne⟩
    · have hne : (B \ Gfin).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hBG)
      obtain ⟨b, hb⟩ := hne
      have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
      have hbG : b ∉ mwb M v := by
        rw [← hGcoe]
        exact (Finset.mem_sdiff.mp hb).2
      have hbE : b ∈ M.E := hB.subset_ground hbB
      have hcl_b : b ∈ M.closure (mwb M v ∩ {x ∈ M.E | v b < v x}) :=
        mem_closure_mwb_gt hbE hbG
      have hind_erase : M.Indep ((B.erase b : Finset α) : Set α) :=
        hB.indep.subset (Finset.coe_subset.mpr (Finset.erase_subset b B))
      have hb_not_cl_erase : b ∉ M.closure ((B.erase b : Finset α) : Set α) := by
        intro hcl
        have hins : insert b ((B.erase b : Finset α) : Set α) = (B : Set α) := by
          rw [← Finset.coe_insert, Finset.insert_erase hbB]
        have hind := hB.indep
        rw [← hins] at hind
        exact (hind_erase.insert_indep_iff_of_notMem (by simp)).mp hind |>.2 hcl
      have hex_g : ∃ g ∈ mwb M v ∩ {x ∈ M.E | v b < v x},
          g ∉ M.closure ((B.erase b : Finset α) : Set α) := by
        by_contra! hall
        exact hb_not_cl_erase (M.closure_subset_closure_of_subset_closure hall hcl_b)
      obtain ⟨g, ⟨hgG, hgE, hlt_v⟩, hg_not_cl⟩ := hex_g
      have hg_not_erase : g ∉ B.erase b := fun h =>
        hg_not_cl (M.subset_closure _ hind_erase.subset_ground h)
      let B' : Finset α := insert g (B.erase b)
      have hB'_indep : M.Indep (B' : Set α) := by
        rw [Finset.coe_insert]
        exact (hind_erase.insert_indep_iff_of_notMem (mt Finset.mem_coe.mp hg_not_erase)).mpr
          ⟨hgE, hg_not_cl⟩
      have hB'_card : (B' : Set α).ncard = M.rank := by
        rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hg_not_erase,
          Finset.card_erase_of_mem hbB]
        have hBcard := hB.ncard_eq_rank
        rw [Set.ncard_coe_finset] at hBcard
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
        omega
      have hB'_base : M.IsBase (B' : Set α) :=
        isBase_of_indep_of_ncard_eq_rank hB'_indep hB'_card
      have hB'_diff : B' \ Gfin = (B \ Gfin).erase b := by
        ext x
        simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        have hgGfin : g ∈ Gfin := by rwa [← Finset.mem_coe, hGcoe]
        constructor
        · rintro ⟨rfl | ⟨hxb, hxB⟩, hxG⟩
          · exact absurd hgGfin hxG
          · exact ⟨hxb, hxB, hxG⟩
        · rintro ⟨hxb, hxB, hxG⟩
          exact ⟨Or.inr ⟨hxb, hxB⟩, hxG⟩
      have hlt_diff : (B' \ Gfin).card < n := by
        rw [hB'_diff, Finset.card_erase_of_mem hb, ← hn]
        exact Nat.sub_lt (Nat.pos_of_ne_zero hBG) Nat.zero_lt_one
      have hsum_lt : ∑ x ∈ B, v x < ∑ x ∈ B', v x := by
        have hBsum : ∑ x ∈ B, v x = v b + ∑ x ∈ B.erase b, v x :=
          (Finset.add_sum_erase B v hbB).symm
        have hB'sum : ∑ x ∈ B', v x = v g + ∑ x ∈ B.erase b, v x :=
          Finset.sum_insert hg_not_erase
        linarith
      have hih := (ih (B' \ Gfin).card hlt_diff rfl hB'_base).1
      exact ⟨le_of_lt (lt_of_lt_of_le hsum_lt hih), fun _ => lt_of_lt_of_le hsum_lt hih⟩

/-- `mwb M v` maximizes total weight over all bases of `M`. -/
theorem sum_le_mwb {M : Matroid α} [M.Finite] {v : α → ℝ}
    (hv : Set.InjOn v M.E) {B : Finset α} (hB : M.IsBase (B : Set α)) :
    ∑ x ∈ B, v x ≤ ∑ x ∈ (M.ground_finite.subset (mwb_subset_ground M v)).toFinset, v x :=
  (sum_le_mwb_and_lt_of_ne hv hB).1

/-- For nonnegative injective weights, `mwb M v` maximizes total weight over all independent
sets. -/
theorem sum_le_mwb_of_indep {M : Matroid α} [M.Finite] {v : α → ℝ}
    (hv : Set.InjOn v M.E) (hv0 : ∀ u ∈ M.E, 0 ≤ v u) {I : Finset α} (hI : M.Indep (I : Set α)) :
    ∑ x ∈ I, v x ≤ ∑ x ∈ (M.ground_finite.subset (mwb_subset_ground M v)).toFinset, v x := by
  classical
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  have hIB' : I ⊆ hBfin.toFinset := by
    intro x hx
    exact hBfin.mem_toFinset.mpr (hIB hx)
  have hle1 : ∑ x ∈ I, v x ≤ ∑ x ∈ hBfin.toFinset, v x :=
    Finset.sum_le_sum_of_subset_of_nonneg hIB' fun x hx _ =>
      hv0 x (hB.subset_ground (hBfin.mem_toFinset.mp hx))
  have hle2 : ∑ x ∈ hBfin.toFinset, v x ≤
      ∑ x ∈ (M.ground_finite.subset (mwb_subset_ground M v)).toFinset, v x :=
    sum_le_mwb hv (by simpa using hB)
  exact le_trans hle1 hle2

/-! ### Lemma `lemma:GreedyAlgo` (Section 2.1, all 6 parts) -/

/-- `\label{lemma:GreedyAlgo}` (part 1): in a finite-rank matroid `M`, an independent set `B` is
a basis of `M` if and only if `B.ncard = M.rk M.E`. -/
theorem lemma_greedyAlgo_basis_iff_card {M : Matroid α} [M.RankFinite] {B : Set α}
    (hB : M.Indep B) : M.IsBase B ↔ B.ncard = M.rk M.E := by
  rw [rk_ground]
  exact ⟨fun hb => hb.ncard_eq_rank, isBase_of_indep_of_ncard_eq_rank hB⟩

/-- `\label{lemma:GreedyAlgo}` (part 2): submodularity of the matroid rank function
`rank(S) + rank(T) ≥ rank(S ∪ T) + rank(S ∩ T)`. -/
theorem lemma_greedyAlgo_rk_submod (M : Matroid α) [M.RankFinite] (S T : Set α) :
    M.rk (S ∪ T) + M.rk (S ∩ T) ≤ M.rk S + M.rk T := by
  rw [add_comm]
  exact M.rk_submod S T

/-- `\label{lemma:GreedyAlgo}` (part 3): adding one element changes rank by `0` or `1`:
`rank(S) ≤ rank(S ∪ {u}) ≤ rank(S) + 1`. -/
theorem lemma_greedyAlgo_rk_insert (M : Matroid α) [M.RankFinite] (S : Set α) (u : α) :
    M.rk S ≤ M.rk (insert u S) ∧ M.rk (insert u S) ≤ M.rk S + 1 :=
  ⟨M.rk_mono (subset_insert u S), rk_insert_le (M.isRkFinite_set S) u⟩

/-- `\label{lemma:GreedyAlgo}` (part 4): monotonicity of span (closure):
`S ⊆ T → span(S) ⊆ span(T)`. -/
theorem lemma_greedyAlgo_closure_mono (M : Matroid α) {S T : Set α} (hST : S ⊆ T) :
    M.closure S ⊆ M.closure T :=
  M.closure_subset_closure hST

/-- `\label{lemma:GreedyAlgo}` (part 5) and Algorithm `\label{algo:Greedy}`: for a finite matroid
`M` with distinct weights `v` on `M.E`, running `Cslib.Algorithms.Lean.Matroid.greedyMaxBasis`
on any enumeration `xs` of `M.E` returns the unique maximum-weight basis `mwb M v`. -/
theorem lemma_greedyAlgo_mwb_eq_greedyMaxBasis [DecidableEq α] {M : Matroid α} [M.Finite]
    {indep : Finset α → Bool} (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α))
    {v : α → ℝ} (hv : Set.InjOn v M.E) {xs : List α} (hxs : {x | x ∈ xs} = M.E) :
    (Cslib.Algorithms.Lean.Matroid.greedyMaxBasis indep v xs : Set α) = mwb M v := by
  have hbasis' := Cslib.Algorithms.Lean.Matroid.greedyMaxBasis_isBasis' hM v xs
  rw [hxs, isBasis'_iff_isBasis_inter_ground, inter_self, isBasis_ground_iff] at hbasis'
  have hge := Cslib.Algorithms.Lean.Matroid.sum_le_greedyMaxBasis hM v xs
    (I := (M.ground_finite.subset (mwb_subset_ground M v)).toFinset)
    (by
      rw [hxs, isBasis'_iff_isBasis_inter_ground, inter_self, isBasis_ground_iff,
        Set.Finite.coe_toFinset]
      exact mwb_isBase hv)
  by_contra hne
  have hlt := (sum_le_mwb_and_lt_of_ne hv hbasis').2 hne
  linarith

/-- `\label{lemma:GreedyAlgo}` (part 6): an element `u ∈ M.E` is accepted by the greedy algorithm
(belongs to `mwb M v`) iff `u` is not spanned by the elements of strictly larger weight. -/
theorem lemma_greedyAlgo_mem_mwb_iff (M : Matroid α) (v : α → ℝ) {u : α} :
    u ∈ mwb M v ↔ u ∈ M.E ∧ u ∉ M.closure {x ∈ M.E | v u < v x} :=
  mem_mwb_iff M v

/-! ### Section 2.2: Observations about Matroids -/

/-- `\label{lemma:SpanTheSame}`: for any set `I` and elements `u, u'`, if `u ∉ M.closure I` and
`u ∈ M.closure (insert u' I)`, then `M.closure (insert u I) = M.closure (insert u' I)`.
This generalizes Lemma `\label{lemma:SpanTheSame}` by not requiring `I` to be independent or
`u' ∉ M.closure I` explicitly. -/
theorem lemma_spanTheSame {M : Matroid α} {I : Set α} {u u' : α}
    (hu : u ∉ M.closure I) (hmem : u ∈ M.closure (insert u' I)) :
    M.closure (insert u I) = M.closure (insert u' I) :=
  M.closure_insert_congr ⟨hmem, hu⟩

/-- `\label{lemma:MWBInSubset}` (part 1): for any `T ⊆ S ⊆ M.E`,
`MWB(S) ∩ T ⊆ MWB(T)`. -/
theorem lemma_mwbInSubset {M : Matroid α} {v : α → ℝ} {T S : Set α}
    (hTS : T ⊆ S) (hS : S ⊆ M.E) :
    mwbOn M v S ∩ T ⊆ mwbOn M v T := by
  intro u ⟨huS, huT⟩
  rw [mem_mwbOn_iff (hTS.trans hS)]
  rw [mem_mwbOn_iff hS] at huS
  refine ⟨huT, fun hcl => huS.2 (M.closure_subset_closure ?_ hcl)⟩
  intro x hx
  exact ⟨hTS hx.1, hx.2⟩

/-- `\label{lemma:MWBInSubset}` (part 2): if `T = {u ∈ S | c ≤ v u}` is an upper threshold slice
of `S ⊆ M.E`, then `MWB(S) ∩ T = MWB(T)`. -/
theorem lemma_mwbInSubset_top {M : Matroid α} {v : α → ℝ} {S : Set α}
    (hS : S ⊆ M.E) (c : ℝ) :
    mwbOn M v S ∩ {u ∈ S | c ≤ v u} = mwbOn M v {u ∈ S | c ≤ v u} := by
  set T : Set α := {u ∈ S | c ≤ v u}
  have hTS : T ⊆ S := fun _ hx => hx.1
  refine subset_antisymm (lemma_mwbInSubset hTS hS) ?_
  intro u huT
  rw [mem_mwbOn_iff (hTS.trans hS)] at huT
  refine ⟨(mem_mwbOn_iff hS).mpr ⟨hTS huT.1, ?_⟩, huT.1⟩
  have heq : {x ∈ S | v u < v x} = {x ∈ T | v u < v x} := by
    ext x
    simp only [T, mem_ofPred_eq]
    exact ⟨fun ⟨hxS, hlt⟩ => ⟨⟨hxS, le_trans huT.1.2 (le_of_lt hlt)⟩, hlt⟩,
      fun ⟨⟨hxS, _⟩, hlt⟩ => ⟨hxS, hlt⟩⟩
  rw [heq]
  exact huT.2

/-- `\label{lemma:MWBKickOutOne}`: adding one element `u ∈ M.E` to a finite subset `S ⊆ M.E`
removes at most one element from `MWB(S)`: `|MWB(S) \ MWB(S ∪ {u})| ≤ 1`. -/
theorem lemma_mwbKickOutOne {M : Matroid α} {v : α → ℝ} {S : Set α} {u : α}
    (hS : S ⊆ M.E) (hSfin : S.Finite) (huE : u ∈ M.E) (hv : Set.InjOn v (insert u S)) :
    (mwbOn M v S \ mwbOn M v (insert u S)).ncard ≤ 1 := by
  have hinsE : insert u S ⊆ M.E := insert_subset huE hS
  have hinsfin : (insert u S).Finite := hSfin.insert u
  have hB1 : M.IsBasis (mwbOn M v S) S :=
    mwbOn_isBasis hS hSfin (hv.mono (subset_insert u S))
  have hB2 : M.IsBasis (mwbOn M v (insert u S)) (insert u S) :=
    mwbOn_isBasis hinsE hinsfin hv
  have hB1fin : (mwbOn M v S).Finite := hSfin.subset (mwbOn_subset M v S)
  have hB2fin : (mwbOn M v (insert u S)).Finite :=
    hinsfin.subset (mwbOn_subset M v (insert u S))
  have hsub_inter : mwbOn M v (insert u S) ∩ S ⊆ mwbOn M v S :=
    lemma_mwbInSubset (subset_insert u S) hinsE
  have hcard_ge : (mwbOn M v S).ncard ≤ (mwbOn M v (insert u S)).ncard := by
    rw [← hB1.rk_eq_ncard, ← hB2.rk_eq_ncard]
    exact rk_mono_of_isRkFinite (M.isRkFinite_of_finite hinsfin) (subset_insert u S)
  have hdiff_sub : mwbOn M v (insert u S) \ (mwbOn M v (insert u S) ∩ S) ⊆ {u} := by
    intro x ⟨hx, hnot⟩
    have hxins : x ∈ insert u S := mwbOn_subset M v (insert u S) hx
    rcases mem_insert_iff.mp hxins with rfl | hxS
    · rfl
    · exact absurd ⟨hx, hxS⟩ hnot
  have hdiff_le_one : (mwbOn M v (insert u S) \ (mwbOn M v (insert u S) ∩ S)).ncard ≤ 1 := by
    calc (mwbOn M v (insert u S) \ (mwbOn M v (insert u S) ∩ S)).ncard
      _ ≤ ({u} : Set α).ncard := Set.ncard_le_ncard hdiff_sub (finite_singleton u)
      _ = 1 := Set.ncard_singleton u
  have hsplit2 := Set.ncard_sdiff_add_ncard_of_subset
    (inter_subset_left (s := mwbOn M v (insert u S)) (t := S)) hB2fin
  have hsplit1 := Set.ncard_sdiff_add_ncard_of_subset hsub_inter hB1fin
  have hmon : (mwbOn M v S \ mwbOn M v (insert u S)).ncard ≤
      (mwbOn M v S \ (mwbOn M v (insert u S) ∩ S)).ncard :=
    Set.ncard_le_ncard (fun x ⟨hx1, hx2⟩ => ⟨hx1, fun h => hx2 h.1⟩)
      (hB1fin.sdiff)
  omega

/-- `\label{prop:MWBisMWBofMWB}`: for any finite subset `S ⊆ M.E` and `u ∈ M.E` with injective
weights `v` on `insert u S`, `MWB(S ∪ {u}) = MWB(MWB(S) ∪ {u})`. -/
theorem prop_mwbIsMWBofMWB {M : Matroid α} {v : α → ℝ} {S : Set α} {u : α}
    (hS : S ⊆ M.E) (hSfin : S.Finite) (huE : u ∈ M.E) (hv : Set.InjOn v (insert u S)) :
    mwbOn M v (insert u S) = mwbOn M v (insert u (mwbOn M v S)) := by
  have hinsE : insert u S ⊆ M.E := insert_subset huE hS
  have hinsfin : (insert u S).Finite := hSfin.insert u
  have hB2 : M.IsBasis (mwbOn M v (insert u S)) (insert u S) :=
    mwbOn_isBasis hinsE hinsfin hv
  have hsub_mwbs : insert u (mwbOn M v S) ⊆ insert u S :=
    insert_subset_insert (mwbOn_subset M v S)
  have hB3 : M.IsBasis (mwbOn M v (insert u (mwbOn M v S))) (insert u (mwbOn M v S)) :=
    mwbOn_isBasis (hsub_mwbs.trans hinsE) (hinsfin.subset hsub_mwbs) (hv.mono hsub_mwbs)
  have h2_in : mwbOn M v (insert u S) ⊆ insert u (mwbOn M v S) := by
    intro x hx
    rcases mem_insert_iff.mp (mwbOn_subset M v (insert u S) hx) with rfl | hxS
    · exact mem_insert x _
    · exact mem_insert_of_mem u (lemma_mwbInSubset (subset_insert u S) hinsE ⟨hx, hxS⟩)
  have hsub_mwb : mwbOn M v (insert u S) ⊆ mwbOn M v (insert u (mwbOn M v S)) := by
    intro x hx
    exact lemma_mwbInSubset hsub_mwbs hinsE ⟨hx, h2_in hx⟩
  exact hB2.eq_of_subset_indep hB3.indep hsub_mwb (hB3.subset.trans hsub_mwbs)

/-- Contraction-restriction identity for `mwb` used in Lemma `\label{lemma:SampleContracted2}`:
if `A` is disjoint from `S` with `S ⊆ M.E` and `u ∈ M.E \ A`, then
`mwb ((M ／ A) ↾ insert u S) v = mwb ((M ↾ insert u (mwb ((M ／ A) ↾ S) v ∪ A)) ／ A) v`. -/
theorem mwb_contract_restrict_eq {M : Matroid α} {v : α → ℝ} {A S : Set α} {u : α}
    (hS : S ⊆ M.E) (hSfin : S.Finite) (hAS : Disjoint A S)
    (huE : u ∈ M.E) (huA : u ∉ A) (hv : Set.InjOn v (insert u S)) :
    mwb ((M ／ A) ↾ insert u S) v =
      mwb ((M ↾ insert u (mwb ((M ／ A) ↾ S) v ∪ A)) ／ A) v := by
  have hS_sub : S ⊆ (M ／ A).E := by
    rw [contract_ground]
    exact subset_sdiff.mpr ⟨hS, hAS.symm⟩
  have hu_mem : u ∈ (M ／ A).E := ⟨huE, huA⟩
  have hprop := prop_mwbIsMWBofMWB (M := M ／ A) (v := v) (S := S) (u := u)
    hS_sub hSfin hu_mem hv
  have hA_sub : A ⊆ insert u (mwb ((M ／ A) ↾ S) v ∪ A) :=
    subset_union_right.trans (subset_insert u _)
  have hdiff_eq : insert u (mwb ((M ／ A) ↾ S) v ∪ A) \ A = insert u (mwb ((M ／ A) ↾ S) v) := by
    have hdisj_B : Disjoint (mwb ((M ／ A) ↾ S) v) A :=
      hAS.symm.mono_left (mwbOn_subset (M ／ A) v S)
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_union]
    constructor
    · rintro ⟨rfl | hxB | hxA, hxnotA⟩
      · exact Or.inl rfl
      · exact Or.inr hxB
      · exact absurd hxA hxnotA
    · rintro (rfl | hxB)
      · exact ⟨Or.inl rfl, huA⟩
      · exact ⟨Or.inr (Or.inl hxB), fun hxA => hdisj_B.le_bot ⟨hxB, hxA⟩⟩
  rw [restrict_contract_eq_contract_restrict M hA_sub, hdiff_eq]
  exact hprop

end MWBProperties

end Papers.arxiv_2211_02755

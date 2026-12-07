module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
public import «Papers».arxiv_2211_17199.AdviceNP
import «Papers».arxiv_2211_17199.SetCoverNP
public import CslibFrontier.Computability.Complexity.Problems.SetCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of `AG-MRM` and `AG-MaxSA-MRM` (Section 5 / Theorem `thm:hardness`)

Formalizes Section 5.1 (`main.tex:1370-1403`) and Supplement Section B.1 (`main.tex:2506-2582`) of
Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz (*Resource Sharing Through Multi-Round Matchings*):

1. **Theorem `thm:hardness`** (`AGMRMOneGtOneLang_npHard`, `AGMRMOneGtOneLang_npComplete`,
   `AGMRMLang_npHard`, `AGMRMLang_npComplete`): `AG-MRM` is NP-complete even when exactly one agent
   has `ρ_i > 1`, proved via the exact Minimum Set Cover reduction `scToAGMRMOne` (using
   `SetCover_npHard` from `SetCoverNP.lean`).
2. **Corollary `cor:agmaxsa-mrm-hard`** (`AGMaxSAMRMLang_npHard`, `AGMaxSAMRMLang_npComplete`):
   `AG-MaxSA-MRM` is NP-complete.

## Main definitions

- `scToRawAG`, `scToAGMRMOne`: polynomial-time reduction `SetCover ≤_p AGMRMOneGtOneLang`.

## Main results

- `polyTimeReducible_SetCover_AGMRMOne`, `AGMRMOneGtOneLang_npHard`,
  `AGMRMOneGtOneLang_npComplete`, `AGMRMLang_npHard`, `AGMRMLang_npComplete`.
- `AGMaxSAMRMLang_npHard`, `AGMaxSAMRMLang_npComplete`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Reduction `SetCover ≤_p AGMRMOneGtOneLang` (Theorem `thm:hardness`) -/

/-- Deduplicated ground elements `U = {z_0, …, z_{t-1}}` of a `SetSystem`. -/
@[expose] def scDistinctGround (S : SetSystem) : List ℕ :=
  selectDistinct S.ground (List.replicate S.ground.length true)

/-- Resource list `R` consisting of pairs `(j, h)` with `z_j ∈ A_h` (`main.tex:2534-2536`). -/
@[expose] def scResources (S : SetSystem) : List (ℕ × ℕ) :=
  let U := scDistinctGround S
  (List.range U.length).flatMap fun j =>
    ((List.range S.sets.length).filter fun h =>
      decide (U.getD j 0 ∈ S.sets.getD h [])).map fun h => (j, h)

/-- Block-assignment list for the `∑_j (t · deg(z_j) - 1)` simple agents (`main.tex:2536-2538`). -/
@[expose] def scSimpleBlocks (S : SetSystem) : List ℕ :=
  let U := scDistinctGround S
  let t := U.length
  (List.range t).flatMap fun j =>
    let deg := ((List.range S.sets.length).filter fun h =>
      decide (U.getD j 0 ∈ S.sets.getD h [])).length
    List.replicate (t * deg - 1) j

/-- Main `RawAGInstance` constructed from a `SetCover` instance `(S, α)` (`main.tex:2527-2549`). -/
@[expose] def scToRawAG (S : SetSystem) (α : ℕ) : RawAGInstance :=
  let U := scDistinctGround S
  let t := U.length
  let q := S.sets.length
  let R := scResources S
  let blocks := scSimpleBlocks S
  let special : ((List ℕ × ℕ) × List ℕ) × ℕ := (((List.range t, t), List.replicate q 1), α)
  let simples := blocks.map fun _ => (((List.range t, 1), []), 0)
  let specialEdges := R.zipIdx.map fun p => ((0, p.2), [p.1.2])
  let simpleEdges := blocks.zipIdx.flatMap fun bp =>
    (R.zipIdx.filter fun rp => decide (rp.1.1 = bp.1)).map fun rp => ((1 + bp.2, rp.2), [])
  { numResources := R.length
    numRounds := t
    agents := special :: simples
    restrictedEdges := specialEdges ++ simpleEdges }

/-- Fixed YES instance of `AGMRMOneGtOneLang` (`1` resource, `2` rounds, `1` agent with `ρ = 2`). -/
def agOneYes : RawAGInstance :=
  ⟨1, 2, [((([0, 1], 2), []), 0)], [((0, 0), [])]⟩

/-- Fixed NO instance of `AGMRMOneGtOneLang` (`0` resources, `2` rounds, `1` agent with `ρ = 2`). -/
def agOneNo : RawAGInstance :=
  ⟨0, 2, [((([0, 1], 2), []), 0)], []⟩

/-- Full polynomial-time reduction `SetCover ≤_p AGMRMOneGtOneLang` (`main.tex:2524-2581`),
handling degenerate `|U| ≤ 1` and uncoverable instances cleanly. -/
@[expose] def scToAGMRMOne (p : SetSystem × ℕ) : RawAGInstance :=
  let S := p.1
  let α := p.2
  let t := (scDistinctGround S).length
  if !S.coverableBool then agOneNo
  else if decide (t = 0) then agOneYes
  else if decide (t = 1) then (if decide (1 ≤ α) then agOneYes else agOneNo)
  else scToRawAG S α

private theorem agOneYes_mem : agOneYes ∈ AGMRMOneGtOneLang := by
  have hwf : agOneYes.IsWellFormed := by
    rw [← RawAGInstance.isWellFormedBool_eq_true_iff]; decide
  have hone : agOneYes.HasOneGtOne := by
    rw [← RawAGInstance.hasOneGtOneBool_eq_true_iff hwf]; decide
  rw [mem_AGMRMOneGtOneLang_iff, mem_AGMRMLang_iff]
  refine ⟨⟨hwf, ?_⟩, hone⟩
  rw [AGInstance.isAGMRMSolvable_iff]
  refine ⟨fun _ => ∅, (AGInstance.isValidAdvice_iff _ _).2 fun i => by
    rw [AGInstance.removalCost_eq_sum]
    simp only [Finset.sum_empty]
    exact Nat.cast_nonneg _, ?_⟩
  let a0 : Fin (agOneYes.toAGInstance.inducedMRM fun _ => ∅).n := ⟨0, by decide⟩
  let b0 : Fin (agOneYes.toAGInstance.inducedMRM fun _ => ∅).m := ⟨0, by decide⟩
  let M : KRoundMatching (agOneYes.toAGInstance.inducedMRM fun _ => ∅) :=
    { round := fun _ => {(a0, b0)}
      isMatching := fun _ => by
        refine ⟨fun e he => ?_, fun i j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j h₁ h₂ => ?_⟩
        · obtain rfl := Finset.mem_singleton.1 he
          exact (AGInstance.inducedMRM_compat_eq_true_iff _ _ _ _).2
            ⟨by decide, fun t _ => Fin.elim0 t⟩
        · have hj1 := congrArg Prod.snd (Finset.mem_singleton.1 h₁)
          have hj2 := congrArg Prod.snd (Finset.mem_singleton.1 h₂)
          exact hj1.trans hj2.symm
        · have hi1 := congrArg Prod.fst (Finset.mem_singleton.1 h₁)
          have hi2 := congrArg Prod.fst (Finset.mem_singleton.1 h₂)
          exact hi1.trans hi2.symm
      mem_permRounds := fun r e he => by
        obtain rfl := Finset.mem_singleton.1 he
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        fin_cases r <;> decide }
  refine ⟨M, (KRoundMatching.isSatisfyingAll_iff M).2 fun i => ?_⟩
  rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card]
  have hi0 : i = a0 := Fin.ext (Nat.lt_one_iff.1 (i.isLt : i.val < 1))
  subst hi0
  have hall : M.matchedRounds a0 = univ := by
    ext r
    simp only [Finset.mem_univ, iff_true, KRoundMatching.mem_matchedRounds_iff]
    exact ⟨b0, Finset.mem_singleton_self (a0, b0)⟩
  rw [hall, Finset.card_univ, Fintype.card_fin]
  have hreq : (agOneYes.toAGInstance.inducedMRM fun _ => ∅).req a0 = 2 := by
    exact agOneYes.toAGInstance_req_of_isWellFormed hwf a0
  rw [hreq]
  exact le_rfl

private theorem agOneNo_not_mem : agOneNo ∉ AGMRMOneGtOneLang := by
  intro h
  rw [mem_AGMRMOneGtOneLang_iff, mem_AGMRMLang_iff, AGInstance.isAGMRMSolvable_iff] at h
  rcases h with ⟨⟨hwf, C, _, M, hM⟩, _⟩
  let i0 : Fin (agOneNo.toAGInstance.inducedMRM C).n := ⟨0, by change 0 < 1; omega⟩
  have hsat := (KRoundMatching.isSatisfyingAll_iff M).1 hM i0
  rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card] at hsat
  have hreq : (agOneNo.toAGInstance.inducedMRM C).req i0 = 2 :=
    agOneNo.toAGInstance_req_of_isWellFormed hwf i0
  have hemp : M.matchedRounds i0 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 fun r hr => ?_
    obtain ⟨j, _⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
    exact Fin.elim0 j
  rw [hreq, hemp, Finset.card_empty] at hsat
  omega

private theorem mem_scResources_iff (S : SetSystem) (j h : ℕ) :
    (j, h) ∈ scResources S ↔
      j < (scDistinctGround S).length ∧ h < S.sets.length ∧
      (scDistinctGround S).getD j 0 ∈ S.sets.getD h [] := by
  simp only [scResources, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', h', ⟨hh', hmem⟩, rfl, rfl⟩; exact ⟨hj', hh', hmem⟩
  · rintro ⟨hj, hh, hmem⟩; exact ⟨j, hj, h, ⟨hh, hmem⟩, rfl, rfl⟩

private theorem nodup_scResources (S : SetSystem) : (scResources S).Nodup := by
  unfold scResources
  refine List.nodup_flatMap.2
    ⟨fun j _ => ((List.nodup_range).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro j₁ j₂ _ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
  exact hne (Prod.mk.inj heq).1.symm

private theorem scToRawAG_isWellFormed (S : SetSystem) (α : ℕ)
    (ht : 2 ≤ (scDistinctGround S).length) : (scToRawAG S α).IsWellFormed := by
  rw [← RawAGInstance.isWellFormedBool_eq_true_iff]
  unfold RawAGInstance.isWellFormedBool
  have hvalid : RawMRMInstance.validRoundCount (scDistinctGround S).length
      (List.range (scDistinctGround S).length) = (scDistinctGround S).length := by
    rw [RawMRMInstance.validRoundCount_eq_card]
    have hall : (univ.filter fun r : Fin (scDistinctGround S).length =>
        r.val ∈ List.range (scDistinctGround S).length) = univ := by
      ext r; simp
    rw [hall, Finset.card_univ, Fintype.card_fin]
  simp only [scToRawAG, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Function.comp_def, hvalid]
  refine ⟨⟨le_rfl, fun c hc => ?_⟩, fun _ _ => ⟨by omega, fun c hc => absurd hc (by simp)⟩⟩
  obtain rfl := List.eq_of_mem_replicate hc
  omega

private theorem scToRawAG_hasOneGtOne (S : SetSystem) (α : ℕ)
    (ht : 2 ≤ (scDistinctGround S).length) : (scToRawAG S α).HasOneGtOne := by
  have hwf := scToRawAG_isWellFormed S α ht
  rw [← RawAGInstance.hasOneGtOneBool_eq_true_iff hwf]
  unfold RawAGInstance.hasOneGtOneBool
  rw [decide_eq_true_eq]
  have hlen : (scToRawAG S α).agents.length = (scSimpleBlocks S).length + 1 := by
    simp [scToRawAG]
  have hfilt : ((List.range (scToRawAG S α).agents.length).filter fun i =>
      decide (1 < ((scToRawAG S α).agents.getD i ((([], 0), []), 0)).1.1.2)) = [0] := by
    rw [hlen, List.range_succ_eq_map, List.filter_cons]
    have h0 : ((scToRawAG S α).agents.getD 0 ((([], 0), []), 0)).1.1.2 =
        (scDistinctGround S).length := by
      rw [List.getD_eq_getElem _ _ (by simp [scToRawAG])]; rfl
    have h0b : decide (1 < ((scToRawAG S α).agents.getD 0 ((([], 0), []), 0)).1.1.2) = true := by
      rw [h0, decide_eq_true_eq]; omega
    simp only [h0b, ↓reduceIte]
    congr 1
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    have haLt : a < (scSimpleBlocks S).length := List.mem_range.1 ha
    have hlt : a + 1 < (scToRawAG S α).agents.length := by simp [scToRawAG]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp [scToRawAG]
  rw [hfilt]; rfl

private theorem scToRawAG_permRounds_univ (S : SetSystem) (α : ℕ)
    (i : Fin (scToRawAG S α).toAGInstance.n) (r : Fin (scToRawAG S α).toAGInstance.k) :
    r ∈ (scToRawAG S α).toAGInstance.permRounds i := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hi : i.val < (scToRawAG S α).agents.length := i.isLt
  have h1 : ((scToRawAG S α).agents[i.val]'hi).1.1.1 = List.range (scDistinctGround S).length := by
    have hmem : (scToRawAG S α).agents[i.val]'hi ∈ (scToRawAG S α).agents := List.getElem_mem hi
    generalize (scToRawAG S α).agents[i.val]'hi = row at hmem ⊢
    simp only [scToRawAG, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨_, _, rfl⟩ <;> rfl
  change r.val ∈ ((scToRawAG S α).agents[i.val]'hi).1.1.1
  rw [h1, List.mem_range]
  exact r.isLt

private theorem card_resources_block (S : SetSystem) {j : ℕ}
    (hj : j < (scDistinctGround S).length) :
    ((univ : Finset (Fin (scResources S).length)).filter fun idx =>
      ((scResources S)[idx.val]'idx.isLt).1 = j).card =
    ((List.range S.sets.length).filter fun h =>
      decide ((scDistinctGround S).getD j 0 ∈ S.sets.getD h [])).length := by
  classical
  have hnd : ((List.range S.sets.length).filter fun h =>
      decide ((scDistinctGround S).getD j 0 ∈ S.sets.getD h [])).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun idx _ => ((scResources S)[idx.val]'idx.isLt).2) ?_ ?_ ?_
  · intro idx hidx
    have h1 := (Finset.mem_filter.1 hidx).2
    have hm := (mem_scResources_iff S
      ((scResources S)[idx.val]'idx.isLt).1 ((scResources S)[idx.val]'idx.isLt).2).1
      (List.getElem_mem idx.isLt)
    rw [h1] at hm
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hm.2.1, hm.2.2⟩
  · intro idx₁ h₁ idx₂ h₂ heq
    have hp : (scResources S)[idx₁.val]'idx₁.isLt = (scResources S)[idx₂.val]'idx₂.isLt :=
      Prod.ext ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm) heq
    exact Fin.ext ((nodup_scResources S).getElem_inj_iff.1 hp)
  · intro h hh
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hh
    have hm : (j, h) ∈ scResources S := (mem_scResources_iff S j h).2 ⟨hj, hh.1, hh.2⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hm
    refine ⟨⟨idx, hidx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hget]⟩, by rw [hget]⟩

private theorem card_simpleBlocks_eq (S : SetSystem) {j : ℕ}
    (hj : j < (scDistinctGround S).length) :
    ((univ : Finset (Fin (scSimpleBlocks S).length)).filter fun a =>
      (scSimpleBlocks S)[a.val]'a.isLt = j).card =
    (scDistinctGround S).length *
      ((List.range S.sets.length).filter fun h =>
        decide ((scDistinctGround S).getD j 0 ∈ S.sets.getD h [])).length - 1 := by
  classical
  have hcnt : ((univ : Finset (Fin (scSimpleBlocks S).length)).filter fun a =>
      (scSimpleBlocks S)[a.val]'a.isLt = j).card = (scSimpleBlocks S).count j := by
    rw [List.count_eq_length_filter]
    have hnd : ((List.range (scSimpleBlocks S).length).filter fun a =>
        decide ((scSimpleBlocks S).getD a 0 = j)).Nodup := (List.nodup_range).filter _
    have hlen : ((scSimpleBlocks S).filter (· == j)).length =
        ((List.range (scSimpleBlocks S).length).filter fun a =>
          decide ((scSimpleBlocks S).getD a 0 = j)).length := by
      have hmap : scSimpleBlocks S =
          (List.range (scSimpleBlocks S).length).map fun a => (scSimpleBlocks S).getD a 0 := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ _ hi).symm
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      congr 1
    rw [hlen, ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro a ha
      have ha' := (Finset.mem_filter.1 ha).2
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨a.isLt, by rwa [List.getD_eq_getElem _ _ a.isLt]⟩
    · intro a ha
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
      refine ⟨⟨a, ha.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ ha.1] at ha
      exact ha.2
  rw [hcnt]
  unfold scSimpleBlocks
  rw [List.count_flatMap]
  have hsum : ((List.range (scDistinctGround S).length).map fun j' =>
      (List.replicate ((scDistinctGround S).length *
        ((List.range S.sets.length).filter fun h =>
          decide ((scDistinctGround S).getD j' 0 ∈ S.sets.getD h [])).length - 1) j').count j).sum =
      ∑ j' ∈ Finset.range (scDistinctGround S).length,
        if j' = j then (scDistinctGround S).length *
          ((List.range S.sets.length).filter fun h =>
            decide ((scDistinctGround S).getD j' 0 ∈ S.sets.getD h [])).length - 1
        else 0 := by
    rw [← List.sum_toFinset _ List.nodup_range]
    have hto : (List.range (scDistinctGround S).length).toFinset =
        Finset.range (scDistinctGround S).length := by ext x; simp
    rw [hto]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [List.count_replicate]
    by_cases hjj : j' = j
    · simp [hjj]
    · simp [hjj]
  dsimp only [Function.comp_def]
  rw [hsum, Finset.sum_ite_eq' (Finset.range (scDistinctGround S).length) j]
  simp [hj]

private theorem rawAG_mem_edgeLabels_iff (x : RawAGInstance) (i : Fin x.toAGInstance.n)
    (j : Fin x.toAGInstance.m) (t : Fin (x.toAGInstance.numLabels i)) :
    t ∈ x.toAGInstance.edgeLabels i j ↔
      (x.restrictedEdges.any fun p =>
        decide (p.1 = (i.val, j.val)) && decide (t.val ∈ p.2)) = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))

private theorem scToRawAG_special_edge (S : SetSystem) (α : ℕ)
    (idx : Fin (scToRawAG S α).toAGInstance.m) :
    (scToRawAG S α).toAGInstance.edgeInGR
      (⟨0, by simp [scToRawAG, RawAGInstance.toAGInstance]⟩, idx) = true ∧
    (scToRawAG S α).toAGInstance.edgeLabels
      ⟨0, by simp [scToRawAG, RawAGInstance.toAGInstance]⟩ idx =
      {⟨((scResources S)[idx.val]'idx.isLt).2, by
        have hm := (mem_scResources_iff S
          ((scResources S)[idx.val]'idx.isLt).1 ((scResources S)[idx.val]'idx.isLt).2).1
          (List.getElem_mem idx.isLt)
        change ((scResources S)[idx.val]'idx.isLt).2 < (List.replicate S.sets.length 1).length
        rw [List.length_replicate]
        exact hm.2.1⟩} := by
  have hidxLt : idx.val < (scResources S).length := idx.isLt
  constructor
  · simp only [RawAGInstance.toAGInstance, scToRawAG, List.any_append, List.any_map,
      Bool.or_eq_true, List.any_eq_true, Function.comp_def, decide_eq_true_eq]
    refine Or.inl ⟨((scResources S)[idx.val]'hidxLt, idx.val), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx.val, by rw [List.length_zipIdx]; exact hidxLt, by simp⟩
  · ext t
    rw [rawAG_mem_edgeLabels_iff, Finset.mem_singleton]
    simp only [scToRawAG, List.any_append, List.any_map, List.any_flatMap, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, Function.comp_def, decide_eq_true_eq, Prod.mk.injEq,
      List.mem_singleton, List.not_mem_nil, and_false, exists_false, or_false]
    constructor
    · rintro ⟨⟨r, idx'⟩, hzip, ⟨_, hidxEq⟩, htEq⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hzip
      have hk' : k < (scResources S).length := by simpa only [List.length_zipIdx] using hk
      have hp : ((scResources S)[k]'hk', 0 + k) = (r, idx') := by
        simpa only [List.getElem_zipIdx] using hget
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp only [Nat.zero_add] at hidxEq
      subst hidxEq
      exact Fin.ext htEq
    · intro htEq
      refine ⟨((scResources S)[idx.val]'hidxLt, idx.val), ?_, ⟨trivial, rfl⟩,
        congrArg Fin.val htEq⟩
      rw [List.mem_iff_getElem]
      exact ⟨idx.val, by rw [List.length_zipIdx]; exact hidxLt, by simp⟩

private theorem scToRawAG_simple_edge_iff (S : SetSystem) (α : ℕ)
    (a : Fin (scSimpleBlocks S).length) (idx : Fin (scToRawAG S α).toAGInstance.m) :
    (scToRawAG S α).toAGInstance.edgeInGR
      (⟨1 + a.val, by simp [scToRawAG, RawAGInstance.toAGInstance]; omega⟩, idx) = true ↔
      ((scResources S)[idx.val]'idx.isLt).1 = (scSimpleBlocks S)[a.val]'a.isLt := by
  have hidxLt : idx.val < (scResources S).length := idx.isLt
  simp only [RawAGInstance.toAGInstance, scToRawAG, List.any_append, List.any_map,
    List.any_flatMap, Bool.or_eq_true, List.any_eq_true, List.mem_filter, Function.comp_def,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨_, _, h0, _⟩ | ⟨⟨j_a, a'⟩, hzipA, ⟨r, idx'⟩, ⟨hzipR, hrj⟩, haEq, hidxEq⟩)
    · omega
    · obtain ⟨kA, hkA, hgetA⟩ := List.mem_iff_getElem.1 hzipA
      have hkA' : kA < (scSimpleBlocks S).length := by simpa only [List.length_zipIdx] using hkA
      have hpA : ((scSimpleBlocks S)[kA]'hkA', 0 + kA) = (j_a, a') := by
        simpa only [List.getElem_zipIdx] using hgetA
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpA
      obtain ⟨kR, hkR, hgetR⟩ := List.mem_iff_getElem.1 hzipR
      have hkR' : kR < (scResources S).length := by simpa only [List.length_zipIdx] using hkR
      have hpR : ((scResources S)[kR]'hkR', 0 + kR) = (r, idx') := by
        simpa only [List.getElem_zipIdx] using hgetR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpR
      simp only [Nat.zero_add] at haEq hidxEq
      have ha' : kA = a.val := by omega
      subst ha'; subst hidxEq
      exact hrj
  · intro heq
    refine Or.inr ⟨((scSimpleBlocks S)[a.val]'a.isLt, a.val), ?_,
      ((scResources S)[idx.val]'hidxLt, idx.val), ⟨?_, heq⟩, rfl, rfl⟩
    · rw [List.mem_iff_getElem]
      exact ⟨a.val, by rw [List.length_zipIdx]; exact a.isLt, by simp⟩
    · rw [List.mem_iff_getElem]
      exact ⟨idx.val, by rw [List.length_zipIdx]; exact hidxLt, by simp⟩

/-- Correctness of `scToAGMRMOne` (`main.tex:2550-2581`):
`scToAGMRMOne p ∈ AGMRMOneGtOneLang ↔ p ∈ SetCover`. -/
theorem scToAGMRMOne_mem_iff (p : SetSystem × ℕ) :
    scToAGMRMOne p ∈ AGMRMOneGtOneLang ↔ p ∈ SetCover := by
  classical
  rcases p with ⟨S, α⟩
  unfold scToAGMRMOne
  dsimp only
  set U := scDistinctGround S
  set t := U.length
  set q := S.sets.length
  by_cases hcov : S.Coverable
  · have hcovB : S.coverableBool = true := (SetSystem.coverableBool_eq_true_iff S).2 hcov
    simp only [hcovB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht0 : t = 0
    · simp only [ht0, decide_true, ↓reduceIte, agOneYes_mem, true_iff, mem_SetCover_iff,
        SetSystem.IsCover]
      refine ⟨∅, fun u hu => ?_, Nat.zero_le _⟩
      have huU : u ∈ U := mem_selectDistinct_replicate.2 hu
      have hnil : U = [] := List.eq_nil_of_length_eq_zero ht0
      simp [hnil] at huU
    · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases ht1 : t = 1
      · simp only [ht1, decide_true, ↓reduceIte]
        have hiff1 : (S, α) ∈ SetCover ↔ 1 ≤ α := by
          rw [mem_SetCover_iff]
          constructor
          · rintro ⟨C, hC, hle⟩
            have hne : U ≠ [] := fun h => by
              have hlen : U.length = 1 := ht1
              have := congrArg List.length h
              simp only [List.length_nil] at this
              omega
            obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil U hne
            obtain ⟨h, hhC, _⟩ := hC u₀ (mem_selectDistinct_replicate.1 hu₀)
            have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨h, hhC⟩
            omega
          · intro h1
            have hu0lt : 0 < U.length := by omega
            have hu0G : U[0]'hu0lt ∈ S.ground :=
              mem_selectDistinct_replicate.1 (List.getElem_mem hu0lt)
            obtain ⟨C₀, hC₀⟩ := hcov
            obtain ⟨h, _, hhMem⟩ := hC₀ (U[0]'hu0lt) hu0G
            refine ⟨{h}, fun u hu => ?_, by simpa using h1⟩
            have huU : u ∈ U := mem_selectDistinct_replicate.2 hu
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 huU
            have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨h, Finset.mem_singleton_self h, hhMem⟩
        rw [hiff1]
        by_cases h1 : 1 ≤ α
        · simp [h1, agOneYes_mem]
        · simp [h1, agOneNo_not_mem]
      · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have ht2 : 2 ≤ t := by omega
        have hwf := scToRawAG_isWellFormed S α ht2
        have hone := scToRawAG_hasOneGtOne S α ht2
        rw [mem_AGMRMOneGtOneLang_iff, mem_AGMRMLang_iff, AGInstance.isAGMRMSolvable_iff,
          mem_SetCover_iff]
        simp only [hwf, hone, and_true, true_and]
        let G := (scToRawAG S α).toAGInstance
        have hG_m : G.m = (scResources S).length := rfl
        have hG_k : G.k = t := rfl
        have hG_n : G.n = 1 + (scSimpleBlocks S).length := by
          simp [G, RawAGInstance.toAGInstance, scToRawAG]; omega
        let x0 : Fin G.n := ⟨0, by simp [G, RawAGInstance.toAGInstance, scToRawAG]⟩
        have hnum0 : G.numLabels x0 = q := by
          simp [G, x0, RawAGInstance.toAGInstance, scToRawAG]; rfl
        have hbud0 : G.budget x0 = (α : ℝ) := rfl
        have hreq0 : G.req x0 = t := by
          have := (scToRawAG S α).toAGInstance_req_of_isWellFormed hwf x0
          simpa [G, x0, scToRawAG] using this
        have hcost0 : ∀ l : Fin (G.numLabels x0), G.cost x0 l = 1 := fun l => by
          have := (scToRawAG S α).toAGInstance_cost_of_isWellFormed hwf x0 l
          simpa [G, x0, scToRawAG] using this
        have hdeg_pos : ∀ j (hj : j < t),
            1 ≤ ((List.range q).filter fun h =>
              decide (U.getD j 0 ∈ S.sets.getD h [])).length := by
          intro j hj
          have huG : U[j]'hj ∈ S.ground := mem_selectDistinct_replicate.1 (List.getElem_mem hj)
          obtain ⟨C₀, hC₀⟩ := hcov
          obtain ⟨h, _, hhMem⟩ := hC₀ (U[j]'hj) huG
          refine List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.2
            ⟨List.mem_range.2 h.isLt, decide_eq_true ?_⟩))
          rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h.isLt]
          exact hhMem
        constructor
        · -- Backward: advice `C` + matching `M` satisfying all agents gives a set cover `≤ α`.
          rintro ⟨C, hC, M, hM⟩
          let C₀ : Finset (Fin q) := (C x0).map
            ⟨fun l : Fin (G.numLabels x0) => ⟨l.val, by rw [← hnum0]; exact l.isLt⟩,
              fun _ _ h => Fin.ext (congrArg (Fin.val : Fin q → ℕ) h)⟩
          have hC₀_card : C₀.card ≤ α := by
            rw [Finset.card_map]
            have hb := (AGInstance.isValidAdvice_iff G C).1 hC x0
            rw [AGInstance.removalCost_eq_sum] at hb
            have hsum : ∑ l ∈ C x0, G.cost x0 l = ((C x0).card : ℝ) := by
              simp [hcost0]
            rw [hsum, hbud0] at hb
            exact_mod_cast hb
          -- For every block `j < t`, `x0` uses resources in block `j` in at most `1` round.
          have hblock_le_one : ∀ j (hj : j < t),
              ((univ : Finset (Fin G.k)).filter fun r =>
                ∃ idx : Fin G.m, ((scResources S)[idx.val]'idx.isLt).1 = j ∧
                  (x0, idx) ∈ M.round r).card ≤ 1 := by
            intro j hj
            let Yj : Finset (Fin G.m) := univ.filter fun idx =>
              ((scResources S)[idx.val]'idx.isLt).1 = j
            let Aj : Finset (Fin (scSimpleBlocks S).length) := univ.filter fun a =>
              (scSimpleBlocks S)[a.val]'a.isLt = j
            let X0j : Finset (Fin G.k × Fin G.m) :=
              (univ ×ˢ Yj).filter fun p => (x0, p.2) ∈ M.round p.1
            have hYj_card : Yj.card = ((List.range q).filter fun h =>
                decide (U.getD j 0 ∈ S.sets.getD h [])).length :=
              card_resources_block S hj
            have hAj_card : Aj.card = t * Yj.card - 1 := by
              rw [hYj_card]; exact card_simpleBlocks_eq S hj
            have hslot_le : Aj.card + X0j.card ≤
                (univ ×ˢ Yj : Finset (Fin G.k × Fin G.m)).card := by
              have hchoose : ∀ a ∈ Aj, ∃ p : Fin G.k × Fin G.m,
                  p ∈ (univ ×ˢ Yj) \ X0j ∧
                  ((⟨1 + a.val, by
                      simp [G, RawAGInstance.toAGInstance, scToRawAG]; omega⟩ : Fin G.n),
                    p.2) ∈ M.round p.1 := by
                intro a ha
                let fa : Fin G.n :=
                  ⟨1 + a.val, by simp [G, RawAGInstance.toAGInstance, scToRawAG]; omega⟩
                have hsat : (G.inducedMRM C).req fa ≤ (M.matchedRounds fa).card :=
                  (KRoundMatching.assignedCount_eq_card M fa) ▸
                    (KRoundMatching.isSatisfied_iff M fa).1
                      ((KRoundMatching.isSatisfyingAll_iff M).1 hM fa)
                have hreq_a : (G.inducedMRM C).req fa = 1 := by
                  change G.req fa = 1
                  rw [(scToRawAG S α).toAGInstance_req_of_isWellFormed hwf fa]
                  have h1a : 1 + a.val = a.val + 1 := Nat.add_comm 1 a.val
                  simp [scToRawAG, fa, h1a]
                rw [hreq_a] at hsat
                obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < (M.matchedRounds fa).card)
                obtain ⟨idx, hidx⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
                have hcomp := (AGInstance.inducedMRM_compat_eq_true_iff G C fa idx).1
                  ((M.isMatching r).1 _ hidx)
                have hblk : ((scResources S)[idx.val]'idx.isLt).1 = j := by
                  have := (scToRawAG_simple_edge_iff S α a idx).1 hcomp.1
                  exact this.trans (Finset.mem_filter.1 ha).2
                have hpIn : (r, idx) ∈ univ ×ˢ Yj :=
                  Finset.mem_product.2
                    ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hblk⟩⟩
                have hpNot : (r, idx) ∉ X0j := fun h0 => by
                  have hm0 := (Finset.mem_filter.1 h0).2
                  have := congrArg Fin.val ((M.isMatching r).2.2 x0 fa idx hm0 hidx)
                  simp [x0, fa] at this
                  omega
                exact ⟨(r, idx), Finset.mem_sdiff.2 ⟨hpIn, hpNot⟩, hidx⟩
              have hAj_le : Aj.card ≤ ((univ ×ˢ Yj) \ X0j).card := by
                rw [← Finset.card_attach]
                refine Finset.card_le_card_of_injOn
                  (fun a => Classical.choose (hchoose a.1 a.2))
                  (fun a _ => Finset.mem_coe.2 (Classical.choose_spec (hchoose a.1 a.2)).1)
                  (fun a₁ _ a₂ _ heq => ?_)
                have hm1 := (Classical.choose_spec (hchoose a₁.1 a₁.2)).2
                have hm2 := (Classical.choose_spec (hchoose a₂.1 a₂.2)).2
                dsimp only at heq
                rw [heq] at hm1
                have := congrArg Fin.val ((M.isMatching _).2.2 _ _ _ hm1 hm2)
                dsimp only at this
                exact Subtype.ext (Fin.ext (by omega))
              have hsub : X0j ⊆ univ ×ˢ Yj := Finset.filter_subset _ _
              have hsplit := Finset.card_sdiff_add_card_eq_card hsub
              omega
            have hprod : (univ ×ˢ Yj : Finset (Fin G.k × Fin G.m)).card = t * Yj.card := by
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hG_k]
            have hposY : 1 ≤ Yj.card := by rw [hYj_card]; exact hdeg_pos j hj
            have hX0j_le : X0j.card ≤ 1 := by
              have : 1 ≤ t * Yj.card := by nlinarith
              omega
            have hproj : ((univ : Finset (Fin G.k)).filter fun r =>
                ∃ idx : Fin G.m, ((scResources S)[idx.val]'idx.isLt).1 = j ∧
                  (x0, idx) ∈ M.round r).card ≤ X0j.card := by
              refine Finset.card_le_card_of_injOn
                (fun r => (r, if h : ∃ idx : Fin G.m,
                    ((scResources S)[idx.val]'idx.isLt).1 = j ∧ (x0, idx) ∈ M.round r
                  then Classical.choose h
                  else Classical.choose (Finset.card_pos.1 (by omega : 0 < Yj.card)))) ?_ ?_
              · intro r hr
                have hr' := (Finset.mem_filter.1 hr).2
                simp only [hr', ↓reduceDIte]
                have hsp := Classical.choose_spec hr'
                exact Finset.mem_filter.2 ⟨Finset.mem_product.2
                  ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.1⟩⟩, hsp.2⟩
              · intro r₁ _ r₂ _ heq
                exact (Prod.mk.inj heq).1
            exact hproj.trans hX0j_le
          -- Show `C₀` covers every `u ∈ S.ground`.
          refine ⟨C₀, fun u hu => ?_, hC₀_card⟩
          have huU : u ∈ U := mem_selectDistinct_replicate.2 hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 huU
          have hex : ∃ r : Fin G.k, ∃ idx : Fin G.m,
              ((scResources S)[idx.val]'idx.isLt).1 = j ∧ (x0, idx) ∈ M.round r := by
            by_contra hno
            push Not at hno
            have hsat0 : t ≤ (M.matchedRounds x0).card :=
              hreq0 ▸ (KRoundMatching.assignedCount_eq_card M x0) ▸
                (KRoundMatching.isSatisfied_iff M x0).1
                  ((KRoundMatching.isSatisfyingAll_iff M).1 hM x0)
            have hsub : M.matchedRounds x0 ⊆
                ((Finset.range t).erase j).biUnion fun j' =>
                  (univ : Finset (Fin G.k)).filter fun r =>
                    ∃ idx : Fin G.m, ((scResources S)[idx.val]'idx.isLt).1 = j' ∧
                      (x0, idx) ∈ M.round r := by
              intro r hr
              obtain ⟨idx, hidx⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
              have hmemR := (mem_scResources_iff S
                ((scResources S)[idx.val]'idx.isLt).1 ((scResources S)[idx.val]'idx.isLt).2).1
                (List.getElem_mem idx.isLt)
              have hne : ((scResources S)[idx.val]'idx.isLt).1 ≠ j := fun heq => hno r idx heq hidx
              exact Finset.mem_biUnion.2
                ⟨((scResources S)[idx.val]'idx.isLt).1,
                  Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 hmemR.1⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, idx, rfl, hidx⟩⟩
            have hle : (M.matchedRounds x0).card ≤ ((Finset.range t).erase j).card := by
              calc (M.matchedRounds x0).card
                  ≤ (((Finset.range t).erase j).biUnion fun j' =>
                      (univ : Finset (Fin G.k)).filter fun r =>
                        ∃ idx : Fin G.m, ((scResources S)[idx.val]'idx.isLt).1 = j' ∧
                          (x0, idx) ∈ M.round r).card := Finset.card_le_card hsub
                _ ≤ ∑ j' ∈ (Finset.range t).erase j,
                      ((univ : Finset (Fin G.k)).filter fun r =>
                        ∃ idx : Fin G.m, ((scResources S)[idx.val]'idx.isLt).1 = j' ∧
                          (x0, idx) ∈ M.round r).card := Finset.card_biUnion_le
                _ ≤ ∑ _j' ∈ (Finset.range t).erase j, 1 :=
                    Finset.sum_le_sum fun j' hj' =>
                      hblock_le_one j' (Finset.mem_range.1 (Finset.mem_erase.1 hj').2)
                _ = ((Finset.range t).erase j).card := by simp
            have her : ((Finset.range t).erase j).card = t - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.2 hj), Finset.card_range]
            omega
          obtain ⟨r, idx, hblk, hmem⟩ := hex
          have hcomp := (AGInstance.inducedMRM_compat_eq_true_iff G C x0 idx).1
            ((M.isMatching r).1 _ hmem)
          have hRmem := (mem_scResources_iff S
            ((scResources S)[idx.val]'idx.isLt).1 ((scResources S)[idx.val]'idx.isLt).2).1
            (List.getElem_mem idx.isLt)
          set h := ((scResources S)[idx.val]'idx.isLt).2
          have hhLt : h < q := hRmem.2.1
          have hlMem : (⟨h, hnum0.symm ▸ hhLt⟩ : Fin (G.numLabels x0)) ∈ C x0 := by
            apply hcomp.2
            rw [(scToRawAG_special_edge S α idx).2]
            exact Finset.mem_singleton_self _
          refine ⟨⟨h, hhLt⟩, Finset.mem_map.2 ⟨⟨h, hnum0.symm ▸ hhLt⟩, hlMem, rfl⟩, ?_⟩
          have hget := hRmem.2.2
          rw [hblk, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hhLt] at hget
          exact hget
        · -- Forward: set cover `C₀` of size `≤ α` yields advice `C` and satisfying matching `M`.
          rintro ⟨C₀, hcov₀, hcard₀⟩
          let C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i)) := fun i =>
            if hi : i.val = 0 then
              C₀.map ⟨fun h : Fin S.sets.length => ⟨h.val, by
                  have : G.numLabels i = q := by
                    simp [G, RawAGInstance.toAGInstance, scToRawAG, hi]; rfl
                  omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (G.numLabels i) → ℕ) h)⟩
            else ∅
          have hC : G.IsValidAdvice C := by
            rw [AGInstance.isValidAdvice_iff]
            intro i
            rw [AGInstance.removalCost_eq_sum]
            by_cases hi : i.val = 0
            · have hi0 : i = x0 := Fin.ext hi
              subst hi0
              simp only [C, x0, ↓reduceDIte, hcost0, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.card_map, hbud0]
              exact_mod_cast hcard₀
            · simp only [C, hi, ↓reduceDIte, Finset.sum_empty]
              exact Nat.cast_nonneg _
          -- For each `j < t`, choose a covered resource `chosenIdx j` in block `j`.
          have hpick : ∀ j : Fin t, ∃ idx : Fin G.m,
              ((scResources S)[idx.val]'idx.isLt).1 = j.val ∧
              ∃ h : Fin q, h ∈ C₀ ∧ ((scResources S)[idx.val]'idx.isLt).2 = h.val := by
            intro j
            have huG : U[j.val]'j.isLt ∈ S.ground :=
              mem_selectDistinct_replicate.1 (List.getElem_mem j.isLt)
            obtain ⟨h, hhC, hhMem⟩ := hcov₀ (U[j.val]'j.isLt) huG
            have hR : (j.val, h.val) ∈ scResources S := (mem_scResources_iff S j.val h.val).2
              ⟨j.isLt, h.isLt, by
                rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ h.isLt]; exact hhMem⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hR
            exact ⟨⟨idx, hidx⟩, by dsimp only; exact congrArg Prod.fst hget, h, hhC,
              by dsimp only; exact congrArg Prod.snd hget⟩
          choose chosenIdx hchosenBlk hchosenH using hpick
          -- For each block `j : Fin t`, biject simple agents `Aj` onto free slots `Slots j`.
          have hbij : ∀ j : Fin t,
              ∃ φ : { a : Fin (scSimpleBlocks S).length //
                  (scSimpleBlocks S)[a.val]'a.isLt = j.val } ≃
                { p : Fin G.k × Fin G.m //
                    ((scResources S)[p.2.val]'p.2.isLt).1 = j.val ∧ p ≠ (j, chosenIdx j) },
                True := by
            intro j
            let Yj : Finset (Fin G.m) := univ.filter fun idx =>
              ((scResources S)[idx.val]'idx.isLt).1 = j.val
            let Aj : Finset (Fin (scSimpleBlocks S).length) := univ.filter fun a =>
              (scSimpleBlocks S)[a.val]'a.isLt = j.val
            let Slots : Finset (Fin G.k × Fin G.m) := (univ ×ˢ Yj).erase (j, chosenIdx j)
            have hmem : (j, chosenIdx j) ∈ (univ ×ˢ Yj : Finset (Fin G.k × Fin G.m)) :=
              Finset.mem_product.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hchosenBlk j⟩⟩
            have hcard_eq : Aj.card = Slots.card := by
              have he1 : Slots.card = (univ ×ˢ Yj : Finset (Fin G.k × Fin G.m)).card - 1 :=
                Finset.card_erase_of_mem hmem
              have he2 : (univ ×ˢ Yj : Finset (Fin G.k × Fin G.m)).card = t * Yj.card := by
                rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hG_k]
              have hYj' : Yj.card = ((List.range S.sets.length).filter fun h =>
                  decide ((scDistinctGround S).getD j.val 0 ∈ S.sets.getD h [])).length :=
                card_resources_block S j.isLt
              have hAj' : Aj.card = t * Yj.card - 1 := by
                rw [hYj']; exact card_simpleBlocks_eq S j.isLt
              omega
            have hF1 : Fintype.card
                { a : Fin (scSimpleBlocks S).length // (scSimpleBlocks S)[a.val]'a.isLt = j.val } =
                Aj.card := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr
                { toFun := fun a => ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
                  invFun := fun a => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            have hF2 : Fintype.card
                { p : Fin G.k × Fin G.m //
                    ((scResources S)[p.2.val]'p.2.isLt).1 = j.val ∧ p ≠ (j, chosenIdx j) } =
                Slots.card := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr
                { toFun := fun p => ⟨p.1, Finset.mem_erase.2 ⟨p.2.2, Finset.mem_product.2
                    ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2.1⟩⟩⟩⟩
                  invFun := fun p => ⟨p.1,
                    (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_erase.1 p.2).2).2).2,
                    (Finset.mem_erase.1 p.2).1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            exact ⟨Fintype.equivOfCardEq (by omega), trivial⟩
          choose φ _ using hbij
          -- Helper: block index of every simple agent `< t`.
          have hblk_lt : ∀ a : Fin (scSimpleBlocks S).length,
              (scSimpleBlocks S)[a.val]'a.isLt < t := by
            intro a
            have hm := List.getElem_mem a.isLt
            simp only [scSimpleBlocks, List.mem_flatMap, List.mem_range, List.mem_replicate] at hm
            obtain ⟨j', hj', _, rfl⟩ := hm
            exact hj'
          -- Assigned `(round, resource)` slot for each simple agent `a`.
          let simpSlot (a : Fin (scSimpleBlocks S).length) : Fin G.k × Fin G.m :=
            (φ ⟨(scSimpleBlocks S)[a.val]'a.isLt, hblk_lt a⟩ ⟨a, rfl⟩).1
          have hsimpSlot_blk : ∀ a,
              ((scResources S)[(simpSlot a).2.val]'(simpSlot a).2.isLt).1 =
                (scSimpleBlocks S)[a.val]'a.isLt := fun a =>
            (φ ⟨(scSimpleBlocks S)[a.val]'a.isLt, hblk_lt a⟩ ⟨a, rfl⟩).2.1
          have hsimpSlot_ne0 : ∀ a,
              simpSlot a ≠ (⟨(scSimpleBlocks S)[a.val]'a.isLt, hblk_lt a⟩,
                chosenIdx ⟨(scSimpleBlocks S)[a.val]'a.isLt, hblk_lt a⟩) := fun a =>
            (φ ⟨(scSimpleBlocks S)[a.val]'a.isLt, hblk_lt a⟩ ⟨a, rfl⟩).2.2
          have hsimpSlot_inj : Function.Injective simpSlot := by
            intro a₁ a₂ heq
            have hblkEq : (scSimpleBlocks S)[a₁.val]'a₁.isLt =
                (scSimpleBlocks S)[a₂.val]'a₂.isLt := by
              rw [← hsimpSlot_blk a₁, ← hsimpSlot_blk a₂, heq]
            let j : Fin t := ⟨(scSimpleBlocks S)[a₁.val]'a₁.isLt, hblk_lt a₁⟩
            have hjEq : (⟨(scSimpleBlocks S)[a₂.val]'a₂.isLt, hblk_lt a₂⟩ : Fin t) = j :=
              Fin.ext hblkEq.symm
            have hφEq : φ j ⟨a₁, rfl⟩ = φ j ⟨a₂, hblkEq.symm⟩ := by
              apply Subtype.ext
              have hcast : ∀ (j₁ j₂ : Fin t) (hj : j₁ = j₂)
                  (h1 : (scSimpleBlocks S)[a₂.val]'a₂.isLt = j₁.val),
                  (φ j₁ ⟨a₂, h1⟩).1 = (φ j₂ ⟨a₂, h1.trans (congrArg Fin.val hj)⟩).1 := by
                rintro j₁ _ rfl h1; rfl
              exact heq.trans (hcast _ j hjEq rfl)
            exact congrArg Subtype.val ((φ j).injective hφEq)
          let M : KRoundMatching (G.inducedMRM C) :=
            { round := fun r =>
                univ.filter fun e : Fin G.n × Fin G.m =>
                  (e.1 = x0 ∧ e.2 = chosenIdx r) ∨
                  ∃ a : Fin (scSimpleBlocks S).length, e.1.val = 1 + a.val ∧ simpSlot a = (r, e.2)
              isMatching := fun r => by
                refine ⟨?_, ?_, ?_⟩
                · rintro ⟨i, j⟩ he
                  have he' := (Finset.mem_filter.1 he).2
                  dsimp only at he'
                  rcases he' with ⟨rfl, rfl⟩ | ⟨a, haEq, hslot⟩
                  · refine (AGInstance.inducedMRM_compat_eq_true_iff G C x0 (chosenIdx r)).2
                      ⟨(scToRawAG_special_edge S α (chosenIdx r)).1, ?_⟩
                    rw [(scToRawAG_special_edge S α (chosenIdx r)).2]
                    intro l hl
                    obtain rfl := Finset.mem_singleton.1 hl
                    obtain ⟨h, hhC, hhEq⟩ := hchosenH r
                    simp only [C, x0, ↓reduceDIte, Finset.mem_map]
                    exact ⟨h, hhC, Fin.ext hhEq.symm⟩
                  · have hres : j = (simpSlot a).2 := (congrArg Prod.snd hslot).symm
                    refine (AGInstance.inducedMRM_compat_eq_true_iff G C i j).2 ⟨?_, ?_⟩
                    · have h1 : G.edgeInGR
                          (⟨1 + a.val, by simp [G, RawAGInstance.toAGInstance, scToRawAG]; omega⟩,
                            j) = true :=
                        (scToRawAG_simple_edge_iff S α a j).2 (by rw [hres]; exact hsimpSlot_blk a)
                      let fi : Fin G.n := i
                      have hfe' : fi = ⟨1 + a.val, by
                          simp [G, RawAGInstance.toAGInstance, scToRawAG]; omega⟩ := Fin.ext haEq
                      exact (congrArg (fun u : Fin G.n => G.edgeInGR (u, j)) hfe').trans h1
                    · intro l _
                      have hl0 : G.numLabels i = 0 := by
                        have h1a : 1 + a.val = a.val + 1 := Nat.add_comm 1 a.val
                        simp [G, RawAGInstance.toAGInstance, scToRawAG, haEq, h1a]
                      have hlt : l.val < G.numLabels i := l.isLt
                      omega
                · intro i j₁ j₂ h₁ h₂
                  have h₁' := (Finset.mem_filter.1 h₁).2; have h₂' := (Finset.mem_filter.1 h₂).2
                  dsimp only at h₁' h₂'
                  rcases h₁' with ⟨hi1, hj1⟩ | ⟨a₁, ha1, hs1⟩ <;>
                    rcases h₂' with ⟨hi2, hj2⟩ | ⟨a₂, ha2, hs2⟩
                  · exact hj1.trans hj2.symm
                  · exfalso; rw [hi1] at ha2; simp [x0] at ha2; omega
                  · exfalso; rw [hi2] at ha1; simp [x0] at ha1; omega
                  · have haEq : a₁ = a₂ := Fin.ext (by omega)
                    subst haEq
                    exact congrArg Prod.snd (hs1.symm.trans hs2)
                · intro i₁ i₂ j h₁ h₂
                  have h₁' := (Finset.mem_filter.1 h₁).2; have h₂' := (Finset.mem_filter.1 h₂).2
                  dsimp only at h₁' h₂'
                  rcases h₁' with ⟨hi1, hj1⟩ | ⟨a₁, ha1, hs1⟩ <;>
                    rcases h₂' with ⟨hi2, hj2⟩ | ⟨a₂, ha2, hs2⟩
                  · exact hi1.trans hi2.symm
                  · exfalso
                    have hblkA : (scSimpleBlocks S)[a₂.val]'a₂.isLt = r.val := by
                      have h1 := hsimpSlot_blk a₂
                      rw [hs2] at h1
                      exact h1.symm.trans (hj1 ▸ hchosenBlk r)
                    have hne := hsimpSlot_ne0 a₂
                    have hrEq : (⟨(scSimpleBlocks S)[a₂.val]'a₂.isLt, hblk_lt a₂⟩ : Fin t) = r :=
                      Fin.ext hblkA
                    rw [hs2] at hne
                    exact hne (Prod.ext hrEq.symm (hj1.trans (congrArg chosenIdx hrEq.symm)))
                  · exfalso
                    have hblkA : (scSimpleBlocks S)[a₁.val]'a₁.isLt = r.val := by
                      have h1 := hsimpSlot_blk a₁
                      rw [hs1] at h1
                      exact h1.symm.trans (hj2 ▸ hchosenBlk r)
                    have hne := hsimpSlot_ne0 a₁
                    have hrEq : (⟨(scSimpleBlocks S)[a₁.val]'a₁.isLt, hblk_lt a₁⟩ : Fin t) = r :=
                      Fin.ext hblkA
                    rw [hs1] at hne
                    exact hne (Prod.ext hrEq.symm (hj2.trans (congrArg chosenIdx hrEq.symm)))
                  · have haEq : a₁ = a₂ := hsimpSlot_inj (hs1.trans hs2.symm)
                    subst haEq
                    exact Fin.ext (ha1.trans ha2.symm)
              mem_permRounds := fun r e _ => scToRawAG_permRounds_univ S α e.1 r }
          refine ⟨C, hC, M, (KRoundMatching.isSatisfyingAll_iff M).2 fun i => ?_⟩
          rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card]
          cases hi : i.val with
          | zero =>
            have hi0 : i = x0 := Fin.ext hi
            subst hi0
            have hall : M.matchedRounds x0 = univ := by
              ext r
              simp only [Finset.mem_univ, iff_true]
              exact (KRoundMatching.mem_matchedRounds_iff M).2
                ⟨chosenIdx r, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
            rw [hall, Finset.card_univ, Fintype.card_fin]
            have hreq' : (G.inducedMRM C).req x0 = t := hreq0
            have hk' : (G.inducedMRM C).k = t := hG_k
            omega
          | succ a =>
            have haLt : a < (scSimpleBlocks S).length := by
              have hiLt : i.val < G.n := i.isLt
              omega
            let fa : Fin (scSimpleBlocks S).length := ⟨a, haLt⟩
            have hreq' : (G.inducedMRM C).req i = 1 := by
              change G.req i = 1
              rw [(scToRawAG S α).toAGInstance_req_of_isWellFormed hwf i]
              simp [scToRawAG, hi]
            rw [hreq']
            refine Finset.card_pos.2 ⟨(simpSlot fa).1, ?_⟩
            exact (KRoundMatching.mem_matchedRounds_iff M).2
              ⟨(simpSlot fa).2,
                Finset.mem_filter.2
                  ⟨Finset.mem_univ _, Or.inr ⟨fa, by dsimp only [fa]; omega, rfl⟩⟩⟩
  · have hcovB : S.coverableBool = false := by
      cases h : S.coverableBool with
      | false => rfl
      | true => exact absurd ((SetSystem.coverableBool_eq_true_iff S).1 h) hcov
    simp only [hcovB, Bool.not_false, ↓reduceIte, agOneNo_not_mem, false_iff, mem_SetCover_iff]
    rintro ⟨C, hC, _⟩
    exact hcov ⟨C, hC⟩

/-! ### Polynomial-time computability of `scToAGMRMOne` and NP-completeness theorems -/

private theorem computableInPolyTime_scDistinctGround :
    ComputableInPolyTime scDistinctGround encSetSystem (encList encNat) := by
  have hrep : ComputableInPolyTime
      (fun S : SetSystem => List.replicate S.ground.length true) encSetSystem encBits :=
    (bitsReplicate true).comp ((length_list encNat).comp computableInPolyTime_setSystemGround)
  exact (computableInPolyTime_selectDistinct encNat).comp
    (computableInPolyTime_setSystemGround.prod hrep)

private theorem computableInPolyTime_scResources :
    ComputableInPolyTime scResources encSetSystem (encList (encPair encUnary encUnary)) := by
  have hU := computableInPolyTime_scDistinctGround
  have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets)
      (encPair (encPair encSetSystem encUnary) encUnary) encNatSetList :=
    computableInPolyTime_setSystemSets.comp (by fun_prop)
  have hUj : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ => (scDistinctGround q.1.1).getD q.1.2 0)
      (encPair (encPair encSetSystem encUnary) encUnary) encNat :=
    listGetDWithInput (hU.comp (by fun_prop)) (by fun_prop) 0
  have hAh : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets.getD q.2 [])
      (encPair (encPair encSetSystem encUnary) encUnary) (encList encNat) :=
    listGetDWithInput hS (by fun_prop) []
  have hpred : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ =>
        decide ((scDistinctGround q.1.1).getD q.1.2 0 ∈ q.1.1.sets.getD q.2 []))
      (encPair (encPair encSetSystem encUnary) encUnary) encBool :=
    decide_mem hAh hUj
  have hq : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      (encPair encSetSystem encUnary) encUnary :=
    (length_list (encList encNat)).comp (computableInPolyTime_setSystemSets.comp (by fun_prop))
  have hfilt : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (List.range p.1.sets.length).filter fun h =>
        decide ((scDistinctGround p.1).getD p.2 0 ∈ p.1.sets.getD h []))
      (encPair encSetSystem encUnary) (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hq) hpred
  have hpair : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => (q.1.2, q.2))
      (encPair (encPair encSetSystem encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
  have hid : ComputableInPolyTime (fun p : SetSystem × ℕ => p)
      (encPair encSetSystem encUnary) (encPair encSetSystem encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        ((List.range p.1.sets.length).filter fun h =>
          decide ((scDistinctGround p.1).getD p.2 0 ∈ p.1.sets.getD h [])).map fun h => (p.2, h))
      (encPair encSetSystem encUnary) (encList (encPair encUnary encUnary)) :=
    mapWith hpair hid hfilt
  have ht : ComputableInPolyTime (fun S : SetSystem => (scDistinctGround S).length)
      encSetSystem encUnary := (length_list encNat).comp hU
  unfold scResources
  exact flatMapWithInput (ComputableInPolyTime.range.comp ht) hinner

private theorem computableInPolyTime_scSimpleBlocks :
    ComputableInPolyTime scSimpleBlocks encSetSystem (encList encUnary) := by
  have hU := computableInPolyTime_scDistinctGround
  have ht : ComputableInPolyTime (fun S : SetSystem => (scDistinctGround S).length)
      encSetSystem encUnary := (length_list encNat).comp hU
  have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets)
      (encPair (encPair encSetSystem encUnary) encUnary) encNatSetList :=
    computableInPolyTime_setSystemSets.comp (by fun_prop)
  have hUj : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ => (scDistinctGround q.1.1).getD q.1.2 0)
      (encPair (encPair encSetSystem encUnary) encUnary) encNat :=
    listGetDWithInput (hU.comp (by fun_prop)) (by fun_prop) 0
  have hAh : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets.getD q.2 [])
      (encPair (encPair encSetSystem encUnary) encUnary) (encList encNat) :=
    listGetDWithInput hS (by fun_prop) []
  have hpred : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ =>
        decide ((scDistinctGround q.1.1).getD q.1.2 0 ∈ q.1.1.sets.getD q.2 []))
      (encPair (encPair encSetSystem encUnary) encUnary) encBool :=
    decide_mem hAh hUj
  have hq : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      (encPair encSetSystem encUnary) encUnary :=
    (length_list (encList encNat)).comp (computableInPolyTime_setSystemSets.comp (by fun_prop))
  have hdeg : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        ((List.range p.1.sets.length).filter fun h =>
          decide ((scDistinctGround p.1).getD p.2 0 ∈ p.1.sets.getD h [])).length)
      (encPair encSetSystem encUnary) encUnary :=
    (length_list encUnary).comp (filterWithInput (ComputableInPolyTime.range.comp hq) hpred)
  have hcnt : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (scDistinctGround p.1).length *
          ((List.range p.1.sets.length).filter fun h =>
            decide ((scDistinctGround p.1).getD p.2 0 ∈ p.1.sets.getD h [])).length - 1)
      (encPair encSetSystem encUnary) encUnary :=
    unary_sub.comp ((unary_mul.comp ((ht.comp (by fun_prop)).prod hdeg)).prod (const 1))
  have hinner : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        List.replicate
          ((scDistinctGround p.1).length *
            ((List.range p.1.sets.length).filter fun h =>
              decide ((scDistinctGround p.1).getD p.2 0 ∈ p.1.sets.getD h [])).length - 1) p.2)
      (encPair encSetSystem encUnary) (encList encUnary) :=
    ComputableInPolyTime.replicate hcnt (by fun_prop)
  unfold scSimpleBlocks
  exact flatMapWithInput (ComputableInPolyTime.range.comp ht) hinner

private theorem computableInPolyTime_scToRawAG_special :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (((List.range (scDistinctGround p.1).length, (scDistinctGround p.1).length),
          List.replicate p.1.sets.length 1), p.2))
      encSetCover
      (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) := by
  have hp1 : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hp2 : ComputableInPolyTime (fun p : SetSystem × ℕ => p.2) encSetCover encNat :=
    ComputableInPolyTime.snd encSetSystem encNat
  have hU : ComputableInPolyTime (fun p : SetSystem × ℕ => scDistinctGround p.1)
      encSetCover (encList encNat) := computableInPolyTime_scDistinctGround.comp hp1
  have ht : ComputableInPolyTime (fun p : SetSystem × ℕ => (scDistinctGround p.1).length)
      encSetCover encUnary := (length_list encNat).comp hU
  have hq : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encUnary :=
    (length_list (encList encNat)).comp (computableInPolyTime_setSystemSets.comp hp1)
  have hc1 : ComputableInPolyTime (fun _ : SetSystem × ℕ => (1 : ℕ)) encSetCover encNat :=
    const 1
  have hrep : ComputableInPolyTime (fun p : SetSystem × ℕ => List.replicate p.1.sets.length 1)
      encSetCover (encList encNat) := ComputableInPolyTime.replicate hq hc1
  have h1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (List.range (scDistinctGround p.1).length, (scDistinctGround p.1).length))
      encSetCover (encPair (encList encUnary) encUnary) :=
    (ComputableInPolyTime.range.comp ht).prod ht
  have h2 : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        ((List.range (scDistinctGround p.1).length, (scDistinctGround p.1).length),
          List.replicate p.1.sets.length 1))
      encSetCover (encPair (encPair (encList encUnary) encUnary) (encList encNat)) :=
    h1.prod hrep
  exact h2.prod hp2

private theorem computableInPolyTime_scToRawAG_simples :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (scSimpleBlocks p.1).map fun _ =>
          (((List.range (scDistinctGround p.1).length, 1), ([] : List ℕ)), 0))
      encSetCover
      (encList
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat)) := by
  have hp1 : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have ht : ComputableInPolyTime (fun p : SetSystem × ℕ => (scDistinctGround p.1).length)
      encSetCover encUnary :=
    (length_list encNat).comp (computableInPolyTime_scDistinctGround.comp hp1)
  have hB : ComputableInPolyTime (fun p : SetSystem × ℕ => scSimpleBlocks p.1)
      encSetCover (encList encUnary) :=
    computableInPolyTime_scSimpleBlocks.comp hp1
  have hq1 : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hc1 : ComputableInPolyTime (fun _ : ℕ × ℕ => (1 : ℕ)) (encPair encUnary encUnary) encUnary :=
    const 1
  have hcNil : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ))
      (encPair encUnary encUnary) (encList encNat) := const []
  have hc0 : ComputableInPolyTime (fun _ : ℕ × ℕ => (0 : ℕ)) (encPair encUnary encUnary) encNat :=
    const 0
  have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => (List.range q.1, 1))
      (encPair encUnary encUnary) (encPair (encList encUnary) encUnary) :=
    (ComputableInPolyTime.range.comp hq1).prod hc1
  have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => ((List.range q.1, 1), ([] : List ℕ)))
      (encPair encUnary encUnary)
      (encPair (encPair (encList encUnary) encUnary) (encList encNat)) :=
    h1.prod hcNil
  have hsimpRow : ComputableInPolyTime
      (fun q : ℕ × ℕ => (((List.range q.1, 1), ([] : List ℕ)), 0))
      (encPair encUnary encUnary)
      (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    h2.prod hc0
  exact mapWith hsimpRow ht hB

private theorem cons_comp' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : γ → α} {g : γ → List α} (hf : ComputableInPolyTime f encIn encA)
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x :: g x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod hg)

private theorem computableInPolyTime_scToRawAG_agents :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        ((((List.range (scDistinctGround p.1).length, (scDistinctGround p.1).length),
          List.replicate p.1.sets.length 1), p.2) ::
        (scSimpleBlocks p.1).map fun _ =>
          (((List.range (scDistinctGround p.1).length, 1), ([] : List ℕ)), 0)))
      encSetCover
      (encList
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat)) :=
  cons_comp' computableInPolyTime_scToRawAG_special computableInPolyTime_scToRawAG_simples

private theorem computableInPolyTime_scToRawAG_edges :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (scResources p.1).zipIdx.map (fun r => ((0, r.2), [r.1.2])) ++
        (scSimpleBlocks p.1).zipIdx.flatMap fun bp =>
          ((scResources p.1).zipIdx.filter fun rp => decide (rp.1.1 = bp.1)).map fun rp =>
            ((1 + bp.2, rp.2), ([] : List ℕ)))
      encSetCover (encList (encPair (encPair encUnary encUnary) (encList encUnary))) := by
  have hp1 : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hR : ComputableInPolyTime (fun p : SetSystem × ℕ => scResources p.1)
      encSetCover (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_scResources.comp hp1
  have hB : ComputableInPolyTime (fun p : SetSystem × ℕ => scSimpleBlocks p.1)
      encSetCover (encList encUnary) :=
    computableInPolyTime_scSimpleBlocks.comp hp1
  have hRzip : ComputableInPolyTime (fun p : SetSystem × ℕ => (scResources p.1).zipIdx)
      encSetCover (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp hR
  have hBzip : ComputableInPolyTime (fun p : SetSystem × ℕ => (scSimpleBlocks p.1).zipIdx)
      encSetCover (encList (encPair encUnary encUnary)) :=
    (zipIdx encUnary).comp hB
  have hq22 : ComputableInPolyTime (fun q : Unit × ((ℕ × ℕ) × ℕ) => q.2.2)
      (encPair encUnit (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  have hq212 : ComputableInPolyTime (fun q : Unit × ((ℕ × ℕ) × ℕ) => q.2.1.2)
      (encPair encUnit (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  have hspecE_f : ComputableInPolyTime
      (fun q : Unit × ((ℕ × ℕ) × ℕ) => ((0, q.2.2), [q.2.1.2]))
      (encPair encUnit (encPair (encPair encUnary encUnary) encUnary))
      (encPair (encPair encUnary encUnary) (encList encUnary)) :=
    ((const 0).prod hq22).prod
      ((ComputableInPolyTime.cons encUnary).comp (hq212.prod (const [])))
  have hspecE : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (scResources p.1).zipIdx.map fun r => ((0, r.2), [r.1.2]))
      encSetCover (encList (encPair (encPair encUnary encUnary) (encList encUnary))) :=
    mapWith hspecE_f (const ()) hRzip
  have hfiltR : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × (ℕ × ℕ) =>
        (scResources q.1.1).zipIdx.filter fun rp => decide (rp.1.1 = q.2.1))
      (encPair encSetCover (encPair encUnary encUnary))
      (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    filterWithInput
      (hRzip.comp (ComputableInPolyTime.fst encSetCover (encPair encUnary encUnary)))
      (by fun_prop)
  have hm1 : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.1)
      (encPair encUnary (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    ComputableInPolyTime.fst encUnary (encPair (encPair encUnary encUnary) encUnary)
  have hm22 : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.2.2)
      (encPair encUnary (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  have hmapR_f : ComputableInPolyTime
      (fun q : ℕ × ((ℕ × ℕ) × ℕ) => ((1 + q.1, q.2.2), ([] : List ℕ)))
      (encPair encUnary (encPair (encPair encUnary encUnary) encUnary))
      (encPair (encPair encUnary encUnary) (encList encUnary)) :=
    ((unary_add.comp ((const 1).prod hm1)).prod hm22).prod (const [])
  have hsimpE_inner : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × (ℕ × ℕ) =>
        ((scResources q.1.1).zipIdx.filter fun rp => decide (rp.1.1 = q.2.1)).map fun rp =>
          ((1 + q.2.2, rp.2), ([] : List ℕ)))
      (encPair encSetCover (encPair encUnary encUnary))
      (encList (encPair (encPair encUnary encUnary) (encList encUnary))) :=
    mapWith hmapR_f (by fun_prop) hfiltR
  have hsimpE : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (scSimpleBlocks p.1).zipIdx.flatMap fun bp =>
          ((scResources p.1).zipIdx.filter fun rp => decide (rp.1.1 = bp.1)).map fun rp =>
            ((1 + bp.2, rp.2), ([] : List ℕ)))
      encSetCover (encList (encPair (encPair encUnary encUnary) (encList encUnary))) :=
    flatMapWithInput hBzip hsimpE_inner
  exact (listAppend (encPair (encPair encUnary encUnary) (encList encUnary))).comp
    (hspecE.prod hsimpE)

private theorem computableInPolyTime_scToRawAG :
    ComputableInPolyTime (fun p : SetSystem × ℕ => scToRawAG p.1 p.2)
      encSetCover encRawAGInstance := by
  have hU : ComputableInPolyTime (fun p : SetSystem × ℕ => scDistinctGround p.1)
      encSetCover (encList encNat) := computableInPolyTime_scDistinctGround.comp (by fun_prop)
  have ht : ComputableInPolyTime (fun p : SetSystem × ℕ => (scDistinctGround p.1).length)
      encSetCover encUnary := (length_list encNat).comp hU
  have hR : ComputableInPolyTime (fun p : SetSystem × ℕ => scResources p.1)
      encSetCover (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_scResources.comp (by fun_prop)
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ => (scResources p.1).length)
      encSetCover encUnary := (length_list (encPair encUnary encUnary)).comp hR
  exact encRawAGInstance_mk_polyTime hm ht
    computableInPolyTime_scToRawAG_agents computableInPolyTime_scToRawAG_edges

theorem computableInPolyTime_scToAGMRMOne :
    ComputableInPolyTime scToAGMRMOne encSetCover encRawAGInstance := by
  have ht : ComputableInPolyTime (fun p : SetSystem × ℕ => (scDistinctGround p.1).length)
      encSetCover encUnary :=
    (length_list encNat).comp (computableInPolyTime_scDistinctGround.comp (by fun_prop))
  have hc1 : ComputableInPolyTime (fun p : SetSystem × ℕ => !p.1.coverableBool)
      encSetCover encBool :=
    bool_not.comp (SetSystem.computableInPolyTime_coverableBool.comp (by fun_prop))
  have hc2 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => decide ((scDistinctGround p.1).length = 0))
      encSetCover encBool :=
    ht.decide_eq' (const 0)
  have hc3 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => decide ((scDistinctGround p.1).length = 1))
      encSetCover encBool :=
    ht.decide_eq' (const 1)
  have hc4 : ComputableInPolyTime (fun p : SetSystem × ℕ => decide (1 ≤ p.2))
      encSetCover encBool :=
    binary_le' (const 1) (by fun_prop)
  have hYes : ComputableInPolyTime (fun _ : SetSystem × ℕ => agOneYes)
      encSetCover encRawAGInstance := const agOneYes
  have hNo : ComputableInPolyTime (fun _ : SetSystem × ℕ => agOneNo)
      encSetCover encRawAGInstance := const agOneNo
  have hbr3 := ComputableInPolyTime.ite hc4 hYes hNo
  have hbr2 := ComputableInPolyTime.ite hc3 hbr3 computableInPolyTime_scToRawAG
  have hbr1 := ComputableInPolyTime.ite hc2 hYes hbr2
  have hall := ComputableInPolyTime.ite hc1 hNo hbr1
  have hfn : scToAGMRMOne = fun p : SetSystem × ℕ =>
      if (!p.1.coverableBool) = true then agOneNo
      else if decide ((scDistinctGround p.1).length = 0) = true then agOneYes
      else if decide ((scDistinctGround p.1).length = 1) = true then
        if decide (1 ≤ p.2) = true then agOneYes else agOneNo
      else scToRawAG p.1 p.2 := by
    funext p; rfl
  rw [hfn]; exact hall

/-- `SetCover` polynomial-time reduces to `AG-MRM` with exactly one agent having `ρ_i > 1`. -/
theorem polyTimeReducible_SetCover_AGMRMOne :
    PolyTimeReducible encSetCover encRawAGInstance SetCover AGMRMOneGtOneLang :=
  ⟨scToAGMRMOne, computableInPolyTime_scToAGMRMOne, fun p => (scToAGMRMOne_mem_iff p).symm⟩

/-- **Theorem `thm:hardness` (`main.tex:1373-1382, 2506-2582`)**: `AG-MRM` is NP-hard even when
there is just one agent `x_i` with `ρ_i > 1`. -/
theorem AGMRMOneGtOneLang_npHard : NPHard encRawAGInstance AGMRMOneGtOneLang :=
  SetCover_npHard.trans polyTimeReducible_SetCover_AGMRMOne

/-- `AG-MRM` with exactly one agent having `ρ_i > 1` is NP-complete. -/
theorem AGMRMOneGtOneLang_npComplete : NPComplete encRawAGInstance AGMRMOneGtOneLang :=
  ⟨AGMRMOneGtOneLang_mem_NP, AGMRMOneGtOneLang_npHard⟩

/-- General `AG-MRM` is NP-hard (immediate from the restricted reduction `scToAGMRMOne`). -/
theorem AGMRMLang_npHard : NPHard encRawAGInstance AGMRMLang := by
  refine SetCover_npHard.trans ⟨scToAGMRMOne, computableInPolyTime_scToAGMRMOne, fun p => ?_⟩
  rw [← scToAGMRMOne_mem_iff p, mem_AGMRMOneGtOneLang_iff]
  have hone : (scToAGMRMOne p).HasOneGtOne := by
    unfold scToAGMRMOne
    dsimp only
    have h1 : agOneYes.HasOneGtOne := (mem_AGMRMOneGtOneLang_iff.1 agOneYes_mem).2
    have h2 : agOneNo.HasOneGtOne := by
      have hwf : agOneNo.IsWellFormed := by
        rw [← RawAGInstance.isWellFormedBool_eq_true_iff]; decide
      rw [← RawAGInstance.hasOneGtOneBool_eq_true_iff hwf]; decide
    split_ifs with c1 c2 c3 c4
    · exact h2
    · exact h1
    · exact h1
    · exact h2
    · apply scToRawAG_hasOneGtOne
      simp only [decide_eq_true_eq] at c2 c3
      omega
  exact ⟨fun h => h.1, fun h => ⟨h, hone⟩⟩

/-- General `AG-MRM` is NP-complete. -/
theorem AGMRMLang_npComplete : NPComplete encRawAGInstance AGMRMLang :=
  ⟨AGMRMLang_mem_NP, AGMRMLang_npHard⟩

/-- **Corollary `cor:agmaxsa-mrm-hard` (`main.tex:1401-1403`)**: `AG-MaxSA-MRM` is NP-hard. -/
theorem AGMaxSAMRMLang_npHard : NPHard (encPair encRawAGInstance encNat) AGMaxSAMRMLang :=
  AGMRMLang_npHard.trans polyTimeReducible_AGMRM_AGMaxSAMRM

/-- `AG-MaxSA-MRM` is NP-complete. -/
theorem AGMaxSAMRMLang_npComplete : NPComplete (encPair encRawAGInstance encNat) AGMaxSAMRMLang :=
  ⟨AGMaxSAMRMLang_mem_NP, AGMaxSAMRMLang_npHard⟩

end Papers.arxiv_2211_17199

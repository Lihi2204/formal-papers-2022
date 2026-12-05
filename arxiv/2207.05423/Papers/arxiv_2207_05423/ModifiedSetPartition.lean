module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Igor Pak, Greta
   Panova, "Positivity of the Symmetric Group Characters Is as Hard as the Polynomial Time
   Hierarchy", arXiv:2207.05423, https://arxiv.org/abs/2207.05423, DOI:
   https://doi.org/10.1093/imrn/rnad273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05423.OrderedSetPartition
public import Papers.arxiv_2207_05423.FrobeniusCharacter
public import Papers.arxiv_2207_05423.MatchingGadgets
public import Papers.arxiv_2207_05423.SetPartitionGadget

import Mathlib.Data.Fintype.Sigma

/-!
# Auxiliary Placement Lemma, Modified SetPartition Instance, and Character Difference

Formalizes Sections 4.3–4.5 of Ikenmeyer, Pak, and Panova (`arXiv:2207.05423`):

* Auxiliary placement lemma (`auxPlacementZero`, `auxPlacementOne`,
  `auxPlacement_special_mem_first_or_second`, `card_auxPlacementZero`, `card_auxPlacementOne`).
* Modified `SetPartition` instance (`modItemList`, `modBinList`, `modBinBar`, `modBinBarPrime`),
  exact counts (`orderedSetPartitionCount_mod_dBar`, `orderedSetPartitionCount_mod_dBarPrime`),
  and counterexample `lem_deltaPcd_unswapped_counterexample` to the verbatim shift order
  (`modItemListPaper`).
* Counterexample `charDiffLists_maxPlus4_counterexample` to `m = max(c, d) + 4` in
  `\label{p:char-part3}`.
* Composed character-difference construction (`joinCharLists`, `spechtCharValue_joinCharLists`).

## Source correspondence & formalization notes

* `\label{lem:auxplacement}` (`main.tex:840-851`), `\label{subsec:modified}` and
  `\label{lem:deltaPcd}` (`main.tex:869-908`), `\label{p:char-part3}` (`main.tex:593`), and
  Section 4.5 (`main.tex:923-948`).
* Note 1 (`main.tex:877-882`, `893-907`): decreasing `H` by `5` and `H'` by `2`
  (`modItemListPaper`) swaps the counts `P(c, d̄)` and `P(c, d̄')`
  (`lem_deltaPcd_unswapped_counterexample`); swapping the shifts to `a₁ - 2` and `a₂ - 5`
  (`modItemList`) restores `\label{lem:deltaPcd}`.
* Note 2 (`main.tex:593`): `m = max(c, d) + 4` fails for `c = [1, 1, 1, 1, 1, 1]`, `d = []`
  (`charDiffLists_maxPlus4_counterexample`, `16 ≠ 15`).
-/

public section

namespace Papers.arxiv_2207_05423

open Finset

/-! ### Section 0: Auxiliary Bin-Sum Bridge for `IsAuxAssignWithOffset` -/
section AuxSumBridge
variable {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
private def localItemVec : ValidAuxItem J → Fin 10 → ℕ
  | Sum.inl p => realVertexVec u p.1 p.2
  | Sum.inr (Sum.inl ⟨p, _⟩) => dummyVertexVec u p.1 p.2
  | Sum.inr (Sum.inr ⟨e, _⟩) => hyperedgeVec u e
private lemma localItemVec_le_max (v : ValidAuxItem J) (k : Fin 10) :
    localItemVec v k ≤ max 4 u := by
  rcases v with ⟨i, j⟩ | ⟨⟨i, j⟩, _⟩ | ⟨e, _⟩
  · simp only [localItemVec, realVertexVec_def]; split_ifs <;> omega
  · have hbj : betaCoeff j ≤ 4 := (by decide : ∀ j' : Fin 4, betaCoeff j' ≤ 4) j
    simp only [localItemVec, dummyVertexVec_def]; split_ifs <;> omega
  · simp only [localItemVec, hyperedgeVec_def]; split_ifs <;> omega
private lemma sum_localItemVec_split (g : ValidAuxItem J → Fin J.card) (b : Fin J.card)
    (k : Fin 10) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), localItemVec v k) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
        realVertexVec u p.1 p.2 k) +
      (∑ x ∈ Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b), dummyVertexVec u x.1.1 x.1.2 k) +
      (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
        hyperedgeVec u e.1 k) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, add_assoc]; rfl
private lemma sum_local_vertex_by_part (g : ValidAuxItem J → Fin J.card) (b : Fin J.card)
    (k : Fin 10) (wr wd : Fin u → Fin 4 → ℕ)
    (hr : ∀ i j, realVertexVec u i j k = wr i j) (hd : ∀ i j, dummyVertexVec u i j k = wd i j) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
        realVertexVec u p.1 p.2 k) +
      (∑ x ∈ Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b), dummyVertexVec u x.1.1 x.1.2 k) =
      ∑ j : Fin 4,
        ((∑ i ∈ Finset.univ.filter (fun i : Fin u ↦ g (Sum.inl (i, j)) = b), wr i j) +
         (∑ x ∈ Finset.univ.filter (fun x : Σ i : Fin u, Fin (vertexMult J i j - 1) ↦
           g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b), wd x.1 j)) := by
  simp only [hr, hd, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_add_distrib]; congr 1; rw [Fintype.sum_sigma, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ ↦
    (Fintype.sum_sigma (fun x : Σ i : Fin u, Fin (vertexMult J i j - 1) ↦
      if g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b then wd x.1 j else 0)).symm
private lemma exists_fourDMatching_of_local_hbin {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), localItemVec v k) = binVec u k) :
    ∃ M : Finset (Fin u × Fin u × Fin u × Fin u), IsFourDMatching J M := by
  classical
  have hEdgeBij : Function.Bijective (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e))) := by
    have hcard1 : ∀ b : Fin J.card,
        (Finset.univ.filter fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b).card = 1 := by
      intro b; have h4 := hbin b ⟨4, by omega⟩; rw [sum_localItemVec_split] at h4
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [realVertexVec_def]),
        Finset.sum_eq_zero (fun _ _ ↦ by simp [dummyVertexVec_def])] at h4
      simp only [zero_add, hyperedgeVec_def, binVec_def, Finset.sum_const,
        smul_eq_mul, mul_one, show ¬(4 : ℕ) < 4 by omega, show (4 : ℕ) < 5 by omega,
        ↓reduceIte] at h4; exact h4
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun e₁ e₂ heq ↦ ?_, by simp⟩
    exact Finset.card_le_one.mp (hcard1 (g (Sum.inr (Sum.inr e₁)))).le
      e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
  let eBij : {e // e ∈ J} ≃ Fin J.card := Equiv.ofBijective _ hEdgeBij
  have hpart1 : ∀ (b : Fin J.card) (j : Fin 4),
      (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j)) = b).card +
      (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i j - 1) ↦
        g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b).card = 1 := by
    intro b j; have hk := hbin b ⟨j.1, by omega⟩; rw [sum_localItemVec_split] at hk
    have hhej : (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
        hyperedgeVec u e.1 ⟨j.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [hyperedgeVec_def, j.isLt]
    rw [hhej, add_zero, sum_local_vertex_by_part g b ⟨j.1, by omega⟩
      (fun _ j' ↦ if j' = j then 1 else 0) (fun _ j' ↦ if j' = j then 1 else 0)
      (fun _ j' ↦ by simp [realVertexVec_def, j.isLt, Fin.ext_iff, eq_comm])
      (fun _ j' ↦ by simp [dummyVertexVec_def, j.isLt, Fin.ext_iff, eq_comm]),
      Finset.sum_eq_single j] at hk
    · have hb : binVec u ⟨j.1, by omega⟩ = 1 := by simp [binVec_def, show j.1 < 5 by omega]
      simp only [↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one] at hk; omega
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoord : ∀ {b : Fin J.card} {e : {e // e ∈ J}} (he : eBij e = b) {i : Fin u} {j : Fin 4},
      g (Sum.inl (i, j)) = b → i = fourTupleCoord e.1 j := by
    intro b e he i j hgi; have hk := hbin b ⟨j.1 + 5, by omega⟩; rw [sum_localItemVec_split] at hk
    have hpc := hpart1 b j
    have hfe : Finset.univ.filter (fun e' : {e' // e' ∈ J} ↦
        g (Sum.inr (Sum.inr e')) = b) = {e} := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ eBij.injective (h.trans he.symm), fun h ↦ h ▸ he⟩
    have hri : Finset.univ.filter (fun i' : Fin u ↦ g (Sum.inl (i', j)) = b) = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩,
        fun i' hi' ↦ Finset.card_le_one.mp (by omega :
          (Finset.univ.filter fun i' : Fin u ↦ g (Sum.inl (i', j)) = b).card ≤ 1)
          i' hi' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)⟩
    have hd0 : (Finset.univ.filter fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
        g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b) = ∅ :=
      Finset.card_eq_zero.mp (by rw [hri, Finset.card_singleton] at hpc; omega)
    rw [hfe, Finset.sum_singleton, sum_local_vertex_by_part g b ⟨j.1 + 5, by omega⟩
      (fun i' j' ↦ if j' = j then i'.1 + 1 else 0) (fun i' j' ↦ if j' = j then i'.1 + 1 else 0)
      (fun _ j' ↦ by simp [realVertexVec_def, show ¬j.1 + 5 < 4 by omega,
        show j.1 + 5 ≠ 4 by omega, show j.1 + 5 < 9 by omega, Fin.ext_iff, eq_comm])
      (fun _ j' ↦ by simp [dummyVertexVec_def, show ¬j.1 + 5 < 4 by omega,
        show j.1 + 5 ≠ 4 by omega, show j.1 + 5 < 9 by omega, Fin.ext_iff, eq_comm]),
      Finset.sum_eq_single j] at hk
    · have hbu : binVec u ⟨j.1 + 5, by omega⟩ = u := by
        simp [binVec_def, show ¬j.1 + 5 < 5 by omega, show j.1 + 5 < 9 by omega]
      have hhe : hyperedgeVec u e.1 ⟨j.1 + 5, by omega⟩ = u - ((fourTupleCoord e.1 j).1 + 1) := by
        simp [hyperedgeVec_def, show ¬j.1 + 5 < 4 by omega, show j.1 + 5 ≠ 4 by omega,
          show j.1 + 5 < 9 by omega]
      simp only [↓reduceIte, hri, hd0, Finset.sum_singleton, Finset.sum_empty, add_zero, hhe] at hk
      exact Fin.ext (by have := (fourTupleCoord e.1 j).isLt; omega)
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpurity : ∀ (b : Fin J.card) (j : Fin 4),
      (∃ i : Fin u, g (Sum.inl (i, 0)) = b) → ∃ i : Fin u, g (Sum.inl (i, j)) = b := by
    intro b j h0; let c : Fin 4 → Bool := fun j' ↦ decide (∃ i : Fin u, g (Sum.inl (i, j')) = b)
    have hk := hbin b ⟨9, by omega⟩; rw [sum_localItemVec_split] at hk
    have hhe9 : (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
        hyperedgeVec u e.1 ⟨9, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [hyperedgeVec_def]
    rw [hhe9, add_zero, sum_local_vertex_by_part g b ⟨9, by omega⟩ (fun _ _ ↦ 3)
      (fun _ j' ↦ betaCoeff j') (fun _ _ ↦ by simp [realVertexVec_def])
      (fun _ _ ↦ by simp [dummyVertexVec_def])] at hk
    have hterm : ∀ j' : Fin 4,
        (∑ _i ∈ Finset.univ.filter (fun i : Fin u ↦ g (Sum.inl (i, j')) = b), 3) +
        (∑ _x ∈ Finset.univ.filter (fun x : Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
          g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b), betaCoeff j') =
        if c j' then 3 else betaCoeff j' := fun j' ↦ by
      have hpc := hpart1 b j'; simp only [Finset.sum_const, smul_eq_mul]
      by_cases hc : c j' = true
      · obtain ⟨i₀, hi₀⟩ := decide_eq_true_eq.mp hc
        have hpos : 0 < (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j')) = b).card :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        rw [hc, ite_eq_left rfl, show (Finset.univ.filter fun i : Fin u ↦
          g (Sum.inl (i, j')) = b).card = 1 by omega, show (Finset.univ.filter fun x :
          Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
            g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b).card = 0 by omega]; omega
      · have hz : (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j')) = b).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦
            hc (decide_eq_true ⟨i, hi⟩))
        rw [Bool.eq_false_iff.mpr hc, hz, show (Finset.univ.filter fun x :
          Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
            g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b).card = 1 by omega]; simp
    rw [Finset.sum_congr rfl (fun j' _ ↦ hterm j'), Fin.sum_univ_four,
      show binVec u ⟨9, by omega⟩ = 12 by simp [binVec_def], tenth_coord_purity_iff] at hk
    have hc0 : c 0 = true := decide_eq_true h0; refine decide_eq_true_eq.mp ?_
    rcases j with ⟨_ | _ | _ | _ | _, _⟩
    exacts [hc0, hk.1.symm.trans hc0, hk.2.1.symm.trans (hk.1.symm.trans hc0),
      hk.2.2.symm.trans (hk.2.1.symm.trans (hk.1.symm.trans hc0)), by omega]
  let M := Finset.univ.image fun i : Fin u ↦ (eBij.symm (g (Sum.inl (i, 0)))).1
  have hinj0 : Function.Injective (fun i : Fin u ↦ (eBij.symm (g (Sum.inl (i, 0)))).1) :=
    fun i₁ i₂ heq ↦ Finset.card_le_one.mp (by have := hpart1 (g (Sum.inl (i₁, 0))) 0; omega :
      (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, 0)) = g (Sum.inl (i₁, 0))).card ≤ 1)
      i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (congrArg eBij (Subtype.ext heq)).symm⟩)
  refine ⟨M, fun e he ↦ ?_, by rw [Finset.card_image_of_injective _ hinj0]; simp,
    fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; exact (eBij.symm _).2
  · rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    have hall : ∀ (i : Fin u) (j : Fin 4),
        g (Sum.inl (fourTupleCoord (eBij.symm (g (Sum.inl (i, 0)))).1 j, j)) = g (Sum.inl (i, 0)) :=
      fun i j ↦ by
        obtain ⟨i', hi'⟩ := hpurity (g (Sum.inl (i, 0))) j ⟨i, rfl⟩
        rwa [← hcoord (eBij.apply_symm_apply (g (Sum.inl (i, 0)))) hi']
    have hneq_j : ∀ j : Fin 4,
        fourTupleCoord (eBij.symm (g (Sum.inl (i₁, 0)))).1 j ≠
          fourTupleCoord (eBij.symm (g (Sum.inl (i₂, 0)))).1 j := fun j hjeq ↦ by
      have h1 := hall i₁ j; rw [hjeq] at h1
      exact hne (congrArg (fun b ↦ (eBij.symm b).1) (h1.symm.trans (hall i₂ j)))
    exact ⟨hneq_j 0, hneq_j 1, hneq_j 2, hneq_j 3⟩
private lemma binVec_lt_auxRadix {m : ℕ} (hm : 1 ≤ m) (c : Fin 10) :
    binVec u c < auxRadix u m := by
  rw [binVec_def, auxRadix_def]
  have : max 4 u * 1 ≤ max 4 u * (5 * m) := Nat.mul_le_mul_left _ (by omega)
  split_ifs <;> omega
private def auxV0 {u : ℕ} (H : Fin u × Fin u × Fin u × Fin u) : Fin u × Fin 4 :=
  (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
private def auxAllV (u : ℕ) : List (Fin u × Fin 4) :=
  (List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)
private def auxRemV (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H : Fin u × Fin u × Fin u × Fin u) : List (ValidAuxItem J) :=
  ((auxAllV u).filter fun p ↦ decide (p ≠ auxV0 H)).map Sum.inl
private def auxDumV (J : Finset (Fin u × Fin u × Fin u × Fin u)) : List (ValidAuxItem J) :=
  (auxAllV u).flatMap fun p ↦
    (List.finRange (vertexMult J p.1 p.2 - 1)).map fun t ↦ Sum.inr (Sum.inl ⟨p, t⟩)
private def auxRemE (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : List (ValidAuxItem J) :=
  (((J.erase H).erase H').sort (fourTupleLE u)).map
    fun e ↦ if he : e ∈ J then Sum.inr (Sum.inr ⟨e, he⟩) else Sum.inl (auxV0 H)
private def localValidAuxList (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) : List (ValidAuxItem J) :=
  Sum.inl (auxV0 H) :: Sum.inr (Sum.inr ⟨H, hH_mem⟩) :: Sum.inr (Sum.inr ⟨H', hH'_mem⟩) ::
    (auxRemV J H ++ auxDumV J ++ auxRemE J H H')
private lemma multiset_localValidAuxList (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') :
    Multiset.ofList (localValidAuxList hH_mem hH'_mem) = Finset.univ.val := by
  have hallV_mem : ∀ p, p ∈ auxAllV u := fun ⟨i, j⟩ ↦
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hallV_nodup : (auxAllV u).Nodup := List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ (List.nodup_finRange 4).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (List.nodup_finRange u).imp fun hne _ h₁ h₂ ↦ by
       rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
       exact hne (Prod.mk.inj hEq).1.symm⟩
  have hmemD : ∀ v ∈ auxDumV J, ∃ p t, v = Sum.inr (Sum.inl ⟨p, t⟩) := fun v hv ↦ by
    rcases List.mem_flatMap.mp hv with ⟨p, _, h⟩; rcases List.mem_map.mp h with ⟨t, _, rfl⟩
    exact ⟨p, t, rfl⟩
  have hmemE : ∀ v ∈ auxRemE J H H', ∃ e ∈ (J.erase H).erase H',
      ∃ he : e ∈ J, v = Sum.inr (Sum.inr ⟨e, he⟩) := fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨e, he, rfl⟩; have he' := (Finset.mem_sort _).mp he
    have heJ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he')
    exact ⟨e, he', heJ, dite_eq_left heJ⟩
  have hnodup : (localValidAuxList hH_mem hH'_mem).Nodup := by
    have h1 : (auxRemV J H).Nodup := (hallV_nodup.filter _).map fun _ _ h ↦ Sum.inl.inj h
    have h2 : (auxDumV J).Nodup := List.nodup_flatMap.mpr
      ⟨fun _ _ ↦ (List.nodup_finRange _).map fun _ _ h ↦
        eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).2,
       hallV_nodup.imp fun hne _ h₁ h₂ ↦ by
         rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
         exact hne (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hEq))).1.symm⟩
    have h3 : (auxRemE J H H').Nodup := (Finset.sort_nodup _ _).map_on fun e₁ h₁ e₂ h₂ hEq ↦ by
      have he₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp h₁))
      have he₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp h₂))
      simp only [he₁, he₂, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hEq))
    have hd12 : List.Disjoint (auxRemV J H) (auxDumV J) := fun _ h₁ h₂ ↦ by
      rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; obtain ⟨_, _, h⟩ := hmemD _ h₂; cases h
    have hd13 : List.Disjoint (auxRemV J H ++ auxDumV J) (auxRemE J H H') := fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, _, rfl⟩ := hmemE _ h₂; rcases List.mem_append.mp h₁ with h₁ | h₁
      · rcases List.mem_map.mp h₁ with ⟨_, _, h⟩; cases h
      · obtain ⟨_, _, h⟩ := hmemD _ h₁; cases h
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, List.nodup_cons.mpr ⟨fun hm ↦ ?_,
      List.nodup_cons.mpr ⟨fun hm ↦ ?_, (h1.append h2 hd12).append h3 hd13⟩⟩⟩
    · simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with h | h | (hm | hm) | hm; all_goals try cases h
      · rcases List.mem_map.mp hm with ⟨_, hp, hEq⟩
        exact (of_decide_eq_true (List.mem_filter.mp hp).2) (Sum.inl.inj hEq)
      · obtain ⟨_, _, h⟩ := hmemD _ hm; cases h
      · obtain ⟨_, _, _, h⟩ := hmemE _ hm; cases h
    · simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with h | (hm | hm) | hm
      · exact hH_ne (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)))
      · rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
      · obtain ⟨_, _, h⟩ := hmemD _ hm; cases h
      · obtain ⟨_, he', _, h⟩ := hmemE _ hm
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
          (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)).symm)
    · simp only [List.mem_append] at hm; rcases hm with (hm | hm) | hm
      · rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
      · obtain ⟨_, _, h⟩ := hmemD _ hm; cases h
      · obtain ⟨_, he', _, h⟩ := hmemE _ hm
        exact (Finset.mem_erase.mp he').1 (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)).symm)
  rw [← Finset.coe_toList Finset.univ]; refine Multiset.coe_eq_coe.mpr
    ((List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr fun v ↦ ?_)
  simp only [Finset.mem_toList, Finset.mem_univ, iff_true, localValidAuxList, auxRemV, auxDumV,
    auxRemE, List.mem_cons, List.mem_append]
  rcases v with p | ⟨p, t⟩ | ⟨e, heJ⟩
  · by_cases hp : p = auxV0 H
    · subst hp; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hallV_mem p, decide_eq_true hp⟩, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_flatMap.mpr
      ⟨p, hallV_mem p, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)))))
  · by_cases heH : e = H
    · subst heH; exact Or.inr (Or.inl rfl)
    · by_cases heH' : e = H'
      · subst heH'; exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr
          (Finset.mem_erase.mpr ⟨heH', Finset.mem_erase.mpr ⟨heH, heJ⟩⟩), dite_eq_left heJ⟩))))

private lemma exists_fourDMatching_of_auxSum (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') {off : Fin J.card → ℤ}
    (hoff_lo : ∀ b, -(auxRadix u J.card : ℤ) < off b)
    (hoff_hi : ∀ b, off b < (auxRadix u J.card : ℤ))
    (f : Fin (auxItemList J H H').length → Fin J.card)
    (hsum : ∀ b : Fin J.card,
      off b + (∑ k ∈ Finset.univ.filter (fun k ↦ f k = b), ((auxItemList J H H')[k] : ℤ)) =
        (binWeight u (auxRadix u J.card) : ℤ)) :
    ∃ M : Finset (Fin u × Fin u × Fin u × Fin u), IsFourDMatching J M := by
  let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
  let r := auxRadix u J.card; let L := localValidAuxList hH_mem hH'_mem
  have hmap : auxItemList J H H' = L.map (fun v ↦ radixPack r (localItemVec v)) := by
    rw [auxItemList_def]
    simp only [L, localValidAuxList, auxRemV, auxDumV, auxRemE, auxAllV, auxV0, List.map_cons,
      List.map_append, List.map_map, List.map_flatMap, Function.comp_def, localItemVec,
      realVertexWeight_def, dummyVertexWeight_def, hyperedgeWeight_def]
    refine congrArg (_ :: _ :: _ :: ·) (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun e he ↦ ?_))
    have heJ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp he))
    simp only [heJ, ↓reduceDIte, r, hyperedgeWeight_def]
  have hlen : (auxItemList J H H').length = L.length := by rw [hmap, List.length_map]
  let eL : Fin (auxItemList J H H').length ≃ Fin L.length := finCongr hlen
  let g : ValidAuxItem J → Fin J.card := fun v ↦
    if hv : v ∈ L then f (eL.symm ⟨L.idxOf v, List.idxOf_lt_length_of_mem hv⟩) else ⟨0, hJ_pos⟩
  have hg_get : ∀ k : Fin L.length, g L[k.1] = f (eL.symm k) := fun k ↦ by
    have hnodup : L.Nodup := Multiset.coe_nodup.mp
      ((multiset_localValidAuxList hH_mem hH'_mem hH_ne).symm ▸ Finset.univ.nodup)
    simp only [g, List.getElem_mem k.isLt, ↓reduceDIte, hnodup.idxOf_getElem k.1 k.isLt, Fin.eta]
  have hcard_valid : Fintype.card (ValidAuxItem J) = 5 * J.card := by
    rw [← Fintype.card_congr (auxItemEquiv hH_mem hH'_mem hH_ne), Fintype.card_fin,
      auxItemList_length hcov hH_mem hH'_mem hH_ne]
  refine exists_fourDMatching_of_local_hbin (g := g) fun b ↦ ?_
  have hsb := hsum b
  have hnat : (∑ k ∈ Finset.univ.filter (fun k ↦ f k = b), (auxItemList J H H')[k]) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), radixPack r (localItemVec v) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp eL.symm]
    have h1 : (∑ k : Fin L.length,
        if f (eL.symm k) = b then (auxItemList J H H')[eL.symm k] else 0) =
        ((L.map fun v ↦ if g v = b then radixPack r (localItemVec v) else 0)).sum := by
      rw [← List.sum_ofFn]; congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_map, hg_get ⟨i, hi⟩]
      have hget : (auxItemList J H H')[(eL.symm ⟨i, hi⟩).1] = radixPack r (localItemVec L[i]) := by
        simp only [hmap, eL, finCongr_symm, finCongr_apply, List.getElem_map, Fin.val_cast]
      rw [Fin.getElem_fin, hget]
    rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, multiset_localValidAuxList hH_mem hH'_mem hH_ne]
    rfl
  rw [show (∑ k ∈ Finset.univ.filter (fun k ↦ f k = b), ((auxItemList J H H')[k] : ℤ)) =
      (radixPack r (fun c ↦ ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), localItemVec v c) : ℤ) by
    rw [← Nat.cast_sum, hnat, sum_radixPack], binWeight_def] at hsb
  have hv : ∀ c : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), localItemVec v c) < r := fun c ↦
    calc (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), localItemVec v c)
        ≤ (Finset.univ.filter (fun v ↦ g v = b)).card * max 4 u := by
          simpa [smul_eq_mul] using Finset.sum_le_sum fun v _ ↦ localItemVec_le_max v c
      _ ≤ Fintype.card (ValidAuxItem J) * max 4 u :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = max 4 u * (5 * J.card) := by rw [hcard_valid, Nat.mul_comm]
      _ < r := max_mul_five_lt_auxRadix u J.card
  exact congrFun ((radixPack_int_offset_eq_iff (hoff_lo b) (hoff_hi b) hv
    (binVec_lt_auxRadix hJ_pos)).mp hsb).2

private lemma auxSum_iff_isAuxAssignWithOffset (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') {off : Fin J.card → ℤ}
    (hoff_lo : ∀ b, -(auxRadix u J.card : ℤ) < off b)
    (hoff_hi : ∀ b, off b < (auxRadix u J.card : ℤ)) (g : ValidAuxItem J → Fin J.card) :
    (∀ b : Fin J.card,
      off b + (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
        (radixPack (auxRadix u J.card) (validItemVec v) : ℤ)) =
        (binWeight u (auxRadix u J.card) : ℤ)) ↔ IsAuxAssignWithOffset J off g := by
  let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
  let r := auxRadix u J.card; let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  have h16 := sixteen_le_auxRadix u J.card
  have hz_lo : ∀ b : Fin J.card, -(auxRadix u J.card : ℤ) < (0 : Fin J.card → ℤ) b :=
    fun _ ↦ by dsimp only [Pi.zero_apply]; omega
  have hz_hi : ∀ b : Fin J.card, (0 : Fin J.card → ℤ) b < (auxRadix u J.card : ℤ) :=
    fun _ ↦ by dsimp only [Pi.zero_apply]; omega
  by_cases hM_ex : ∃ M : Finset (Fin u × Fin u × Fin u × Fin u), IsFourDMatching J M
  · obtain ⟨M, hM⟩ := hM_ex
    obtain ⟨symm⟩ := Fintype.card_pos_iff.mp
      (by rw [card_auxPlacementSymm J hM]; exact deltaFactor_pos J)
    let g₀ := (auxAssignEquiv J hcov hJ_pos).symm ⟨⟨M, hM⟩, symm⟩
    have hbin₀ := ((isAuxAssignWithOffset_iff hcov hJ_pos hz_lo hz_hi g₀.1).mp g₀.2).2
    have hbound : ∀ (v : ValidAuxItem J) (k : Fin 10), validItemVec v k ≤ 3 * max 4 u :=
      fun v k ↦ by
      have hle : validItemVec v k ≤ binVec u k := by
        rw [← hbin₀ (g₀.1 v) k]
        exact Finset.single_le_sum (f := fun v' ↦ validItemVec v' k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      rw [binVec_def] at hle; split_ifs at hle <;> omega
    have hcard_valid : Fintype.card (ValidAuxItem J) = 5 * J.card := by
      rw [← Fintype.card_congr eItem, Fintype.card_fin,
        auxItemList_length hcov hH_mem hH'_mem hH_ne]
    rw [isAuxAssignWithOffset_iff hcov hJ_pos hoff_lo hoff_hi g]
    have hstep : ∀ b : Fin J.card,
        (off b + (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
          (radixPack r (validItemVec v) : ℤ)) = (binWeight u r : ℤ)) ↔
        (off b = 0 ∧ ∀ k : Fin 10,
          (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k) := fun b ↦ by
      have hv : ∀ k : Fin 10,
          (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) < r := fun k ↦ by
        have h1 : (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) ≤
            (5 * J.card) * (3 * max 4 u) :=
          le_trans (Finset.sum_le_sum fun v _ ↦ hbound v k)
            (by rw [Finset.sum_const, smul_eq_mul, ← hcard_valid]
                exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
        have h2 : 5 * J.card * (3 * max 4 u) = 3 * (max 4 u * (5 * J.card)) := by ring
        dsimp only [r]; rw [auxRadix_def]; omega
      rw [show (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), (radixPack r (validItemVec v) : ℤ)) =
          (radixPack r (fun k ↦ ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
            validItemVec v k) : ℤ) by rw [← Nat.cast_sum, sum_radixPack], binWeight_def,
        radixPack_int_offset_eq_iff (hoff_lo b) (hoff_hi b) hv (binVec_lt_auxRadix hJ_pos)]
      simp [funext_iff]
    exact ⟨fun h ↦ ⟨fun b ↦ ((hstep b).mp (h b)).1, fun b ↦ ((hstep b).mp (h b)).2⟩,
      fun ⟨h0, hb⟩ b ↦ (hstep b).mpr ⟨h0 b, hb b⟩⟩
  · refine ⟨fun hsum ↦ absurd (exists_fourDMatching_of_auxSum hcov hH_mem hH'_mem hH_ne hoff_lo
        hoff_hi (fun k ↦ g (eItem k)) fun b ↦ ?_) hM_ex, fun hg ↦ ?_⟩
    · rw [← hsum b]; congr 1; rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv eItem _ _ fun k ↦ by
        rw [Fin.getElem_fin, auxItemList_getElem_eq_radixPack hH_mem hH'_mem hH_ne k]
    · have hbin := ((isAuxAssignWithOffset_iff hcov hJ_pos hoff_lo hoff_hi g).mp hg).2
      have hg0 : IsAuxAssignWithOffset J 0 g :=
        (isAuxAssignWithOffset_iff hcov hJ_pos hz_lo hz_hi g).mpr ⟨fun _ ↦ rfl, hbin⟩
      exact absurd ⟨(auxAssignEquiv J hcov hJ_pos ⟨g, hg0⟩).1.1,
        (auxAssignEquiv J hcov hJ_pos ⟨g, hg0⟩).1.2⟩ hM_ex

end AuxSumBridge
/-! ### Section 1: Auxiliary Placement Lemma (`lem:auxplacement`) -/
section AuxPlacement
/-- Subset `\mathcal{P}(a, b)_0` of auxiliary ordered set partitions in which the special vertex
item shares a bin with the first special hyperedge item `H`. -/
abbrev auxPlacementZero {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : Type :=
  {P : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat) //
    P.findBin (auxSpecialVertIdx J H H') = P.findBin (auxFirstEdgeIdx J H H')}
/-- Subset `\mathcal{P}(a, b)_1` of auxiliary ordered set partitions in which the special vertex
item does not share a bin with the first special hyperedge item `H`. -/
abbrev auxPlacementOne {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : Type :=
  {P : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat) //
    P.findBin (auxSpecialVertIdx J H H') ≠ P.findBin (auxFirstEdgeIdx J H H')}
section AuxUniqueLast
variable {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
private def auxPartitionEquivAssign (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') :
    OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat) ≃
      {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g} := by
  let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  let eBin : Fin ((auxBinList J).map Int.ofNat).length ≃ Fin J.card :=
    finCongr (by rw [List.length_map, auxBinList_length])
  have h16 := sixteen_le_auxRadix u J.card
  have hz_lo : ∀ b : Fin J.card, -(auxRadix u J.card : ℤ) < (0 : Fin J.card → ℤ) b :=
    fun _ ↦ by dsimp only [Pi.zero_apply]; omega
  have hz_hi : ∀ b : Fin J.card, (0 : Fin J.card → ℤ) b < (auxRadix u J.card : ℤ) :=
    fun _ ↦ by dsimp only [Pi.zero_apply]; omega
  have hbin_get : ∀ b : Fin J.card,
      ((auxBinList J).map Int.ofNat)[eBin.symm b] = (binWeight u (auxRadix u J.card) : ℤ) :=
    fun _ ↦ by simp [auxBinList_def]
  refine (OrderedSetPartition.equivAssignment (auxItemList J H H')
    ((auxBinList J).map Int.ofNat)).trans
    { toFun := fun f ↦ ⟨fun v ↦ eBin (f.1 (eItem.symm v)), ?_⟩
      invFun := fun g ↦ ⟨fun k ↦ eBin.symm (g.1 (eItem k)), fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext k; simp
      right_inv := fun g ↦ by ext v; simp }
  · refine (auxSum_iff_isAuxAssignWithOffset hcov hH_mem hH'_mem hH_ne hz_lo hz_hi _).mp fun b ↦ ?_
    have hfb := f.2 (eBin.symm b); rw [hbin_get b] at hfb
    rw [Pi.zero_apply, zero_add, ← hfb, Finset.sum_filter, Finset.sum_filter]
    refine (Fintype.sum_equiv eItem _ _ fun k ↦ ?_).symm
    simp only [Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    rw [Fin.getElem_fin, auxItemList_getElem_eq_radixPack hH_mem hH'_mem hH_ne k]
  · have hgb := (auxSum_iff_isAuxAssignWithOffset hcov hH_mem hH'_mem hH_ne hz_lo hz_hi g.1).mpr
      g.2 (eBin i)
    rw [Pi.zero_apply, zero_add] at hgb
    rw [show ((auxBinList J).map Int.ofNat)[i] = (binWeight u (auxRadix u J.card) : ℤ) by
      simpa using hbin_get (eBin i), ← hgb, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eItem _ _ fun k ↦ ?_
    simp only [Equiv.symm_apply_eq]
    rw [Fin.getElem_fin, auxItemList_getElem_eq_radixPack hH_mem hH'_mem hH_ne k]
private lemma auxPartitionEquivAssign_findBin_eq_iff (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H')
    (P : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat))
    (k₁ k₂ : Fin (auxItemList J H H').length) :
    P.findBin k₁ = P.findBin k₂ ↔
      (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P).1
        (auxItemEquiv hH_mem hH'_mem hH_ne k₁) =
      (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P).1
        (auxItemEquiv hH_mem hH'_mem hH_ne k₂) := by
  have hf : ∀ k, (OrderedSetPartition.equivAssignment (auxItemList J H H')
      ((auxBinList J).map Int.ofNat) P).1 k = P.findBin k := fun _ ↦ rfl
  dsimp only [auxPartitionEquivAssign, Equiv.trans_apply, Equiv.coe_fn_mk]
  simp only [Equiv.symm_apply_apply, hf, EmbeddingLike.apply_eq_iff_eq]
private lemma card_subtype_isFourDMatching (K : Finset (Fin u × Fin u × Fin u × Fin u)) :
    Fintype.card {M : Finset (Fin u × Fin u × Fin u × Fin u) // IsFourDMatching K M} =
      countFourDMatching K := by
  rw [countFourDMatching_def, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun M ↦ ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr M.2.1, M.2⟩⟩
      invFun := fun M ↦ ⟨M.1, (Finset.mem_filter.mp M.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private lemma auxAssign_special_mem_iff (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_last : H.2.2.2.1 + 1 = u) (hH'_last : H'.2.2.2.1 + 1 = u)
    (g : {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g}) :
    let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
    let v0 : Fin u × Fin 4 := (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
    (g.1 (Sum.inl v0) = g.1 (Sum.inr (Sum.inr ⟨H, hH_mem⟩)) ↔
      H ∈ (auxAssignEquiv J hcov hJ_pos g).1.1) ∧
    (g.1 (Sum.inl v0) = g.1 (Sum.inr (Sum.inr ⟨H', hH'_mem⟩)) ↔
      H' ∈ (auxAssignEquiv J hcov hJ_pos g).1.1) :=
  ⟨auxAssignEquiv_mem_iff hcov _ g ⟨H, hH_mem⟩ _ (by
      simp only [fourTupleCoord_three]; exact Fin.ext (by dsimp; omega)),
    auxAssignEquiv_mem_iff hcov _ g ⟨H', hH'_mem⟩ _ (by
      simp only [fourTupleCoord_three]; exact Fin.ext (by dsimp; omega))⟩
private lemma isFourDMatching_mem_first_or_second_of_unique_last (hH_ne : H ≠ H')
    (hH_last : H.2.2.2.1 + 1 = u) (hH'_last : H'.2.2.2.1 + 1 = u)
    (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H')
    {M : Finset (Fin u × Fin u × Fin u × Fin u)} (hM : IsFourDMatching J M) :
    (H ∈ M ∨ H' ∈ M) ∧ ¬(H ∈ M ∧ H' ∈ M) := by
  refine ⟨?_, fun ⟨hHM, hH'M⟩ ↦ (hM.2.2 H hHM H' hH'M hH_ne).2.2.2 (Fin.ext (by omega))⟩
  obtain ⟨e, ⟨heM, he4⟩, _⟩ :=
    hM.existsUnique_coords.2.2.2 ⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩
  have he4_val : e.2.2.2.1 + 1 = u := by
    have := congrArg Fin.val he4; dsimp at this; have := H.1.pos; omega
  rcases honly e (hM.1 heM) he4_val with rfl | rfl
  exacts [Or.inl heM, Or.inr heM]
/-- General version of the first part of `\label{lem:auxplacement}`: for any covering 4D hypergraph
`J` in which `H ≠ H'` are the unique hyperedges with last coordinate `u - 1`, every auxiliary
ordered set partition places the special vertex item with either `H` or `H'`, and never both. -/
theorem auxPlacement_special_mem_first_or_second_of_unique_last (hcov : CoversFourD J)
    (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u)
    (hH'_last : H'.2.2.2.1 + 1 = u) (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H')
    (P : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat)) :
    let b_v := P.findBin (auxSpecialVertIdx J H H')
    let b_H := P.findBin (auxFirstEdgeIdx J H H')
    let b_H' := P.findBin (auxSecondEdgeIdx J H H')
    (b_v = b_H ∨ b_v = b_H') ∧ ¬(b_v = b_H ∧ b_v = b_H') := by
  intro b_v b_H b_H'
  let g := auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P
  let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
  rw [show b_v = b_H ↔ H ∈ (auxAssignEquiv J hcov hJ_pos g).1.1 by
      rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne, auxItemEquiv_zero,
        auxItemEquiv_one]
      exact (auxAssign_special_mem_iff hcov hH_mem hH'_mem hH_last hH'_last g).1,
    show b_v = b_H' ↔ H' ∈ (auxAssignEquiv J hcov hJ_pos g).1.1 by
      rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne, auxItemEquiv_zero,
        auxItemEquiv_two]
      exact (auxAssign_special_mem_iff hcov hH_mem hH'_mem hH_last hH'_last g).2]
  exact isFourDMatching_mem_first_or_second_of_unique_last hH_ne hH_last hH'_last honly
    (auxAssignEquiv J hcov hJ_pos g).1.2
private lemma card_auxPlacement_filter {K : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H')
    (p : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat) → Prop)
    [DecidablePred p]
    (hsub : ∀ {M : Finset (Fin u × Fin u × Fin u × Fin u)},
      IsFourDMatching K M → IsFourDMatching J M)
    (hiff : ∀ P, p P ↔ IsFourDMatching K
      (auxAssignEquiv J hcov (Finset.one_le_card.mpr ⟨H, hH_mem⟩)
        (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P)).1.1) :
    Fintype.card {P // p P} = deltaFactor J * countFourDMatching K := by
  let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
  let eAll := (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne).trans
    (auxAssignEquiv J hcov hJ_pos)
  let κ : {M // IsFourDMatching K M} → Type := fun M ↦ AuxPlacementSymm J M.1
  let eSub : {P // p P} ≃ Σ M : {M // IsFourDMatching K M}, κ M :=
    { toFun := fun P ↦ ⟨⟨(eAll P.1).1.1, (hiff P.1).mp P.2⟩, (eAll P.1).2⟩
      invFun := fun ⟨M, symm⟩ ↦
        ⟨eAll.symm ⟨⟨M.1, hsub M.2⟩, symm⟩, (hiff _).mpr (by
          change IsFourDMatching K (eAll (eAll.symm ⟨⟨M.1, hsub M.2⟩, symm⟩)).1.1
          rw [Equiv.apply_symm_apply]; exact M.2)⟩
      left_inv := fun P ↦ Subtype.ext (eAll.symm_apply_apply P.1)
      right_inv := fun ⟨M, symm⟩ ↦ by
        have hEq : eAll (eAll.symm ⟨⟨M.1, hsub M.2⟩, symm⟩) = ⟨⟨M.1, hsub M.2⟩, symm⟩ :=
          eAll.apply_symm_apply _
        exact Sigma.ext (Subtype.ext (by simp [hEq])) (Sigma.ext_iff.mp hEq).2 }
  let _ : ∀ M, Fintype (κ M) := fun M ↦ inferInstanceAs (Fintype (AuxPlacementSymm J M.1))
  rw [Fintype.card_congr eSub, Fintype.card_sigma,
    Finset.sum_congr rfl fun M _ ↦ card_auxPlacementSymm J (hsub M.2)]
  simp [Finset.sum_const, mul_comm, card_subtype_isFourDMatching]
/-- General cardinality of `auxPlacementZero J H H'`: equals `δ · #4DM(J \ {H'})`. -/
theorem card_auxPlacementZero_of_unique_last (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u)
    (hH'_last : H'.2.2.2.1 + 1 = u) (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H') :
    Fintype.card (auxPlacementZero J H H') = deltaFactor J * countFourDMatching (J.erase H') := by
  refine card_auxPlacement_filter hcov hH_mem hH'_mem hH_ne _
    (fun hM ↦ ((isFourDMatching_mem_first_iff_erase_second hH_ne hH_last hH'_last honly).mp hM).1)
    fun P ↦ ?_
  rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne, auxItemEquiv_zero,
    auxItemEquiv_one, (auxAssign_special_mem_iff hcov hH_mem hH'_mem hH_last hH'_last _).1,
    isFourDMatching_mem_first_iff_erase_second hH_ne hH_last hH'_last honly]
  exact ⟨fun hH ↦ ⟨(auxAssignEquiv J hcov _ _).1.2, hH⟩, fun h ↦ h.2⟩
/-- General cardinality of `auxPlacementOne J H H'`: equals `δ · #4DM(J \ {H})`. -/
theorem card_auxPlacementOne_of_unique_last (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u)
    (hH'_last : H'.2.2.2.1 + 1 = u) (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H') :
    Fintype.card (auxPlacementOne J H H') = deltaFactor J * countFourDMatching (J.erase H) := by
  refine card_auxPlacement_filter hcov hH_mem hH'_mem hH_ne _
    (fun hM ↦ ((isFourDMatching_mem_second_iff_erase_first hH_ne hH_last hH'_last honly).mp hM).1)
    fun P ↦ ?_
  have hxor := auxPlacement_special_mem_first_or_second_of_unique_last hcov hH_mem hH'_mem hH_ne
    hH_last hH'_last honly P
  have hne_iff : P.findBin (auxSpecialVertIdx J H H') ≠ P.findBin (auxFirstEdgeIdx J H H') ↔
      P.findBin (auxSpecialVertIdx J H H') = P.findBin (auxSecondEdgeIdx J H H') :=
    ⟨fun hne ↦ hxor.1.resolve_left hne, fun heq h1 ↦ hxor.2 ⟨h1, heq⟩⟩
  rw [hne_iff, auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne, auxItemEquiv_zero,
    auxItemEquiv_two, (auxAssign_special_mem_iff hcov hH_mem hH'_mem hH_last hH'_last _).2,
    isFourDMatching_mem_second_iff_erase_first hH_ne hH_last hH'_last honly]
  exact ⟨fun hH' ↦ ⟨(auxAssignEquiv J hcov _ _).1.2, hH'⟩, fun h ↦ h.2⟩
end AuxUniqueLast
private lemma join_last_helpers {k k' : ℕ}
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k')) :
    (joinFirstEdge k k').2.2.2.1 + 1 = joinSize k k' ∧
    (joinSecondEdge k k').2.2.2.1 + 1 = joinSize k k' ∧
    (∀ e ∈ joinHypergraph E E', e.2.2.2.1 + 1 = joinSize k k' →
      e = joinFirstEdge k k' ∨ e = joinSecondEdge k k') := by
  have hj : joinSize k k' = max k k' + 1 := joinSize_def k k'
  refine ⟨by change (Fin.last (max k k') : Fin (joinSize k k')).1 + 1 = _; rw [Fin.val_last, hj],
    by change (Fin.last (max k k') : Fin (joinSize k k')).1 + 1 = _; rw [Fin.val_last, hj],
    fun e heJ he4 ↦ eq_joinFirstEdge_or_joinSecondEdge_of_last_eq heJ
      (Fin.ext (by simp only [Fin.val_last]; omega))⟩
/-- **Lemma `lem:auxplacement` (first part)** on `J := joinHypergraph E E'`. -/
theorem auxPlacement_special_mem_first_or_second {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E)
    (P : OrderedSetPartition
      (auxItemList (joinHypergraph E E') (joinFirstEdge k k') (joinSecondEdge k k'))
      ((auxBinList (joinHypergraph E E')).map Int.ofNat)) :
    let J := joinHypergraph E E'
    let b_v := P.findBin (auxSpecialVertIdx J (joinFirstEdge k k') (joinSecondEdge k k'))
    let b_H := P.findBin (auxFirstEdgeIdx J (joinFirstEdge k k') (joinSecondEdge k k'))
    let b_H' := P.findBin (auxSecondEdgeIdx J (joinFirstEdge k k') (joinSecondEdge k k'))
    (b_v = b_H ∨ b_v = b_H') ∧ ¬(b_v = b_H ∧ b_v = b_H') :=
  auxPlacement_special_mem_first_or_second_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinFirstEdge_mem_joinHypergraph E E') (joinSecondEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk) (join_last_helpers E E').1
    (join_last_helpers E E').2.1 (join_last_helpers E E').2.2 P
/-- **Lemma `lem:auxplacement` (first count)**: `|auxPlacementZero| = δ · #4DM(J \ {H'})`. -/
theorem card_auxPlacementZero {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    Fintype.card (auxPlacementZero (joinHypergraph E E')
      (joinFirstEdge k k') (joinSecondEdge k k')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge k k')) :=
  card_auxPlacementZero_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinFirstEdge_mem_joinHypergraph E E') (joinSecondEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk) (join_last_helpers E E').1
    (join_last_helpers E E').2.1 (join_last_helpers E E').2.2
/-- **Lemma `lem:auxplacement` (second count)**: `|auxPlacementOne| = δ · #4DM(J \ {H})`. -/
theorem card_auxPlacementOne {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    Fintype.card (auxPlacementOne (joinHypergraph E E')
      (joinFirstEdge k k') (joinSecondEdge k k')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge k k')) :=
  card_auxPlacementOne_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinFirstEdge_mem_joinHypergraph E E') (joinSecondEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk) (join_last_helpers E E').1
    (join_last_helpers E E').2.1 (join_last_helpers E E').2.2
end AuxPlacement
/-! ### Section 2: Modified `SetPartition` Instance and `lem:deltaPcd` -/
section ModifiedSetPartition
/-- Verbatim item-size list from Section 4.4 (`main.tex:882`):
`c_paper = (1, 2, 4, 5, a₀ + 1, a₁ - 5, a₂ - 2, a₃, ...)`. -/
def modItemListPaper {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : List ℕ :=
  let a := auxItemList J H H'; let h3 := three_le_auxItemList_length J H H'
  1 :: 2 :: 4 :: 5 :: (a[0]'(Nat.lt_of_lt_of_le (by decide) h3) + 1) ::
    (a[1]'(Nat.lt_of_lt_of_le (by decide) h3) - 5) ::
    (a[2]'(Nat.lt_of_lt_of_le (by decide) h3) - 2) :: a.drop 3
theorem modItemListPaper_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) :
    modItemListPaper J H H' =
      let a := auxItemList J H H'; let h3 := three_le_auxItemList_length J H H'
      1 :: 2 :: 4 :: 5 :: (a[0]'(Nat.lt_of_lt_of_le (by decide) h3) + 1) ::
        (a[1]'(Nat.lt_of_lt_of_le (by decide) h3) - 5) ::
        (a[2]'(Nat.lt_of_lt_of_le (by decide) h3) - 2) :: a.drop 3 := by rfl
/-- Repaired modified item-size list: `c = (1, 2, 4, 5, a₀ + 1, a₁ - 2, a₂ - 5, a₃, ...)`. -/
def modItemList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : List ℕ :=
  let a := auxItemList J H H'; let h3 := three_le_auxItemList_length J H H'
  1 :: 2 :: 4 :: 5 :: (a[0]'(Nat.lt_of_lt_of_le (by decide) h3) + 1) ::
    (a[1]'(Nat.lt_of_lt_of_le (by decide) h3) - 2) ::
    (a[2]'(Nat.lt_of_lt_of_le (by decide) h3) - 5) :: a.drop 3
theorem modItemList_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) :
    modItemList J H H' =
      let a := auxItemList J H H'; let h3 := three_le_auxItemList_length J H H'
      1 :: 2 :: 4 :: 5 :: (a[0]'(Nat.lt_of_lt_of_le (by decide) h3) + 1) ::
        (a[1]'(Nat.lt_of_lt_of_le (by decide) h3) - 2) ::
        (a[2]'(Nat.lt_of_lt_of_le (by decide) h3) - 5) :: a.drop 3 := by rfl
/-- The bin-size list `d = auxBinList J` of the modified `SetPartition` instance. -/
def modBinList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : List ℕ := auxBinList J
theorem modBinList_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    modBinList J = auxBinList J := by rfl
/-- The augmented bin-size list `d̄ = (2, 4, d₁, d₂, ...)` of Section 4.4. -/
def modBinBar {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : List ℤ :=
  2 :: 4 :: (modBinList J).map Int.ofNat
theorem modBinBar_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    modBinBar J = 2 :: 4 :: (modBinList J).map Int.ofNat := by rfl
/-- The second augmented bin-size list `d̄' = (1, 5, d₁, d₂, ...)` of Section 4.4. -/
def modBinBarPrime {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : List ℤ :=
  1 :: 5 :: (modBinList J).map Int.ofNat
theorem modBinBarPrime_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    modBinBarPrime J = 1 :: 5 :: (modBinList J).map Int.ofNat := by rfl
private lemma list_eq_cons_three {α : Type*} {l : List α} (h3 : 3 ≤ l.length) :
    l = l[0]'(Nat.lt_of_lt_of_le (by decide) h3) :: l[1]'(Nat.lt_of_lt_of_le (by decide) h3) ::
      l[2]'(Nat.lt_of_lt_of_le (by decide) h3) :: l.drop 3 := by
  rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, zs⟩⟩⟩ <;> simp at h3 ⊢
private lemma auxItemList_sixteen_le {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) {k : ℕ} (hk : k < (auxItemList J H H').length) :
    16 ≤ (auxItemList J H H')[k] :=
  le_trans (sixteen_le_auxRadix u J.card) (auxRadix_le_mem_auxItemList J H H' (List.getElem_mem hk))

/-- Every entry of `modItemList J H H'` is strictly positive. -/
theorem modItemList_pos {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : ∀ x ∈ modItemList J H H', 0 < x := by
  intro x hx; rw [modItemList_def] at hx; dsimp only at hx
  have h3 := three_le_auxItemList_length J H H'
  have h16_1 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3)
  have h16_2 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 2 < 3) h3)
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  all_goals first | omega | exact auxItemList_pos J H H' (List.mem_of_mem_drop hx)
/-- `modItemListPaper J H H'` is a permutation of `modItemList J H' H`. -/
theorem modItemListPaper_perm_swap {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) :
    (modItemListPaper J H H').Perm (modItemList J H' H) := by
  have hdrop : (auxItemList J H H').drop 3 = (auxItemList J H' H).drop 3 := by
    simp only [auxItemList_def, List.drop_succ_cons, List.drop_zero, Finset.erase_right_comm]
  rw [modItemListPaper_def, modItemList_def]; dsimp only; rw [hdrop]
  simp only [auxItemList_def, List.getElem_cons_zero, List.getElem_cons_succ]
  exact (((((List.Perm.swap _ _ _).cons _).cons _).cons _).cons _).cons _
section ModAux
variable {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
/-- The sum of `modItemList J H H'` equals `(modBinList J).sum + 6`. -/
theorem modItemList_sum (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') : (modItemList J H H').sum = (modBinList J).sum + 6 := by
  have h3 := three_le_auxItemList_length J H H'
  have h16_1 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3)
  have h16_2 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 2 < 3) h3)
  have hsum_a := auxItemList_sum hcov hH_mem hH'_mem hH_ne
  have hsplit := congrArg List.sum (list_eq_cons_three h3); simp only [List.sum_cons] at hsplit
  rw [modItemList_def, modBinList_def]; dsimp only; simp only [List.sum_cons]; omega
private lemma modItemList_length :
    (modItemList J H H').length = (auxItemList J H H').length + 4 := by
  have h3 := three_le_auxItemList_length J H H'
  rw [modItemList_def]; dsimp only; simp only [List.length_cons, List.length_drop]; omega
private lemma modItemList_getElem_add_four (k : Fin (auxItemList J H H').length) :
    ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) =
      ((auxItemList J H H')[k.1] : ℤ) +
        (if k.1 = 0 then (1 : ℤ) else if k.1 = 1 then -2 else if k.1 = 2 then -5 else 0) := by
  have h3 := three_le_auxItemList_length J H H'
  have h16_1 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3)
  have h16_2 := auxItemList_sixteen_le J H H' (Nat.lt_of_lt_of_le (by decide : 2 < 3) h3)
  rcases k with ⟨_ | _ | _ | k', hk⟩
  · simp [modItemList_def]
  · simp only [modItemList_def, List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
    change (((auxItemList J H H')[1]'(Nat.lt_of_lt_of_le (by decide) h3) - 2 : ℕ) : ℤ) =
      ((auxItemList J H H')[1]'(Nat.lt_of_lt_of_le (by decide) h3) : ℤ) + -2; omega
  · simp only [modItemList_def, List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
    change (((auxItemList J H H')[2]'(Nat.lt_of_lt_of_le (by decide) h3) - 5 : ℕ) : ℤ) =
      ((auxItemList J H H')[2]'(Nat.lt_of_lt_of_le (by decide) h3) : ℤ) + -5; omega
  · simp only [modItemList_def, List.getElem_cons_succ, List.getElem_drop,
      show k' + 3 ≠ 0 by omega, show k' + 3 ≠ 1 by omega, show k' + 3 ≠ 2 by omega, ↓reduceIte,
      add_zero]; congr 1; congr 1; omega
private lemma sum_modItemList_split {β : Type*} [DecidableEq β]
    (f : Fin (modItemList J H H').length → β) (b : β) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ f j = b), ((modItemList J H H')[j] : ℤ)) =
      (if f ⟨0, by rw [modItemList_length]; omega⟩ = b then (1 : ℤ) else 0) +
      (if f ⟨1, by rw [modItemList_length]; omega⟩ = b then (2 : ℤ) else 0) +
      (if f ⟨2, by rw [modItemList_length]; omega⟩ = b then (4 : ℤ) else 0) +
      (if f ⟨3, by rw [modItemList_length]; omega⟩ = b then (5 : ℤ) else 0) +
      ∑ k : Fin (auxItemList J H H').length,
        if f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ = b then
          ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0 := by
  have h0123 : (modItemList J H H')[0]'(by rw [modItemList_length]; omega) = 1 ∧
      (modItemList J H H')[1]'(by rw [modItemList_length]; omega) = 2 ∧
      (modItemList J H H')[2]'(by rw [modItemList_length]; omega) = 4 ∧
      (modItemList J H H')[3]'(by rw [modItemList_length]; omega) = 5 := by simp [modItemList_def]
  let e : Fin ((auxItemList J H H').length + 4) ≃ Fin (modItemList J H H').length :=
    finCongr modItemList_length.symm
  have he0 : e 0 = ⟨0, by rw [modItemList_length]; omega⟩ := Fin.ext rfl
  have he1 : e (Fin.succ 0) = ⟨1, by rw [modItemList_length]; omega⟩ := Fin.ext rfl
  have he2 : e (Fin.succ 0).succ = ⟨2, by rw [modItemList_length]; omega⟩ := Fin.ext rfl
  have he3 : e (Fin.succ 0).succ.succ = ⟨3, by rw [modItemList_length]; omega⟩ := Fin.ext rfl
  have he4 : ∀ k : Fin (auxItemList J H H').length,
      e k.succ.succ.succ.succ = ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ :=
    fun _ ↦ Fin.ext (by simp [e])
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [he0, he1, he2, he3, he4, Fin.getElem_fin, h0123.1, h0123.2.1, h0123.2.2.1,
    h0123.2.2.2, Nat.cast_one, Nat.cast_ofNat]; ring
private lemma modItemList_tail_sum_eq_offset (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H')
    (g : ValidAuxItem J → Fin J.card) (b : Fin J.card) :
    (∑ k : Fin (auxItemList J H H').length,
      if g (auxItemEquiv hH_mem hH'_mem hH_ne k) = b then
        ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0) =
    (if g (auxItemEquiv hH_mem hH'_mem hH_ne (auxSpecialVertIdx J H H')) = b then (1 : ℤ) else 0) +
    (if g (auxItemEquiv hH_mem hH'_mem hH_ne (auxFirstEdgeIdx J H H')) = b then (-2 : ℤ) else 0) +
    (if g (auxItemEquiv hH_mem hH'_mem hH_ne (auxSecondEdgeIdx J H H')) = b then (-5 : ℤ) else 0) +
    ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
      (radixPack (auxRadix u J.card) (validItemVec v) : ℤ) := by
  let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  have hsplit : (∑ k : Fin (auxItemList J H H').length,
      if g (eItem k) = b then
        ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0) =
      (∑ k : Fin (auxItemList J H H').length,
        if g (eItem k) = b then (radixPack (auxRadix u J.card) (validItemVec (eItem k)) : ℤ)
          else 0) +
      (∑ k : Fin (auxItemList J H H').length,
        if g (eItem k) = b then
          (if k.1 = 0 then (1 : ℤ) else if k.1 = 1 then -2 else if k.1 = 2 then -5 else 0)
          else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hg : g (eItem k) = b
    · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg, modItemList_getElem_add_four,
        auxItemList_getElem_eq_radixPack hH_mem hH'_mem hH_ne k]
    · rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, add_zero]
  have hmain : (∑ k : Fin (auxItemList J H H').length,
      if g (eItem k) = b then (radixPack (auxRadix u J.card) (validItemVec (eItem k)) : ℤ) else 0) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
        (radixPack (auxRadix u J.card) (validItemVec v) : ℤ) := by
    rw [Finset.sum_filter]; exact Fintype.sum_equiv eItem _ _ fun _ ↦ rfl
  let S : Finset (Fin (auxItemList J H H').length) :=
    {auxSpecialVertIdx J H H', auxFirstEdgeIdx J H H', auxSecondEdgeIdx J H H'}
  have hshift : (∑ k : Fin (auxItemList J H H').length,
      if g (eItem k) = b then
        (if k.1 = 0 then (1 : ℤ) else if k.1 = 1 then -2 else if k.1 = 2 then -5 else 0)
        else 0) =
      (if g (eItem (auxSpecialVertIdx J H H')) = b then (1 : ℤ) else 0) +
      (if g (eItem (auxFirstEdgeIdx J H H')) = b then (-2 : ℤ) else 0) +
      (if g (eItem (auxSecondEdgeIdx J H H')) = b then (-5 : ℤ) else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_insert (by simp [Fin.ext_iff, val_auxSpecialVertIdx, val_auxFirstEdgeIdx,
          val_auxSecondEdgeIdx]),
        Finset.sum_insert (by simp [Fin.ext_iff, val_auxFirstEdgeIdx, val_auxSecondEdgeIdx]),
        Finset.sum_singleton]
      simp only [val_auxSpecialVertIdx, val_auxFirstEdgeIdx, val_auxSecondEdgeIdx, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; ring
    · intro k _ hkS; simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        val_auxSpecialVertIdx, val_auxFirstEdgeIdx, val_auxSecondEdgeIdx, not_or] at hkS
      simp [hkS.1, hkS.2.1, hkS.2.2]
  rw [hsplit, hmain, hshift]; ring
private lemma small_item_bin_ge_two_of_le_five {B : List ℤ}
    (f : Fin (modItemList J H H').length → Fin B.length)
    (hf : ∀ i : Fin B.length,
      (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), ((modItemList J H H')[j] : ℤ)) = B[i])
    {i : Fin B.length} (hBi : B[i] ≤ 5) (k : Fin (auxItemList J H H').length) :
    f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ ≠ i := by
  intro heq; have hsum := hf i
  let idx : Fin (modItemList J H H').length := ⟨k.1 + 4, by rw [modItemList_length]; omega⟩
  have hsingle : ((modItemList J H H')[idx] : ℤ) ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), ((modItemList J H H')[j] : ℤ) :=
    Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, heq⟩)
  have h11 : (11 : ℤ) ≤
      ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) := by
    rw [modItemList_getElem_add_four]; have := auxItemList_sixteen_le J H H' k.isLt
    split_ifs <;> omega
  dsimp only [idx] at hsingle; rw [Fin.getElem_fin] at hsingle; dsimp only at hsingle; omega
private def smallBinSum (t : Fin 4 → ℕ) (k : ℕ) : ℤ :=
  (if t 0 = k then (1 : ℤ) else 0) + (if t 1 = k then 2 else 0) +
  (if t 2 = k then 4 else 0) + (if t 3 = k then 5 else 0)
private lemma smallBinSum_unfold (t : Fin 4 → ℕ) (k : ℕ) :
    smallBinSum t k = (if t 0 = k then (1 : ℤ) else 0) + (if t 1 = k then 2 else 0) +
      (if t 2 = k then 4 else 0) + (if t 3 = k then 5 else 0) := rfl
private lemma sum_modItemList_four {B : List ℤ} (f : Fin (modItemList J H H').length → Fin B.length)
    (i : Fin B.length) :
    (if f ⟨0, by rw [modItemList_length]; omega⟩ = i then (1 : ℤ) else 0) +
    (if f ⟨1, by rw [modItemList_length]; omega⟩ = i then 2 else 0) +
    (if f ⟨2, by rw [modItemList_length]; omega⟩ = i then 4 else 0) +
    (if f ⟨3, by rw [modItemList_length]; omega⟩ = i then 5 else 0) =
    smallBinSum (fun s ↦ (f ⟨s.1, by rw [modItemList_length]; omega⟩).1) i.1 := by
  simp [smallBinSum, Fin.ext_iff]
private def auxShiftSum (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H')
    (g : ValidAuxItem J → Fin J.card) (b : Fin J.card) : ℤ :=
  let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  (if g (eItem (auxSpecialVertIdx J H H')) = b then (1 : ℤ) else 0) +
  (if g (eItem (auxFirstEdgeIdx J H H')) = b then -2 else 0) +
  (if g (eItem (auxSecondEdgeIdx J H H')) = b then -5 else 0)
private lemma mod_small_bins_split {b₀ b₁ : ℤ} {B : List ℤ} (hBlen : B.length = J.card + 2)
    (hb0 : B[(⟨0, by omega⟩ : Fin B.length)] = b₀) (hb1 : B[(⟨1, by omega⟩ : Fin B.length)] = b₁)
    (hb0_le : b₀ ≤ 5) (hb1_le : b₁ ≤ 5) (f : Fin (modItemList J H H').length → Fin B.length)
    (hf : ∀ i : Fin B.length,
      (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), ((modItemList J H H')[j] : ℤ)) = B[i]) :
    let t : Fin 4 → ℕ := fun s ↦ (f ⟨s.1, by rw [modItemList_length]; omega⟩).1
    smallBinSum t 0 = b₀ ∧ smallBinSum t 1 = b₁ ∧
    (∀ k : Fin (auxItemList J H H').length,
      2 ≤ (f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩).1) := by
  intro t; let bin0 : Fin B.length := ⟨0, by omega⟩; let bin1 : Fin B.length := ⟨1, by omega⟩
  have htail0 := small_item_bin_ge_two_of_le_five f hf (hb0.trans_le hb0_le)
  have htail1 := small_item_bin_ge_two_of_le_five f hf (hb1.trans_le hb1_le)
  have hs0 := hf bin0; rw [sum_modItemList_split f bin0, sum_modItemList_four, hb0,
    Finset.sum_eq_zero (fun k _ ↦ by rw [ite_eq_right (htail0 k)]), add_zero] at hs0
  have hs1 := hf bin1; rw [sum_modItemList_split f bin1, sum_modItemList_four, hb1,
    Finset.sum_eq_zero (fun k _ ↦ by rw [ite_eq_right (htail1 k)]), add_zero] at hs1
  refine ⟨hs0, hs1, fun k ↦ ?_⟩
  have h0 : (f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩).1 ≠ 0 := fun h ↦ htail0 k (Fin.ext h)
  have h1 : (f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩).1 ≠ 1 := fun h ↦ htail1 k (Fin.ext h)
  omega
private def modTailMap (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') {B : List ℤ}
    (hBlen : B.length = J.card + 2) (f : Fin (modItemList J H H').length → Fin B.length) :
    ValidAuxItem J → Fin J.card := fun v ↦
  ⟨(f ⟨((auxItemEquiv hH_mem hH'_mem hH_ne).symm v).1 + 4,
      by rw [modItemList_length]; omega⟩).1 - 2, by
    have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
    have := (f ⟨((auxItemEquiv hH_mem hH'_mem hH_ne).symm v).1 + 4,
      by rw [modItemList_length]; omega⟩).isLt; omega⟩
private def mkModAssign (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') {B : List ℤ}
    (hBlen : B.length = J.card + 2) (g : ValidAuxItem J → Fin J.card) (t : Fin 4 → Fin B.length) :
    Fin (modItemList J H H').length → Fin B.length := fun j ↦
  if hj : j.1 < 4 then t ⟨j.1, hj⟩
  else ⟨(g (auxItemEquiv hH_mem hH'_mem hH_ne ⟨j.1 - 4, by
      have hlen : (modItemList J H H').length = (auxItemList J H H').length + 4 :=
        modItemList_length
      have := j.isLt; omega⟩)).1 + 2, by omega⟩

private lemma mkModAssign_sum_eq (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') {b₀ b₁ : ℤ} {B : List ℤ} (hB : B = b₀ :: b₁ :: (modBinList J).map Int.ofNat)
    (hBlen : B.length = J.card + 2)
    (g : {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g})
    (t : Fin 4 → Fin B.length)
    (ht0 : smallBinSum (fun s ↦ (t s).1) 0 = b₀) (ht1 : smallBinSum (fun s ↦ (t s).1) 1 = b₁)
    (ht_aux : ∀ b : Fin J.card,
      smallBinSum (fun s ↦ (t s).1) (b.1 + 2) + auxShiftSum hH_mem hH'_mem hH_ne g.1 b = 0)
    (i : Fin B.length) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ mkModAssign hH_mem hH'_mem hH_ne hBlen g.1 t j = i),
      ((modItemList J H H')[j] : ℤ)) = B[i] := by
  subst hB; let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  rw [sum_modItemList_split _ i, sum_modItemList_four]
  have hs : (fun s : Fin 4 ↦ (mkModAssign hH_mem hH'_mem hH_ne hBlen g.1 t
      ⟨s.1, by rw [modItemList_length]; omega⟩).1) = fun s ↦ (t s).1 := funext fun s ↦ by
    simp [mkModAssign, s.isLt]
  have hk : ∀ k : Fin (auxItemList J H H').length,
      mkModAssign hH_mem hH'_mem hH_ne hBlen g.1 t ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ =
        ⟨(g.1 (eItem k)).1 + 2, by omega⟩ := fun k ↦ by
    simp only [mkModAssign, show ¬(k.1 + 4 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta, eItem]
  rw [hs, Finset.sum_congr rfl fun k _ ↦ by rw [hk k]]
  rcases i with ⟨_ | _ | b', hi⟩
  · rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [ite_eq_right (by simp [Fin.ext_iff])]), add_zero]
    exact ht0
  · rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [ite_eq_right (by simp [Fin.ext_iff])]), add_zero]
    exact ht1
  · let b : Fin J.card := ⟨b', by simp [modBinList_def] at hi; omega⟩
    have htail : (∑ k : Fin (auxItemList J H H').length,
        if (⟨(g.1 (eItem k)).1 + 2, by omega⟩ :
            Fin (b₀ :: b₁ :: (modBinList J).map Int.ofNat).length) = ⟨b' + 1 + 1, hi⟩ then
          ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0) =
        ∑ k : Fin (auxItemList J H H').length,
          if g.1 (eItem k) = b then
            ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_congr (propext (show (⟨(g.1 (eItem k)).1 + 2, by omega⟩ :
            Fin (b₀ :: b₁ :: (modBinList J).map Int.ofNat).length) = ⟨b' + 1 + 1, hi⟩ ↔
            g.1 (eItem k) = b by simp [Fin.ext_iff, b])) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rw [htail, modItemList_tail_sum_eq_offset hH_mem hH'_mem hH_ne g.1 b]
    have h16 := sixteen_le_auxRadix u J.card
    have hgb := (auxSum_iff_isAuxAssignWithOffset hcov hH_mem hH'_mem hH_ne
      (fun _ ↦ by dsimp only [Pi.zero_apply]; omega)
      (fun _ ↦ by dsimp only [Pi.zero_apply]; omega) g.1).mpr g.2 b
    rw [Pi.zero_apply, zero_add] at hgb
    have hBi : (b₀ :: b₁ :: (modBinList J).map Int.ofNat)[(⟨b' + 1 + 1, hi⟩ : Fin _)] =
        (binWeight u (auxRadix u J.card) : ℤ) := by simp [modBinList_def, auxBinList_def]
    have hta := ht_aux b; dsimp only [auxShiftSum, eItem] at hta
    rw [hBi, ← hgb]; dsimp only
    rw [show b' + 1 + 1 = b.1 + 2 from rfl]; linarith

private lemma mod_tail_to_aux (hcov : CoversFourD J) (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u) (hH'_last : H'.2.2.2.1 + 1 = u)
    (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H')
    {b₀ b₁ : ℤ} {B : List ℤ} (hB : B = b₀ :: b₁ :: (modBinList J).map Int.ofNat)
    (hBlen : B.length = J.card + 2) (f : Fin (modItemList J H H').length → Fin B.length)
    (hf : ∀ i : Fin B.length,
      (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), ((modItemList J H H')[j] : ℤ)) = B[i])
    (hge2 : ∀ k : Fin (auxItemList J H H').length,
      2 ≤ (f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩).1) :
    let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
    let g := modTailMap hH_mem hH'_mem hH_ne hBlen f
    IsAuxAssignWithOffset J 0 g ∧
    (∀ b : Fin J.card,
      smallBinSum (fun s ↦ (f ⟨s.1, by rw [modItemList_length]; omega⟩).1) (b.1 + 2) +
        auxShiftSum hH_mem hH'_mem hH_ne g b = 0) ∧
    (g (eItem (auxSpecialVertIdx J H H')) = g (eItem (auxFirstEdgeIdx J H H')) ∨
      g (eItem (auxSpecialVertIdx J H H')) = g (eItem (auxSecondEdgeIdx J H H'))) ∧
    g (eItem (auxFirstEdgeIdx J H H')) ≠ g (eItem (auxSecondEdgeIdx J H H')) := by
  intro eItem g; let hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, hH_mem⟩
  have h16 := sixteen_le_auxRadix u J.card
  let off : Fin J.card → ℤ := fun b ↦
    smallBinSum (fun s ↦ (f ⟨s.1, by rw [modItemList_length]; omega⟩).1) (b.1 + 2) +
      auxShiftSum hH_mem hH'_mem hH_ne g b
  have hoff_bnd : ∀ b, -(auxRadix u J.card : ℤ) < off b ∧ off b < (auxRadix u J.card : ℤ) :=
    fun _ ↦ by dsimp only [off, smallBinSum, auxShiftSum]; split_ifs <;> omega
  have hoff_eq : IsAuxAssignWithOffset J off g := by
    refine (auxSum_iff_isAuxAssignWithOffset hcov hH_mem hH'_mem hH_ne
      (fun b ↦ (hoff_bnd b).1) (fun b ↦ (hoff_bnd b).2) g).mp fun b ↦ ?_
    have hfb := hf ⟨b.1 + 2, by omega⟩
    rw [sum_modItemList_split f ⟨b.1 + 2, by omega⟩, sum_modItemList_four,
      show B[(⟨b.1 + 2, by omega⟩ : Fin B.length)] = (binWeight u (auxRadix u J.card) : ℤ) by
        subst hB; simp [modBinList_def, auxBinList_def]] at hfb
    have hiffk : ∀ k : Fin (auxItemList J H H').length,
        (f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ = ⟨b.1 + 2, by omega⟩) ↔
          g (eItem k) = b := fun k ↦
      ⟨fun h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; simp only [g, modTailMap, eItem, Equiv.symm_apply_apply]
          dsimp only at hv; omega),
       fun h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; simp only [g, modTailMap, eItem, Equiv.symm_apply_apply]
            at hv; have hk2 := hge2 k; dsimp only; omega)⟩
    have htail : (∑ k : Fin (auxItemList J H H').length,
        if f ⟨k.1 + 4, by rw [modItemList_length]; omega⟩ = ⟨b.1 + 2, by omega⟩ then
          ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0) =
        ∑ k : Fin (auxItemList J H H').length,
          if g (eItem k) = b then
            ((modItemList J H H')[k.1 + 4]'(by rw [modItemList_length]; omega) : ℤ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_congr (propext (hiffk k)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rw [htail, modItemList_tail_sum_eq_offset hH_mem hH'_mem hH_ne g b] at hfb
    dsimp only [off, auxShiftSum, eItem]; linarith
  obtain ⟨hoff0, hbin⟩ :=
    (isAuxAssignWithOffset_iff hcov hJ_pos (fun b ↦ (hoff_bnd b).1) (fun b ↦ (hoff_bnd b).2) g).mp
      hoff_eq
  have hg0 : IsAuxAssignWithOffset J 0 g :=
    (isAuxAssignWithOffset_iff hcov hJ_pos (fun _ ↦ by dsimp only [Pi.zero_apply]; omega)
      (fun _ ↦ by dsimp only [Pi.zero_apply]; omega) g).mpr ⟨fun _ ↦ rfl, hbin⟩
  let P := (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne).symm ⟨g, hg0⟩
  have hxor := auxPlacement_special_mem_first_or_second_of_unique_last hcov hH_mem hH'_mem hH_ne
    hH_last hH'_last honly P
  dsimp only at hxor
  have hPb : ∀ k₁ k₂ : Fin (auxItemList J H H').length,
      P.findBin k₁ = P.findBin k₂ ↔ g (eItem k₁) = g (eItem k₂) := fun _ _ ↦ by
    rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne]; simp [P, eItem]
  rw [hPb, hPb] at hxor
  refine ⟨hg0, hoff0, hxor.1, fun h ↦ ?_⟩
  rcases hxor.1 with hv | hv
  exacts [hxor.2 ⟨hv, hv.trans h⟩, hxor.2 ⟨hv.trans h.symm, hv⟩]

private lemma card_mod_equiv_auxPlacement (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') {b₀ b₁ : ℤ} {B : List ℤ}
    (hB : B = b₀ :: b₁ :: (modBinList J).map Int.ofNat) (hBlen : B.length = J.card + 2)
    (p : OrderedSetPartition (auxItemList J H H') ((auxBinList J).map Int.ofNat) → Prop)
    [DecidablePred p] (tOf : (ValidAuxItem J → Fin J.card) → Fin 4 → Fin B.length)
    (hfwd : ∀ f : {f : Fin (modItemList J H H').length → Fin B.length //
        ∀ i : Fin B.length,
          (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), ((modItemList J H H')[j] : ℤ)) = B[i]},
      let g := modTailMap hH_mem hH'_mem hH_ne hBlen f.1
      ∃ hg : IsAuxAssignWithOffset J 0 g,
        p ((auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne).symm ⟨g, hg⟩) ∧
        (∀ s : Fin 4, f.1 ⟨s.1, by rw [modItemList_length]; omega⟩ = tOf g s) ∧
        (∀ k : Fin (auxItemList J H H').length,
          2 ≤ (f.1 ⟨k.1 + 4, by rw [modItemList_length]; omega⟩).1))
    (hbwd : ∀ P : {P // p P},
      let g := auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1
      let t := tOf g.1
      smallBinSum (fun s ↦ (t s).1) 0 = b₀ ∧ smallBinSum (fun s ↦ (t s).1) 1 = b₁ ∧
      ∀ b : Fin J.card,
        smallBinSum (fun s ↦ (t s).1) (b.1 + 2) + auxShiftSum hH_mem hH'_mem hH_ne g.1 b = 0) :
    orderedSetPartitionCount (modItemList J H H') B = Fintype.card {P // p P} := by
  classical
  rw [orderedSetPartitionCount_eq_card_assignments]; let eItem := auxItemEquiv hH_mem hH'_mem hH_ne
  refine Fintype.card_congr
    { toFun := fun f ↦
        ⟨(auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne).symm
          ⟨modTailMap hH_mem hH'_mem hH_ne hBlen f.1, (hfwd f).choose⟩, (hfwd f).choose_spec.1⟩
      invFun := fun P ↦
        let g := auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1
        ⟨mkModAssign hH_mem hH'_mem hH_ne hBlen g.1 (tOf g.1),
          mkModAssign_sum_eq hcov hH_mem hH'_mem hH_ne hB hBlen g (tOf g.1)
            (hbwd P).1 (hbwd P).2.1 (hbwd P).2.2⟩
      left_inv := fun f ↦ by
        obtain ⟨_, hs, hge2⟩ := (hfwd f).choose_spec
        ext j; dsimp only; simp only [Equiv.apply_symm_apply]
        by_cases hj : j.1 < 4
        · simp only [mkModAssign, hj, ↓reduceDIte]; exact (congrArg Fin.val (hs ⟨j.1, hj⟩)).symm
        · simp only [mkModAssign, hj, ↓reduceDIte]
          have hlen : (modItemList J H H').length = (auxItemList J H H').length + 4 :=
            modItemList_length
          have hidx : (⟨j.1 - 4 + 4, by have := j.isLt; omega⟩ :
              Fin (modItemList J H H').length) = j := Fin.ext (by dsimp; omega)
          have hk2 : 2 ≤ (f.1 j).1 := hidx ▸ hge2 ⟨j.1 - 4, by have := j.isLt; omega⟩
          simp only [modTailMap, Equiv.symm_apply_apply]; rw [hidx]; omega
      right_inv := fun P ↦ by
        apply Subtype.ext; apply (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne).injective
        simp only [Equiv.apply_symm_apply]; apply Subtype.ext; funext v; ext
        simp [modTailMap, mkModAssign, show ¬((eItem.symm v).1 + 4 < 4) by omega, eItem] }

private lemma mod_shift_solve {b_v b_H b_H' : Fin J.card} (hHH'_ne : b_H ≠ b_H')
    {sA sB : Fin 4} {wA wB : ℤ} (_hwA : wA = 1 ∨ wA = 2) (_hwB : wB = 4 ∨ wB = 5) {t : Fin 4 → ℕ}
    (hoff_H' : (if t sA = b_H'.1 + 2 then wA else 0) + (if t sB = b_H'.1 + 2 then wB else 0) +
      ((if b_v = b_H' then (1 : ℤ) else 0) + (if b_H = b_H' then -2 else 0) +
       (if b_H' = b_H' then -5 else 0)) = 0)
    (hoff_H : (if t sA = b_H.1 + 2 then wA else 0) + (if t sB = b_H.1 + 2 then wB else 0) +
      ((if b_v = b_H then (1 : ℤ) else 0) + (if b_H = b_H then -2 else 0) +
       (if b_H' = b_H then -5 else 0)) = 0) (hxor : b_v = b_H ∨ b_v = b_H') :
    (wA = 1 → b_v = b_H ∧ t sA = b_H.1 + 2 ∧ t sB = b_H'.1 + 2) ∧
    (wA = 2 → b_v = b_H' ∧ t sA = b_H.1 + 2 ∧ t sB = b_H'.1 + 2) := by
  have hval_ne : b_H.1 + 2 ≠ b_H'.1 + 2 := fun h ↦ hHH'_ne (Fin.ext (by omega))
  rw [ite_eq_right hHH'_ne, ite_eq_left rfl] at hoff_H'
  rw [ite_eq_left rfl, ite_eq_right hHH'_ne.symm] at hoff_H
  refine ⟨fun hwA1 ↦ ?_, fun hwA2 ↦ ?_⟩ <;>
    (rcases hxor with rfl | rfl <;> split_ifs at hoff_H hoff_H' <;>
      first | exact ⟨rfl, by assumption, by assumption⟩ | omega)

private lemma mod_bwd_ring {b_v b_H b_H' b : Fin J.card} {t0 t1 t2 t3 : ℕ}
    (hbv : (t0 = 0 ∧ t1 = b_H.1 + 2 ∧ t2 = b_H'.1 + 2 ∧ t3 = 1 ∧ b_v = b_H') ∨
           (t0 = b_H.1 + 2 ∧ t1 = 0 ∧ t2 = 1 ∧ t3 = b_H'.1 + 2 ∧ b_v = b_H)) :
    (if t0 = b.1 + 2 then (1 : ℤ) else 0) + (if t1 = b.1 + 2 then 2 else 0) +
    (if t2 = b.1 + 2 then 4 else 0) + (if t3 = b.1 + 2 then 5 else 0) +
    ((if b_v = b then 1 else 0) + (if b_H = b then -2 else 0) +
     (if b_H' = b then -5 else 0)) = 0 := by
  have heq : ∀ x : Fin J.card, x.1 + 2 = b.1 + 2 ↔ x = b := fun _ ↦ by simp [Fin.ext_iff]
  have hne0 : (0 : ℕ) ≠ b.1 + 2 := by omega
  have hne1 : (1 : ℕ) ≠ b.1 + 2 := by omega
  rcases hbv with ⟨rfl, rfl, rfl, rfl, hbv⟩ | ⟨rfl, rfl, rfl, rfl, hbv⟩ <;>
    simp only [hbv, heq, hne0, hne1, ↓reduceIte] <;> split_ifs <;> ring

/-- General form of `\label{lem:deltaPcd}` (first equality, repaired `modItemList`). -/
theorem orderedSetPartitionCount_mod_dBar_of_unique_last (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u)
    (hH'_last : H'.2.2.2.1 + 1 = u) (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H') :
    orderedSetPartitionCount (modItemList J H H') (modBinBar J) =
      deltaFactor J * countFourDMatching (J.erase H') := by
  let eItem := auxItemEquiv hH_mem hH'_mem hH_ne; let dBar := modBinBar J
  have hd_len : dBar.length = J.card + 2 := by simp [dBar, modBinBar_def, modBinList_def]
  let bin0 : Fin dBar.length := ⟨0, by omega⟩; let bin1 : Fin dBar.length := ⟨1, by omega⟩
  let tOf : (ValidAuxItem J → Fin J.card) → Fin 4 → Fin dBar.length := fun g ↦
    ![⟨(g (eItem (auxFirstEdgeIdx J H H'))).1 + 2, by omega⟩, bin0, bin1,
      ⟨(g (eItem (auxSecondEdgeIdx J H H'))).1 + 2, by omega⟩]
  rw [← card_auxPlacementZero_of_unique_last hcov hH_mem hH'_mem hH_ne hH_last hH'_last honly]
  refine card_mod_equiv_auxPlacement hcov hH_mem hH'_mem hH_ne (modBinBar_def J) hd_len _ tOf
    (fun f ↦ ?_) (fun P ↦ ?_)
  · obtain ⟨hsum0, hsum1, hge2⟩ := mod_small_bins_split hd_len
      (by simp [dBar, modBinBar_def, bin0] : dBar[bin0] = 2)
      (by simp [dBar, modBinBar_def, bin1] : dBar[bin1] = 4) (by omega) (by omega) f.1 f.2
    rw [smallBinSum_unfold] at hsum0 hsum1
    have hf1 : f.1 ⟨(1 : Fin 4).1, by rw [modItemList_length]; omega⟩ = bin0 := by
      by_contra hne
      rw [ite_eq_right (fun h ↦ hne (Fin.ext h))] at hsum0; split_ifs at hsum0 <;> omega
    have hf2 : f.1 ⟨(2 : Fin 4).1, by rw [modItemList_length]; omega⟩ = bin1 := by
      by_contra hne
      have h10 : (f.1 ⟨(1 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ 1 := by
        rw [hf1]; dsimp [bin0]; omega
      rw [ite_eq_right h10, ite_eq_right (fun h ↦ hne (Fin.ext h))] at hsum1
      split_ifs at hsum1 <;> omega
    obtain ⟨hg0, hoff0, hxor, hHH'_ne⟩ := mod_tail_to_aux hcov hH_mem hH'_mem hH_ne hH_last
      hH'_last honly (modBinBar_def J) hd_len f.1 f.2 hge2
    have hsimp : ∀ b : Fin J.card,
        (if (f.1 ⟨(0 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 = b.1 + 2 then (1 : ℤ)
          else 0) +
        (if (f.1 ⟨(3 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 = b.1 + 2 then 5 else 0) +
        auxShiftSum hH_mem hH'_mem hH_ne (modTailMap hH_mem hH'_mem hH_ne hd_len f.1) b = 0 :=
      fun b ↦ by
      have hb := hoff0 b; rw [smallBinSum_unfold] at hb
      rw [ite_eq_right (show (f.1 ⟨(1 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ b.1 + 2 by
          rw [hf1]; dsimp [bin0]; omega),
        ite_eq_right (show (f.1 ⟨(2 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ b.1 + 2 by
          rw [hf2]; dsimp [bin1]; omega)] at hb; linarith
    dsimp only [auxShiftSum] at hsimp
    obtain ⟨hbv, hf0, hf3⟩ := (mod_shift_solve (sA := (0 : Fin 4)) (sB := (3 : Fin 4))
      (wA := 1) (wB := 5) (t := fun s ↦ (f.1 ⟨s.1, by rw [modItemList_length]; omega⟩).1) hHH'_ne
      (Or.inl rfl) (Or.inr rfl) (hsimp _) (hsimp _) hxor).1 rfl
    refine ⟨hg0, ?_, fun s ↦ ?_, hge2⟩
    · rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne, Equiv.apply_symm_apply]
      exact hbv
    · rcases s with ⟨_ | _ | _ | _ | _, _⟩; exacts [Fin.ext hf0, hf1, hf2, Fin.ext hf3, by omega]
  · have hbv : (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
        (eItem (auxSpecialVertIdx J H H')) =
        (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
          (eItem (auxFirstEdgeIdx J H H')) := by
      have hp := P.2; rwa [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne] at hp
    refine ⟨by simp [smallBinSum, tOf, bin0, bin1], by simp [smallBinSum, tOf, bin0, bin1],
      fun b ↦ ?_⟩
    simpa [smallBinSum, auxShiftSum, tOf, bin0, bin1, eItem] using mod_bwd_ring
      (b_H' := (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
        (eItem (auxSecondEdgeIdx J H H'))) (b := b) (Or.inr ⟨rfl, rfl, rfl, rfl, hbv⟩)

/-- General form of `\label{lem:deltaPcd}` (second equality, repaired `modItemList`). -/
theorem orderedSetPartitionCount_mod_dBarPrime_of_unique_last (hcov : CoversFourD J)
    (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u)
    (hH'_last : H'.2.2.2.1 + 1 = u) (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H') :
    orderedSetPartitionCount (modItemList J H H') (modBinBarPrime J) =
      deltaFactor J * countFourDMatching (J.erase H) := by
  let eItem := auxItemEquiv hH_mem hH'_mem hH_ne; let dBar' := modBinBarPrime J
  have hd_len : dBar'.length = J.card + 2 := by simp [dBar', modBinBarPrime_def, modBinList_def]
  let bin0 : Fin dBar'.length := ⟨0, by omega⟩; let bin1 : Fin dBar'.length := ⟨1, by omega⟩
  let tOf : (ValidAuxItem J → Fin J.card) → Fin 4 → Fin dBar'.length := fun g ↦
    ![bin0, ⟨(g (eItem (auxFirstEdgeIdx J H H'))).1 + 2, by omega⟩,
      ⟨(g (eItem (auxSecondEdgeIdx J H H'))).1 + 2, by omega⟩, bin1]
  rw [← card_auxPlacementOne_of_unique_last hcov hH_mem hH'_mem hH_ne hH_last hH'_last honly]
  refine card_mod_equiv_auxPlacement hcov hH_mem hH'_mem hH_ne (modBinBarPrime_def J) hd_len _ tOf
    (fun f ↦ ?_) (fun P ↦ ?_)
  · obtain ⟨hsum0, hsum1, hge2⟩ := mod_small_bins_split hd_len
      (by simp [dBar', modBinBarPrime_def, bin0] : dBar'[bin0] = 1)
      (by simp [dBar', modBinBarPrime_def, bin1] : dBar'[bin1] = 5) (by omega) le_rfl f.1 f.2
    rw [smallBinSum_unfold] at hsum0 hsum1
    have hf0 : f.1 ⟨(0 : Fin 4).1, by rw [modItemList_length]; omega⟩ = bin0 := by
      by_contra hne
      rw [ite_eq_right (fun h ↦ hne (Fin.ext h))] at hsum0; split_ifs at hsum0 <;> omega
    have hf3 : f.1 ⟨(3 : Fin 4).1, by rw [modItemList_length]; omega⟩ = bin1 := by
      by_contra hne
      have h01 : (f.1 ⟨(0 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ 1 := by
        rw [hf0]; dsimp [bin0]; omega
      rw [ite_eq_right h01, ite_eq_right (fun h ↦ hne (Fin.ext h))] at hsum1
      split_ifs at hsum1 <;> omega
    obtain ⟨hg0, hoff0, hxor, hHH'_ne⟩ := mod_tail_to_aux hcov hH_mem hH'_mem hH_ne hH_last
      hH'_last honly (modBinBarPrime_def J) hd_len f.1 f.2 hge2
    have hsimp : ∀ b : Fin J.card,
        (if (f.1 ⟨(1 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 = b.1 + 2 then (2 : ℤ)
          else 0) +
        (if (f.1 ⟨(2 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 = b.1 + 2 then 4 else 0) +
        auxShiftSum hH_mem hH'_mem hH_ne (modTailMap hH_mem hH'_mem hH_ne hd_len f.1) b = 0 :=
      fun b ↦ by
      have hb := hoff0 b; rw [smallBinSum_unfold] at hb
      rw [ite_eq_right (show (f.1 ⟨(0 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ b.1 + 2 by
          rw [hf0]; dsimp [bin0]; omega),
        ite_eq_right (show (f.1 ⟨(3 : Fin 4).1, by rw [modItemList_length]; omega⟩).1 ≠ b.1 + 2 by
          rw [hf3]; dsimp [bin1]; omega)] at hb; linarith
    dsimp only [auxShiftSum] at hsimp
    obtain ⟨hbv, hf1, hf2⟩ := (mod_shift_solve (sA := (1 : Fin 4)) (sB := (2 : Fin 4))
      (wA := 2) (wB := 4) (t := fun s ↦ (f.1 ⟨s.1, by rw [modItemList_length]; omega⟩).1) hHH'_ne
      (Or.inr rfl) (Or.inl rfl) (hsimp _) (hsimp _) hxor).2 rfl
    refine ⟨hg0, ?_, fun s ↦ ?_, hge2⟩
    · rw [ne_eq, auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne,
        Equiv.apply_symm_apply]
      exact fun h ↦ hHH'_ne (h.symm.trans hbv)
    · rcases s with ⟨_ | _ | _ | _ | _, _⟩; exacts [hf0, Fin.ext hf1, Fin.ext hf2, hf3, by omega]
  · have hxor := auxPlacement_special_mem_first_or_second_of_unique_last hcov hH_mem hH'_mem hH_ne
      hH_last hH'_last honly P.1
    dsimp only at hxor
    have hne : (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
        (eItem (auxSpecialVertIdx J H H')) ≠
        (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
          (eItem (auxFirstEdgeIdx J H H')) := by
      have hp := P.2
      rwa [ne_eq, auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne] at hp
    rw [auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne,
      auxPartitionEquivAssign_findBin_eq_iff hcov hH_mem hH'_mem hH_ne] at hxor
    refine ⟨by simp [smallBinSum, tOf, bin0, bin1], by simp [smallBinSum, tOf, bin0, bin1],
      fun b ↦ ?_⟩
    simpa [smallBinSum, auxShiftSum, tOf, bin0, bin1, eItem] using mod_bwd_ring
      (b_H := (auxPartitionEquivAssign hcov hH_mem hH'_mem hH_ne P.1).1
        (eItem (auxFirstEdgeIdx J H H'))) (b := b)
      (Or.inl ⟨rfl, rfl, rfl, rfl, hxor.1.resolve_left hne⟩)

end ModAux

/-- **Lemma `lem:deltaPcd` (first equality, repaired)**: for `J := joinHypergraph E E'`,
`P(c, d̄) = δ · #4DM(J \ {H'})`. -/
theorem orderedSetPartitionCount_mod_dBar {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    orderedSetPartitionCount
        (modItemList (joinHypergraph E E') (joinFirstEdge k k') (joinSecondEdge k k'))
        (modBinBar (joinHypergraph E E')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge k k')) :=
  orderedSetPartitionCount_mod_dBar_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinFirstEdge_mem_joinHypergraph E E') (joinSecondEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk) (join_last_helpers E E').1
    (join_last_helpers E E').2.1 (join_last_helpers E E').2.2
/-- **Lemma `lem:deltaPcd` (second equality, repaired)**: for `J := joinHypergraph E E'`,
`P(c, d̄') = δ · #4DM(J \ {H})`. -/
theorem orderedSetPartitionCount_mod_dBarPrime {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    orderedSetPartitionCount
        (modItemList (joinHypergraph E E') (joinFirstEdge k k') (joinSecondEdge k k'))
        (modBinBarPrime (joinHypergraph E E')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge k k')) :=
  orderedSetPartitionCount_mod_dBarPrime_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinFirstEdge_mem_joinHypergraph E E') (joinSecondEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk) (join_last_helpers E E').1
    (join_last_helpers E E').2.1 (join_last_helpers E E').2.2
/-- Exact count for the paper's verbatim `modItemListPaper` with `modBinBar`: the two counts are
swapped, yielding `δ · #4DM(J \ {H})` instead of `δ · #4DM(J \ {H'})`. -/
theorem orderedSetPartitionCount_modPaper_dBar {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    orderedSetPartitionCount
        (modItemListPaper (joinHypergraph E E') (joinFirstEdge k k') (joinSecondEdge k k'))
        (modBinBar (joinHypergraph E E')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinFirstEdge k k')) := by
  rw [orderedSetPartitionCount_perm_left (modItemListPaper_perm_swap _ _ _)]
  exact orderedSetPartitionCount_mod_dBar_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinSecondEdge_mem_joinHypergraph E E') (joinFirstEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk).symm (join_last_helpers E E').2.1
    (join_last_helpers E E').1 (fun e heJ he4 ↦ ((join_last_helpers E E').2.2 e heJ he4).symm)
/-- Exact count for the paper's verbatim `modItemListPaper` with `modBinBarPrime`: yields
`δ · #4DM(J \ {H'})` instead of `δ · #4DM(J \ {H})`. -/
theorem orderedSetPartitionCount_modPaper_dBarPrime {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    {E : Finset (Fin k × Fin k × Fin k)} (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    orderedSetPartitionCount
        (modItemListPaper (joinHypergraph E E') (joinFirstEdge k k') (joinSecondEdge k k'))
        (modBinBarPrime (joinHypergraph E E')) =
      deltaFactor (joinHypergraph E E') *
        countFourDMatching ((joinHypergraph E E').erase (joinSecondEdge k k')) := by
  rw [orderedSetPartitionCount_perm_left (modItemListPaper_perm_swap _ _ _)]
  exact orderedSetPartitionCount_mod_dBarPrime_of_unique_last (coversFourD_joinHypergraph E' hE)
    (joinSecondEdge_mem_joinHypergraph E E') (joinFirstEdge_mem_joinHypergraph E E')
    (joinFirstEdge_ne_joinSecondEdge hk).symm (join_last_helpers E E').2.1
    (join_last_helpers E E').1 (fun e heJ he4 ↦ ((join_last_helpers E E').2.2 e heJ he4).symm)
/-- Concrete counterexample to the unswapped statement of `\label{lem:deltaPcd}` with the paper's
verbatim shift formula `modItemListPaper`: on `E = {(0, 0, 0)}` (`#3DM(E) = 1`) and
`E' = {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}` (`#3DM(E') = 2`), `P(c_paper, d̄)` equals
`δ · 2` rather than `δ · 1 = δ · #4DM(J \ {H'})`. -/
theorem lem_deltaPcd_unswapped_counterexample :
    let E : Finset (Fin 1 × Fin 1 × Fin 1) := {(0, 0, 0)}
    let E' : Finset (Fin 2 × Fin 2 × Fin 2) := {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}
    let J := joinHypergraph E E'
    orderedSetPartitionCount (modItemListPaper J (joinFirstEdge 1 2) (joinSecondEdge 1 2))
        (modBinBar J) = deltaFactor J * 2 ∧
      orderedSetPartitionCount (modItemListPaper J (joinFirstEdge 1 2) (joinSecondEdge 1 2))
        (modBinBar J) ≠ deltaFactor J * countFourDMatching (J.erase (joinSecondEdge 1 2)) := by
  intro E E' J; have ⟨_, h1, h2⟩ := concrete_join_check; have hpos := deltaFactor_pos J
  have hval :=
    orderedSetPartitionCount_modPaper_dBar (Or.inl le_rfl) E' (by decide : CoversThreeD E)
  change orderedSetPartitionCount (modItemListPaper J (joinFirstEdge 1 2) (joinSecondEdge 1 2))
      (modBinBar J) = deltaFactor J * countFourDMatching (J.erase (joinFirstEdge 1 2)) at hval
  rw [h2] at hval; refine ⟨hval, ?_⟩; rw [hval, h1]; omega
end ModifiedSetPartition
/-! ### Section 3: Counterexample to `m = max(c, d) + 4` in `p:char-part3` -/
section MaxPlusFourCounterexample
/-- Concrete counterexample showing that setting `m = max(c, d) + 4` in the proof of
`\label{p:char-part3}` (`main.tex:593`) fails for `c = [1, 1, 1, 1, 1, 1]` and `d = []`:
here `m = 5`, `m - 3 = 2`, and `P(2 :: c, [2, 6]) = 16 ≠ 15 = P(c, [2, 4])` because the item of
size `2` can also occupy the bin of size `2`. -/
theorem charDiffLists_maxPlus4_counterexample :
    let c : List ℕ := [1, 1, 1, 1, 1, 1]
    orderedSetPartitionCount (2 :: c) [2, 6] = 16 ∧
      orderedSetPartitionCount c [2, 4] = 15 ∧
      orderedSetPartitionCount (2 :: c) [2, 6] ≠ orderedSetPartitionCount c [2, 4] := by
  intro c
  have h24 : orderedSetPartitionCount c [2, 4] = 15 := by
    rw [orderedSetPartitionCount_eq_card_filter]; decide
  have h06 : orderedSetPartitionCount c [0, 6] = 1 := by
    rw [orderedSetPartitionCount_eq_card_filter]; decide
  have h26 : orderedSetPartitionCount (2 :: c) [2, 6] = 16 := by
    rw [orderedSetPartitionCount_cons_left]
    change ∑ i : Fin 2, orderedSetPartitionCount c ([2, 6].set i.1 ([2, 6][i] - 2)) = 16
    rw [Fin.sum_univ_two]
    change orderedSetPartitionCount c [0, 6] + orderedSetPartitionCount c [2, 4] = 16
    rw [h06, h24]
  exact ⟨h26, h24, by omega⟩
end MaxPlusFourCounterexample
/-! ### Section 4: Composed Character-Difference Construction -/
section ComposedCharacter
/-- Explicit construction mapping two 3D-matching instances `(E, E')` to a pair of positive integer
lists `(lamList, alphaList)` whose Specht character value equals
`deltaFactor (joinHypergraph E E') * (#3DM(E) - #3DM(E'))`. -/
def joinCharLists {k k' : ℕ} (E : Finset (Fin k × Fin k × Fin k))
    (E' : Finset (Fin k' × Fin k' × Fin k')) : List ℕ × List ℕ :=
  let J := joinHypergraph E E'
  charDiffLists (modItemList J (joinFirstEdge k k') (joinSecondEdge k k')) (modBinList J)
/-- Unfolding lemma for `joinCharLists`. -/
theorem joinCharLists_def {k k' : ℕ} (E : Finset (Fin k × Fin k × Fin k))
    (E' : Finset (Fin k' × Fin k' × Fin k')) :
    joinCharLists E E' =
      let J := joinHypergraph E E'
      charDiffLists (modItemList J (joinFirstEdge k k') (joinSecondEdge k k')) (modBinList J) := by
  dsimp [joinCharLists]
private lemma joinCharLists_spec {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    let res := joinCharLists E E'
    ∃ (hlamPos : ∀ x ∈ res.1, 0 < x) (halphaPos : ∀ x ∈ res.2, 0 < x)
      (hsumEq : res.2.sum = res.1.sum),
      TauCeti.spechtCharValue (partitionOfPosList res.1 hlamPos)
          (hsumEq ▸ partitionOfPosList res.2 halphaPos) =
        (deltaFactor (joinHypergraph E E') : ℤ) *
          ((countThreeDMatching E : ℤ) - (countThreeDMatching E' : ℤ)) := by
  dsimp only [joinCharLists]
  let J := joinHypergraph E E'; let H := joinFirstEdge k k'; let H' := joinSecondEdge k k'
  obtain ⟨hlamPos, halphaPos, hsumEq, _, _, _, _, hchar⟩ :=
    spechtCharValue_charDiffLists (modItemList J H H') (modBinList J) (modItemList_pos J H H')
      (modItemList_sum (coversFourD_joinHypergraph E' hE) (joinFirstEdge_mem_joinHypergraph E E')
        (joinSecondEdge_mem_joinHypergraph E E') (joinFirstEdge_ne_joinSecondEdge hk))
  refine ⟨hlamPos, halphaPos, hsumEq, ?_⟩
  rw [hchar, ← modBinBar_def, ← modBinBarPrime_def,
    orderedSetPartitionCount_mod_dBar hk E' hE, orderedSetPartitionCount_mod_dBarPrime hk E' hE,
    countFourDMatching_join_erase_second hk, countFourDMatching_join_erase_first hk]
  push_cast; ring
/-- Every entry of `(joinCharLists E E').1` is positive. -/
theorem joinCharLists_fst_pos {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) : ∀ x ∈ (joinCharLists E E').1, 0 < x :=
  (joinCharLists_spec hk E E' hE).choose
/-- Every entry of `(joinCharLists E E').2` is positive. -/
theorem joinCharLists_snd_pos {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) : ∀ x ∈ (joinCharLists E E').2, 0 < x :=
  (joinCharLists_spec hk E E' hE).choose_spec.choose
/-- The two lists produced by `joinCharLists E E'` have equal sums. -/
theorem joinCharLists_sum_eq {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) : (joinCharLists E E').2.sum = (joinCharLists E E').1.sum :=
  (joinCharLists_spec hk E E' hE).choose_spec.choose_spec.choose
/-- **Composed character-difference identity (Section 4.5)**: for covering `E ⊆ (Fin k)^3` and any
`E' ⊆ (Fin k')^3` with `1 ≤ k ∨ 1 ≤ k'`, the Specht character value at `joinCharLists E E'` equals
`deltaFactor (joinHypergraph E E') * (#3DM(E) - #3DM(E'))`. -/
theorem spechtCharValue_joinCharLists {k k' : ℕ} (hk : 1 ≤ k ∨ 1 ≤ k')
    (E : Finset (Fin k × Fin k × Fin k)) (E' : Finset (Fin k' × Fin k' × Fin k'))
    (hE : CoversThreeD E) :
    TauCeti.spechtCharValue
        (partitionOfPosList (joinCharLists E E').1 (joinCharLists_fst_pos hk E E' hE))
        ((joinCharLists_sum_eq hk E E' hE) ▸
          partitionOfPosList (joinCharLists E E').2 (joinCharLists_snd_pos hk E E' hE)) =
      (deltaFactor (joinHypergraph E E') : ℤ) *
        ((countThreeDMatching E : ℤ) - (countThreeDMatching E' : ℤ)) :=
  (joinCharLists_spec hk E E' hE).choose_spec.choose_spec.choose_spec
/-- Non-vacuity check: on the concrete `k = 1, k' = 2` pair from `concrete_join_check`,
`spechtCharValue_joinCharLists` evaluates to `-(deltaFactor J : ℤ) < 0`. -/
theorem concrete_joinCharLists_neg :
    let E : Finset (Fin 1 × Fin 1 × Fin 1) := {(0, 0, 0)}
    let E' : Finset (Fin 2 × Fin 2 × Fin 2) := {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}
    have hE : CoversThreeD E := by decide
    TauCeti.spechtCharValue
        (partitionOfPosList (joinCharLists E E').1 (joinCharLists_fst_pos (Or.inl le_rfl) E E' hE))
        ((joinCharLists_sum_eq (Or.inl le_rfl) E E' hE) ▸
          partitionOfPosList (joinCharLists E E').2
            (joinCharLists_snd_pos (Or.inl le_rfl) E E' hE)) < 0 := by
  intro E E' hE; rw [spechtCharValue_joinCharLists (Or.inl le_rfl) E E' hE]
  have h1 : countThreeDMatching E = 1 := by decide
  have h2 : countThreeDMatching E' = 2 := by decide
  have hpos := deltaFactor_pos (joinHypergraph E E'); rw [h1, h2]; omega
end ComposedCharacter
end Papers.arxiv_2207_05423

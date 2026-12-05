module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujan Pal, Jyotirmoy Poddar, "A Study Of
   Some Generalized Central Sets Theorem Along Phulara's Way", arXiv:2207.01247 (v3),
   https://arxiv.org/abs/2207.01247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01247.Defs
public import Papers.arxiv_2207_01247.NearZeroStoneCech
public import Papers.arxiv_2207_01247.NearZeroJSets

/-!
# Phulara's Generalized Central Sets Theorems Near Zero

Formalizes Theorems 3.2 and 3.3 from Section 3 of Jyotirmoy Poddar and Sujan Pal,
*"Some Generalized Central Sets Theorem Near Zero Along Phulara's Way"* (`arXiv:2207.01247v3`,
`main.tex`, lines 335–477), together with minimal-idempotent
specializations and joint non-vacuity witnesses on `ℝ₊` and `ℚ₊`.

## Main declarations & Source correspondence

- `Papers.arxiv_2207_01247.finsetSumS`: finite sums over nonempty `Finset ι` in `S`.
- `Papers.arxiv_2207_01247.generalized_central_sets_near_zero`,
  `Papers.arxiv_2207_01247.generalized_central_sets_near_zero_Ioo`,
  `Papers.arxiv_2207_01247.generalized_central_sets_near_zero_of_isMinimalIdempotentElem`
  (`main.tex`, lines 335–424, ).
- `Papers.arxiv_2207_01247.phulara_central_sets_near_zero_seq`,
  `Papers.arxiv_2207_01247.phulara_central_sets_near_zero_seq_central`,
  `Papers.arxiv_2207_01247.phulara_central_sets_near_zero_seq_of_isMinimalIdempotentElem`
  (`main.tex`, lines 427–477, ).
- `Papers.arxiv_2207_01247.exists_phulara_near_zero_witnesses`: joint non-vacuity witnesses
  on `DensePosAddSubsemigroup.posRealSubsemigroup` and `DensePosAddSubsemigroup.posRatSubsemigroup`.

## Formalization notes

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. Choosing `α F < min δ (1 / (F.card + 1))` in `generalized_central_sets_near_zero`
yields `IsNearZeroSeq S α` in `phulara_central_sets_near_zero_seq`.
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set Topology

/-! ### 1. Nonempty Finite Sums in `DensePosAddSubsemigroup` -/

/-- Sum of `g : ι → S` over a nonempty finite index set `K : Finset ι` inside a dense positive
additive subsemigroup `S`. -/
@[expose]
def finsetSumS {S : DensePosAddSubsemigroup} {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (g : ι → S) : S :=
  ⟨∑ i ∈ K, ((g i : S) : ℝ), by
    induction hK using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      rw [Finset.sum_cons]
      exact S.carrier.add_mem' (g a).2 ih⟩

@[simp, grind =]
theorem coe_finsetSumS {S : DensePosAddSubsemigroup} {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (g : ι → S) : ((finsetSumS K hK g : S) : ℝ) = ∑ i ∈ K, ((g i : S) : ℝ) := rfl

@[simp, grind =]
theorem finsetSumS_singleton {S : DensePosAddSubsemigroup} {ι : Type*} (a : ι) (g : ι → S) :
    finsetSumS {a} (Finset.singleton_nonempty a) g = g a :=
  Subtype.ext (Finset.sum_singleton _ _)

/-! ### 2. Generalized Central Sets Theorem Near Zero Along Phulara's Tree -/

section GeneralizedCentralSets

open scoped PaperLib.UltrafilterSemigroup

private abbrev TreeStepData (S : DensePosAddSubsemigroup) : Type :=
  S × {H : Finset ℕ // H.Nonempty}

private noncomputable def phularaChainSet {S : DensePosAddSubsemigroup}
    (F : Finset (ℕ → S)) (stepProper : ∀ G : Finset (ℕ → S), G ⊂ F → TreeStepData S)
    (r : ℕ) : Finset S := by
  classical
  exact (Finset.Icc 1 F.card).biUnion fun k ↦
    if hk : 0 < k then
      let proper := F.powerset.erase F
      let chains : Finset {G : Fin k → ↥proper //
          (G ⟨0, hk⟩).1.Nonempty ∧ (G ⟨0, hk⟩).1.card = r ∧
          ∀ i j : Fin k, i < j → (G i).1 ⊂ (G j).1} := Finset.univ
      chains.biUnion fun G ↦
        (Finset.univ : Finset (∀ i : Fin k, ↥(G.1 i).1)).image fun f ↦
          finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i : Fin k ↦
            have hGi : (G.1 i).1 ⊂ F := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase (G.1 i).2),
                (Finset.mem_erase.mp (G.1 i).2).1⟩
            (stepProper (G.1 i).1 hGi).1 +
              DensePosAddSubsemigroup.nonemptyFinsetSum
                (stepProper (G.1 i).1 hGi).2.1 (stepProper (G.1 i).1 hGi).2.2 (f i).1
    else ∅

private noncomputable def phularaStepSet {S : DensePosAddSubsemigroup}
    (p : ZeroPlus S) (C : ℕ → Set S) (F : Finset (ℕ → S))
    (stepProper : ∀ G : Finset (ℕ → S), G ⊂ F → TreeStepData S) : Set S :=
  let Cstar : ℕ → Set S := fun r ↦ Ultrafilter.betaAddStar (p : Ultrafilter S) (C r)
  let M := phularaChainSet F stepProper
  (⋂ r ∈ Finset.Icc 1 F.card, Cstar r) ∩
    (⋂ r ∈ Finset.Icc 1 F.card, ⋂ y ∈ M r, {z : S | y ∈ Cstar r → y + z ∈ Cstar r})

private lemma phularaStepSet_mem {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hp_idem : p + p = p) {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    (F : Finset (ℕ → S)) (stepProper : ∀ G : Finset (ℕ → S), G ⊂ F → TreeStepData S) :
    phularaStepSet p C F stepProper ∈ (p : Ultrafilter S) := by
  refine Filter.inter_mem ?_ ?_
  · exact (Filter.biInter_finset_mem _).mpr fun r _ ↦
      Ultrafilter.betaAddStar_mem_of_add_self (congrArg Subtype.val hp_idem) (hC r)
  · refine (Filter.biInter_finset_mem _).mpr fun r _ ↦
      (Filter.biInter_finset_mem _).mpr fun y _ ↦ ?_
    by_cases hy : y ∈ Ultrafilter.betaAddStar (p : Ultrafilter S) (C r)
    · exact Filter.mem_of_superset (leftAddPreimageSet_betaAddStar_mem_zeroPlus hp_idem hy)
        fun z hz _ ↦ Set.mem_leftAddPreimageSet_iff.mp hz
    · exact Filter.mem_of_superset Filter.univ_mem fun z _ hmem ↦ False.elim (hy hmem)

private def PhularaTreeSpec
    {S : DensePosAddSubsemigroup} (p : ZeroPlus S)
    (C : ℕ → Set S) (δ : ℝ) (tree : Finset (ℕ → S) → TreeStepData S)
    (F : Finset (ℕ → S)) : Prop :=
  F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
    ((tree F).1 : ℝ) < min δ (1 / ((F.card : ℝ) + 1)) ∧
    (∀ G : Finset (ℕ → S), G.Nonempty → G ⊂ F →
      ∀ s ∈ (tree G).2.1, ∀ t ∈ (tree F).2.1, s < t) ∧
    (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
      (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
      (∀ i j : Fin m, i < j → G i ⊂ G j) →
      G ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = F →
      ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
        finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
          (tree (G i)).1 +
            DensePosAddSubsemigroup.nonemptyFinsetSum
              (tree (G i)).2.1 (tree (G i)).2.2 (f i)) ∈
          Ultrafilter.betaAddStar (p : Ultrafilter S) (C (G ⟨0, hm⟩).card))

private noncomputable def buildPhularaTree
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    {δ : ℝ} (hδ : 0 < δ) : Finset (ℕ → S) → TreeStepData S := by
  classical
  exact WellFounded.fix (InvImage.wf Finset.card wellFounded_lt) fun F ih ↦
    if hF : F.Nonempty ∧ ∀ f ∈ F, IsNearZeroSeq S f then
      let stepProper : ∀ G : Finset (ℕ → S), G ⊂ F → TreeStepData S := fun G hGF ↦
        ih G (Finset.card_lt_card hGF)
      let d : ℕ := (F.powerset.erase F).attach.sup fun G ↦
        have hGF : G.1 ⊂ F := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase G.2), (Finset.mem_erase.mp G.2).1⟩
        (stepProper G.1 hGF).2.1.sup id
      let B : Set S := phularaStepSet p C F stepProper
      have hB_J : IsJSetNearZero S B :=
        (mem_jZeroSetUltrafilters_iff.mp hpJ) B (phularaStepSet_mem hp_idem hC F stepProper)
      have hex := (isJSetNearZero_iff_forall_min_gt S B).mp
        hB_J F hF.2 (min δ (1 / ((F.card : ℝ) + 1))) (lt_min hδ (by positivity)) d
      ⟨Classical.choose hex,
        ⟨Classical.choose (Classical.choose_spec hex).2,
          Classical.choose (Classical.choose_spec (Classical.choose_spec hex).2)⟩⟩
    else ⟨Classical.arbitrary S, ⟨{0}, Finset.singleton_nonempty 0⟩⟩

private theorem buildPhularaTree_spec
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ F : Finset (ℕ → S), PhularaTreeSpec p C δ (buildPhularaTree hpJ hp_idem hC hδ) F := by
  classical
  intro F
  refine WellFounded.induction (InvImage.wf Finset.card wellFounded_lt) F fun F ih hFne hF ↦ ?_
  have hdom : F.Nonempty ∧ ∀ f ∈ F, IsNearZeroSeq S f := ⟨hFne, hF⟩
  let proper := F.powerset.erase F
  let stepProper : ∀ G : Finset (ℕ → S), G ⊂ F → TreeStepData S := fun G _ ↦
    buildPhularaTree hpJ hp_idem hC hδ G
  let d : ℕ := proper.attach.sup fun G ↦ (buildPhularaTree hpJ hp_idem hC hδ G.1).2.1.sup id
  let Cstar : ℕ → Set S := fun r ↦ Ultrafilter.betaAddStar (p : Ultrafilter S) (C r)
  let M := phularaChainSet F stepProper
  let B : Set S := phularaStepSet p C F stepProper
  have hex := (isJSetNearZero_iff_forall_min_gt S B).mp
    ((mem_jZeroSetUltrafilters_iff.mp hpJ) B (phularaStepSet_mem hp_idem hC F stepProper))
    F hF (min δ (1 / ((F.card : ℝ) + 1))) (lt_min hδ (by positivity)) d
  let a : S := Classical.choose hex
  let L : Finset ℕ := Classical.choose (Classical.choose_spec hex).2
  have hL : L.Nonempty := Classical.choose (Classical.choose_spec (Classical.choose_spec hex).2)
  have hL_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex).2)
  have htree_eq : buildPhularaTree hpJ hp_idem hC hδ F = ⟨a, ⟨L, hL⟩⟩ := by
    dsimp only [buildPhularaTree]; rw [WellFounded.fix_eq, dite_eq_left hdom]; rfl
  refine ⟨htree_eq ▸ (Classical.choose_spec hex).1, fun G _ hGF s hs t htL ↦ ?_,
    fun m hm G hG_dom hG_mono hG_last f hfG ↦ ?_⟩
  · rw [htree_eq] at htL
    have hG_prop : G ∈ proper := Finset.mem_erase.mpr ⟨(Finset.ssubset_iff_subset_ne.mp hGF).2,
      Finset.mem_powerset.mpr (Finset.ssubset_iff_subset_ne.mp hGF).1⟩
    exact lt_of_le_of_lt (le_trans (Finset.le_sup (f := id) hs)
      (Finset.le_sup (f := fun G' : ↥proper ↦ (buildPhularaTree hpJ hp_idem hC hδ G'.1).2.1.sup id)
        (Finset.mem_attach proper ⟨G, hG_prop⟩))) (hL_spec.1 t htL)
  · have hlast_mem := hL_spec.2 (f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hG_last ▸ hfG _)
    rcases Nat.eq_or_lt_of_le hm with rfl | hm_gt
    · have hG0 : G ⟨0, hm⟩ = F := by simpa using hG_last
      have hr_mem : (G ⟨0, hm⟩).card ∈ Finset.Icc 1 F.card := by
        rw [hG0]; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hFne, le_rfl⟩
      have hsum1 : finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i : Fin 1 ↦ (buildPhularaTree hpJ hp_idem hC hδ (G i)).1 +
            DensePosAddSubsemigroup.nonemptyFinsetSum (buildPhularaTree hpJ hp_idem hC hδ (G i)).2.1
              (buildPhularaTree hpJ hp_idem hC hδ (G i)).2.2 (f i)) =
          a + DensePosAddSubsemigroup.nonemptyFinsetSum L hL (f ⟨0, hm⟩) := by
        apply Subtype.ext
        have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
        have hG0' : G 0 = F := hG0
        rw [coe_finsetSumS, huniv1, Finset.sum_singleton]; simp only [hG0', htree_eq]; rfl
      exact hsum1 ▸ Set.mem_iInter₂.mp hlast_mem.1 _ hr_mem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hk : 0 < k := by omega
      have hG_ss_F : ∀ i : Fin k, G i.castSucc ⊂ F := fun i ↦
        hG_last ▸ hG_mono i.castSucc ⟨k, Nat.lt_succ_self k⟩ (Fin.lt_def.mpr (by simp))
      let G' : Fin k → ↥proper := fun i ↦ ⟨G i.castSucc, Finset.mem_erase.mpr
        ⟨(Finset.ssubset_iff_subset_ne.mp (hG_ss_F i)).2,
          Finset.mem_powerset.mpr (Finset.ssubset_iff_subset_ne.mp (hG_ss_F i)).1⟩⟩
      let y : S := finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun i : Fin k ↦ (buildPhularaTree hpJ hp_idem hC hδ (G i.castSucc)).1 +
          DensePosAddSubsemigroup.nonemptyFinsetSum
            (buildPhularaTree hpJ hp_idem hC hδ (G i.castSucc)).2.1
            (buildPhularaTree hpJ hp_idem hC hδ (G i.castSucc)).2.2 (f i.castSucc)
      let idxLast : Fin (k + 1) := (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k).castSucc
      have hy_Cstar : y ∈ Cstar (G ⟨0, hm⟩).card :=
        (ih (G idxLast) (Finset.card_lt_card (hG_ss_F ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
          (hG_dom idxLast).1 (hG_dom idxLast).2).2.2 k hk (fun i ↦ G i.castSucc)
          (fun i ↦ hG_dom i.castSucc) (fun i j hij ↦ hG_mono i.castSucc j.castSucc hij)
          rfl (fun i ↦ f i.castSucc) (fun i ↦ hfG i.castSucc)
      have hk_le : k ≤ (G idxLast).card := by
        have hchain : ∀ (r : ℕ) (hr : r < k),
            r + 1 ≤ (G ⟨r, Nat.lt_trans hr (Nat.lt_succ_self k)⟩).card := fun r ↦ by
          induction r with
          | zero => intro _; exact Finset.card_pos.mpr (hG_dom ⟨0, hm⟩).1
          | succ r ihr =>
            intro hr
            have hlt := Finset.card_lt_card
              (hG_mono ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (Fin.lt_def.mpr (Nat.lt_succ_self r)))
            have := ihr (Nat.lt_of_succ_lt hr); omega
        have hlast : k - 1 + 1 ≤ (G idxLast).card := hchain (k - 1) (Nat.sub_lt hk zero_lt_one)
        omega
      have hy_M : y ∈ M (G ⟨0, hm⟩).card := by
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_of_lt (lt_of_le_of_lt hk_le
          (Finset.card_lt_card (hG_ss_F ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)))⟩, ?_⟩
        simp only [dite_eq_left hk]
        exact Finset.mem_biUnion.mpr
          ⟨⟨G', ⟨(hG_dom ⟨0, hm⟩).1, rfl, fun i j hij ↦ hG_mono i.castSucc j.castSucc hij⟩⟩,
            Finset.mem_univ _, Finset.mem_image.mpr
              ⟨fun i ↦ ⟨f i.castSucc, hfG i.castSucc⟩, Finset.mem_univ _, rfl⟩⟩
      have hr_mem : (G ⟨0, hm⟩).card ∈ Finset.Icc 1 F.card :=
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hG_dom ⟨0, hm⟩).1,
          (Finset.card_lt_card (hG_ss_F ⟨0, hk⟩)).le⟩
      have hB2 := (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hlast_mem.2 _ hr_mem) y hy_M) hy_Cstar
      have hsum_split : finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i : Fin k.succ ↦ (buildPhularaTree hpJ hp_idem hC hδ (G i)).1 +
            DensePosAddSubsemigroup.nonemptyFinsetSum (buildPhularaTree hpJ hp_idem hC hδ (G i)).2.1
              (buildPhularaTree hpJ hp_idem hC hδ (G i)).2.2 (f i)) =
          y + (a + DensePosAddSubsemigroup.nonemptyFinsetSum L hL
            (f ⟨k.succ - 1, Nat.sub_lt hm zero_lt_one⟩)) := by
        apply Subtype.ext
        rw [coe_finsetSumS, DensePosAddSubsemigroup.coe_add, coe_finsetSumS, Fin.sum_univ_castSucc]
        congr 1
        have hlast_eq : G ⟨k.succ - 1, Nat.sub_lt hm zero_lt_one⟩ = G (Fin.last k) :=
          congrArg G (Fin.ext rfl)
        rw [← hlast_eq, hG_last, htree_eq]; rfl
      exact hsum_split ▸ hB2

/-- Generalized central sets theorem near zero along Phulara's tree for any additive idempotent
`p ∈ jZeroSetUltrafilters S` (`p + p = p`). Strengthening the shift bound to
`(α F : ℝ) < min δ (1 / (F.card + 1))` directly recovers `(α F : ℝ) < δ` and also yields
`IsNearZeroSeq S` in the sequential extraction. -/
theorem generalized_central_sets_near_zero
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (α : Finset (ℕ → S) → S) (H : Finset (ℕ → S) → Finset ℕ),
      (∀ F : Finset (ℕ → S), F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        (α F : ℝ) < min δ (1 / ((F.card : ℝ) + 1)) ∧ (H F).Nonempty) ∧
      (∀ G F : Finset (ℕ → S), G.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        G ⊂ F → ∀ s ∈ H G, ∀ t ∈ H F, s < t) ∧
      (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
        (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
        (∀ i j : Fin m, i < j → G i ⊂ G j) →
        ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
          ∀ hH : ∀ i : Fin m, (H (G i)).Nonempty,
            finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
              α (G i) + DensePosAddSubsemigroup.nonemptyFinsetSum (H (G i)) (hH i) (f i)) ∈
                C (G ⟨0, hm⟩).card) := by
  classical
  let tree := buildPhularaTree hpJ hp_idem hC hδ
  have hspec := buildPhularaTree_spec hpJ hp_idem hC hδ
  refine ⟨fun F ↦ (tree F).1, fun F ↦ (tree F).2.1,
    fun F hFne hF ↦ ⟨(hspec F hFne hF).1, (tree F).2.2⟩,
    fun G F hGne hF hGF s hs t ht ↦ (hspec F (hGne.mono hGF.le) hF).2.1 G hGne hGF s hs t ht,
    fun m hm G hG_dom hG_mono f hfG _ ↦ Ultrafilter.betaAddStar_subset (p := (p : Ultrafilter S))
      (A := C (G ⟨0, hm⟩).card) ((hspec (G ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
        (hG_dom _).1 (hG_dom _).2).2.2 m hm G hG_dom hG_mono rfl f hfG)⟩

/-- Compatibility form of `generalized_central_sets_near_zero` for `δ ∈ Set.Ioo (0 : ℝ) 1` with
the direct bound `(α F : ℝ) < δ`. -/
theorem generalized_central_sets_near_zero_Ioo
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (α : Finset (ℕ → S) → S) (H : Finset (ℕ → S) → Finset ℕ),
      (∀ F : Finset (ℕ → S), F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        (α F : ℝ) < δ ∧ (H F).Nonempty) ∧
      (∀ G F : Finset (ℕ → S), G.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        G ⊂ F → ∀ s ∈ H G, ∀ t ∈ H F, s < t) ∧
      (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
        (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
        (∀ i j : Fin m, i < j → G i ⊂ G j) →
        ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
          ∀ hH : ∀ i : Fin m, (H (G i)).Nonempty,
            finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
              α (G i) + DensePosAddSubsemigroup.nonemptyFinsetSum (H (G i)) (hH i) (f i)) ∈
                C (G ⟨0, hm⟩).card) := by
  obtain ⟨α, H, h1, h2, h3⟩ := generalized_central_sets_near_zero hpJ hp_idem hC hδ.1
  exact ⟨α, H, fun F hFne hF ↦
    ⟨lt_of_lt_of_le (h1 F hFne hF).1 (min_le_left _ _), (h1 F hFne hF).2⟩, h2, h3⟩

/-- Minimal-idempotent specialization of `generalized_central_sets_near_zero`. -/
theorem generalized_central_sets_near_zero_of_isMinimalIdempotentElem
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hp : AddSemigroup.IsMinimalIdempotentElem p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (α : Finset (ℕ → S) → S) (H : Finset (ℕ → S) → Finset ℕ),
      (∀ F : Finset (ℕ → S), F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        (α F : ℝ) < min δ (1 / ((F.card : ℝ) + 1)) ∧ (H F).Nonempty) ∧
      (∀ G F : Finset (ℕ → S), G.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
        G ⊂ F → ∀ s ∈ H G, ∀ t ∈ H F, s < t) ∧
      (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
        (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
        (∀ i j : Fin m, i < j → G i ⊂ G j) →
        ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
          ∀ hH : ∀ i : Fin m, (H (G i)).Nonempty,
            finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
              α (G i) + DensePosAddSubsemigroup.nonemptyFinsetSum (H (G i)) (hH i) (f i)) ∈
                C (G ⟨0, hm⟩).card) :=
  generalized_central_sets_near_zero
    (IsMinimalIdempotentElem.mem_jZeroSetUltrafilters hp) hp.add_self hC hδ

end GeneralizedCentralSets

/-! ### 3. Sequential Phulara Central Sets Theorem Near Zero -/

section SequentialPhulara

private def natMulS {S : DensePosAddSubsemigroup} (c : ℕ) (hc : 0 < c) (s : S) : S :=
  ⟨(c : ℝ) * (s : ℝ), by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    induction m with
    | zero => simp [s.2]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]; exact S.carrier.add_mem' (ih (Nat.succ_pos m)) s.2⟩

private lemma coe_natMulS {S : DensePosAddSubsemigroup} (c : ℕ) (hc : 0 < c) (s : S) :
    ((natMulS c hc s : S) : ℝ) = (c : ℝ) * (s : ℝ) := rfl

private lemma isNearZeroSeq_of_eventually_le {S : DensePosAddSubsemigroup} {f : ℕ → S}
    {N₀ : ℕ} (hf : ∀ n : ℕ, N₀ ≤ n → ((f n : S) : ℝ) ≤ 1 / ((n : ℝ) + 1)) :
    IsNearZeroSeq S f := by
  rw [isNearZeroSeq_iff, tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦ lt_trans ha (S.coe_pos (f n)),
    fun b hb ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hb
  refine Filter.eventually_atTop.mpr ⟨max N₀ N, fun n hn ↦ ?_⟩
  have h1 : ((f n : S) : ℝ) ≤ 1 / ((n : ℝ) + 1) := hf n (le_trans (le_max_left _ _) hn)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right _ _) hn) 1)
  linarith

/-- For any sequence `(C n)_{n ∈ ℕ}` of members of an additive idempotent
`p ∈ jZeroSetUltrafilters S` and any finite family `y : Fin k → ℕ → S` of near-zero sequences,
there exist a near-zero sequence `α : ℕ → S` and strictly increasing nonempty finite blocks
`H : ℕ → Finset ℕ` such that
`finsetSumS F hF (fun n ↦ α n + nonemptyFinsetSum (H n) (hH n) (y l)) ∈ C (F.min' hF)` for every
nonempty `F : Finset ℕ` and `l : Fin k`. -/
theorem phulara_central_sets_near_zero_seq
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    (k : ℕ) (y : Fin k → ℕ → S)
    (hy : ∀ l : Fin k, IsNearZeroSeq S (y l)) :
    ∃ (α : ℕ → S) (H : ℕ → Finset ℕ) (hH : ∀ n : ℕ, (H n).Nonempty),
      IsNearZeroSeq S α ∧
      (∀ n : ℕ, ∀ s ∈ H n, ∀ t ∈ H (n + 1), s < t) ∧
      (∀ (F : Finset ℕ) (hF : F.Nonempty) (l : Fin k),
        finsetSumS F hF (fun n : ℕ ↦
          α n + DensePosAddSubsemigroup.nonemptyFinsetSum (H n) (hH n) (y l)) ∈
            C (F.min' hF)) := by
  classical
  let C' : ℕ → Set S := fun n ↦ ⋂ j ∈ Finset.Iic n, C j
  have hC' : ∀ n : ℕ, C' n ∈ (p : Ultrafilter S) := fun n ↦
    (Filter.biInter_finset_mem (Finset.Iic n)).mpr fun j _ ↦ hC j
  have hC'_anti : Antitone C' := fun _ _ hmn _ hx ↦ Set.mem_iInter₂.mpr fun j hj ↦
    Set.mem_iInter₂.mp hx j (Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hj) hmn))
  let w : ℕ → S := fun n ↦
    Classical.choose (S.exists_lt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hw_lt : ∀ n : ℕ, ((w n : S) : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
    Classical.choose_spec (S.exists_lt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  let s₀ : S := Classical.arbitrary S
  let b : ℕ → S := fun u ↦
    let M_u : ℝ := (∑ l : Fin k, ((y l u : S) : ℝ)) + ((w u : S) : ℝ) + 1
    natMulS (Nat.ceil (M_u / (s₀ : ℝ)) + 1) (Nat.succ_pos _) s₀
  have hb_ge : ∀ u : ℕ,
      (∑ l' : Fin k, ((y l' u : S) : ℝ)) + ((w u : S) : ℝ) + 1 ≤ ((b u : S) : ℝ) := fun u ↦ by
    dsimp only [b]; rw [coe_natMulS, Nat.cast_add, Nat.cast_one]
    have hmul := (div_le_iff₀ (S.coe_pos s₀)).mp (Nat.le_ceil
      (((∑ l' : Fin k, ((y l' u : S) : ℝ)) + ((w u : S) : ℝ) + 1) / (s₀ : ℝ)))
    nlinarith [S.coe_pos s₀]
  have hb_gt_y : ∀ (u : ℕ) (l : Fin k), ((y l u : S) : ℝ) < ((b u : S) : ℝ) := fun u l ↦ by
    linarith [hb_ge u, S.coe_pos (w u),
      Finset.single_le_sum (fun l' _ ↦ (S.coe_pos (y l' u)).le) (Finset.mem_univ l)]
  have hb_gt_w : ∀ u : ℕ, ((w u : S) : ℝ) < ((b u : S) : ℝ) := fun u ↦ by
    linarith [hb_ge u, Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
      fun l' _ ↦ (S.coe_pos (y l' u)).le]
  let γ : ℕ → ℕ → S := fun u n ↦ if n = u then b u else w n
  have hγ_near : ∀ u : ℕ, IsNearZeroSeq S (γ u) := fun u ↦
    isNearZeroSeq_of_eventually_le (N₀ := u + 1) fun n hn ↦ by
      have hne : n ≠ u := by omega
      simp only [γ, hne, ↓reduceIte]; exact (hw_lt n).le
  have hγ_inj : Function.Injective γ := fun u v huv ↦ by
    by_contra hne
    have hval := congrArg (fun g : ℕ → S ↦ ((g u : S) : ℝ)) huv
    simp only [γ, ↓reduceIte, hne] at hval; exact (ne_of_gt (hb_gt_w u)) hval
  have hγ_disj : ∀ (u : ℕ) (l : Fin k), γ u ≠ y l := fun u l heq ↦ by
    have hval := congrArg (fun g : ℕ → S ↦ ((g u : S) : ℝ)) heq
    simp only [γ, ↓reduceIte] at hval; exact (ne_of_gt (hb_gt_y u l)) hval
  let G : ℕ → Finset (ℕ → S) := fun u ↦ (Finset.univ.image y) ∪ ((Finset.range (u + 1)).image γ)
  have hG_ne : ∀ u : ℕ, (G u).Nonempty := fun u ↦
    ⟨γ u, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_range.mpr (Nat.lt_succ_self u), rfl⟩)⟩
  have hG_near : ∀ u : ℕ, ∀ f ∈ G u, IsNearZeroSeq S f := fun u f hfG ↦ by
    rcases Finset.mem_union.mp hfG with hfy | hfγ
    · rcases Finset.mem_image.mp hfy with ⟨l, _, rfl⟩; exact hy l
    · rcases Finset.mem_image.mp hfγ with ⟨v, _, rfl⟩; exact hγ_near v
  have hG_ss : ∀ u : ℕ, G u ⊂ G (u + 1) := fun u ↦
    Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf ↦ by
      rcases Finset.mem_union.mp hf with hfy | hfγ
      · exact Finset.mem_union_left _ hfy
      · rcases Finset.mem_image.mp hfγ with ⟨v, hv, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hv) (Nat.lt_succ_self _)), rfl⟩),
      fun heq ↦ by
      have hmem : γ (u + 1) ∈ G (u + 1) := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
      rw [← heq] at hmem
      rcases Finset.mem_union.mp hmem with hfy | hfγ
      · rcases Finset.mem_image.mp hfy with ⟨l, _, hyl⟩; exact hγ_disj (u + 1) l hyl.symm
      · rcases Finset.mem_image.mp hfγ with ⟨v, hv, hvγ⟩
        have := hγ_inj hvγ; have := Finset.mem_range.mp hv; omega⟩
  have hG_mono : ∀ u v : ℕ, u < v → G u ⊂ G v := fun u v huv ↦ by
    induction huv with | refl => exact hG_ss u | step _ ih => exact lt_trans ih (hG_ss _)
  have hG_card_ge : ∀ u : ℕ, u + 1 ≤ (G u).card := fun u ↦ by
    have hcard_img : ((Finset.range (u + 1)).image γ).card = u + 1 := by
      rw [Finset.card_image_of_injective _ hγ_inj, Finset.card_range]
    exact hcard_img ▸ Finset.card_le_card Finset.subset_union_right
  obtain ⟨αT, HT, hT1, hT2, hT3⟩ :=
    generalized_central_sets_near_zero hpJ hp_idem hC' zero_lt_one
  refine ⟨fun n ↦ αT (G n), fun n ↦ HT (G n), fun n ↦ (hT1 (G n) (hG_ne n) (hG_near n)).2,
    isNearZeroSeq_of_eventually_le (N₀ := 0) fun n _ ↦ ?_,
    fun n s hs t ht ↦ hT2 (G n) (G (n + 1)) (hG_ne n) (hG_near (n + 1)) (hG_ss n) s hs t ht,
    fun F hF l ↦ ?_⟩
  · exact le_trans (lt_of_lt_of_le (hT1 (G n) (hG_ne n) (hG_near n)).1 (min_le_right _ _)).le
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast le_trans (hG_card_ge n) (Nat.le_succ _)))
  · let m : ℕ := F.card; have hm : 0 < m := Finset.card_pos.mpr hF
    let emb : Fin m ↪o ℕ := F.orderEmbOfFin rfl
    have hmem := hT3 m hm (fun i ↦ G (emb i)) (fun i ↦ ⟨hG_ne (emb i), hG_near (emb i)⟩)
      (fun i j hij ↦ hG_mono (emb i) (emb j) (emb.strictMono hij)) (fun _ ↦ y l)
      (fun _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_univ l)))
      (fun i ↦ (hT1 (G (emb i)) (hG_ne (emb i)) (hG_near (emb i))).2)
    have hrange : Finset.univ.image emb = F := by ext x; simp [emb]
    have hsum_eq : finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i : Fin m ↦ αT (G (emb i)) + DensePosAddSubsemigroup.nonemptyFinsetSum
            (HT (G (emb i))) ((hT1 (G (emb i)) (hG_ne (emb i)) (hG_near (emb i))).2) (y l)) =
        finsetSumS F hF (fun n : ℕ ↦ αT (G n) + DensePosAddSubsemigroup.nonemptyFinsetSum
            (HT (G n)) ((hT1 (G n) (hG_ne n) (hG_near n)).2) (y l)) := by
      apply Subtype.ext; simp only [coe_finsetSumS]
      conv_rhs => rw [← hrange]
      rw [Finset.sum_image (fun i _ j _ hij ↦ emb.injective hij)]
    rw [hsum_eq] at hmem
    have hmin_eq : emb ⟨0, hm⟩ = F.min' hF := le_antisymm
      (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases Finset.mem_image.mp (hrange.symm ▸ hx) with ⟨i, _, rfl⟩
        exact emb.monotone (Fin.le_def.mpr (Nat.zero_le i)))
      (Finset.min'_le F (emb ⟨0, hm⟩) (F.orderEmbOfFin_mem rfl ⟨0, hm⟩))
    have hcard_le : F.min' hF ≤ (G (emb ⟨0, hm⟩)).card :=
      hmin_eq ▸ le_trans (Nat.le_succ _) (hG_card_ge (emb ⟨0, hm⟩))
    exact Set.mem_iInter₂.mp (hC'_anti hcard_le hmem) (F.min' hF) (Finset.mem_Iic.mpr le_rfl)

/-- Verbatim-hypothesis form of `phulara_central_sets_near_zero_seq` explicitly assuming each
`C n` is central near zero (`IsCentralNearZero S (C n)`) in addition to belonging to an additive
idempotent `p ∈ jZeroSetUltrafilters S`. -/
theorem phulara_central_sets_near_zero_seq_central
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hpJ : p ∈ jZeroSetUltrafilters S) (hp_idem : p + p = p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    (k : ℕ) (y : Fin k → ℕ → S)
    (hy : ∀ l : Fin k, IsNearZeroSeq S (y l)) :
    (∀ n : ℕ, IsCentralNearZero S (C n)) →
    ∃ (α : ℕ → S) (H : ℕ → Finset ℕ) (hH : ∀ n : ℕ, (H n).Nonempty),
      IsNearZeroSeq S α ∧
      (∀ n : ℕ, ∀ s ∈ H n, ∀ t ∈ H (n + 1), s < t) ∧
      (∀ (F : Finset ℕ) (hF : F.Nonempty) (l : Fin k),
        finsetSumS F hF (fun n : ℕ ↦
          α n + DensePosAddSubsemigroup.nonemptyFinsetSum (H n) (hH n) (y l)) ∈
            C (F.min' hF)) :=
  fun _ ↦ phulara_central_sets_near_zero_seq hpJ hp_idem hC k y hy

/-- Minimal-idempotent specialization of `phulara_central_sets_near_zero_seq`. -/
theorem phulara_central_sets_near_zero_seq_of_isMinimalIdempotentElem
    {S : DensePosAddSubsemigroup} {p : ZeroPlus S}
    (hp : AddSemigroup.IsMinimalIdempotentElem p)
    {C : ℕ → Set S} (hC : ∀ n : ℕ, C n ∈ (p : Ultrafilter S))
    (k : ℕ) (y : Fin k → ℕ → S)
    (hy : ∀ l : Fin k, IsNearZeroSeq S (y l)) :
    ∃ (α : ℕ → S) (H : ℕ → Finset ℕ) (hH : ∀ n : ℕ, (H n).Nonempty),
      IsNearZeroSeq S α ∧
      (∀ n : ℕ, ∀ s ∈ H n, ∀ t ∈ H (n + 1), s < t) ∧
      (∀ (F : Finset ℕ) (hF : F.Nonempty) (l : Fin k),
        finsetSumS F hF (fun n : ℕ ↦
          α n + DensePosAddSubsemigroup.nonemptyFinsetSum (H n) (hH n) (y l)) ∈
            C (F.min' hF)) :=
  phulara_central_sets_near_zero_seq
    (IsMinimalIdempotentElem.mem_jZeroSetUltrafilters hp) hp.add_self hC k y hy

end SequentialPhulara

/-! ### 4. Joint Non-Vacuity Witnesses on `ℝ₊` and `ℚ₊` -/

section ConcreteWitnesses

private lemma exists_shrinking_central_ultrafilter
    (S : DensePosAddSubsemigroup) (x₁ : S) (hx₁ : (1 : ℝ) ≤ (x₁ : ℝ)) :
    let C : ℕ → Set S := fun n ↦ {x : S | (x : ℝ) < 1 / ((n : ℝ) + 1)}
    ∃ p : ZeroPlus S, p ∈ jZeroSetUltrafilters S ∧ p + p = p ∧
      (∀ n : ℕ, C n ∈ (p : Ultrafilter S)) ∧ (∀ n : ℕ, IsCentralNearZero S (C n)) ∧
      (∀ n : ℕ, C n ≠ Set.univ) := by
  intro C; obtain ⟨p, hp_min⟩ := exists_isMinimalIdempotentElem_zeroPlus S
  have hC_mem : ∀ n : ℕ, C n ∈ (p : Ultrafilter S) :=
    fun n ↦ p.2 (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨p, IsMinimalIdempotentElem.mem_jZeroSetUltrafilters hp_min, hp_min.add_self,
    hC_mem, fun n ↦ isCentralNearZero_iff.mpr ⟨p, hp_min, hC_mem n⟩, fun n heq ↦ ?_⟩
  have hx_mem : x₁ ∈ C n := heq ▸ Set.mem_univ x₁
  have hlt : (x₁ : ℝ) < 1 / ((n : ℝ) + 1) := Set.mem_ofPred_eq.mp hx_mem
  linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (n : ℝ) + 1 by
    linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

/-- Joint non-vacuity witnesses on `DensePosAddSubsemigroup.posRealSubsemigroup` and
`DensePosAddSubsemigroup.posRatSubsemigroup` exhibiting an additive idempotent
`p ∈ jZeroSetUltrafilters S`, nontrivial shrinking central sets
`C n = {x : S | (x : ℝ) < 1 / (n + 1)}`, concrete near-zero sequences, and both the tree and
sequential extraction conclusions. -/
theorem exists_phulara_near_zero_witnesses :
    (let S := DensePosAddSubsemigroup.posRealSubsemigroup
     let C : ℕ → Set S := fun n ↦ {x : S | (x : ℝ) < 1 / ((n : ℝ) + 1)}
     let y : Fin 2 → ℕ → S := fun l n ↦
       ⟨1 / ((n : ℝ) + (l : ℝ) + 1), Set.mem_ofPred_eq.mpr (by positivity)⟩
     ∃ p : ZeroPlus S, p ∈ jZeroSetUltrafilters S ∧ p + p = p ∧
       (∀ n : ℕ, C n ∈ (p : Ultrafilter S) ∧ IsCentralNearZero S (C n) ∧ C n ≠ Set.univ) ∧
       (∀ l : Fin 2, IsNearZeroSeq S (y l)) ∧
       (∃ (αT : Finset (ℕ → S) → S) (HT : Finset (ℕ → S) → Finset ℕ),
         (∀ F : Finset (ℕ → S), F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
           (αT F : ℝ) < (1 : ℝ) / 2 ∧ (HT F).Nonempty) ∧
         (∀ G F : Finset (ℕ → S), G.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
           G ⊂ F → ∀ s ∈ HT G, ∀ t ∈ HT F, s < t) ∧
         (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
           (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
           (∀ i j : Fin m, i < j → G i ⊂ G j) →
           ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
             ∀ hH : ∀ i : Fin m, (HT (G i)).Nonempty,
               finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
                 αT (G i) + DensePosAddSubsemigroup.nonemptyFinsetSum (HT (G i)) (hH i) (f i)) ∈
                   C (G ⟨0, hm⟩).card)) ∧
       (∃ (αS : ℕ → S) (HS : ℕ → Finset ℕ) (hHS : ∀ n : ℕ, (HS n).Nonempty),
         IsNearZeroSeq S αS ∧ (∀ n : ℕ, ∀ s ∈ HS n, ∀ t ∈ HS (n + 1), s < t) ∧
         (∀ (F : Finset ℕ) (hF : F.Nonempty) (l : Fin 2),
           finsetSumS F hF (fun n : ℕ ↦
             αS n + DensePosAddSubsemigroup.nonemptyFinsetSum (HS n) (hHS n) (y l)) ∈
               C (F.min' hF)))) ∧
    (let S := DensePosAddSubsemigroup.posRatSubsemigroup
     let C : ℕ → Set S := fun n ↦ {x : S | (x : ℝ) < 1 / ((n : ℝ) + 1)}
     let y : Fin 2 → ℕ → S := fun l n ↦
       ⟨1 / ((n : ℝ) + (l : ℝ) + 1), Set.mem_ofPred_eq.mpr
         ⟨by positivity, (1 : ℚ) / ((n : ℚ) + (l : ℚ) + 1), by push_cast; rfl⟩⟩
     ∃ p : ZeroPlus S, p ∈ jZeroSetUltrafilters S ∧ p + p = p ∧
       (∀ n : ℕ, C n ∈ (p : Ultrafilter S) ∧ IsCentralNearZero S (C n) ∧ C n ≠ Set.univ) ∧
       (∀ l : Fin 2, IsNearZeroSeq S (y l)) ∧
       (∃ (αT : Finset (ℕ → S) → S) (HT : Finset (ℕ → S) → Finset ℕ),
         (∀ F : Finset (ℕ → S), F.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
           (αT F : ℝ) < (1 : ℝ) / 2 ∧ (HT F).Nonempty) ∧
         (∀ G F : Finset (ℕ → S), G.Nonempty → (∀ f ∈ F, IsNearZeroSeq S f) →
           G ⊂ F → ∀ s ∈ HT G, ∀ t ∈ HT F, s < t) ∧
         (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ → S)),
           (∀ i : Fin m, (G i).Nonempty ∧ ∀ f ∈ G i, IsNearZeroSeq S f) →
           (∀ i j : Fin m, i < j → G i ⊂ G j) →
           ∀ f : Fin m → ℕ → S, (∀ i : Fin m, f i ∈ G i) →
             ∀ hH : ∀ i : Fin m, (HT (G i)).Nonempty,
               finsetSumS Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i : Fin m ↦
                 αT (G i) + DensePosAddSubsemigroup.nonemptyFinsetSum (HT (G i)) (hH i) (f i)) ∈
                   C (G ⟨0, hm⟩).card)) ∧
       (∃ (αS : ℕ → S) (HS : ℕ → Finset ℕ) (hHS : ∀ n : ℕ, (HS n).Nonempty),
         IsNearZeroSeq S αS ∧ (∀ n : ℕ, ∀ s ∈ HS n, ∀ t ∈ HS (n + 1), s < t) ∧
         (∀ (F : Finset ℕ) (hF : F.Nonempty) (l : Fin 2),
           finsetSumS F hF (fun n : ℕ ↦
             αS n + DensePosAddSubsemigroup.nonemptyFinsetSum (HS n) (hHS n) (y l)) ∈
               C (F.min' hF)))) := by
  have hy_real : ∀ l : Fin 2, IsNearZeroSeq DensePosAddSubsemigroup.posRealSubsemigroup
      (fun n ↦ ⟨1 / ((n : ℝ) + (l : ℝ) + 1), Set.mem_ofPred_eq.mpr (by positivity)⟩) := fun l ↦
    isNearZeroSeq_of_eventually_le (N₀ := 0) fun n _ ↦
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l.1])
  have hy_rat : ∀ l : Fin 2, IsNearZeroSeq DensePosAddSubsemigroup.posRatSubsemigroup
      (fun n ↦ ⟨1 / ((n : ℝ) + (l : ℝ) + 1), Set.mem_ofPred_eq.mpr
        ⟨by positivity, (1 : ℚ) / ((n : ℚ) + (l : ℚ) + 1), by push_cast; rfl⟩⟩) := fun l ↦
    isNearZeroSeq_of_eventually_le (N₀ := 0) fun n _ ↦
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l.1])
  obtain ⟨pR, hpRJ, hpR_idem, hCR_mem, hCR_cent, hCR_ne⟩ := exists_shrinking_central_ultrafilter
    DensePosAddSubsemigroup.posRealSubsemigroup ⟨1, Set.mem_ofPred_eq.mpr zero_lt_one⟩ le_rfl
  obtain ⟨pQ, hpQJ, hpQ_idem, hCQ_mem, hCQ_cent, hCQ_ne⟩ := exists_shrinking_central_ultrafilter
    DensePosAddSubsemigroup.posRatSubsemigroup
    ⟨1, Set.mem_ofPred_eq.mpr ⟨zero_lt_one, 1, by norm_num⟩⟩ le_rfl
  refine ⟨⟨pR, hpRJ, hpR_idem, fun n ↦ ⟨hCR_mem n, hCR_cent n, hCR_ne n⟩, hy_real,
      generalized_central_sets_near_zero_Ioo hpRJ hpR_idem hCR_mem ⟨by norm_num, by norm_num⟩,
      phulara_central_sets_near_zero_seq_central hpRJ hpR_idem hCR_mem 2 _ hy_real hCR_cent⟩,
    ⟨pQ, hpQJ, hpQ_idem, fun n ↦ ⟨hCQ_mem n, hCQ_cent n, hCQ_ne n⟩, hy_rat,
      generalized_central_sets_near_zero_Ioo hpQJ hpQ_idem hCQ_mem ⟨by norm_num, by norm_num⟩,
      phulara_central_sets_near_zero_seq_central hpQJ hpQ_idem hCQ_mem 2 _ hy_rat hCQ_cent⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2207_01247

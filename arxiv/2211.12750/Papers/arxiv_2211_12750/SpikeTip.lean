module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.Spikes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spike Basis Pairs Missing the Tip

This module formalizes reusable symmetric-exchange helpers on spike matroids together with the
complete basis classification in `F.ground \ {F.tip}` and the weighted exchange theorem for
compatible disjoint basis pairs missing the tip `F.tip` from Section 5 of Kristóf Bérczi, Bence
Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs*
(`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.IsSpikeWith.isBase_iff_of_isTransversalLegSet`,
  `Papers.arxiv_2211_12750.IsSpikeWith.isBase_of_same_leg_ncard`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_legSwap_strictlyMonotoneSeq`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_of_one_twice_one_unused`:
  transversal and non-transversal basis criteria, multi-leg strictly monotone swaps across split
  legs, and the single-repeated / single-unused weight-and-length bound criterion.
- `Papers.arxiv_2211_12750.IsSpikeWith.isBase_sdiff_tip_iff`,
  `Papers.arxiv_2211_12750.IsSpikeWith.isTransversalLegSet_fst_iff_snd_of_notMem_tip`:
  characterization of bases of a spike disjoint from the tip into non-transversal and transversal
  bases, and simultaneous transversality of complementary basis pairs on `F.ground \ {F.tip}`.
- `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_tip`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_tip_sdiff`:
  weighted and unweighted symmetric exchange bounds for compatible basis pairs missing the tip.

## Source correspondence

In `weighted.tex`:
- Section 5, Lemma 8 (, lines 538–624):
  `IsSpikeWith.isBase_sdiff_tip_iff`,
  `IsSpikeWith.exists_isExchangeSeq_missing_tip`,
  `IsSpikeWith.exists_isExchangeSeq_missing_tip_sdiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid

/-! ### 1. Finite-sum and spike exchange helpers -/

section ExchangeHelpers

variable {α : Type*} {r : ℕ}

private lemma sum_eq_card_imp_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ 1) (hsum : ∑ i ∈ s, f i = s.card) :
    ∀ i ∈ s, f i = 1 := by
  classical
  intro i₀ hi₀
  by_contra hne
  have hzero : f i₀ = 0 := by have := hle i₀ hi₀; omega
  have herase := Finset.add_sum_erase s f hi₀
  have hbound : ∑ i ∈ s.erase i₀, f i ≤ ∑ _ ∈ s.erase i₀, 1 :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi₀] at hbound
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  omega

private lemma ncard_sdiff_singleton_mem_local {X : Set α} {x : α} (hx : x ∈ X) (hfin : X.Finite) :
    (X \ {x}).ncard + 1 = X.ncard := by
  have h := ncard_insert_of_notMem (show x ∉ X \ {x} by simp) hfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem hx] at h
  exact h.symm

/-- Given distinct pairs `(a, b)` and `(c, d)` in `Fin n`, there exists a permutation of `Fin n`
sending `a` to `c` and `b` to `d`. -/
lemma exists_perm_of_ne_pair {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin n), σ a = c ∧ σ b = d := by
  let σ₁ := Equiv.swap a c
  by_cases h : σ₁ b = d
  · exact ⟨σ₁, Equiv.swap_apply_left a c, h⟩
  · refine ⟨σ₁.trans (Equiv.swap (σ₁ b) d), ?_, ?_⟩
    · simp only [Equiv.trans_apply]
      have hac : σ₁ a = c := Equiv.swap_apply_left a c
      have hne1 : c ≠ σ₁ b := fun heq ↦ hab (σ₁.injective (hac.trans heq))
      rw [hac, Equiv.swap_apply_of_ne_of_ne hne1 hcd]
    · simp [Equiv.trans_apply]

/-- A transversal leg set `Z` of a spike `(F, C₃)` is a basis of `M` if and only if `Z ∉ C₃`. -/
theorem IsSpikeWith.isBase_iff_of_isTransversalLegSet {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : M.IsBase Z ↔ Z ∉ C₃ := by
  rw [hM.isBase_iff]
  refine ⟨fun ⟨h, _⟩ hZC₃ ↦ h.2.2 Z (Or.inr hZC₃) Subset.rfl, fun hnot ↦ ⟨⟨hZ.subset_ground,
    hZ.ncard_eq.le, ?_⟩, hZ.ncard_eq⟩⟩
  rintro C ((⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) | h3) hCZ
  · exact hZ.tip_notMem (hCZ (mem_insert _ _))
  · have hle := ncard_le_ncard (subset_inter (subset_union_left.trans hCZ) Subset.rfl)
      (hZ.finite.subset inter_subset_left)
    rw [F.ncard_leg, hZ.ncard_inter_leg] at hle
    omega
  · exact hnot (eq_of_subset_of_ncard_le hCZ
      (by rw [hZ.ncard_eq, (hM.transversal_of_mem h3).ncard_eq]) hZ.finite ▸ h3)

/-- Any subset `Y ⊆ F.ground` agreeing with a non-transversal basis `X` on tip membership and on the
cardinality of every leg intersection is also a non-transversal basis of `M`. -/
theorem IsSpikeWith.isBase_of_same_leg_ncard {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {X Y : Set α} (hX : M.IsBase X)
    (hnX : ¬ F.IsTransversalLegSet X) (hY : Y ⊆ F.ground) (ht : F.tip ∈ Y ↔ F.tip ∈ X)
    (hleg : ∀ i : Fin r, (Y ∩ F.leg i).ncard = (X ∩ F.leg i).ncard) :
    M.IsBase Y ∧ ¬ F.IsTransversalLegSet Y := by
  obtain ⟨hXind, hXcard⟩ := hM.isBase_iff.mp hX
  have hXfin : X.Finite := F.ground_finite.subset hXind.1
  have hYfin : Y.Finite := F.ground_finite.subset hY
  have hsdiff : (Y \ {F.tip}).ncard = (X \ {F.tip}).ncard := by
    rw [F.ncard_sdiff_tip_eq_sum_leg hY, F.ncard_sdiff_tip_eq_sum_leg hXind.1]
    exact Finset.sum_congr rfl fun i _ ↦ hleg i
  have hYcard : Y.ncard = r := by
    by_cases htY : F.tip ∈ Y
    · have h1 := ncard_sdiff_singleton_mem_local htY hYfin
      have h2 := ncard_sdiff_singleton_mem_local (ht.mp htY) hXfin
      omega
    · rw [sdiff_singleton_eq_self htY, sdiff_singleton_eq_self (mt ht.mpr htY), hXcard] at hsdiff
      exact hsdiff
  have hnY : ¬ F.IsTransversalLegSet Y := fun htr ↦ hnX
    ⟨hXind.1, hXcard, fun i ↦ (hleg i).symm.trans (htr.ncard_inter_leg i)⟩
  refine ⟨hM.isBase_iff.mpr ⟨⟨hY, hYcard.le, ?_⟩, hYcard⟩, hnY⟩
  have hsub_of : ∀ m, F.leg m ⊆ Y → F.leg m ⊆ X := fun m hm ↦ by
    have hcardX : (X ∩ F.leg m).ncard = 2 := by
      rw [← hleg m, inter_eq_self_of_subset_right hm, F.ncard_leg]
    have heqX := eq_of_subset_of_ncard_le (inter_subset_right : X ∩ F.leg m ⊆ F.leg m)
      (by rw [F.ncard_leg, hcardX]) (F.leg_finite m)
    exact heqX ▸ inter_subset_left
  rintro C ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | h3) hCY
  · exact hXind.2.2 _ (Or.inl (Or.inl ⟨i, rfl⟩))
      (insert_subset (ht.mp (hCY (mem_insert _ _))) (hsub_of i ((subset_insert _ _).trans hCY)))
  · exact hXind.2.2 _ (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
      (union_subset (hsub_of i (subset_union_left.trans hCY))
        (hsub_of j (subset_union_right.trans hCY)))
  · exact hnY (eq_of_subset_of_ncard_le hCY
      (by rw [hYcard, (hM.transversal_of_mem h3).ncard_eq]) hYfin ▸ hM.transversal_of_mem h3)

/-- If `P` and `P₂` are compatible basis pairs with `e ∈ P.1`, `f ∈ P.2`, and
`insert f (P.1 \ {e}) = P₂.1`, then `[(e, f)]` is a strictly monotone exchange sequence from `P`
to `P₂`. -/
lemma strictlyMonotone_single_to_target {M : Matroid α} {P P₂ : Set α × Set α}
    {e f : α} (hP : IsBasisPair M P) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P P₂)
    (he : e ∈ P.1) (hf : f ∈ P.2) (hfst : insert f (P.1 \ {e}) = P₂.1) :
    IsStrictlyMonotoneSeq M P₂ P [(e, f)] P₂ := by
  have henot2 : e ∉ P.2 := hP.disjoint.notMem_of_mem_left he
  have hfnot1 : f ∉ P.1 := hP.disjoint.notMem_of_mem_right hf
  have hne : e ≠ f := fun h ↦ hfnot1 (h ▸ he)
  have hsnd : insert e (P.2 \ {f}) = P₂.2 := by
    ext x
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hx2, hxf⟩)
      · exact (hc ▸ Or.inl he : x ∈ P₂.1 ∪ P₂.2).resolve_left (by rw [← hfst]; simp [hne])
      · exact (hc ▸ Or.inr hx2 : x ∈ P₂.1 ∪ P₂.2).resolve_left
          (by rw [← hfst]; simp [hxf, hP.disjoint.notMem_of_mem_right hx2])
    · intro hx2'
      have hxnot1' : x ∉ P₂.1 := hP₂.disjoint.notMem_of_mem_right hx2'
      rcases (hc.symm ▸ Or.inr hx2' : x ∈ P.1 ∪ P.2) with hx1 | hx2
      · by_cases hxe : x = e
        exacts [Or.inl hxe, False.elim (hxnot1' (hfst ▸ Or.inr ⟨hx1, hxe⟩))]
      · exact Or.inr ⟨hx2, fun hxf ↦ hxnot1' (hfst ▸ Or.inl hxf)⟩
  have hsymm : symmExchange P e f = P₂ := Prod.ext hfst hsnd
  have hfeas : IsFeasibleExchange M P e f :=
    ⟨⟨he, henot2⟩, ⟨hf, hfnot1⟩, hfst.symm ▸ hP₂.isBase_fst, hsnd.symm ▸ hP₂.isBase_snd⟩
  have heT : e ∈ P.1 \ P₂.1 := ⟨he, by rw [← hfst]; simp [hne]⟩
  have hfT : f ∈ P.2 ∩ P₂.1 := ⟨hf, hfst ▸ mem_insert f _⟩
  have h1 := IsStrictlyMonotoneSeq.single (T := P₂) hP hfeas heT hfT
  rwa [hsymm] at h1

/-- Swap opposite-colored leg elements across any finite set of split legs `S : Finset (Fin r)`
starting from a non-transversal basis pair `P`, yielding a strictly monotone exchange sequence
toward `T` that preserves non-transversality and leaves elements outside `⋃ i ∈ S, F.leg i`
untouched. -/
theorem IsSpikeWith.exists_legSwap_strictlyMonotoneSeq {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P T : Set α × Set α}
    (hP : IsBasisPair M P) (hc : AreCompatible P T)
    (hPn1 : ¬ F.IsTransversalLegSet P.1) (hPn2 : ¬ F.IsTransversalLegSet P.2)
    (S : Finset (Fin r))
    (hsplitP : ∀ i ∈ S, (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1)
    (hsplitT : ∀ i ∈ S, (T.1 ∩ F.leg i).ncard = 1 ∧ (T.2 ∩ F.leg i).ncard = 1) :
    ∃ P' seq, IsBasisPair M P' ∧ ¬ F.IsTransversalLegSet P'.1 ∧ ¬ F.IsTransversalLegSet P'.2 ∧
      IsStrictlyMonotoneSeq M T P seq P' ∧
      (∀ i ∈ S, P'.1 ∩ F.leg i = T.1 ∩ F.leg i ∧ P'.2 ∩ F.leg i = T.2 ∩ F.leg i) ∧
      (∀ x ∉ ⋃ i ∈ S, F.leg i, (x ∈ P'.1 ↔ x ∈ P.1) ∧ (x ∈ P'.2 ↔ x ∈ P.2)) ∧
      (∀ x ∉ ⋃ i ∈ S, F.leg i, elemUseCount seq x = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨P, [], hP, hPn1, hPn2, .nil hP, by simp, fun _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩,
      fun x _ ↦ elemUseCount_nil x⟩
  | @insert i₀ S hi₀S ih =>
    obtain ⟨P₁, seq₁, hP₁, hP₁n1, hP₁n2, hmono₁, hagree₁, hout₁, hcnt₁⟩ :=
      ih (fun i hi ↦ hsplitP i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hsplitT i (Finset.mem_insert_of_mem hi))
    have hc₁ : AreCompatible P₁ T := hmono₁.isExchangeSeq.areCompatible.symm.trans hc
    have hnot_i₀ : ∀ x ∈ F.leg i₀, x ∉ ⋃ i ∈ S, F.leg i := fun x hx hmem ↦ by
      obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hmem
      exact hi₀S (F.mem_leg_inj hx hxj ▸ hjS)
    have hP₁_leg0_1 : P₁.1 ∩ F.leg i₀ = P.1 ∩ F.leg i₀ := by
      ext x; exact and_congr_left fun hx ↦ (hout₁ x (hnot_i₀ x hx)).1
    have hP₁_leg0_2 : P₁.2 ∩ F.leg i₀ = P.2 ∩ F.leg i₀ := by
      ext x; exact and_congr_left fun hx ↦ (hout₁ x (hnot_i₀ x hx)).2
    obtain ⟨hspP1, hspP2⟩ := hsplitP i₀ (Finset.mem_insert_self i₀ S)
    obtain ⟨hspT1, hspT2⟩ := hsplitT i₀ (Finset.mem_insert_self i₀ S)
    rw [← hP₁_leg0_1] at hspP1
    rw [← hP₁_leg0_2] at hspP2
    obtain ⟨e, heP₁, heleg⟩ := nonempty_of_ncard_ne_zero (by rw [hspP1]; exact one_ne_zero)
    obtain ⟨f, hfP₁, hfleg⟩ := nonempty_of_ncard_ne_zero (by rw [hspP2]; exact one_ne_zero)
    have hP₁e : P₁.1 ∩ F.leg i₀ = {e} := (eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr (⟨heP₁, heleg⟩ : e ∈ P₁.1 ∩ F.leg i₀))
      (by rw [hspP1, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
    have hP₁f : P₁.2 ∩ F.leg i₀ = {f} := (eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr (⟨hfP₁, hfleg⟩ : f ∈ P₁.2 ∩ F.leg i₀))
      (by rw [hspP2, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
    have hnef : e ≠ f := fun h ↦ hP₁.disjoint.notMem_of_mem_left heP₁ (h ▸ hfP₁)
    have heT_union : e ∈ T.1 ∪ T.2 := hc₁ ▸ Or.inl heP₁
    have hfT_union : f ∈ T.1 ∪ T.2 := hc₁ ▸ Or.inr hfP₁
    by_cases heT1 : e ∈ T.1
    · have hT1e : T.1 ∩ F.leg i₀ = {e} := (eq_of_subset_of_ncard_le
        (singleton_subset_iff.mpr (⟨heT1, heleg⟩ : e ∈ T.1 ∩ F.leg i₀))
        (by rw [hspT1, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
      have hfT2 : f ∈ T.2 := hfT_union.resolve_left fun hfT1 ↦
        hnef (mem_singleton_iff.mp (hT1e ▸ ⟨hfT1, hfleg⟩)).symm
      have hT2f : T.2 ∩ F.leg i₀ = {f} := (eq_of_subset_of_ncard_le
        (singleton_subset_iff.mpr (⟨hfT2, hfleg⟩ : f ∈ T.2 ∩ F.leg i₀))
        (by rw [hspT2, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
      refine ⟨P₁, seq₁, hP₁, hP₁n1, hP₁n2, hmono₁, fun i hi ↦ ?_,
        fun x hx ↦ hout₁ x fun hxS ↦ hx (mem_iUnion₂_of_mem (Finset.mem_insert_of_mem
          (mem_iUnion₂.mp hxS).choose_spec.1) (mem_iUnion₂.mp hxS).choose_spec.2),
        fun x hx ↦ hcnt₁ x fun hxS ↦ hx (mem_iUnion₂_of_mem (Finset.mem_insert_of_mem
          (mem_iUnion₂.mp hxS).choose_spec.1) (mem_iUnion₂.mp hxS).choose_spec.2)⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨hP₁e.trans hT1e.symm, hP₁f.trans hT2f.symm⟩
      · exact hagree₁ i hiS
    · have heT2 : e ∈ T.2 := heT_union.resolve_left heT1
      have hT2e : T.2 ∩ F.leg i₀ = {e} := (eq_of_subset_of_ncard_le
        (singleton_subset_iff.mpr (⟨heT2, heleg⟩ : e ∈ T.2 ∩ F.leg i₀))
        (by rw [hspT2, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
      have hfT1 : f ∈ T.1 := hfT_union.resolve_right fun hfT2 ↦
        hnef (mem_singleton_iff.mp (hT2e ▸ ⟨hfT2, hfleg⟩)).symm
      have hT1f : T.1 ∩ F.leg i₀ = {f} := (eq_of_subset_of_ncard_le
        (singleton_subset_iff.mpr (⟨hfT1, hfleg⟩ : f ∈ T.1 ∩ F.leg i₀))
        (by rw [hspT1, ncard_singleton]) ((F.leg_finite i₀).subset inter_subset_right)).symm
      let P' := symmExchange P₁ e f
      have hP'1_leg0 : P'.1 ∩ F.leg i₀ = {f} := by
        ext x
        simp only [P', symmExchange_fst, mem_inter_iff, mem_insert_iff, mem_sdiff,
          mem_singleton_iff]
        refine ⟨fun ⟨h, hxleg⟩ ↦ h.elim id fun ⟨hxP, hxe⟩ ↦
          False.elim (hxe (mem_singleton_iff.mp (hP₁e ▸ ⟨hxP, hxleg⟩))), ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, hfleg⟩
      have hP'2_leg0 : P'.2 ∩ F.leg i₀ = {e} := by
        ext x
        simp only [P', symmExchange_snd, mem_inter_iff, mem_insert_iff, mem_sdiff,
          mem_singleton_iff]
        refine ⟨fun ⟨h, hxleg⟩ ↦ h.elim id fun ⟨hxP, hxf⟩ ↦
          False.elim (hxf (mem_singleton_iff.mp (hP₁f ▸ ⟨hxP, hxleg⟩))), ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, heleg⟩
      have hP'1_other : ∀ j ≠ i₀, P'.1 ∩ F.leg j = P₁.1 ∩ F.leg j := fun j hj ↦ by
        ext x
        simp only [P', symmExchange_fst, mem_inter_iff, mem_insert_iff, mem_sdiff,
          mem_singleton_iff]
        exact and_congr_left fun hxj ↦
          ⟨fun h ↦ h.elim (fun hxf ↦ False.elim (hj (F.mem_leg_inj (hxf ▸ hxj) hfleg))) And.left,
            fun hxP ↦ Or.inr ⟨hxP, fun hxe ↦ hj (F.mem_leg_inj (hxe ▸ hxj) heleg)⟩⟩
      have hP'2_other : ∀ j ≠ i₀, P'.2 ∩ F.leg j = P₁.2 ∩ F.leg j := fun j hj ↦ by
        ext x
        simp only [P', symmExchange_snd, mem_inter_iff, mem_insert_iff, mem_sdiff,
          mem_singleton_iff]
        exact and_congr_left fun hxj ↦
          ⟨fun h ↦ h.elim (fun hxe ↦ False.elim (hj (F.mem_leg_inj (hxe ▸ hxj) heleg))) And.left,
            fun hxP ↦ Or.inr ⟨hxP, fun hxf ↦ hj (F.mem_leg_inj (hxf ▸ hxj) hfleg)⟩⟩
      have ht_ne_e : F.tip ≠ e := fun h ↦ F.tip_notMem_leg i₀ (h ▸ heleg)
      have ht_ne_f : F.tip ≠ f := fun h ↦ F.tip_notMem_leg i₀ (h ▸ hfleg)
      have hP'1_sub : P'.1 ⊆ F.ground := insert_subset (hM.ground_eq ▸ hP₁.subset_ground_snd hfP₁)
        (sdiff_subset.trans (hM.ground_eq ▸ hP₁.subset_ground_fst))
      have hP'2_sub : P'.2 ⊆ F.ground := insert_subset (hM.ground_eq ▸ hP₁.subset_ground_fst heP₁)
        (sdiff_subset.trans (hM.ground_eq ▸ hP₁.subset_ground_snd))
      have ht1 : F.tip ∈ P'.1 ↔ F.tip ∈ P₁.1 := by
        simp only [P', symmExchange_fst, mem_insert_iff, mem_sdiff, mem_singleton_iff, ht_ne_e,
          ht_ne_f, false_or, not_false_eq_true, and_true]
      have ht2 : F.tip ∈ P'.2 ↔ F.tip ∈ P₁.2 := by
        simp only [P', symmExchange_snd, mem_insert_iff, mem_sdiff, mem_singleton_iff, ht_ne_e,
          ht_ne_f, false_or, not_false_eq_true, and_true]
      obtain ⟨hB'1, hn'1⟩ := hM.isBase_of_same_leg_ncard hP₁.isBase_fst hP₁n1 hP'1_sub ht1
        (fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; rw [hP'1_leg0, hP₁e, ncard_singleton, ncard_singleton]
          · rw [hP'1_other j hj])
      obtain ⟨hB'2, hn'2⟩ := hM.isBase_of_same_leg_ncard hP₁.isBase_snd hP₁n2 hP'2_sub ht2
        (fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; rw [hP'2_leg0, hP₁f, ncard_singleton, ncard_singleton]
          · rw [hP'2_other j hj])
      have hfeas : IsFeasibleExchange M P₁ e f :=
        ⟨⟨heP₁, hP₁.disjoint.notMem_of_mem_left heP₁⟩,
          ⟨hfP₁, hP₁.disjoint.notMem_of_mem_right hfP₁⟩, hB'1, hB'2⟩
      have hP'BP : IsBasisPair M P' := hfeas.isBasisPair_symmExchange hP₁
      refine ⟨P', seq₁ ++ [(e, f)], hP'BP, hn'1, hn'2,
        hmono₁.append (IsStrictlyMonotoneSeq.single hP₁ hfeas ⟨heP₁, heT1⟩ ⟨hfP₁, hfT1⟩),
        fun i hi ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact ⟨hP'1_leg0.trans hT1f.symm, hP'2_leg0.trans hT2e.symm⟩
        · have hne_i : i ≠ i₀ := fun h ↦ hi₀S (h ▸ hiS)
          exact ⟨(hP'1_other i hne_i).trans (hagree₁ i hiS).1,
            (hP'2_other i hne_i).trans (hagree₁ i hiS).2⟩
      · have hxnot0 : x ∉ F.leg i₀ := fun hx0 ↦
          hx (mem_iUnion₂_of_mem (Finset.mem_insert_self i₀ S) hx0)
        have hxnotS : x ∉ ⋃ i ∈ S, F.leg i := fun hxS ↦
          hx (mem_iUnion₂_of_mem (Finset.mem_insert_of_mem
            (mem_iUnion₂.mp hxS).choose_spec.1) (mem_iUnion₂.mp hxS).choose_spec.2)
        have hxe : x ≠ e := fun h ↦ hxnot0 (h ▸ heleg)
        have hxf : x ≠ f := fun h ↦ hxnot0 (h ▸ hfleg)
        exact ⟨(by simp [P', hxe, hxf] : x ∈ P'.1 ↔ x ∈ P₁.1).trans (hout₁ x hxnotS).1,
          (by simp [P', hxe, hxf] : x ∈ P'.2 ↔ x ∈ P₁.2).trans (hout₁ x hxnotS).2⟩
      · have hxnot0 : x ∉ F.leg i₀ := fun hx0 ↦
          hx (mem_iUnion₂_of_mem (Finset.mem_insert_self i₀ S) hx0)
        have hxnotS : x ∉ ⋃ i ∈ S, F.leg i := fun hxS ↦
          hx (mem_iUnion₂_of_mem (Finset.mem_insert_of_mem
            (mem_iUnion₂.mp hxS).choose_spec.1) (mem_iUnion₂.mp hxS).choose_spec.2)
        have hex : e ≠ x := fun h ↦ hxnot0 (h ▸ heleg)
        have hfx : f ≠ x := fun h ↦ hxnot0 (h ▸ hfleg)
        rw [elemUseCount_append, hcnt₁ x hxnotS, zero_add,
          elemUseCount_cons_of_ne (p := (e, f)) hex hfx, elemUseCount_nil]

/-- If a valid exchange sequence `seq` from `P₁` to `P₂` on a spike `M` uses `u ∈ P₁.1 ∪ P₁.2` at
most twice, does not use `v ∈ P₁.1 ∪ P₁.2` (`u ≠ v`), uses every other element at most once, and
satisfies `w u ≤ w v`, then `seq` has length at most `r`, total weight at most
`setWeight w (P₁.1 ∪ P₁.2)`, and element usage count at most `2`. -/
theorem IsSpikeWith.exists_isExchangeSeq_of_one_twice_one_unused {M : Matroid α}
    {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ} {P₁ P₂ : Set α × Set α}
    {seq : List (α × α)} {u v : α} (hM : IsSpikeWith M r F C₃)
    (hseq : IsExchangeSeq M P₁ seq P₂) (hu : u ∈ P₁.1 ∪ P₁.2) (hv : v ∈ P₁.1 ∪ P₁.2)
    (huv : u ≠ v) (hu2 : elemUseCount seq u ≤ 2) (hv0 : elemUseCount seq v = 0)
    (hrest : ∀ x, x ≠ u → elemUseCount seq x ≤ 1)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) (hwuv : w u ≤ w v) :
    ∃ s, IsExchangeSeq M P₁ s P₂ ∧ s.length ≤ r ∧
      seqWeight w s ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount s x ≤ 2 := by
  classical
  have _ := hM.rankFinite
  let U := P₁.1 ∪ P₁.2
  have hU : U.Finite := hseq.isBasisPair_left.finite_union
  have hw_gen : ∀ w' : α → ℝ, (∀ x ∈ U, 0 ≤ w' x) → w' u ≤ w' v →
      seqWeight w' seq ≤ setWeight w' U := fun w' hw' hwuv' ↦ by
    rw [seqWeight_eq_finsum_elemUseCount w' hseq, setWeight_def,
      ← finsum_mem_add_sdiff (pair_subset hu hv) hU,
      ← finsum_mem_add_sdiff (f := w') (pair_subset hu hv) hU,
      finsum_mem_pair huv, finsum_mem_pair huv, hv0, Nat.cast_zero, zero_mul, add_zero]
    have hpair : (elemUseCount seq u : ℝ) * w' u ≤ w' u + w' v := by
      have hc : (elemUseCount seq u : ℝ) ≤ 2 := by exact_mod_cast hu2
      nlinarith [hw' u hu]
    have hdiff : (∑ᶠ x ∈ U \ {u, v}, (elemUseCount seq x : ℝ) * w' x) ≤
        ∑ᶠ x ∈ U \ {u, v}, w' x := by
      rw [← sub_nonneg, ← finsum_mem_sub_distrib _ _ hU.sdiff]
      refine finsum_mem_induction (0 ≤ ·) le_rfl (fun _ _ ↦ add_nonneg) fun x hx ↦ ?_
      have hc1 : (elemUseCount seq x : ℝ) ≤ 1 := by
        exact_mod_cast hrest x fun hxu ↦ hx.2 (Or.inl hxu)
      nlinarith [hw' x hx.1]
    linarith
  have hlen : seq.length ≤ r := hM.rank_eq ▸
    length_le_rank_of_seqWeight_one_le hseq (hw_gen _ (fun _ _ ↦ zero_le_one) le_rfl)
  exact ⟨seq, hseq, hlen, hw_gen w hw hwuv, fun x ↦
    if hxu : x = u then hxu ▸ hu2 else (hrest x hxu).trans (by omega)⟩

private def ExchBound (M : Matroid α) (r : ℕ) (w : α → ℝ) (P₁ P₂ : Set α × Set α) : Prop :=
  ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
    seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2

private lemma ExchBound.of_strictlyMonotone {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} {P₁ P₂ : Set α × Set α} {seq : List (α × α)} (hM : IsSpikeWith M r F C₃)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) (hm : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) :
    ExchBound M r w P₁ P₂ := by
  have _ := hM.rankFinite
  exact ⟨seq, hm.isExchangeSeq, hM.rank_eq ▸ hm.length_le_rank,
    hm.seqWeight_le_setWeight_union hw, hm.elemUseCount_le_two⟩

private lemma ExchBound.symm {M : Matroid α} {w : α → ℝ} {P₁ P₂ : Set α × Set α}
    (hc : AreCompatible P₁ P₂) (h : ExchBound M r w P₂ P₁) : ExchBound M r w P₁ P₂ := by
  obtain ⟨seq, hseq, hlen, hw, hcnt⟩ := h
  have heq : P₁.1 ∪ P₁.2 = P₂.1 ∪ P₂.2 := hc
  exact ⟨seq.reverse.map Prod.swap, hseq.reverse, by simpa using hlen,
    by rw [heq]; simpa using hw, fun x ↦ by simpa using hcnt x⟩

private lemma ExchBound.of_swap_colors {M : Matroid α} {w : α → ℝ} {P₁ P₂ : Set α × Set α}
    (h : ExchBound M r w (P₁.2, P₁.1) (P₂.2, P₂.1)) : ExchBound M r w P₁ P₂ := by
  obtain ⟨seq, hseq, hlen, hw, hcnt⟩ := h
  refine ⟨seq.map Prod.swap, ?_, by simpa using hlen,
    by simpa [union_comm P₁.2 P₁.1] using hw, fun x ↦ by simpa using hcnt x⟩
  simpa using hseq.swap_colors

end ExchangeHelpers

/-! ### 2. Basis characterization and complementary basis pairs missing the tip -/

section MissingTipBases

variable {α : Type*} {r : ℕ}

private lemma ncard_inter_leg_le_one_of_not_subset_local (F : SpikeFrame α r) {X : Set α}
    {i : Fin r} (hnot : ¬ F.leg i ⊆ X) : (X ∩ F.leg i).ncard ≤ 1 := by
  have hlt := ncard_lt_ncard ((inter_subset_right : X ∩ F.leg i ⊆ F.leg i).ssubset_of_ne fun heq ↦
    hnot (heq ▸ inter_subset_left)) (F.leg_finite i)
  rw [F.ncard_leg] at hlt
  omega

private lemma ncard_eq_r_of_full_miss_split (F : SpikeFrame α r) (hr : 3 ≤ r) {Z : Set α}
    {k ℓ : Fin r} (hkℓ : k ≠ ℓ) (hsub : Z ⊆ F.ground \ {F.tip}) (hk : F.leg k ⊆ Z)
    (hℓ : Disjoint (F.leg ℓ) Z) (hsplit : ∀ i : Fin r, i ≠ k → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) :
    Z.ncard = r := by
  classical
  have hZt : F.tip ∉ Z := fun ht ↦ (hsub ht).2 rfl
  have hsum := F.ncard_sdiff_tip_eq_sum_leg (hsub.trans sdiff_subset)
  rw [sdiff_singleton_eq_self hZt] at hsum
  have hk2 : (Z ∩ F.leg k).ncard = 2 := by
    rw [inter_eq_self_of_subset_right hk, F.ncard_leg]
  have hℓ0 : (Z ∩ F.leg ℓ).ncard = 0 := by
    rw [hℓ.symm.inter_eq, ncard_empty]
  have hℓ_mem : ℓ ∈ (Finset.univ : Finset (Fin r)).erase k :=
    Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ hℓ_mem, hk2, hℓ0, zero_add] at hsum
  have hrest : ∑ i ∈ (Finset.univ.erase k).erase ℓ, (Z ∩ F.leg i).ncard = r - 2 := by
    have hcongr : ∑ i ∈ (Finset.univ.erase k).erase ℓ, (Z ∩ F.leg i).ncard =
        ∑ _ ∈ (Finset.univ.erase k).erase ℓ, 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hiℓ, hik⟩ := Finset.mem_erase.mp hi
        exact hsplit i (Finset.mem_erase.mp hik).1 hiℓ
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hℓ_mem,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  omega

/-- A subset `Z ⊆ F.ground \ {F.tip}` is a basis of a spike `(F, C₃)` if and only if either `Z`
contains one full leg `F.leg k`, misses another leg `F.leg ℓ` (`k ≠ ℓ`), and meets every remaining
leg in one element (non-transversal basis), or `Z` is a transversal leg set not belonging to `C₃`
(transversal basis). -/
theorem IsSpikeWith.isBase_sdiff_tip_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Z : Set α} (hZsub : Z ⊆ F.ground \ {F.tip}) :
    M.IsBase Z ↔
      (∃ k ℓ : Fin r, k ≠ ℓ ∧ F.leg k ⊆ Z ∧ Disjoint (F.leg ℓ) Z ∧
        ∀ i : Fin r, i ≠ k → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.IsTransversalLegSet Z ∧ Z ∉ C₃) := by
  classical
  have hr := hM.three_le
  refine ⟨fun hZ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hZind, hZcard⟩ := hM.isBase_iff.mp hZ
    have hZt : F.tip ∉ Z := fun ht ↦ (hZsub ht).2 rfl
    have hsum : ∑ i : Fin r, (Z ∩ F.leg i).ncard = r := by
      have h := F.ncard_sdiff_tip_eq_sum_leg (hZsub.trans sdiff_subset)
      rw [sdiff_singleton_eq_self hZt, hZcard] at h
      exact h.symm
    by_cases hex : ∃ k : Fin r, F.leg k ⊆ Z
    · obtain ⟨k, hk⟩ := hex
      have hle1 : ∀ m : Fin r, m ≠ k → (Z ∩ F.leg m).ncard ≤ 1 := fun m hmk ↦
        ncard_inter_leg_le_one_of_not_subset_local F fun hm ↦
          hZind.2.2 _ (Or.inl (Or.inr ⟨k, m, hmk.symm, rfl⟩)) (union_subset hk hm)
      have hk2 : (Z ∩ F.leg k).ncard = 2 := by
        rw [inter_eq_self_of_subset_right hk, F.ncard_leg]
      set s₁ : Finset (Fin r) := Finset.univ.erase k
      have hs₁_card : s₁.card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hs₁_sum : ∑ i ∈ s₁, (Z ∩ F.leg i).ncard = r - 2 := by
        have h : (Z ∩ F.leg k).ncard + ∑ i ∈ s₁, (Z ∩ F.leg i).ncard =
            ∑ i : Fin r, (Z ∩ F.leg i).ncard :=
          Finset.add_sum_erase Finset.univ (fun i ↦ (Z ∩ F.leg i).ncard) (Finset.mem_univ k)
        omega
      have hex_zero : ∃ ℓ ∈ s₁, (Z ∩ F.leg ℓ).ncard = 0 := by
        by_contra! hpos
        have hge : ∑ _ ∈ s₁, 1 ≤ ∑ i ∈ s₁, (Z ∩ F.leg i).ncard :=
          Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (hpos i hi)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hs₁_card, hs₁_sum] at hge
        omega
      obtain ⟨ℓ, hℓs₁, hℓ0⟩ := hex_zero
      have hkℓ : k ≠ ℓ := (Finset.mem_erase.mp hℓs₁).1.symm
      have hℓ_empty : Z ∩ F.leg ℓ = ∅ :=
        (ncard_eq_zero ((F.leg_finite ℓ).subset inter_subset_right)).mp hℓ0
      have hdjℓ : Disjoint (F.leg ℓ) Z :=
        disjoint_iff_inter_eq_empty.mpr (inter_comm Z (F.leg ℓ) ▸ hℓ_empty)
      set s₂ : Finset (Fin r) := s₁.erase ℓ
      have hs₂_card : s₂.card = r - 2 := by
        rw [Finset.card_erase_of_mem hℓs₁, hs₁_card]
        omega
      have hs₂_sum : ∑ i ∈ s₂, (Z ∩ F.leg i).ncard = s₂.card := by
        have h : (Z ∩ F.leg ℓ).ncard + ∑ i ∈ s₂, (Z ∩ F.leg i).ncard =
            ∑ i ∈ s₁, (Z ∩ F.leg i).ncard :=
          Finset.add_sum_erase s₁ (fun i ↦ (Z ∩ F.leg i).ncard) hℓs₁
        omega
      have hall1 := sum_eq_card_imp_eq_one
        (fun i hi ↦ hle1 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1) hs₂_sum
      exact Or.inl ⟨k, ℓ, hkℓ, hk, hdjℓ, fun i hik hiℓ ↦
        hall1 i (Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩)⟩
    · push Not at hex
      have hall1 := sum_eq_card_imp_eq_one
        (s := Finset.univ) (fun i _ ↦ ncard_inter_leg_le_one_of_not_subset_local F (hex i))
        (by rw [hsum, Finset.card_univ, Fintype.card_fin])
      have htr : F.IsTransversalLegSet Z :=
        ⟨hZsub.trans sdiff_subset, hZcard, fun i ↦ hall1 i (Finset.mem_univ i)⟩
      exact Or.inr ⟨htr, (hM.isBase_iff_of_isTransversalLegSet htr).mp hZ⟩
  · rcases h with ⟨k, ℓ, hkℓ, hk, hℓ, hsplit⟩ | ⟨htr, hnot⟩
    · exact isBase_full_leg_miss_leg hM hZsub
        (ncard_eq_r_of_full_miss_split F hr hkℓ hZsub hk hℓ hsplit) hℓ hsplit
    · exact (hM.isBase_iff_of_isTransversalLegSet htr).mpr hnot

private lemma inter_leg_union_of_sdiff_tip (F : SpikeFrame α r) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (i : Fin r) :
    (Q.1 ∩ F.leg i) ∪ (Q.2 ∩ F.leg i) = F.leg i := by
  rw [← union_inter_distrib_right, hU]
  exact inter_eq_self_of_subset_right
    (subset_sdiff_singleton (F.leg_subset_ground i) (F.tip_notMem_leg i))

private lemma ncard_inter_leg_add_of_sdiff_tip (F : SpikeFrame α r) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (hdj : Disjoint Q.1 Q.2) (i : Fin r) :
    (Q.1 ∩ F.leg i).ncard + (Q.2 ∩ F.leg i).ncard = 2 := by
  have h := ncard_union_eq (hdj.mono inter_subset_left inter_subset_left)
    ((F.leg_finite i).subset inter_subset_right) ((F.leg_finite i).subset inter_subset_right)
  rw [inter_leg_union_of_sdiff_tip F hU i, F.ncard_leg] at h
  exact h.symm

private lemma leg_subset_snd_iff_disjoint_fst (F : SpikeFrame α r) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (hdj : Disjoint Q.1 Q.2) (i : Fin r) :
    F.leg i ⊆ Q.2 ↔ Disjoint (F.leg i) Q.1 := by
  refine ⟨fun hsub ↦ disjoint_left.mpr fun x hxi hx1 ↦ hdj.notMem_of_mem_left hx1 (hsub hxi),
    fun hdis x hxi ↦ ?_⟩
  have hxU : x ∈ Q.1 ∪ Q.2 :=
    hU.symm ▸ ⟨F.leg_subset_ground i hxi, fun ht ↦ F.tip_notMem_leg i (ht ▸ hxi)⟩
  exact hxU.resolve_left (hdis.notMem_of_mem_left hxi)

private lemma leg_subset_fst_iff_disjoint_snd (F : SpikeFrame α r) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (hdj : Disjoint Q.1 Q.2) (i : Fin r) :
    F.leg i ⊆ Q.1 ↔ Disjoint (F.leg i) Q.2 :=
  leg_subset_snd_iff_disjoint_fst F (Q := (Q.2, Q.1)) (union_comm Q.1 Q.2 ▸ hU) hdj.symm i

private lemma exists_pair_of_ncard_inter_leg_eq_one (F : SpikeFrame α r) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (hdj : Disjoint Q.1 Q.2) {i : Fin r}
    (h1 : (Q.1 ∩ F.leg i).ncard = 1) :
    ∃ e f, e ∈ Q.1 ∧ f ∈ Q.2 ∧ e ∈ F.leg i ∧ f ∈ F.leg i ∧ e ≠ f ∧
      Q.1 ∩ F.leg i = {e} ∧ Q.2 ∩ F.leg i = {f} ∧ F.leg i = {e, f} := by
  have h2 : (Q.2 ∩ F.leg i).ncard = 1 := by
    have h := ncard_inter_leg_add_of_sdiff_tip F hU hdj i
    omega
  obtain ⟨e, he1, heleg⟩ := nonempty_of_ncard_ne_zero (by rw [h1]; exact one_ne_zero)
  obtain ⟨f, hf2, hfleg⟩ := nonempty_of_ncard_ne_zero (by rw [h2]; exact one_ne_zero)
  have hQe : Q.1 ∩ F.leg i = {e} := (eq_of_subset_of_ncard_le
    (singleton_subset_iff.mpr (⟨he1, heleg⟩ : e ∈ Q.1 ∩ F.leg i))
    (by rw [h1, ncard_singleton]) ((F.leg_finite i).subset inter_subset_right)).symm
  have hQf : Q.2 ∩ F.leg i = {f} := (eq_of_subset_of_ncard_le
    (singleton_subset_iff.mpr (⟨hf2, hfleg⟩ : f ∈ Q.2 ∩ F.leg i))
    (by rw [h2, ncard_singleton]) ((F.leg_finite i).subset inter_subset_right)).symm
  have hne : e ≠ f := fun h ↦ hdj.notMem_of_mem_left he1 (h ▸ hf2)
  have hleg_eq : F.leg i = {e, f} := by
    rw [← inter_leg_union_of_sdiff_tip F hU i, hQe, hQf, singleton_union]
  exact ⟨e, f, he1, hf2, heleg, hfleg, hne, hQe, hQf, hleg_eq⟩

private lemma isBasisPair_of_full_legs {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.tip}) (hdj : Disjoint Q.1 Q.2) {k ℓ : Fin r}
    (hkℓ : k ≠ ℓ) (hk : F.leg k ⊆ Q.1) (hℓ : F.leg ℓ ⊆ Q.2)
    (hsplit : ∀ i : Fin r, i ≠ k → i ≠ ℓ → (Q.1 ∩ F.leg i).ncard = 1) :
    IsBasisPair M Q ∧ ¬ F.IsTransversalLegSet Q.1 ∧ ¬ F.IsTransversalLegSet Q.2 := by
  have hsub1 : Q.1 ⊆ F.ground \ {F.tip} := subset_union_left.trans hU.le
  have hsub2 : Q.2 ⊆ F.ground \ {F.tip} := subset_union_right.trans hU.le
  have hmiss1 : Disjoint (F.leg ℓ) Q.1 := (leg_subset_snd_iff_disjoint_fst F hU hdj ℓ).mp hℓ
  have hmiss2 : Disjoint (F.leg k) Q.2 := (leg_subset_fst_iff_disjoint_snd F hU hdj k).mp hk
  have hsplit2 : ∀ i : Fin r, i ≠ ℓ → i ≠ k → (Q.2 ∩ F.leg i).ncard = 1 := fun i hiℓ hik ↦ by
    have hsum := ncard_inter_leg_add_of_sdiff_tip F hU hdj i
    have h1 := hsplit i hik hiℓ
    omega
  have hB1 : M.IsBase Q.1 := (hM.isBase_sdiff_tip_iff hsub1).mpr
    (Or.inl ⟨k, ℓ, hkℓ, hk, hmiss1, hsplit⟩)
  have hB2 : M.IsBase Q.2 := (hM.isBase_sdiff_tip_iff hsub2).mpr
    (Or.inl ⟨ℓ, k, hkℓ.symm, hℓ, hmiss2, hsplit2⟩)
  exact ⟨⟨hB1, hB2, hdj⟩, not_isTransversalLegSet_of_disjoint_leg F hmiss1,
    not_isTransversalLegSet_of_disjoint_leg F hmiss2⟩

private lemma union_eq_sdiff_tip_of_notMem {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {P : Set α × Set α} (hP : IsBasisPair M P)
    (ht : F.tip ∉ P.1 ∪ P.2) : P.1 ∪ P.2 = F.ground \ {F.tip} := by
  rw [← hM.ground_eq]
  exact hM.union_eq_ground_sdiff_of_notMem hP (hM.ground_eq ▸ F.tip_mem_ground) ht

/-- For any disjoint basis pair `P` of a spike missing the tip `F.tip`, `P.1` is a transversal leg
set if and only if `P.2` is a transversal leg set. -/
theorem IsSpikeWith.isTransversalLegSet_fst_iff_snd_of_notMem_tip {M : Matroid α}
    {F : SpikeFrame α r} {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P : Set α × Set α}
    (hP : IsBasisPair M P) (ht : F.tip ∉ P.1 ∪ P.2) :
    F.IsTransversalLegSet P.1 ↔ F.IsTransversalLegSet P.2 := by
  have hU := union_eq_sdiff_tip_of_notMem hM hP ht
  refine ⟨fun h1 ↦ ⟨hM.ground_eq ▸ hP.subset_ground_snd, hM.rank_eq ▸ hP.ncard_snd, fun i ↦ ?_⟩,
    fun h2 ↦ ⟨hM.ground_eq ▸ hP.subset_ground_fst, hM.rank_eq ▸ hP.ncard_fst, fun i ↦ ?_⟩⟩
  · have hsum := ncard_inter_leg_add_of_sdiff_tip F hU hP.disjoint i
    have hi := h1.ncard_inter_leg i
    omega
  · have hsum := ncard_inter_leg_add_of_sdiff_tip F hU hP.disjoint i
    have hi := h2.ncard_inter_leg i
    omega

private lemma exists_full_legs_of_not_transversal {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P : Set α × Set α} (hP : IsBasisPair M P)
    (ht : F.tip ∉ P.1 ∪ P.2) (hn : ¬ F.IsTransversalLegSet P.1) :
    ∃ k ℓ : Fin r, k ≠ ℓ ∧ F.leg k ⊆ P.1 ∧ F.leg ℓ ⊆ P.2 ∧
      ∀ i : Fin r, i ≠ k → i ≠ ℓ → (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1 := by
  have hU := union_eq_sdiff_tip_of_notMem hM hP ht
  have hsub1 : P.1 ⊆ F.ground \ {F.tip} := subset_union_left.trans hU.le
  rcases (hM.isBase_sdiff_tip_iff hsub1).mp hP.isBase_fst with
    ⟨k, ℓ, hkℓ, hk, hmiss, hsplit⟩ | ⟨htr, _⟩
  · refine ⟨k, ℓ, hkℓ, hk, (leg_subset_snd_iff_disjoint_fst F hU hP.disjoint ℓ).mpr hmiss,
      fun i hik hiℓ ↦ ⟨hsplit i hik hiℓ, ?_⟩⟩
    have hsum := ncard_inter_leg_add_of_sdiff_tip F hU hP.disjoint i
    have h1 := hsplit i hik hiℓ
    omega
  · exact False.elim (hn htr)

private lemma split_of_full_legs {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {P : Set α × Set α} (hP : IsBasisPair M P)
    (ht : F.tip ∉ P.1 ∪ P.2) {k ℓ : Fin r} (hkℓ : k ≠ ℓ)
    (hk : F.leg k ⊆ P.1) (hℓ : F.leg ℓ ⊆ P.2) :
    ∀ i : Fin r, i ≠ k → i ≠ ℓ → (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1 := by
  have hU := union_eq_sdiff_tip_of_notMem hM hP ht
  have hmiss : Disjoint (F.leg ℓ) P.1 := (leg_subset_snd_iff_disjoint_fst F hU hP.disjoint ℓ).mp hℓ
  obtain ⟨k', ℓ', _, hk', hℓ', hsplit'⟩ := exists_full_legs_of_not_transversal hM hP ht
    (not_isTransversalLegSet_of_disjoint_leg F hmiss)
  have hkk' : k' = k := by
    by_contra hne
    by_cases hk'ℓ : k' = ℓ
    · subst hk'ℓ
      exact hP.disjoint.notMem_of_mem_left (hk' (F.legX_mem_leg k')) (hℓ (F.legX_mem_leg k'))
    · have hk_ne_ℓ' : k ≠ ℓ' := fun h ↦
        hP.disjoint.notMem_of_mem_left (hk (F.legX_mem_leg k)) (hℓ' (h ▸ F.legX_mem_leg k))
      have h1 := (hsplit' k (Ne.symm hne) hk_ne_ℓ').1
      rw [inter_eq_self_of_subset_right hk, F.ncard_leg] at h1
      omega
  have hℓℓ' : ℓ' = ℓ := by
    by_contra hne
    by_cases hℓ'k : ℓ' = k
    · subst hℓ'k
      exact hP.disjoint.notMem_of_mem_left (hk (F.legX_mem_leg ℓ')) (hℓ' (F.legX_mem_leg ℓ'))
    · have h2 := (hsplit' ℓ (hkk' ▸ hkℓ.symm) (Ne.symm hne)).2
      rw [inter_eq_self_of_subset_right hℓ, F.ncard_leg] at h2
      omega
  subst hkk'; subst hℓℓ'
  exact hsplit'

end MissingTipBases

/-! ### 3. Weighted exchange sequence construction missing the tip -/

section MissingTipExchange

variable {α : Type*} {r : ℕ}

private lemma insert_sdiff_inter_leg_of_ne (F : SpikeFrame α r) (X : Set α) {e f : α}
    {a b j : Fin r} (he : e ∈ F.leg a) (hf : f ∈ F.leg b) (hja : j ≠ a) (hjb : j ≠ b) :
    insert f (X \ {e}) ∩ F.leg j = X ∩ F.leg j := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact and_congr_left fun hxj ↦
    ⟨fun h ↦ h.elim (fun hxf ↦ False.elim (hjb (F.mem_leg_inj (hxf ▸ hxj) hf))) And.left,
      fun hxX ↦ Or.inr ⟨hxX, fun hxe ↦ hja (F.mem_leg_inj (hxe ▸ hxj) he)⟩⟩

private lemma insert_sdiff_inter_leg_left (F : SpikeFrame α r) (X : Set α) {e f : α}
    {a b : Fin r} (hf : f ∈ F.leg b) (hab : a ≠ b) :
    insert f (X \ {e}) ∩ F.leg a = (X ∩ F.leg a) \ {e} := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨h, hxa⟩ ↦ h.elim (fun hxf ↦ False.elim (hab (F.mem_leg_inj (hxf ▸ hxa) hf)))
      fun ⟨hxX, hxe⟩ ↦ ⟨⟨hxX, hxa⟩, hxe⟩,
    fun ⟨⟨hxX, hxa⟩, hxe⟩ ↦ ⟨Or.inr ⟨hxX, hxe⟩, hxa⟩⟩

private lemma insert_sdiff_inter_leg_right (F : SpikeFrame α r) (X : Set α) {e f : α}
    {a b : Fin r} (he : e ∈ F.leg a) (hf : f ∈ F.leg b) (hab : a ≠ b) :
    insert f (X \ {e}) ∩ F.leg b = insert f (X ∩ F.leg b) := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  refine ⟨fun ⟨h, hxb⟩ ↦ h.elim Or.inl fun ⟨hxX, _⟩ ↦ Or.inr ⟨hxX, hxb⟩, ?_⟩
  rintro (rfl | ⟨hxX, hxb⟩)
  · exact ⟨Or.inl rfl, hf⟩
  · exact ⟨Or.inr ⟨hxX, fun hxe ↦ hab.symm (F.mem_leg_inj (hxe ▸ hxb) he)⟩, hxb⟩

private lemma eq_of_sdiff_tip_and_inter_leg (F : SpikeFrame α r) {X Y : Set α}
    (hX : X ⊆ F.ground \ {F.tip}) (hY : Y ⊆ F.ground \ {F.tip})
    (hleg : ∀ i : Fin r, X ∩ F.leg i = Y ∩ F.leg i) : X = Y :=
  F.eq_of_tip_and_inter_leg (hX.trans sdiff_subset) (hY.trans sdiff_subset)
    (iff_of_false (fun ht ↦ (hX ht).2 rfl) (fun ht ↦ (hY ht).2 rfl)) hleg

private lemma pair_eq_of_fst_eq {P Q : Set α × Set α} (hdjP : Disjoint P.1 P.2)
    (hdjQ : Disjoint Q.1 Q.2) (hc : AreCompatible P Q) (h1 : P.1 = Q.1) : P = Q := by
  refine Prod.ext h1 ?_
  have hU : P.1 ∪ P.2 = Q.1 ∪ Q.2 := hc
  calc
    P.2 = (P.1 ∪ P.2) \ P.1 := by rw [union_sdiff_left, hdjP.sdiff_eq_right]
    _ = (Q.1 ∪ Q.2) \ Q.1 := by rw [hU, h1]
    _ = Q.2 := by rw [union_sdiff_left, hdjQ.sdiff_eq_right]

private lemma symmExchange_partition_sdiff_tip (F : SpikeFrame α r) {P : Set α × Set α}
    (hU : P.1 ∪ P.2 = F.ground \ {F.tip}) (hdj : Disjoint P.1 P.2) {e f : α}
    (he : e ∈ P.1) (hf : f ∈ P.2) :
    (symmExchange P e f).1 ∪ (symmExchange P e f).2 = F.ground \ {F.tip} ∧
      Disjoint (symmExchange P e f).1 (symmExchange P e f).2 := by
  have he2 : e ∉ P.2 := hdj.notMem_of_mem_left he
  have hf1 : f ∉ P.1 := hdj.notMem_of_mem_right hf
  have hne : e ≠ f := fun h ↦ hf1 (h ▸ he)
  refine ⟨?_, disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  · rw [← hU]
    ext x
    simp only [symmExchange_fst, symmExchange_snd, mem_union, mem_insert_iff, mem_sdiff,
      mem_singleton_iff]
    grind
  · simp only [symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
      mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | ⟨hxP1, hxe⟩
    · exact hx2.elim (fun hfe ↦ hne hfe.symm) (fun ⟨_, hff⟩ ↦ hff rfl)
    · exact hx2.elim hxe fun ⟨hxP2, _⟩ ↦ hdj.notMem_of_mem_left hxP1 hxP2

/-- Strictly monotone sequence when `P₁` and `P₂` share the same full red leg `k`. -/
private lemma same_red_leg {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁)
    (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) (ht : F.tip ∉ P₁.1 ∪ P₁.2)
    {k ℓ₁ ℓ₂ : Fin r} (hk₁ : k ≠ ℓ₁) (hk₂ : k ≠ ℓ₂)
    (hkP₁ : F.leg k ⊆ P₁.1) (hℓ₁P₁ : F.leg ℓ₁ ⊆ P₁.2)
    (hkP₂ : F.leg k ⊆ P₂.1) (hℓ₂P₂ : F.leg ℓ₂ ⊆ P₂.2) :
    ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ := by
  classical
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have ht₂ : F.tip ∉ P₂.1 ∪ P₂.2 := hc ▸ ht
  have hU₂ := union_eq_sdiff_tip_of_notMem hM hP₂ ht₂
  have hsp₁ := split_of_full_legs hM hP₁ ht hk₁ hkP₁ hℓ₁P₁
  have hsp₂ := split_of_full_legs hM hP₂ ht₂ hk₂ hkP₂ hℓ₂P₂
  have hn₁_1 := not_isTransversalLegSet_of_disjoint_leg F
    ((leg_subset_snd_iff_disjoint_fst F hU₁ hP₁.disjoint ℓ₁).mp hℓ₁P₁)
  have hn₁_2 := not_isTransversalLegSet_of_disjoint_leg F
    ((leg_subset_fst_iff_disjoint_snd F hU₁ hP₁.disjoint k).mp hkP₁)
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    let S : Finset (Fin r) := (Finset.univ.erase k).erase ℓ₁
    obtain ⟨P', seq, hP', _, _, hmono, hagree, hout, _⟩ :=
      hM.exists_legSwap_strictlyMonotoneSeq hP₁ hc hn₁_1 hn₁_2 S
        (fun i hi ↦ hsp₁ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          (Finset.mem_erase.mp hi).1)
        (fun i hi ↦ hsp₂ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          (Finset.mem_erase.mp hi).1)
    have hc' : AreCompatible P' P₂ := hmono.isExchangeSeq.areCompatible.symm.trans hc
    have hU' : P'.1 ∪ P'.2 = F.ground \ {F.tip} := Eq.trans hc' hU₂
    have hP'eq : P' = P₂ := pair_eq_of_fst_eq hP'.disjoint hP₂.disjoint hc' <|
      eq_of_sdiff_tip_and_inter_leg F (subset_union_left.trans hU'.le)
        (subset_union_left.trans hU₂.le) fun i ↦ by
          by_cases hik : i = k
          · subst hik
            have hnot : ∀ x ∈ F.leg i, x ∉ ⋃ j ∈ S, F.leg j := fun x hx hm ↦ by
              obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hm
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hjS)).1
                (F.mem_leg_inj hxj hx)
            have heq : P'.1 ∩ F.leg i = P₁.1 ∩ F.leg i := by
              ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).1
            rw [heq, inter_eq_self_of_subset_right hkP₁, inter_eq_self_of_subset_right hkP₂]
          · by_cases hiℓ : i = ℓ₁
            · subst hiℓ
              have hnot : ∀ x ∈ F.leg i, x ∉ ⋃ j ∈ S, F.leg j := fun x hx hm ↦ by
                obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hm
                exact (Finset.mem_erase.mp hjS).1 (F.mem_leg_inj hxj hx)
              have heq : P'.1 ∩ F.leg i = P₁.1 ∩ F.leg i := by
                ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).1
              rw [heq,
                ((leg_subset_snd_iff_disjoint_fst F hU₁ hP₁.disjoint i).mp hℓ₁P₁).symm.inter_eq,
                ((leg_subset_snd_iff_disjoint_fst F hU₂ hP₂.disjoint i).mp hℓ₂P₂).symm.inter_eq]
            · exact (hagree i (Finset.mem_erase.mpr
                ⟨hiℓ, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩)).1
    exact ⟨seq, hP'eq ▸ hmono⟩
  · let S : Finset (Fin r) := ((Finset.univ.erase k).erase ℓ₁).erase ℓ₂
    obtain ⟨P', seq₁, hP', _, _, hmono₁, hagree, hout, _⟩ :=
      hM.exists_legSwap_strictlyMonotoneSeq hP₁ hc hn₁_1 hn₁_2 S
        (fun i hi ↦ by
          obtain ⟨_, hi'⟩ := Finset.mem_erase.mp hi
          obtain ⟨hiℓ₁, hik⟩ := Finset.mem_erase.mp hi'
          exact hsp₁ i (Finset.mem_erase.mp hik).1 hiℓ₁)
        (fun i hi ↦ by
          obtain ⟨hiℓ₂, hi'⟩ := Finset.mem_erase.mp hi
          obtain ⟨_, hik⟩ := Finset.mem_erase.mp hi'
          exact hsp₂ i (Finset.mem_erase.mp hik).1 hiℓ₂)
    have hc' : AreCompatible P' P₂ := hmono₁.isExchangeSeq.areCompatible.symm.trans hc
    have hU' : P'.1 ∪ P'.2 = F.ground \ {F.tip} := Eq.trans hc' hU₂
    have hnot_out : ∀ m, (m = k ∨ m = ℓ₁ ∨ m = ℓ₂) →
        P'.1 ∩ F.leg m = P₁.1 ∩ F.leg m ∧ P'.2 ∩ F.leg m = P₁.2 ∩ F.leg m := fun m hm ↦ by
      have hnot : ∀ x ∈ F.leg m, x ∉ ⋃ j ∈ S, F.leg j := fun x hx hmem ↦ by
        obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hmem
        have hjm : j = m := F.mem_leg_inj hxj hx
        subst hjm
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hjS
        rcases hm with rfl | rfl | rfl <;> tauto
      exact ⟨by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).1,
        by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).2⟩
    obtain ⟨e, _, heP', _, heleg, _, _, hP'e, _, _⟩ :=
      exists_pair_of_ncard_inter_leg_eq_one F hU' hP'.disjoint (i := ℓ₂)
        (by rw [(hnot_out ℓ₂ (Or.inr (Or.inr rfl))).1]; exact (hsp₁ ℓ₂ hk₂.symm (Ne.symm hℓ)).1)
    obtain ⟨f, _, hfP₂, _, hfleg, _, _, hP₂f, _, _⟩ :=
      exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (i := ℓ₁)
        (hsp₂ ℓ₁ hk₁.symm hℓ).1
    have hfP'2 : f ∈ P'.2 := by
      have h : f ∈ P'.2 ∩ F.leg ℓ₁ := by
        rw [(hnot_out ℓ₁ (Or.inr (Or.inl rfl))).2]; exact ⟨hℓ₁P₁ hfleg, hfleg⟩
      exact h.1
    have hfst : insert f (P'.1 \ {e}) = P₂.1 := by
      refine eq_of_sdiff_tip_and_inter_leg F
        (insert_subset (subset_union_right.trans hU'.le hfP'2)
          (sdiff_subset.trans (subset_union_left.trans hU'.le)))
        (subset_union_left.trans hU₂.le) fun i ↦ ?_
      by_cases hiℓ₂ : i = ℓ₂
      · subst hiℓ₂
        rw [insert_sdiff_inter_leg_left F P'.1 hfleg (Ne.symm hℓ), hP'e, sdiff_self,
          ((leg_subset_snd_iff_disjoint_fst F hU₂ hP₂.disjoint i).mp hℓ₂P₂).symm.inter_eq]
      · by_cases hiℓ₁ : i = ℓ₁
        · subst hiℓ₁
          have hP'0 : P'.1 ∩ F.leg i = ∅ := by
            rw [(hnot_out i (Or.inr (Or.inl rfl))).1,
              ((leg_subset_snd_iff_disjoint_fst F hU₁ hP₁.disjoint i).mp hℓ₁P₁).symm.inter_eq]
          rw [insert_sdiff_inter_leg_right F P'.1 heleg hfleg (Ne.symm hℓ), hP'0, insert_empty_eq,
            hP₂f]
        · rw [insert_sdiff_inter_leg_of_ne F P'.1 heleg hfleg hiℓ₂ hiℓ₁]
          by_cases hik : i = k
          · subst hik
            rw [(hnot_out i (Or.inl rfl)).1, inter_eq_self_of_subset_right hkP₁,
              inter_eq_self_of_subset_right hkP₂]
          · exact (hagree i (Finset.mem_erase.mpr ⟨hiℓ₂,
              Finset.mem_erase.mpr ⟨hiℓ₁, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩⟩)).1
    exact ⟨seq₁ ++ [(e, f)],
      hmono₁.append (strictlyMonotone_single_to_target hP' hP₂ hc' heP' hfP'2 hfst)⟩

/-- Strictly monotone sequence when `P₁` has full red `a`, full blue `b`, and `P₂` has full red `b`,
full blue `c` for three pairwise distinct legs `a, b, c`. -/
private lemma case_chain_three_legs {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁)
    (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) (ht : F.tip ∉ P₁.1 ∪ P₁.2)
    {a b c : Fin r} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (haP₁ : F.leg a ⊆ P₁.1) (hbP₁ : F.leg b ⊆ P₁.2)
    (hbP₂ : F.leg b ⊆ P₂.1) (hcP₂ : F.leg c ⊆ P₂.2) :
    ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ := by
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have hsp₁ := split_of_full_legs hM hP₁ ht hab haP₁ hbP₁
  obtain ⟨e, g, heP₁, hgP₁, heleg, hgleg, _, hP₁e, hP₁g, hlegc⟩ :=
    exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (hsp₁ c hac.symm hbc.symm).1
  let f := F.legX b
  have hfleg : f ∈ F.leg b := F.legX_mem_leg b
  have hfP₁ : f ∈ P₁.2 := hbP₁ hfleg
  have hfP₂ : f ∈ P₂.1 := hbP₂ hfleg
  have henotP₂ : e ∉ P₂.1 := hP₂.disjoint.notMem_of_mem_right (hcP₂ heleg)
  let Q₁ := symmExchange P₁ e f
  obtain ⟨hUQ₁, hdjQ₁⟩ := symmExchange_partition_sdiff_tip F hU₁ hP₁.disjoint heP₁ hfP₁
  have haQ₁ : F.leg a ⊆ Q₁.1 := fun x hxa ↦ Or.inr ⟨haP₁ hxa, fun hxe ↦ hac (F.mem_leg_inj hxa
    (hxe ▸ heleg))⟩
  have hcQ₁ : F.leg c ⊆ Q₁.2 := by
    rw [hlegc]
    rintro x (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hgP₁, fun hgf ↦ hbc (F.mem_leg_inj hfleg (hgf ▸ hgleg))⟩
  have hQ₁BP : IsBasisPair M Q₁ := (isBasisPair_of_full_legs hM hUQ₁ hdjQ₁ hac haQ₁ hcQ₁
    fun i hia hic ↦ by
      by_cases hib : i = b
      · subst hib
        have hP₁b0 : P₁.1 ∩ F.leg i = ∅ :=
          ((leg_subset_snd_iff_disjoint_fst F hU₁ hP₁.disjoint i).mp hbP₁).symm.inter_eq
        change (insert f (P₁.1 \ {e}) ∩ F.leg i).ncard = 1
        rw [insert_sdiff_inter_leg_right F P₁.1 heleg hfleg hbc.symm, hP₁b0, insert_empty_eq,
          ncard_singleton]
      · change (insert f (P₁.1 \ {e}) ∩ F.leg i).ncard = 1
        rw [insert_sdiff_inter_leg_of_ne F P₁.1 heleg hfleg hic hib]
        exact (hsp₁ i hia hib).1).1
  have hfeas : IsFeasibleExchange M P₁ e f :=
    ⟨⟨heP₁, hP₁.disjoint.notMem_of_mem_left heP₁⟩,
      ⟨hfP₁, hP₁.disjoint.notMem_of_mem_right hfP₁⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
  have hstep1 : IsStrictlyMonotoneSeq M P₂ P₁ [(e, f)] Q₁ :=
    IsStrictlyMonotoneSeq.single hP₁ hfeas ⟨heP₁, henotP₂⟩ ⟨hfP₁, hfP₂⟩
  have hcQ₁P₂ : AreCompatible Q₁ P₂ := hfeas.areCompatible_symmExchange.symm.trans hc
  have htQ₁_swap : F.tip ∉ Q₁.2 ∪ Q₁.1 := by
    rw [union_comm, hUQ₁]; simp
  obtain ⟨seq', hseq'⟩ := same_red_leg hM hQ₁BP.swap hP₂.swap hcQ₁P₂.swap htQ₁_swap
    hac.symm hbc.symm hcQ₁ haQ₁ hcP₂ hbP₂
  have hseq'_back := hseq'.swap_colors hP₂.swap hcQ₁P₂.swap
  exact ⟨[(e, f)] ++ seq'.map Prod.swap, hstep1.append hseq'_back⟩

/-- 3-step detour for Case 1.4b when all middle legs agree between `P₁` and `P₂` and `w b_j ≤ w r_j`
on a middle leg `j`. -/
private lemma case_opposite_legs_agree_le {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    {k ℓ j : Fin r} (hkℓ : k ≠ ℓ) (hjk : j ≠ k) (hjℓ : j ≠ ℓ)
    (hkP₁ : F.leg k ⊆ P₁.1) (hℓP₁ : F.leg ℓ ⊆ P₁.2)
    (hℓP₂ : F.leg ℓ ⊆ P₂.1) (hkP₂ : F.leg k ⊆ P₂.2)
    (hagree : ∀ i : Fin r, i ≠ k → i ≠ ℓ → P₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i)
    {rj bj : α} (hrj : P₁.1 ∩ F.leg j = {rj}) (hbj : P₁.2 ∩ F.leg j = {bj})
    (hwjb : w bj ≤ w rj) : ExchBound M r w P₁ P₂ := by
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have ht₂ : F.tip ∉ P₂.1 ∪ P₂.2 := hc ▸ ht
  have hU₂ := union_eq_sdiff_tip_of_notMem hM hP₂ ht₂
  have hsp₁ := split_of_full_legs hM hP₁ ht hkℓ hkP₁ hℓP₁
  have hrj1 : rj ∈ P₁.1 := (hrj ▸ mem_singleton rj).1
  have hrjleg : rj ∈ F.leg j := (hrj ▸ mem_singleton rj).2
  have hbj2 : bj ∈ P₁.2 := (hbj ▸ mem_singleton bj).1
  have hbjleg : bj ∈ F.leg j := (hbj ▸ mem_singleton bj).2
  have hrjbj : rj ≠ bj := fun h ↦ hP₁.disjoint.notMem_of_mem_left hrj1 (h ▸ hbj2)
  have hlegj : F.leg j = {rj, bj} := by
    rw [← inter_leg_union_of_sdiff_tip F hU₁ j, hrj, hbj, singleton_union]
  let xk := F.legX k
  let yk := F.legY k
  let xℓ := F.legX ℓ
  let yℓ := F.legY ℓ
  have hxkleg : xk ∈ F.leg k := F.legX_mem_leg k
  have hykleg : yk ∈ F.leg k := F.legY_mem_leg k
  have hxℓleg : xℓ ∈ F.leg ℓ := F.legX_mem_leg ℓ
  have hyℓleg : yℓ ∈ F.leg ℓ := F.legY_mem_leg ℓ
  have hxk_ne_yk : xk ≠ yk := F.legX_ne_legY k k
  have hxℓ_ne_yℓ : xℓ ≠ yℓ := F.legX_ne_legY ℓ ℓ
  -- Step 1: S₁ = symmExchange P₁ xk bj (full red j, full blue ℓ)
  let S₁ := symmExchange P₁ xk bj
  obtain ⟨hUS₁, hdjS₁⟩ := symmExchange_partition_sdiff_tip F hU₁ hP₁.disjoint (hkP₁ hxkleg) hbj2
  have hjS₁ : F.leg j ⊆ S₁.1 := by
    rw [hlegj]
    rintro x (rfl | rfl)
    · exact Or.inr ⟨hrj1, fun h ↦ hjk (F.mem_leg_inj hrjleg (h ▸ hxkleg))⟩
    · exact Or.inl rfl
  have hℓS₁ : F.leg ℓ ⊆ S₁.2 := fun x hx ↦
    Or.inr ⟨hℓP₁ hx, fun h ↦ hjℓ.symm (F.mem_leg_inj hx (h ▸ hbjleg))⟩
  have hS₁k : S₁.1 ∩ F.leg k = {yk} := by
    change insert bj (P₁.1 \ {xk}) ∩ F.leg k = {yk}
    rw [insert_sdiff_inter_leg_left F P₁.1 hbjleg hjk.symm, inter_eq_self_of_subset_right hkP₁]
    ext x
    simp only [SpikeFrame.leg_def, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxk_ne_yk.symm⟩⟩
  have hS₁BP : IsBasisPair M S₁ := (isBasisPair_of_full_legs hM hUS₁ hdjS₁ hjℓ hjS₁ hℓS₁
    fun i hij hiℓ ↦ by
      by_cases hik : i = k
      · subst hik; rw [hS₁k, ncard_singleton]
      · change (insert bj (P₁.1 \ {xk}) ∩ F.leg i).ncard = 1
        rw [insert_sdiff_inter_leg_of_ne F P₁.1 hxkleg hbjleg hik hij]
        exact (hsp₁ i hik hiℓ).1).1
  have hfeas1 : IsFeasibleExchange M P₁ xk bj :=
    ⟨⟨hkP₁ hxkleg, hP₁.disjoint.notMem_of_mem_left (hkP₁ hxkleg)⟩,
      ⟨hbj2, hP₁.disjoint.notMem_of_mem_right hbj2⟩, hS₁BP.isBase_fst, hS₁BP.isBase_snd⟩
  -- Step 2: S₂ = symmExchange S₁ yk xℓ (full red j, full blue k)
  have hykS₁ : yk ∈ S₁.1 := (hS₁k ▸ mem_singleton yk).1
  have hxℓS₁ : xℓ ∈ S₁.2 := hℓS₁ hxℓleg
  let S₂ := symmExchange S₁ yk xℓ
  obtain ⟨hUS₂, hdjS₂⟩ := symmExchange_partition_sdiff_tip F hUS₁ hdjS₁ hykS₁ hxℓS₁
  have hjS₂ : F.leg j ⊆ S₂.1 := fun x hx ↦
    Or.inr ⟨hjS₁ hx, fun h ↦ hjk (F.mem_leg_inj hx (h ▸ hykleg))⟩
  have hkS₂ : F.leg k ⊆ S₂.2 := by
    rintro x (rfl | rfl)
    · exact Or.inr ⟨Or.inl rfl, fun h ↦ by
        have h' : xk = xℓ := mem_singleton_iff.mp h
        exact hkℓ (F.mem_leg_inj (h' ▸ hxkleg) hxℓleg)⟩
    · exact Or.inl rfl
  have hS₂ℓ : S₂.1 ∩ F.leg ℓ = {xℓ} := by
    have hS₁ℓ0 : S₁.1 ∩ F.leg ℓ = ∅ :=
      ((leg_subset_snd_iff_disjoint_fst F hUS₁ hdjS₁ ℓ).mp hℓS₁).symm.inter_eq
    change insert xℓ (S₁.1 \ {yk}) ∩ F.leg ℓ = {xℓ}
    rw [insert_sdiff_inter_leg_right F S₁.1 hykleg hxℓleg hkℓ, hS₁ℓ0, insert_empty_eq]
  have hS₂BP : IsBasisPair M S₂ := (isBasisPair_of_full_legs hM hUS₂ hdjS₂ hjk hjS₂ hkS₂
    fun i hij hik ↦ by
      by_cases hiℓ : i = ℓ
      · subst hiℓ; rw [hS₂ℓ, ncard_singleton]
      · change (insert xℓ (S₁.1 \ {yk}) ∩ F.leg i).ncard = 1
        rw [insert_sdiff_inter_leg_of_ne F S₁.1 hykleg hxℓleg hik hiℓ]
        change (insert bj (P₁.1 \ {xk}) ∩ F.leg i).ncard = 1
        rw [insert_sdiff_inter_leg_of_ne F P₁.1 hxkleg hbjleg hik hij]
        exact (hsp₁ i hik hiℓ).1).1
  have hfeas2 : IsFeasibleExchange M S₁ yk xℓ :=
    ⟨⟨hykS₁, hdjS₁.notMem_of_mem_left hykS₁⟩, ⟨hxℓS₁, hdjS₁.notMem_of_mem_right hxℓS₁⟩,
      hS₂BP.isBase_fst, hS₂BP.isBase_snd⟩
  -- Step 3: symmExchange S₂ bj yℓ = P₂
  have hbjS₂ : bj ∈ S₂.1 := hjS₂ hbjleg
  have hyℓS₂ : yℓ ∈ S₂.2 :=
    Or.inr ⟨hℓS₁ hyℓleg, fun h ↦ hxℓ_ne_yℓ (Eq.symm h)⟩
  let S₃ := symmExchange S₂ bj yℓ
  obtain ⟨hUS₃, hdjS₃⟩ := symmExchange_partition_sdiff_tip F hUS₂ hdjS₂ hbjS₂ hyℓS₂
  have hS₃eq : S₃ = P₂ := pair_eq_of_fst_eq hdjS₃ hP₂.disjoint (hUS₃.trans hU₂.symm) <|
    eq_of_sdiff_tip_and_inter_leg F (subset_union_left.trans hUS₃.le)
      (subset_union_left.trans hU₂.le) fun i ↦ by
        by_cases hij : i = j
        · subst hij
          change insert yℓ (S₂.1 \ {bj}) ∩ F.leg i = P₂.1 ∩ F.leg i
          rw [insert_sdiff_inter_leg_left F S₂.1 hyℓleg hjℓ,
            inter_eq_self_of_subset_right hjS₂, ← hagree i hjk hjℓ, hrj, hlegj]
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hrjbj⟩⟩
        · by_cases hiℓ : i = ℓ
          · subst hiℓ
            change insert yℓ (S₂.1 \ {bj}) ∩ F.leg i = P₂.1 ∩ F.leg i
            rw [insert_sdiff_inter_leg_right F S₂.1 hbjleg hyℓleg hjℓ, hS₂ℓ,
              inter_eq_self_of_subset_right hℓP₂, SpikeFrame.leg_def, pair_comm]
          · by_cases hik : i = k
            · subst hik
              change insert yℓ (S₂.1 \ {bj}) ∩ F.leg i = P₂.1 ∩ F.leg i
              rw [insert_sdiff_inter_leg_of_ne F S₂.1 hbjleg hyℓleg hjk.symm hkℓ,
                ((leg_subset_snd_iff_disjoint_fst F hUS₂ hdjS₂ i).mp hkS₂).symm.inter_eq,
                ((leg_subset_snd_iff_disjoint_fst F hU₂ hP₂.disjoint i).mp hkP₂).symm.inter_eq]
            · change insert yℓ (S₂.1 \ {bj}) ∩ F.leg i = P₂.1 ∩ F.leg i
              rw [insert_sdiff_inter_leg_of_ne F S₂.1 hbjleg hyℓleg hij hiℓ]
              change insert xℓ (S₁.1 \ {yk}) ∩ F.leg i = P₂.1 ∩ F.leg i
              rw [insert_sdiff_inter_leg_of_ne F S₁.1 hykleg hxℓleg hik hiℓ]
              change insert bj (P₁.1 \ {xk}) ∩ F.leg i = P₂.1 ∩ F.leg i
              rw [insert_sdiff_inter_leg_of_ne F P₁.1 hxkleg hbjleg hik hij]
              exact hagree i hik hiℓ
  have hfeas3 : IsFeasibleExchange M S₂ bj yℓ :=
    ⟨⟨hbjS₂, hdjS₂.notMem_of_mem_left hbjS₂⟩, ⟨hyℓS₂, hdjS₂.notMem_of_mem_right hyℓS₂⟩,
      by change M.IsBase S₃.1; rw [hS₃eq]; exact hP₂.isBase_fst,
      by change M.IsBase S₃.2; rw [hS₃eq]; exact hP₂.isBase_snd⟩
  let seq : List (α × α) := [(xk, bj), (yk, xℓ), (bj, yℓ)]
  have hseq : IsExchangeSeq M P₁ seq P₂ :=
    .cons hP₁ hfeas1 (.cons hS₁BP hfeas2 (hS₃eq ▸ IsExchangeSeq.single hS₂BP hfeas3))
  have hxk_ne_bj : xk ≠ bj := fun h ↦ hjk (F.mem_leg_inj hbjleg (h ▸ hxkleg))
  have hyk_ne_bj : yk ≠ bj := fun h ↦ hjk (F.mem_leg_inj hbjleg (h ▸ hykleg))
  have hxℓ_ne_bj : xℓ ≠ bj := fun h ↦ hjℓ (F.mem_leg_inj hbjleg (h ▸ hxℓleg))
  have hyℓ_ne_bj : yℓ ≠ bj := fun h ↦ hjℓ (F.mem_leg_inj hbjleg (h ▸ hyℓleg))
  have hbj_cnt : elemUseCount seq bj ≤ 2 := by
    rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
      elemUseCount_cons_of_ne (p := (yk, xℓ)) hyk_ne_bj hxℓ_ne_bj,
      elemUseCount_cons_of_eq_or_eq (Or.inl rfl), elemUseCount_nil]
  have hrj_cnt : elemUseCount seq rj = 0 := by
    have h1 : xk ≠ rj := fun h ↦ hjk (F.mem_leg_inj hrjleg (h ▸ hxkleg))
    have h2 : yk ≠ rj := fun h ↦ hjk (F.mem_leg_inj hrjleg (h ▸ hykleg))
    have h3 : xℓ ≠ rj := fun h ↦ hjℓ (F.mem_leg_inj hrjleg (h ▸ hxℓleg))
    have h4 : yℓ ≠ rj := fun h ↦ hjℓ (F.mem_leg_inj hrjleg (h ▸ hyℓleg))
    rw [elemUseCount_cons_of_ne (p := (xk, bj)) h1 hrjbj.symm,
      elemUseCount_cons_of_ne (p := (yk, xℓ)) h2 h3,
      elemUseCount_cons_of_ne (p := (bj, yℓ)) hrjbj.symm h4, elemUseCount_nil]
  have hrest_cnt : ∀ x, x ≠ bj → elemUseCount seq x ≤ 1 := fun x hxbj ↦ by
    have hxk_ne_xℓ : xk ≠ xℓ := fun h ↦ hkℓ (F.mem_leg_inj hxkleg (h ▸ hxℓleg))
    have hxk_ne_yℓ : xk ≠ yℓ := fun h ↦ hkℓ (F.mem_leg_inj hxkleg (h ▸ hyℓleg))
    have hyk_ne_xℓ : yk ≠ xℓ := fun h ↦ hkℓ (F.mem_leg_inj hykleg (h ▸ hxℓleg))
    have hyk_ne_yℓ : yk ≠ yℓ := fun h ↦ hkℓ (F.mem_leg_inj hykleg (h ▸ hyℓleg))
    by_cases h1 : x = xk
    · subst h1
      rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
        elemUseCount_cons_of_ne (p := (yk, xℓ)) hxk_ne_yk.symm hxk_ne_xℓ.symm,
        elemUseCount_cons_of_ne (p := (bj, yℓ)) hxbj.symm hxk_ne_yℓ.symm, elemUseCount_nil]
    · rw [elemUseCount_cons_of_ne (p := (xk, bj)) (Ne.symm h1) (Ne.symm hxbj)]
      by_cases h2 : yk = x ∨ xℓ = x
      · rw [elemUseCount_cons_of_eq_or_eq h2]
        have hyℓx : yℓ ≠ x := by
          rcases h2 with rfl | rfl
          exacts [hyk_ne_yℓ.symm, hxℓ_ne_yℓ.symm]
        rw [elemUseCount_cons_of_ne (p := (bj, yℓ)) (Ne.symm hxbj) hyℓx, elemUseCount_nil]
      · push Not at h2
        rw [elemUseCount_cons_of_ne (p := (yk, xℓ)) h2.1 h2.2]
        by_cases h3 : yℓ = x
        · rw [elemUseCount_cons_of_eq_or_eq (Or.inr h3), elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne (p := (bj, yℓ)) (Ne.symm hxbj) h3, elemUseCount_nil]
          omega
  exact hM.exists_isExchangeSeq_of_one_twice_one_unused hseq (Or.inr hbj2) (Or.inl hrj1)
    hrjbj.symm hbj_cnt hrj_cnt hrest_cnt hw hwjb

/-- Weighted exchange bound when both `P₁` and `P₂` are non-transversal basis pairs missing
`F.tip`. -/
private lemma case_both_nonTransversal {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (hn₁ : ¬ F.IsTransversalLegSet P₁.1) (hn₂ : ¬ F.IsTransversalLegSet P₂.1) :
    ExchBound M r w P₁ P₂ := by
  classical
  have hr := hM.three_le
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have ht₂ : F.tip ∉ P₂.1 ∪ P₂.2 := hc ▸ ht
  have hU₂ := union_eq_sdiff_tip_of_notMem hM hP₂ ht₂
  obtain ⟨k₁, ℓ₁, hk₁ℓ₁, hk₁P₁, hℓ₁P₁, hsp₁⟩ := exists_full_legs_of_not_transversal hM hP₁ ht hn₁
  obtain ⟨k₂, ℓ₂, hk₂ℓ₂, hk₂P₂, hℓ₂P₂, hsp₂⟩ := exists_full_legs_of_not_transversal hM hP₂ ht₂ hn₂
  by_cases hkk : k₂ = k₁
  · subst hkk
    obtain ⟨seq, hm⟩ := same_red_leg hM hP₁ hP₂ hc ht hk₁ℓ₁ hk₂ℓ₂ hk₁P₁ hℓ₁P₁ hk₂P₂ hℓ₂P₂
    exact ExchBound.of_strictlyMonotone hM hw hm
  · by_cases hk₂ℓ₁ : k₂ = ℓ₁
    · subst k₂
      by_cases hℓ₂k₁ : ℓ₂ = k₁
      · subst ℓ₂
        -- Subcase 1.4: k₂ = ℓ₁ and ℓ₂ = k₁
        by_cases hex_diff : ∃ j : Fin r, j ≠ k₁ ∧ j ≠ ℓ₁ ∧ P₁.1 ∩ F.leg j ≠ P₂.1 ∩ F.leg j
        · obtain ⟨j, hjk₁, hjℓ₁, hdiff⟩ := hex_diff
          obtain ⟨uj, vj, huj1, hvj2, hujleg, hvjleg, _, hP₁uj, hP₁vj, hlegj⟩ :=
            exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (hsp₁ j hjk₁ hjℓ₁).1
          have hvjP₂1 : vj ∈ P₂.1 := by
            obtain ⟨z, _, hzP₂1, _, hzleg, _, _, hP₂z, _, _⟩ :=
              exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint
                (hsp₂ j hjℓ₁ hjk₁).1
            rcases hlegj ▸ hzleg with rfl | rfl
            · exact False.elim (hdiff (hP₁uj.trans hP₂z.symm))
            · exact hzP₂1
          let xk := F.legX k₁
          have hxkleg : xk ∈ F.leg k₁ := F.legX_mem_leg k₁
          have hxk1 : xk ∈ P₁.1 := hk₁P₁ hxkleg
          have hxk_not2 : xk ∉ P₂.1 := hP₂.disjoint.notMem_of_mem_right (hℓ₂P₂ hxkleg)
          let Q₁ := symmExchange P₁ xk vj
          obtain ⟨hUQ₁, hdjQ₁⟩ := symmExchange_partition_sdiff_tip F hU₁ hP₁.disjoint hxk1 hvj2
          have hjQ₁ : F.leg j ⊆ Q₁.1 := by
            rw [hlegj]
            rintro x (rfl | rfl)
            · exact Or.inr ⟨huj1, fun h ↦ hjk₁ (F.mem_leg_inj hujleg (h ▸ hxkleg))⟩
            · exact Or.inl rfl
          have hℓ₁Q₁ : F.leg ℓ₁ ⊆ Q₁.2 := fun x hx ↦
            Or.inr ⟨hℓ₁P₁ hx, fun h ↦ hjℓ₁.symm (F.mem_leg_inj hx (h ▸ hvjleg))⟩
          have hQ₁k₁ : Q₁.1 ∩ F.leg k₁ = {F.legY k₁} := by
            change insert vj (P₁.1 \ {xk}) ∩ F.leg k₁ = {F.legY k₁}
            rw [insert_sdiff_inter_leg_left F P₁.1 hvjleg hjk₁.symm,
              inter_eq_self_of_subset_right hk₁P₁]
            ext x
            simp only [SpikeFrame.leg_def, mem_sdiff, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
              fun h ↦ ⟨Or.inr h, h ▸ (F.legX_ne_legY k₁ k₁).symm⟩⟩
          have hQ₁BP : IsBasisPair M Q₁ := (isBasisPair_of_full_legs hM hUQ₁ hdjQ₁ hjℓ₁ hjQ₁ hℓ₁Q₁
            fun i hij hiℓ₁ ↦ by
              by_cases hik₁ : i = k₁
              · subst hik₁; rw [hQ₁k₁, ncard_singleton]
              · change (insert vj (P₁.1 \ {xk}) ∩ F.leg i).ncard = 1
                rw [insert_sdiff_inter_leg_of_ne F P₁.1 hxkleg hvjleg hik₁ hij]
                exact (hsp₁ i hik₁ hiℓ₁).1).1
          have hfeas : IsFeasibleExchange M P₁ xk vj :=
            ⟨⟨hxk1, hP₁.disjoint.notMem_of_mem_left hxk1⟩,
              ⟨hvj2, hP₁.disjoint.notMem_of_mem_right hvj2⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
          have hstep1 : IsStrictlyMonotoneSeq M P₂ P₁ [(xk, vj)] Q₁ :=
            IsStrictlyMonotoneSeq.single hP₁ hfeas ⟨hxk1, hxk_not2⟩ ⟨hvj2, hvjP₂1⟩
          have hcQ₁ : AreCompatible Q₁ P₂ := hfeas.areCompatible_symmExchange.symm.trans hc
          have htQ₁ : F.tip ∉ Q₁.1 ∪ Q₁.2 := by rw [hUQ₁]; simp
          obtain ⟨seq', hm'⟩ := case_chain_three_legs hM hQ₁BP hP₂ hcQ₁ htQ₁
            hjℓ₁ hk₁ℓ₁.symm hjk₁ hjQ₁ hℓ₁Q₁ hk₂P₂ hℓ₂P₂
          exact ExchBound.of_strictlyMonotone hM hw (hstep1.append hm')
        · push Not at hex_diff
          have hcard_mid : 0 < ((Finset.univ.erase k₁).erase ℓ₁).card := by
            have hℓ_mem : ℓ₁ ∈ (Finset.univ : Finset (Fin r)).erase k₁ :=
              Finset.mem_erase.mpr ⟨hk₁ℓ₁.symm, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hℓ_mem, Finset.card_erase_of_mem (Finset.mem_univ k₁),
              Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨j, hjmem⟩ := Finset.card_pos.mp hcard_mid
          have hjℓ₁ : j ≠ ℓ₁ := (Finset.mem_erase.mp hjmem).1
          have hjk₁ : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hjmem)).1
          obtain ⟨rj, bj, _, _, _, _, _, hrj, hbj, _⟩ :=
            exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (hsp₁ j hjk₁ hjℓ₁).1
          rcases le_total (w bj) (w rj) with hle | hle
          · exact case_opposite_legs_agree_le hM hP₁ hP₂ hc ht hw hk₁ℓ₁ hjk₁ hjℓ₁
              hk₁P₁ hℓ₁P₁ hk₂P₂ hℓ₂P₂ hex_diff hrj hbj hle
          · apply ExchBound.of_swap_colors
            have hagree_swap : ∀ i : Fin r, i ≠ ℓ₁ → i ≠ k₁ →
                P₁.2 ∩ F.leg i = P₂.2 ∩ F.leg i := fun i hiℓ₁ hik₁ ↦ by
              have h1 := hex_diff i hik₁ hiℓ₁
              calc
                P₁.2 ∩ F.leg i = F.leg i \ (P₁.1 ∩ F.leg i) := by
                  have h := union_sdiff_left (s := P₁.1 ∩ F.leg i) (t := P₁.2 ∩ F.leg i)
                  rw [inter_leg_union_of_sdiff_tip F hU₁ i,
                    (hP₁.disjoint.mono inter_subset_left inter_subset_left).sdiff_eq_right] at h
                  exact h.symm
                _ = F.leg i \ (P₂.1 ∩ F.leg i) := by rw [h1]
                _ = P₂.2 ∩ F.leg i := by
                  have h := union_sdiff_left (s := P₂.1 ∩ F.leg i) (t := P₂.2 ∩ F.leg i)
                  rw [inter_leg_union_of_sdiff_tip F hU₂ i,
                    (hP₂.disjoint.mono inter_subset_left inter_subset_left).sdiff_eq_right] at h
                  exact h
            exact case_opposite_legs_agree_le hM hP₁.swap hP₂.swap hc.swap
              (union_comm P₁.1 P₁.2 ▸ ht) (fun x hx ↦ hw x (union_comm P₁.2 P₁.1 ▸ hx))
              hk₁ℓ₁.symm hjℓ₁ hjk₁ hℓ₁P₁ hk₁P₁ hℓ₂P₂ hk₂P₂ hagree_swap hbj hrj hle
      · -- Subcase 1.3: k₂ = ℓ₁ and ℓ₂ ≠ k₁
        obtain ⟨seq, hm⟩ := case_chain_three_legs hM hP₁ hP₂ hc ht
          hk₁ℓ₁ hk₂ℓ₂ (Ne.symm hℓ₂k₁) hk₁P₁ hℓ₁P₁ hk₂P₂ hℓ₂P₂
        exact ExchBound.of_strictlyMonotone hM hw hm
    · -- Subcase 1.2: k₂ ≠ k₁ and k₂ ≠ ℓ₁
      obtain ⟨uk, vk, huk1, hvk2, hukleg, hvkleg, _, _, _, hlegk₂⟩ :=
        exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (hsp₁ k₂ hkk hk₂ℓ₁).1
      have hex_a₀ : ∃ a₀ b₀, a₀ ∈ P₁.1 ∧ a₀ ∉ P₂.1 ∧ a₀ ∈ F.leg k₁ ∧ b₀ ∈ F.leg k₁ ∧
          a₀ ≠ b₀ ∧ F.leg k₁ = {a₀, b₀} := by
        by_cases hℓ₂k₁ : ℓ₂ = k₁
        · subst hℓ₂k₁
          exact ⟨F.legX ℓ₂, F.legY ℓ₂, hk₁P₁ (F.legX_mem_leg ℓ₂),
            hP₂.disjoint.notMem_of_mem_right (hℓ₂P₂ (F.legX_mem_leg ℓ₂)),
            F.legX_mem_leg ℓ₂, F.legY_mem_leg ℓ₂, F.legX_ne_legY ℓ₂ ℓ₂, rfl⟩
        · obtain ⟨b₀, a₀, hb₀_P₂1, ha₀_P₂2, hb₀leg, ha₀leg, hba, _, _, hlegk₁⟩ :=
            exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint
              (hsp₂ k₁ (Ne.symm hkk) (Ne.symm hℓ₂k₁)).1
          exact ⟨a₀, b₀, hk₁P₁ ha₀leg, hP₂.disjoint.notMem_of_mem_right ha₀_P₂2,
            ha₀leg, hb₀leg, hba.symm, pair_comm b₀ a₀ ▸ hlegk₁⟩
      obtain ⟨a₀, b₀, ha₀1, ha₀_not2, ha₀leg, _, hab₀, hlegk₁⟩ := hex_a₀
      let Q₁ := symmExchange P₁ a₀ vk
      obtain ⟨hUQ₁, hdjQ₁⟩ := symmExchange_partition_sdiff_tip F hU₁ hP₁.disjoint ha₀1 hvk2
      have hk₂Q₁ : F.leg k₂ ⊆ Q₁.1 := by
        rw [hlegk₂]
        rintro x (rfl | rfl)
        · exact Or.inr ⟨huk1, fun h ↦ hkk (F.mem_leg_inj hukleg (h ▸ ha₀leg))⟩
        · exact Or.inl rfl
      have hℓ₁Q₁ : F.leg ℓ₁ ⊆ Q₁.2 := fun x hx ↦
        Or.inr ⟨hℓ₁P₁ hx, fun h ↦ Ne.symm hk₂ℓ₁ (F.mem_leg_inj hx (h ▸ hvkleg))⟩
      have hQ₁k₁ : Q₁.1 ∩ F.leg k₁ = {b₀} := by
        change insert vk (P₁.1 \ {a₀}) ∩ F.leg k₁ = {b₀}
        rw [insert_sdiff_inter_leg_left F P₁.1 hvkleg (Ne.symm hkk),
          inter_eq_self_of_subset_right hk₁P₁, hlegk₁]
        ext x
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab₀.symm⟩⟩
      have hQ₁BP : IsBasisPair M Q₁ := (isBasisPair_of_full_legs hM hUQ₁ hdjQ₁ hk₂ℓ₁ hk₂Q₁ hℓ₁Q₁
        fun i hik₂ hiℓ₁ ↦ by
          by_cases hik₁ : i = k₁
          · subst hik₁; rw [hQ₁k₁, ncard_singleton]
          · change (insert vk (P₁.1 \ {a₀}) ∩ F.leg i).ncard = 1
            rw [insert_sdiff_inter_leg_of_ne F P₁.1 ha₀leg hvkleg hik₁ hik₂]
            exact (hsp₁ i hik₁ hiℓ₁).1).1
      have hfeas : IsFeasibleExchange M P₁ a₀ vk :=
        ⟨⟨ha₀1, hP₁.disjoint.notMem_of_mem_left ha₀1⟩,
          ⟨hvk2, hP₁.disjoint.notMem_of_mem_right hvk2⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
      have hstep1 : IsStrictlyMonotoneSeq M P₂ P₁ [(a₀, vk)] Q₁ :=
        IsStrictlyMonotoneSeq.single hP₁ hfeas ⟨ha₀1, ha₀_not2⟩ ⟨hvk2, hk₂P₂ hvkleg⟩
      have hcQ₁ : AreCompatible Q₁ P₂ := hfeas.areCompatible_symmExchange.symm.trans hc
      have htQ₁ : F.tip ∉ Q₁.1 ∪ Q₁.2 := by rw [hUQ₁]; simp
      obtain ⟨seq', hm'⟩ := same_red_leg hM hQ₁BP hP₂ hcQ₁ htQ₁ hk₂ℓ₁ hk₂ℓ₂ hk₂Q₁ hℓ₁Q₁ hk₂P₂ hℓ₂P₂
      exact ExchBound.of_strictlyMonotone hM hw (hstep1.append hm')

/-- Weighted exchange bound when both `P₁` and `P₂` are transversal basis pairs missing `F.tip`.
-/
private lemma case_both_transversal {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (htr₁ : F.IsTransversalLegSet P₁.1) (htr₂ : F.IsTransversalLegSet P₂.1) :
    ExchBound M r w P₁ P₂ := by
  classical
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have ht₂ : F.tip ∉ P₂.1 ∪ P₂.2 := hc ▸ ht
  have hU₂ := union_eq_sdiff_tip_of_notMem hM hP₂ ht₂
  have htr₁_2 := (hM.isTransversalLegSet_fst_iff_snd_of_notMem_tip hP₁ ht).mp htr₁
  have htr₂_2 := (hM.isTransversalLegSet_fst_iff_snd_of_notMem_tip hP₂ ht₂).mp htr₂
  let D : Finset (Fin r) := Finset.univ.filter fun i ↦ P₁.1 ∩ F.leg i ≠ P₂.1 ∩ F.leg i
  by_cases hD0 : D.card = 0
  · have hPeq : P₁ = P₂ := pair_eq_of_fst_eq hP₁.disjoint hP₂.disjoint hc <|
      eq_of_sdiff_tip_and_inter_leg F (subset_union_left.trans hU₁.le)
        (subset_union_left.trans hU₂.le) fun i ↦ by
          by_contra hne
          have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    subst hPeq; exact ExchBound.of_strictlyMonotone hM hw (.nil hP₁)
  · by_cases hD1 : D.card = 1
    · obtain ⟨i₀, hi₀D⟩ := Finset.card_eq_one.mp hD1
      have hdiff0 : P₁.1 ∩ F.leg i₀ ≠ P₂.1 ∩ F.leg i₀ :=
        (Finset.mem_filter.mp (show i₀ ∈ D by rw [hi₀D]; exact Finset.mem_singleton_self i₀)).2
      obtain ⟨e, f, he1, hf2, heleg, hfleg, _, hP₁e, _, hlegi₀⟩ :=
        exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (htr₁.ncard_inter_leg i₀)
      obtain ⟨z, _, _, _, hzleg, _, _, hP₂z, _, _⟩ :=
        exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (htr₂.ncard_inter_leg i₀)
      have hzf : z = f := by
        rcases hlegi₀ ▸ hzleg with rfl | rfl
        · exact False.elim (hdiff0 (hP₁e.trans hP₂z.symm))
        · rfl
      subst z
      have hfst : insert f (P₁.1 \ {e}) = P₂.1 :=
        eq_of_sdiff_tip_and_inter_leg F
          (insert_subset (subset_union_right.trans hU₁.le hf2)
            (sdiff_subset.trans (subset_union_left.trans hU₁.le)))
          (subset_union_left.trans hU₂.le) fun i ↦ by
            by_cases hi : i = i₀
            · subst hi
              rw [hP₂z]
              ext x
              simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
              refine ⟨fun ⟨h, hxi⟩ ↦ h.elim id fun ⟨hx1, hxe⟩ ↦
                False.elim (hxe (mem_singleton_iff.mp ((Set.ext_iff.mp hP₁e x).mp ⟨hx1, hxi⟩))),
                fun hx ↦ ⟨Or.inl hx, hx ▸ hfleg⟩⟩
            · rw [insert_sdiff_inter_leg_of_ne F P₁.1 heleg hfleg hi hi]
              by_contra hne
              have hm : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              rw [hi₀D, Finset.mem_singleton] at hm
              exact hi hm
      exact ExchBound.of_strictlyMonotone hM hw
        (strictlyMonotone_single_to_target hP₁ hP₂ hc he1 hf2 hfst)
    · have h2le : 1 < D.card := by omega
      obtain ⟨a, haD, b, hbD, hab⟩ := Finset.one_lt_card.mp h2le
      have hdiff_a : P₁.1 ∩ F.leg a ≠ P₂.1 ∩ F.leg a := (Finset.mem_filter.mp haD).2
      have hdiff_b : P₁.1 ∩ F.leg b ≠ P₂.1 ∩ F.leg b := (Finset.mem_filter.mp hbD).2
      obtain ⟨xa, ya, hxa1, hya2, hxaleg, hyaleg, _, hP₁xa, hP₁ya, hlega⟩ :=
        exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (htr₁.ncard_inter_leg a)
      obtain ⟨xb, yb, hxb1, hyb2, hxbleg, hybleg, hxbyb, hP₁xb, _, hlegb⟩ :=
        exists_pair_of_ncard_inter_leg_eq_one F hU₁ hP₁.disjoint (htr₁.ncard_inter_leg b)
      have hP₂a : P₂.1 ∩ F.leg a = {ya} := by
        obtain ⟨z, _, _, _, hzleg, _, _, hP₂z, _, _⟩ :=
          exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (htr₂.ncard_inter_leg a)
        rcases hlega ▸ hzleg with rfl | rfl
        · exact False.elim (hdiff_a (hP₁xa.trans hP₂z.symm))
        · exact hP₂z
      have hP₂b : P₂.1 ∩ F.leg b = {yb} := by
        obtain ⟨z, _, _, _, hzleg, _, _, hP₂z, _, _⟩ :=
          exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (htr₂.ncard_inter_leg b)
        rcases hlegb ▸ hzleg with rfl | rfl
        · exact False.elim (hdiff_b (hP₁xb.trans hP₂z.symm))
        · exact hP₂z
      have hxa_not2 : xa ∉ P₂.1 := fun h ↦ by
        have hyaxa : xa = ya := mem_singleton_iff.mp (hP₂a ▸ ⟨h, hxaleg⟩)
        exact hP₁.disjoint.notMem_of_mem_left hxa1 (hyaxa ▸ hya2)
      have hybP₂1 : yb ∈ P₂.1 := (hP₂b ▸ mem_singleton yb).1
      -- Step 1: Q₁ = symmExchange P₁ xa yb (full red b, full blue a)
      let Q₁ := symmExchange P₁ xa yb
      obtain ⟨hUQ₁, hdjQ₁⟩ := symmExchange_partition_sdiff_tip F hU₁ hP₁.disjoint hxa1 hyb2
      have hbQ₁ : F.leg b ⊆ Q₁.1 := by
        rw [hlegb]
        rintro x (rfl | rfl)
        · exact Or.inr ⟨hxb1, fun h ↦ hab.symm (F.mem_leg_inj hxbleg (h ▸ hxaleg))⟩
        · exact Or.inl rfl
      have haQ₁ : F.leg a ⊆ Q₁.2 := by
        rw [hlega]
        rintro x (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨hya2, fun h ↦ hab (F.mem_leg_inj hyaleg (h ▸ hybleg))⟩
      obtain ⟨hQ₁BP, hnQ₁_1, hnQ₁_2⟩ := isBasisPair_of_full_legs hM hUQ₁ hdjQ₁ hab.symm hbQ₁ haQ₁
        fun i hib hia ↦ by
          change (insert yb (P₁.1 \ {xa}) ∩ F.leg i).ncard = 1
          rw [insert_sdiff_inter_leg_of_ne F P₁.1 hxaleg hybleg hia hib]
          exact htr₁.ncard_inter_leg i
      have hfeas1 : IsFeasibleExchange M P₁ xa yb :=
        ⟨⟨hxa1, hP₁.disjoint.notMem_of_mem_left hxa1⟩,
          ⟨hyb2, hP₁.disjoint.notMem_of_mem_right hyb2⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
      have hstep1 : IsStrictlyMonotoneSeq M P₂ P₁ [(xa, yb)] Q₁ :=
        IsStrictlyMonotoneSeq.single hP₁ hfeas1 ⟨hxa1, hxa_not2⟩ ⟨hyb2, hybP₂1⟩
      have hcQ₁ : AreCompatible Q₁ P₂ := hfeas1.areCompatible_symmExchange.symm.trans hc
      have htQ₁ : F.tip ∉ Q₁.1 ∪ Q₁.2 := by rw [hUQ₁]; simp
      have hspQ₁ := split_of_full_legs hM hQ₁BP htQ₁ hab.symm hbQ₁ haQ₁
      -- Step 2: swap split legs outside {a, b}
      let S : Finset (Fin r) := (Finset.univ.erase b).erase a
      obtain ⟨Q₂, seq_mid, hQ₂BP, _, _, hmono_mid, hagree, hout, _⟩ :=
        hM.exists_legSwap_strictlyMonotoneSeq hQ₁BP hcQ₁ hnQ₁_1 hnQ₁_2 S
          (fun i hi ↦ hspQ₁ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            (Finset.mem_erase.mp hi).1)
          (fun i _ ↦ ⟨htr₂.ncard_inter_leg i, htr₂_2.ncard_inter_leg i⟩)
      have hcQ₂ : AreCompatible Q₂ P₂ := hmono_mid.isExchangeSeq.areCompatible.symm.trans hcQ₁
      have hUQ₂ : Q₂.1 ∪ Q₂.2 = F.ground \ {F.tip} := Eq.trans hcQ₂ hU₂
      have hnotS : ∀ m, (m = a ∨ m = b) →
          Q₂.1 ∩ F.leg m = Q₁.1 ∩ F.leg m ∧ Q₂.2 ∩ F.leg m = Q₁.2 ∩ F.leg m := fun m hm ↦ by
        have hnot : ∀ x ∈ F.leg m, x ∉ ⋃ j ∈ S, F.leg j := fun x hx hmem ↦ by
          obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hmem
          have hjm : j = m := F.mem_leg_inj hxj hx
          subst hjm
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hjS
          rcases hm with rfl | rfl <;> tauto
        exact ⟨by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).1,
          by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).2⟩
      have hxbQ₂ : xb ∈ Q₂.1 :=
        ((Set.ext_iff.mp (hnotS b (Or.inr rfl)).1 xb).mpr ⟨hbQ₁ hxbleg, hxbleg⟩).1
      have hyaQ₂ : ya ∈ Q₂.2 :=
        ((Set.ext_iff.mp (hnotS a (Or.inl rfl)).2 ya).mpr ⟨haQ₁ hyaleg, hyaleg⟩).1
      -- Step 3: exchange (xb, ya) reaches P₂
      have hfst : insert ya (Q₂.1 \ {xb}) = P₂.1 :=
        eq_of_sdiff_tip_and_inter_leg F
          (insert_subset (subset_union_right.trans hUQ₂.le hyaQ₂)
            (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
          (subset_union_left.trans hU₂.le) fun i ↦ by
            by_cases hib : i = b
            · subst hib
              rw [insert_sdiff_inter_leg_left F Q₂.1 hyaleg hab.symm, (hnotS i (Or.inr rfl)).1,
                inter_eq_self_of_subset_right hbQ₁, hP₂b, hlegb]
              ext x
              simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
              exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxbyb.symm⟩⟩
            · by_cases hia : i = a
              · subst hia
                have hQ₂a0 : Q₂.1 ∩ F.leg i = ∅ := by
                  rw [(hnotS i (Or.inl rfl)).1,
                    ((leg_subset_snd_iff_disjoint_fst F hUQ₁ hdjQ₁ i).mp haQ₁).symm.inter_eq]
                rw [insert_sdiff_inter_leg_right F Q₂.1 hxbleg hyaleg hab.symm, hQ₂a0,
                  insert_empty_eq, hP₂a]
              · rw [insert_sdiff_inter_leg_of_ne F Q₂.1 hxbleg hyaleg hib hia]
                exact (hagree i (Finset.mem_erase.mpr
                  ⟨hia, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ _⟩⟩)).1
      have hstep3 := strictlyMonotone_single_to_target hQ₂BP hP₂ hcQ₂ hxbQ₂ hyaQ₂ hfst
      exact ExchBound.of_strictlyMonotone hM hw ((hstep1.append hmono_mid).append hstep3)

/-- Weighted exchange bound when `P₁` is non-transversal and `P₂` is transversal, missing
`F.tip`. -/
private lemma case_nonTransversal_transversal {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (hn₁ : ¬ F.IsTransversalLegSet P₁.1) (htr₂ : F.IsTransversalLegSet P₂.1) :
    ExchBound M r w P₁ P₂ := by
  classical
  have hU₁ := union_eq_sdiff_tip_of_notMem hM hP₁ ht
  have ht₂ : F.tip ∉ P₂.1 ∪ P₂.2 := hc ▸ ht
  have hU₂ := union_eq_sdiff_tip_of_notMem hM hP₂ ht₂
  have htr₂_2 := (hM.isTransversalLegSet_fst_iff_snd_of_notMem_tip hP₂ ht₂).mp htr₂
  obtain ⟨k, ℓ, hkℓ, hkP₁, hℓP₁, hsp₁⟩ := exists_full_legs_of_not_transversal hM hP₁ ht hn₁
  have hn₁_2 := not_isTransversalLegSet_of_disjoint_leg F
    ((leg_subset_fst_iff_disjoint_snd F hU₁ hP₁.disjoint k).mp hkP₁)
  let S : Finset (Fin r) := (Finset.univ.erase k).erase ℓ
  obtain ⟨P', seq₁, hP', _, _, hmono₁, hagree, hout, _⟩ :=
    hM.exists_legSwap_strictlyMonotoneSeq hP₁ hc hn₁ hn₁_2 S
      (fun i hi ↦ hsp₁ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        (Finset.mem_erase.mp hi).1)
      (fun i _ ↦ ⟨htr₂.ncard_inter_leg i, htr₂_2.ncard_inter_leg i⟩)
  have hc' : AreCompatible P' P₂ := hmono₁.isExchangeSeq.areCompatible.symm.trans hc
  have hU' : P'.1 ∪ P'.2 = F.ground \ {F.tip} := Eq.trans hc' hU₂
  have hnotS : ∀ m, (m = k ∨ m = ℓ) →
      P'.1 ∩ F.leg m = P₁.1 ∩ F.leg m ∧ P'.2 ∩ F.leg m = P₁.2 ∩ F.leg m := fun m hm ↦ by
    have hnot : ∀ x ∈ F.leg m, x ∉ ⋃ j ∈ S, F.leg j := fun x hx hmem ↦ by
      obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hmem
      have hjm : j = m := F.mem_leg_inj hxj hx
      subst hjm
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hjS
      rcases hm with rfl | rfl <;> tauto
    exact ⟨by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).1,
      by ext x; exact and_congr_left fun hx ↦ (hout x (hnot x hx)).2⟩
  obtain ⟨uk, e, _, _, _, heleg, huke, hP₂uk, _, hlegk⟩ :=
    exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (htr₂.ncard_inter_leg k)
  obtain ⟨f, _, _, _, hfleg, _, _, hP₂f, _, _⟩ :=
    exists_pair_of_ncard_inter_leg_eq_one F hU₂ hP₂.disjoint (htr₂.ncard_inter_leg ℓ)
  have heP'1 : e ∈ P'.1 :=
    ((Set.ext_iff.mp (hnotS k (Or.inl rfl)).1 e).mpr ⟨hkP₁ heleg, heleg⟩).1
  have hfP'2 : f ∈ P'.2 :=
    ((Set.ext_iff.mp (hnotS ℓ (Or.inr rfl)).2 f).mpr ⟨hℓP₁ hfleg, hfleg⟩).1
  have hfst : insert f (P'.1 \ {e}) = P₂.1 :=
    eq_of_sdiff_tip_and_inter_leg F
      (insert_subset (subset_union_right.trans hU'.le hfP'2)
        (sdiff_subset.trans (subset_union_left.trans hU'.le)))
      (subset_union_left.trans hU₂.le) fun i ↦ by
        by_cases hik : i = k
        · subst hik
          rw [insert_sdiff_inter_leg_left F P'.1 hfleg hkℓ, (hnotS i (Or.inl rfl)).1,
            inter_eq_self_of_subset_right hkP₁, hP₂uk, hlegk]
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ huke⟩⟩
        · by_cases hiℓ : i = ℓ
          · subst hiℓ
            have hP'ℓ0 : P'.1 ∩ F.leg i = ∅ := by
              rw [(hnotS i (Or.inr rfl)).1,
                ((leg_subset_snd_iff_disjoint_fst F hU₁ hP₁.disjoint i).mp hℓP₁).symm.inter_eq]
            rw [insert_sdiff_inter_leg_right F P'.1 heleg hfleg hkℓ, hP'ℓ0, insert_empty_eq, hP₂f]
          · rw [insert_sdiff_inter_leg_of_ne F P'.1 heleg hfleg hik hiℓ]
            exact (hagree i (Finset.mem_erase.mpr
              ⟨hiℓ, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩)).1
  exact ExchBound.of_strictlyMonotone hM hw
    (hmono₁.append (strictlyMonotone_single_to_target hP' hP₂ hc' heP'1 hfP'2 hfst))

/-- For any compatible disjoint basis pairs `P₁` and `P₂` of a rank-`r` spike `M` missing the tip
`F.tip` and any weight function `w` nonnegative on `P₁.1 ∪ P₁.2`, there exists a valid symmetric
exchange sequence transforming `P₁` into `P₂` of length at most `r` and total weight at most
`setWeight w (P₁.1 ∪ P₁.2)` that uses each element at most twice. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_tip {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  by_cases htr₁ : F.IsTransversalLegSet P₁.1
  · by_cases htr₂ : F.IsTransversalLegSet P₂.1
    · exact case_both_transversal hM hP₁ hP₂ hc ht hw htr₁ htr₂
    · exact ExchBound.symm hc
        (case_nonTransversal_transversal hM hP₂ hP₁ hc.symm (hc ▸ ht) (hc ▸ hw) htr₂ htr₁)
  · by_cases htr₂ : F.IsTransversalLegSet P₂.1
    · exact case_nonTransversal_transversal hM hP₁ hP₂ hc ht hw htr₁ htr₂
    · exact case_both_nonTransversal hM hP₁ hP₂ hc ht hw htr₁ htr₂

/-- Form of `IsSpikeWith.exists_isExchangeSeq_missing_tip` expressing the weight bound directly as
`setWeight w (M.E \ {F.tip})`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_tip_sdiff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (ht : F.tip ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ M.E \ {F.tip}, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (M.E \ {F.tip}) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  have hU : P₁.1 ∪ P₁.2 = M.E \ {F.tip} :=
    hM.union_eq_ground_sdiff_of_notMem hP₁ (hM.ground_eq ▸ F.tip_mem_ground) ht
  rw [← hU] at hw ⊢
  exact hM.exists_isExchangeSeq_missing_tip hP₁ hP₂ hc ht hw

end MissingTipExchange

end Papers.arxiv_2211_12750

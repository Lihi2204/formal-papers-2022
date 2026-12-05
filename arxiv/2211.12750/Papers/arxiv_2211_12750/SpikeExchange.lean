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

public import Papers.arxiv_2211_12750.SpikeNonTipBases
public import Papers.arxiv_2211_12750.SpikeBinary

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted Symmetric Exchange on Spikes and the Main Spike Theorem

This module formalizes Case 1 of Lemma 9, the complete Lemma 9 (for
compatible basis pairs missing any non-tip element), Theorem 10, the
resulting verification of the Weighted Hamidoune, Hamidoune, White, and Gabow conjectures for all
spikes, and a concrete rank-`3` binary spike non-vacuity and sharpness witness on `Fin 7` from
Section 5 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of
basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_legX_sameColor`: Case 1 of
  Lemma 9 (when `F.tip` and `F.legY i₀` have the same color in at least one of `P₁` or `P₂`).
- `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_legX`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_legX_sdiff`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_nonTip`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_nonTip_sdiff`: full Lemma 9
  for compatible basis pairs missing `F.legX i₀` or any non-tip element `s ∈ M.E \ {F.tip}`.
- `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq`,
  `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_ground`,
  `Papers.arxiv_2211_12750.IsSpike.exists_isExchangeSeq`,
  `Papers.arxiv_2211_12750.IsSpike.exists_isExchangeSeq_ground`: Theorem 10 for arbitrary
  compatible basis pairs of any spike.
- `Papers.arxiv_2211_12750.IsSpike.weightedHamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsSpike.hamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsSpike.whiteConjecture`,
  `Papers.arxiv_2211_12750.IsSpike.gabowConjecture`: conjecture consequences for spikes.
- `Papers.arxiv_2211_12750.binarySpike_fin7_exchange_not_strictlyMonotone`: concrete `Fin 7`
  rank-`3` binary spike witness exhibiting distinct compatible `IsBinarySpikeEvenColoring` pairs
  without a strictly monotone exchange sequence yet admitting bounded length/weight/multiplicity
  sequences.

## Source correspondence

In `weighted.tex`:
- Section 5, Lemma 9 (, lines 628–630 and Case 1, lines 643–669):
  `IsSpikeWith.exists_isExchangeSeq_missing_legX_sameColor`,
  `IsSpikeWith.exists_isExchangeSeq_missing_legX`,
  `IsSpikeWith.exists_isExchangeSeq_missing_nonTip`.
- Section 5, Theorem 10 (, lines 692–697): `IsSpikeWith.exists_isExchangeSeq`,
  `IsSpike.exists_isExchangeSeq`, `IsSpike.weightedHamidouneConjecture`,
  `IsSpike.hamidouneConjecture`, `IsSpike.whiteConjecture`, `IsSpike.gabowConjecture`.
- Section 5, Remark 11 (lines 699–704) contrasted with Theorem 10:
  `binarySpike_fin7_exchange_not_strictlyMonotone`.

## Formalization Notes

None (see `SpikeNonTipBases.lean` and `Spikes.lean` for upstream Section 2 and Lemma 9 notes).
-/

public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid

/-! ### 1. Exchange-bound wrappers and non-tip leg/transversal helpers -/

section ExchangeHelpers

variable {α : Type*} {r : ℕ}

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

private lemma inter_legX_eq_of_subset_sdiff_local (F : SpikeFrame α r) {i₀ : Fin r} {Z : Set α}
    (hZ : Z ⊆ F.ground \ {F.legX i₀}) :
    (F.legY i₀ ∈ Z → Z ∩ F.leg i₀ = {F.legY i₀} ∧ (Z ∩ F.leg i₀).ncard = 1) ∧
      (F.legY i₀ ∉ Z → Disjoint (F.leg i₀) Z ∧ (Z ∩ F.leg i₀).ncard = 0) := by
  have hx₀ : F.legX i₀ ∉ Z := fun hx ↦ (hZ hx).2 rfl
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have heq : Z ∩ F.leg i₀ = {F.legY i₀} := by
      ext x; simp only [SpikeFrame.leg_def, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hxZ, hx⟩ ↦ hx.elim (fun h ↦ False.elim (hx₀ (h ▸ hxZ))) id,
        fun h ↦ h.symm ▸ ⟨hy, Or.inr rfl⟩⟩
    exact ⟨heq, by rw [heq, ncard_singleton]⟩
  · have hdj : Disjoint (F.leg i₀) Z :=
      disjoint_left.mpr fun x hx hxZ ↦ hx.elim (fun h ↦ hx₀ (h ▸ hxZ)) (fun h ↦ hy (h ▸ hxZ))
    exact ⟨hdj, by rw [hdj.symm.inter_eq, ncard_empty]⟩

private lemma eq_of_sdiff_legX_and_inter_leg_local (F : SpikeFrame α r) (i₀ : Fin r) {X Y : Set α}
    (hX : X ⊆ F.ground \ {F.legX i₀}) (hY : Y ⊆ F.ground \ {F.legX i₀})
    (ht : F.tip ∈ X ↔ F.tip ∈ Y) (hy₀ : F.legY i₀ ∈ X ↔ F.legY i₀ ∈ Y)
    (hleg : ∀ i : Fin r, i ≠ i₀ → X ∩ F.leg i = Y ∩ F.leg i) : X = Y := by
  refine F.eq_of_tip_and_inter_leg (hX.trans sdiff_subset) (hY.trans sdiff_subset) ht fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    by_cases hy : F.legY i ∈ X
    · rw [((inter_legX_eq_of_subset_sdiff_local F hX).1 hy).1,
        ((inter_legX_eq_of_subset_sdiff_local F hY).1 (hy₀.mp hy)).1]
    · rw [((inter_legX_eq_of_subset_sdiff_local F hX).2 hy).1.symm.inter_eq,
        ((inter_legX_eq_of_subset_sdiff_local F hY).2 (mt hy₀.mpr hy)).1.symm.inter_eq]
  · exact hleg i hi

private lemma pair_eq_of_fst_eq_local {P Q : Set α × Set α} (hdjP : Disjoint P.1 P.2)
    (hdjQ : Disjoint Q.1 Q.2) (hc : AreCompatible P Q) (h1 : P.1 = Q.1) : P = Q := by
  refine Prod.ext h1 ?_
  have hU : P.1 ∪ P.2 = Q.1 ∪ Q.2 := hc
  calc P.2 = (P.1 ∪ P.2) \ P.1 := by rw [union_sdiff_left, hdjP.sdiff_eq_right]
    _ = (Q.1 ∪ Q.2) \ Q.1 := by rw [hU, h1]
    _ = Q.2 := by rw [union_sdiff_left, hdjQ.sdiff_eq_right]

private lemma union_eq_sdiff_legX_local {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {i₀ : Fin r} {P : Set α × Set α}
    (hP : IsBasisPair M P) (hx₀ : F.legX i₀ ∉ P.1 ∪ P.2) :
    P.1 ∪ P.2 = F.ground \ {F.legX i₀} := by
  rw [← hM.ground_eq]
  exact hM.union_eq_ground_sdiff_of_notMem hP (hM.ground_eq ▸ F.legX_mem_ground i₀) hx₀

private lemma inter_leg_union_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r} {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) {i : Fin r} (hi : i ≠ i₀) :
    (Q.1 ∩ F.leg i) ∪ (Q.2 ∩ F.leg i) = F.leg i := by
  rw [← union_inter_distrib_right, hU]
  exact inter_eq_self_of_subset_right
    (subset_sdiff_singleton (F.leg_subset_ground i) fun h ↦
      hi (F.mem_leg_inj h (F.legX_mem_leg i₀)))

private lemma ncard_inter_leg_add_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r}
    {Q : Set α × Set α} (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint Q.1 Q.2)
    {i : Fin r} (hi : i ≠ i₀) : (Q.1 ∩ F.leg i).ncard + (Q.2 ∩ F.leg i).ncard = 2 := by
  have h := ncard_union_eq (hdj.mono inter_subset_left inter_subset_left)
    ((F.leg_finite i).subset inter_subset_right) ((F.leg_finite i).subset inter_subset_right)
  rw [inter_leg_union_sdiff_legX F hU hi, F.ncard_leg] at h; exact h.symm

private lemma exists_pair_inter_leg_eq_one (F : SpikeFrame α r) {i₀ : Fin r}
    {Q : Set α × Set α} (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint Q.1 Q.2)
    {i : Fin r} (hi : i ≠ i₀) (h1 : (Q.1 ∩ F.leg i).ncard = 1) :
    ∃ e f, e ∈ Q.1 ∧ f ∈ Q.2 ∧ e ∈ F.leg i ∧ f ∈ F.leg i ∧ e ≠ f ∧
      Q.1 ∩ F.leg i = {e} ∧ Q.2 ∩ F.leg i = {f} ∧ F.leg i = {e, f} := by
  have h2 : (Q.2 ∩ F.leg i).ncard = 1 := by
    have := ncard_inter_leg_add_sdiff_legX F hU hdj hi; omega
  obtain ⟨e, he1, heleg⟩ := nonempty_of_ncard_ne_zero (by rw [h1]; exact one_ne_zero)
  obtain ⟨f, hf2, hfleg⟩ := nonempty_of_ncard_ne_zero (by rw [h2]; exact one_ne_zero)
  have hQe : Q.1 ∩ F.leg i = {e} := (eq_of_subset_of_ncard_le
    (singleton_subset_iff.mpr (⟨he1, heleg⟩ : e ∈ Q.1 ∩ F.leg i))
    (by rw [h1, ncard_singleton]) ((F.leg_finite i).subset inter_subset_right)).symm
  have hQf : Q.2 ∩ F.leg i = {f} := (eq_of_subset_of_ncard_le
    (singleton_subset_iff.mpr (⟨hf2, hfleg⟩ : f ∈ Q.2 ∩ F.leg i))
    (by rw [h2, ncard_singleton]) ((F.leg_finite i).subset inter_subset_right)).symm
  have hne : e ≠ f := fun h ↦ hdj.notMem_of_mem_left he1 (h ▸ hf2)
  exact ⟨e, f, he1, hf2, heleg, hfleg, hne, hQe, hQf,
    by rw [← inter_leg_union_sdiff_legX F hU hi, hQe, hQf, singleton_union]⟩

private lemma symmExchange_partition_sdiff_legX (F : SpikeFrame α r) (i₀ : Fin r)
    {P : Set α × Set α} (hU : P.1 ∪ P.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint P.1 P.2)
    {e f : α} (he : e ∈ P.1) (hf : f ∈ P.2) :
    (symmExchange P e f).1 ∪ (symmExchange P e f).2 = F.ground \ {F.legX i₀} ∧
      Disjoint (symmExchange P e f).1 (symmExchange P e f).2 := by
  have hne : e ≠ f := fun h ↦ hdj.notMem_of_mem_left he (h ▸ hf)
  refine ⟨?_, disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  · rw [← hU]; ext x
    simp only [symmExchange_fst, symmExchange_snd, mem_union, mem_insert_iff, mem_sdiff,
      mem_singleton_iff]; grind
  · simp only [symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
      mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | ⟨hxP1, hxe⟩
    · exact hx2.elim (fun hfe ↦ hne hfe.symm) (fun ⟨_, hff⟩ ↦ hff rfl)
    · exact hx2.elim hxe fun ⟨hxP2, _⟩ ↦ hdj.notMem_of_mem_left hxP1 hxP2

private lemma notMem_leg_of_ne (F : SpikeFrame α r) {x : α} {a b : Fin r}
    (hx : x ∈ F.leg a) (h : b ≠ a) : x ∉ F.leg b := fun hxb ↦ h (F.mem_leg_inj hxb hx)

private lemma insert_sdiff_inter_of_notMem {X S : Set α} {e f : α}
    (he : e ∉ S) (hf : f ∉ S) : insert f (X \ {e}) ∩ S = X ∩ S := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind

private lemma insert_sdiff_inter_of_notMem_left {X S : Set α} {e f : α}
    (he : e ∉ S) (hf : f ∈ S) : insert f (X \ {e}) ∩ S = insert f (X ∩ S) := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind

private lemma insert_sdiff_inter_of_notMem_right {X S : Set α} {e f : α}
    (hf : f ∉ S) : insert f (X \ {e}) ∩ S = (X ∩ S) \ {e} := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind

private lemma notMem_biUnion_leg_of_ne (F : SpikeFrame α r) {S : Finset (Fin r)} {a : Fin r}
    {x : α} (hx : x ∈ F.leg a) (ha : a ∉ S) : x ∉ ⋃ i ∈ S, F.leg i := fun h ↦ by
  obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp h; exact ha (F.mem_leg_inj hxi hx ▸ hiS)

private lemma notMem_biUnion_leg_tip (F : SpikeFrame α r) (S : Finset (Fin r)) :
    F.tip ∉ ⋃ i ∈ S, F.leg i := fun h ↦ by
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h; exact F.tip_notMem_leg i hi

private lemma not_mem_c3_of_sdiff_singleton_subset {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {Z₁ Z₂ : Set α} {a : α}
    (hZ₁ : Z₁ ∈ C₃) (hZ₂_sub : Z₁ \ {a} ⊆ Z₂) (ha₁ : a ∈ Z₁) (ha₂ : a ∉ Z₂) : Z₂ ∉ C₃ := by
  intro hZ₂
  have htr₁ := hM.transversal_of_mem hZ₁
  have hne : Z₁ ≠ Z₂ := fun h ↦ ha₂ (h ▸ ha₁)
  have hle := (ncard_le_ncard (subset_inter sdiff_subset hZ₂_sub)
    (htr₁.finite.subset inter_subset_left)).trans (hM.ncard_inter_le hZ₁ hZ₂ hne)
  have h1 := ncard_sdiff_singleton_add_one ha₁ htr₁.finite
  have hcard := htr₁.ncard_eq; have hr := hM.three_le; omega

private lemma isTransversalLegSet_sdiff_legX {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {Z : Set α}
    (hZsub : Z ⊆ F.ground \ {F.legX i₀}) (ht : F.tip ∉ Z) (hy₀ : F.legY i₀ ∈ Z)
    (hsplit : ∀ i : Fin r, i ≠ i₀ → (Z ∩ F.leg i).ncard = 1) :
    F.IsTransversalLegSet Z := by
  classical
  have hr := hM.three_le
  have hsum := F.ncard_sdiff_tip_eq_sum_leg (hZsub.trans sdiff_subset)
  rw [sdiff_singleton_eq_self ht, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ((inter_legX_eq_of_subset_sdiff_local F hZsub).1 hy₀).2] at hsum
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, (Z ∩ F.leg i).ncard =
      ∑ _ ∈ Finset.univ.erase i₀, 1 :=
    Finset.sum_congr rfl fun i hi ↦ hsplit i (Finset.mem_erase.mp hi).1
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hsum
  refine ⟨hZsub.trans sdiff_subset, by omega, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; exact ((inter_legX_eq_of_subset_sdiff_local F hZsub).1 hy₀).2
  · exact hsplit i hi

private lemma isTransversalLegSet_insert_legY_sdiff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ rIdx : Fin r) (hrIdx : rIdx ≠ i₀)
    {P : Set α × Set α} (hU : P.1 ∪ P.2 = F.ground \ {F.legX i₀}) (ht : F.tip ∈ P.1)
    (hdj : Disjoint P.1 P.2) (hrIdx_sub : F.leg rIdx ⊆ P.2)
    (hP2_other : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P.2 ∩ F.leg i).ncard = 1)
    {a b : α} (ha : a ∈ F.leg rIdx) (hb : b ∈ F.leg rIdx) (hab : a ≠ b) :
    F.IsTransversalLegSet (insert (F.legY i₀) (P.2 \ {a})) := by
  have hleg : F.leg rIdx = {a, b} :=
    (eq_of_subset_of_ncard_le (pair_subset ha hb) (by rw [F.ncard_leg, ncard_pair hab])
      (F.leg_finite rIdx)).symm
  have hsub : insert (F.legY i₀) (P.2 \ {a}) ⊆ F.ground \ {F.legX i₀} :=
    insert_subset ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩
      (sdiff_subset.trans (subset_union_right.trans hU.le))
  refine isTransversalLegSet_sdiff_legX hM i₀ hsub
    (by rintro (h | ⟨hx, _⟩); exacts [F.tip_ne_legY i₀ h, hdj.notMem_of_mem_left ht hx])
    (Or.inl rfl) fun i hii₀ ↦ ?_
  by_cases hir : i = rIdx
  · subst hir
    have heq : insert (F.legY i₀) (P.2 \ {a}) ∩ F.leg i = {b} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      refine ⟨fun ⟨hx, hxi⟩ ↦ ?_, fun h ↦ h ▸ ⟨Or.inr ⟨hrIdx_sub hb, hab.symm⟩, hb⟩⟩
      rcases hx with rfl | ⟨_, hne⟩
      · exact False.elim (hii₀ (F.mem_leg_inj (F.legY_mem_leg i₀) hxi).symm)
      · exact (hleg ▸ hxi).resolve_left hne
    rw [heq, ncard_singleton]
  · rw [insert_sdiff_inter_of_notMem (notMem_leg_of_ne F ha hir)
      (notMem_leg_of_ne F (F.legY_mem_leg i₀) hii₀)]
    exact hP2_other i hii₀ hir

private lemma elemUseCount_append_three {S : Finset (Fin r)} {F : SpikeFrame α r}
    {seq₁ : List (α × α)} (hcnt0 : ∀ z ∉ ⋃ i ∈ S, F.leg i, elemUseCount seq₁ z = 0)
    (hcnt1 : ∀ x, elemUseCount seq₁ x ≤ 1)
    {a₁ b₁ a₂ b₂ a₃ b₃ u v : α}
    (ha₁ : a₁ ∉ ⋃ i ∈ S, F.leg i) (hb₁ : b₁ ∉ ⋃ i ∈ S, F.leg i)
    (ha₂ : a₂ ∉ ⋃ i ∈ S, F.leg i) (hb₂ : b₂ ∉ ⋃ i ∈ S, F.leg i)
    (ha₃ : a₃ ∉ ⋃ i ∈ S, F.leg i) (hb₃ : b₃ ∉ ⋃ i ∈ S, F.leg i)
    (hu : u ∉ ⋃ i ∈ S, F.leg i) (hv : v ∉ ⋃ i ∈ S, F.leg i)
    (htail_u : elemUseCount [(a₁, b₁), (a₂, b₂), (a₃, b₃)] u ≤ 2)
    (htail_v : elemUseCount [(a₁, b₁), (a₂, b₂), (a₃, b₃)] v = 0)
    (htail_rest : ∀ x, x ≠ u → elemUseCount [(a₁, b₁), (a₂, b₂), (a₃, b₃)] x ≤ 1) :
    let seq := seq₁ ++ [(a₁, b₁), (a₂, b₂), (a₃, b₃)]
    elemUseCount seq u ≤ 2 ∧ elemUseCount seq v = 0 ∧
      ∀ x, x ≠ u → elemUseCount seq x ≤ 1 := by
  intro seq
  have hne : ∀ {y x : α}, y ∉ ⋃ i ∈ S, F.leg i → x ∈ ⋃ i ∈ S, F.leg i → y ≠ x :=
    fun hy hx h ↦ hy (h ▸ hx)
  have htail0 : ∀ x ∈ ⋃ i ∈ S, F.leg i,
      elemUseCount [(a₁, b₁), (a₂, b₂), (a₃, b₃)] x = 0 := fun x hx ↦ by
    rw [elemUseCount_cons_of_ne (hne ha₁ hx) (hne hb₁ hx),
      elemUseCount_cons_of_ne (hne ha₂ hx) (hne hb₂ hx),
      elemUseCount_cons_of_ne (hne ha₃ hx) (hne hb₃ hx), elemUseCount_nil]
  refine ⟨?_, ?_, fun x hxu ↦ ?_⟩
  · rw [elemUseCount_append, hcnt0 u hu, zero_add]; exact htail_u
  · rw [elemUseCount_append, hcnt0 v hv, htail_v]
  · rw [elemUseCount_append]
    by_cases hx : x ∈ ⋃ i ∈ S, F.leg i
    · rw [htail0 x hx, add_zero]; exact hcnt1 x
    · rw [hcnt0 x hx, zero_add]; exact htail_rest x hxu

private lemma swap_legY_to_leg_elem {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) (i₀ rIdx : Fin r) (hrIdx : rIdx ≠ i₀)
    {P'₁ : Set α × Set α} (hP'₁ : IsBasisPair M P'₁)
    (hU' : P'₁.1 ∪ P'₁.2 = F.ground \ {F.legX i₀})
    (ht' : F.tip ∈ P'₁.1) (hy' : F.legY i₀ ∈ P'₁.1) (hrIdx_sub : F.leg rIdx ⊆ P'₁.2)
    (hsp' : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P'₁.1 ∩ F.leg i).ncard = 1)
    {a : α} (ha : a ∈ F.leg rIdx) (hBa : M.IsBase (insert (F.legY i₀) (P'₁.2 \ {a}))) :
    let Q := symmExchange P'₁ (F.legY i₀) a
    IsBasisPair M Q ∧ IsFeasibleExchange M P'₁ (F.legY i₀) a ∧
      Q.1 ∪ Q.2 = F.ground \ {F.legX i₀} ∧ F.tip ∈ Q.1 ∧ F.legY i₀ ∉ Q.1 ∧
      Q.1 ∩ F.leg rIdx = {a} ∧ (∀ i : Fin r, i ≠ i₀ → (Q.1 ∩ F.leg i).ncard = 1) ∧
      (∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → Q.1 ∩ F.leg i = P'₁.1 ∩ F.leg i) := by
  intro Q
  have ha2 : a ∈ P'₁.2 := hrIdx_sub ha
  obtain ⟨hUQ, hdjQ⟩ := symmExchange_partition_sdiff_legX F i₀ hU' hP'₁.disjoint hy' ha2
  have htQ : F.tip ∈ Q.1 := Or.inr ⟨ht', F.tip_ne_legY i₀⟩
  have hyQ : F.legY i₀ ∉ Q.1 := by
    rintro (h | ⟨_, hne⟩)
    · exact hrIdx (F.mem_leg_inj ha (h ▸ F.legY_mem_leg i₀))
    · exact hne rfl
  have hQr : Q.1 ∩ F.leg rIdx = {a} := by
    have hdis : P'₁.1 ∩ F.leg rIdx = ∅ := (hP'₁.disjoint.mono_right hrIdx_sub).inter_eq
    rw [symmExchange_fst, insert_sdiff_inter_of_notMem_left
      (notMem_leg_of_ne F (F.legY_mem_leg i₀) hrIdx) ha, hdis, insert_empty_eq]
  have hQ_other : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → Q.1 ∩ F.leg i = P'₁.1 ∩ F.leg i :=
    fun i hii₀ hir ↦ by
      rw [symmExchange_fst, insert_sdiff_inter_of_notMem
        (notMem_leg_of_ne F (F.legY_mem_leg i₀) hii₀) (notMem_leg_of_ne F ha hir)]
  have hQ_sp : ∀ i : Fin r, i ≠ i₀ → (Q.1 ∩ F.leg i).ncard = 1 := fun i hii₀ ↦ by
    by_cases hir : i = rIdx
    · subst hir; rw [hQr, ncard_singleton]
    · rw [hQ_other i hii₀ hir]; exact hsp' i hii₀ hir
  have hBQ1 : M.IsBase Q.1 := (hM.isBase_sdiff_legX_iff i₀ (subset_union_left.trans hUQ.le)).mpr
    (Or.inr (Or.inl ⟨htQ, hyQ, hQ_sp⟩))
  have hfeas : IsFeasibleExchange M P'₁ (F.legY i₀) a :=
    ⟨⟨hy', hP'₁.disjoint.notMem_of_mem_left hy'⟩, ⟨ha2, hP'₁.disjoint.notMem_of_mem_right ha2⟩,
      hBQ1, hBa⟩
  exact ⟨hfeas.isBasisPair_symmExchange hP'₁, hfeas, hUQ, htQ, hyQ, hQr, hQ_sp, hQ_other⟩

end ExchangeHelpers

/-! ### 2. Case 1 of Lemma 9 (same color for `F.tip` and `F.legY i₀` in `P₁` or `P₂`) -/

section MissingLegXSameColor

variable {α : Type*} {r : ℕ}

private lemma case12_aux {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ}
    (hM : IsSpikeWith M r F C₃) (i₀ rIdx : Fin r) (hrIdx : rIdx ≠ i₀)
    {P₁ P'₁ P₂ : Set α × Set α} {seq₁ : List (α × α)}
    (hP'₁ : IsBasisPair M P'₁) (hP₂ : IsBasisPair M P₂) (hc' : AreCompatible P'₁ P₂)
    (hU' : P'₁.1 ∪ P'₁.2 = F.ground \ {F.legX i₀})
    (hU₂ : P₂.1 ∪ P₂.2 = F.ground \ {F.legX i₀})
    (hmono₁ : IsStrictlyMonotoneSeq M P₂ P₁ seq₁ P'₁)
    (ht' : F.tip ∈ P'₁.1) (hy' : F.legY i₀ ∈ P'₁.1) (hrIdx_sub : F.leg rIdx ⊆ P'₁.2)
    (hagree_all : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → P'₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i)
    (hdiff₂ : ¬ (F.tip ∈ P₂.1 ↔ F.legY i₀ ∈ P₂.1))
    (hsp₂_r : (P₂.1 ∩ F.leg rIdx).ncard = 1)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) : ExchBound M r w P₁ P₂ := by
  classical
  obtain ⟨f, _, _, _, hfleg, _, _, hP₂f, _, _⟩ :=
    exists_pair_inter_leg_eq_one F hU₂ hP₂.disjoint hrIdx hsp₂_r
  have hf_2 : f ∈ P'₁.2 := hrIdx_sub hfleg
  let e := if F.tip ∈ P₂.1 then F.legY i₀ else F.tip
  have he_1 : e ∈ P'₁.1 := by dsimp only [e]; split_ifs <;> assumption
  have hf_not_tip : f ≠ F.tip := fun h ↦ F.tip_notMem_leg rIdx (h ▸ hfleg)
  have hf_not_y₀ : f ≠ F.legY i₀ :=
    fun h ↦ hrIdx (F.mem_leg_inj hfleg (h ▸ F.legY_mem_leg i₀))
  have hfst : insert f (P'₁.1 \ {e}) = P₂.1 := by
    refine eq_of_sdiff_legX_and_inter_leg_local F i₀
      (insert_subset (subset_union_right.trans hU'.le hf_2)
        (sdiff_subset.trans (subset_union_left.trans hU'.le)))
      (subset_union_left.trans hU₂.le) ?_ ?_ fun i hii₀ ↦ ?_
    · by_cases ht2 : F.tip ∈ P₂.1 <;> simp [e, ht2, ht', hf_not_tip.symm, F.tip_ne_legY i₀]
    · by_cases ht2 : F.tip ∈ P₂.1
      · have hy2 : F.legY i₀ ∉ P₂.1 := fun hy ↦ hdiff₂ (iff_of_true ht2 hy)
        simp [e, ht2, hy2, hf_not_y₀.symm]
      · have hy2 : F.legY i₀ ∈ P₂.1 := by_contra fun hy ↦ hdiff₂ (iff_of_false ht2 hy)
        simp [e, ht2, hy2, hy', (F.tip_ne_legY i₀).symm]
    · by_cases hir : i = rIdx
      · subst hir
        have hdis : P'₁.1 ∩ F.leg i = ∅ := (hP'₁.disjoint.mono_right hrIdx_sub).inter_eq
        have he_not : e ∉ F.leg i := by
          dsimp only [e]; split_ifs
          · exact notMem_leg_of_ne F (F.legY_mem_leg i₀) hrIdx
          · exact F.tip_notMem_leg i
        rw [insert_sdiff_inter_of_notMem_left he_not hfleg, hdis, insert_empty_eq, hP₂f]
      · have he_not : e ∉ F.leg i := by
          dsimp only [e]; split_ifs
          · exact notMem_leg_of_ne F (F.legY_mem_leg i₀) hii₀
          · exact F.tip_notMem_leg i
        rw [insert_sdiff_inter_of_notMem he_not (notMem_leg_of_ne F hfleg hir),
          hagree_all i hii₀ hir]
  exact ExchBound.of_strictlyMonotone hM hw
    (hmono₁.append (strictlyMonotone_single_to_target hP'₁ hP₂ hc' he_1 hf_2 hfst))

private lemma case13_same_leg {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ}
    (hM : IsSpikeWith M r F C₃) (i₀ rIdx : Fin r) (hrIdx : rIdx ≠ i₀)
    {P₁ P'₁ P₂ : Set α × Set α} {seq₁ : List (α × α)}
    (hP'₁ : IsBasisPair M P'₁) (hP₂ : IsBasisPair M P₂) (hc' : AreCompatible P'₁ P₂)
    (hU' : P'₁.1 ∪ P'₁.2 = F.ground \ {F.legX i₀})
    (hU₂ : P₂.1 ∪ P₂.2 = F.ground \ {F.legX i₀})
    (hmono₁ : IsStrictlyMonotoneSeq M P₂ P₁ seq₁ P'₁)
    (ht' : F.tip ∈ P'₁.1) (hy' : F.legY i₀ ∈ P'₁.1) (hrIdx_sub : F.leg rIdx ⊆ P'₁.2)
    (hagree_all : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → P'₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i)
    (hsp' : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P'₁.1 ∩ F.leg i).ncard = 1)
    (ht₂ : F.tip ∉ P₂.1) (hy₂ : F.legY i₀ ∉ P₂.1) (hrIdx_sub₂ : F.leg rIdx ⊆ P₂.1)
    {a b : α} (ha : a ∈ F.leg rIdx) (hb : b ∈ F.leg rIdx) (hab : a ≠ b)
    (hBa : M.IsBase (insert (F.legY i₀) (P'₁.2 \ {a})))
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) : ExchBound M r w P₁ P₂ := by
  have hleg_eq : F.leg rIdx = {a, b} :=
    (eq_of_subset_of_ncard_le (pair_subset ha hb) (by rw [F.ncard_leg, ncard_pair hab])
      (F.leg_finite rIdx)).symm
  have hb_2 : b ∈ P'₁.2 := hrIdx_sub hb
  have hb_not_y₀ : b ≠ F.legY i₀ := fun h ↦ hrIdx (F.mem_leg_inj hb (h ▸ F.legY_mem_leg i₀))
  have hb_not_tip : b ≠ F.tip := fun h ↦ F.tip_notMem_leg rIdx (h ▸ hb)
  let Q := symmExchange P'₁ (F.legY i₀) a
  obtain ⟨hQBP, hfeas1, hUQ, htQ, hyQ, hQ1_r, _, hQ_other⟩ :=
    swap_legY_to_leg_elem hM i₀ rIdx hrIdx hP'₁ hU' ht' hy' hrIdx_sub hsp' ha hBa
  have hstep1 : IsStrictlyMonotoneSeq M P₂ P'₁ [(F.legY i₀, a)] Q :=
    IsStrictlyMonotoneSeq.single hP'₁ hfeas1 ⟨hy', hy₂⟩ ⟨hrIdx_sub ha, hrIdx_sub₂ ha⟩
  have hcQ : AreCompatible Q P₂ := hfeas1.areCompatible_symmExchange.symm.trans hc'
  have hbQ2 : b ∈ Q.2 := Or.inr ⟨hb_2, hab.symm⟩
  have hfst : insert b (Q.1 \ {F.tip}) = P₂.1 := by
    refine eq_of_sdiff_legX_and_inter_leg_local F i₀
      (insert_subset (subset_union_right.trans hUQ.le hbQ2)
        (sdiff_subset.trans (subset_union_left.trans hUQ.le)))
      (subset_union_left.trans hU₂.le) (by simp [ht₂, hb_not_tip.symm])
      (iff_of_false (by rintro (h | ⟨hx, _⟩); exacts [hb_not_y₀ h.symm, hyQ hx]) hy₂)
      fun i hii₀ ↦ ?_
    by_cases hir : i = rIdx
    · subst hir
      rw [insert_sdiff_inter_of_notMem_left (F.tip_notMem_leg i) hb, hQ1_r, pair_comm, ← hleg_eq,
        inter_eq_self_of_subset_right hrIdx_sub₂]
    · rw [insert_sdiff_inter_of_notMem (F.tip_notMem_leg i) (notMem_leg_of_ne F hb hir),
        hQ_other i hii₀ hir, hagree_all i hii₀ hir]
  have hstep2 := strictlyMonotone_single_to_target hQBP hP₂ hcQ htQ hbQ2 hfst
  exact ExchBound.of_strictlyMonotone hM hw ((hmono₁.append hstep1).append hstep2)

private lemma case13_diff_leg {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ}
    (hM : IsSpikeWith M r F C₃) (i₀ rIdx ℓ : Fin r) (hrIdx : rIdx ≠ i₀) (hℓi₀ : ℓ ≠ i₀)
    (hℓr : ℓ ≠ rIdx) {P₁ P'₁ P₂ : Set α × Set α} {seq₁ : List (α × α)} {S : Finset (Fin r)}
    (hi₀S : i₀ ∉ S) (hrIdxS : rIdx ∉ S) (hℓS : ℓ ∉ S)
    (hP'₁ : IsBasisPair M P'₁) (hP₂ : IsBasisPair M P₂) (hc' : AreCompatible P'₁ P₂)
    (hU₁ : P₁.1 ∪ P₁.2 = F.ground \ {F.legX i₀})
    (hU' : P'₁.1 ∪ P'₁.2 = F.ground \ {F.legX i₀})
    (hU₂ : P₂.1 ∪ P₂.2 = F.ground \ {F.legX i₀})
    (hmono₁ : IsStrictlyMonotoneSeq M P₂ P₁ seq₁ P'₁)
    (hcnt0 : ∀ z ∉ ⋃ i ∈ S, F.leg i, elemUseCount seq₁ z = 0)
    (hcnt1 : ∀ x, elemUseCount seq₁ x ≤ 1)
    (ht' : F.tip ∈ P'₁.1) (hy' : F.legY i₀ ∈ P'₁.1)
    (hrIdx_sub : F.leg rIdx ⊆ P'₁.2) (hsp'ℓ : (P'₁.1 ∩ F.leg ℓ).ncard = 1)
    (hagree_other : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → i ≠ ℓ → P'₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i)
    (hsp'_other : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → i ≠ ℓ → (P'₁.1 ∩ F.leg i).ncard = 1)
    (ht₂ : F.tip ∉ P₂.1) (hy₂ : F.legY i₀ ∉ P₂.1) (hℓsub₂ : F.leg ℓ ⊆ P₂.1)
    (hsp₂_r : (P₂.1 ∩ F.leg rIdx).ncard = 1)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) : ExchBound M r w P₁ P₂ := by
  classical
  obtain ⟨xℓ, yℓ, hxℓ1, hyℓ2, hxℓ_leg, hyℓ_leg, hxℓyℓ, hP'ℓ1, _, hlegℓ⟩ :=
    exists_pair_inter_leg_eq_one F hU' hP'₁.disjoint hℓi₀ hsp'ℓ
  obtain ⟨xr, yr, hxr_P21, _, hxr_leg, hyr_leg, hxryr, hP2r1, _, hlegr⟩ :=
    exists_pair_inter_leg_eq_one F hU₂ hP₂.disjoint hrIdx hsp₂_r
  have hxr_2 : xr ∈ P'₁.2 := hrIdx_sub hxr_leg
  have hyr_2 : yr ∈ P'₁.2 := hrIdx_sub hyr_leg
  have hnot_y₀ : ∀ {a : Fin r} {z : α}, a ≠ i₀ → z ∈ F.leg a → z ≠ F.legY i₀ :=
    fun ha hza h ↦ ha (F.mem_leg_inj hza (h ▸ F.legY_mem_leg i₀))
  have hxℓ_not_y₀ := hnot_y₀ hℓi₀ hxℓ_leg; have hyℓ_not_y₀ := hnot_y₀ hℓi₀ hyℓ_leg
  have hxr_not_y₀ := hnot_y₀ hrIdx hxr_leg; have hyr_not_y₀ := hnot_y₀ hrIdx hyr_leg
  have hxℓ_not_tip : xℓ ≠ F.tip := fun h ↦ F.tip_notMem_leg ℓ (h ▸ hxℓ_leg)
  have hyℓ_not_tip : yℓ ≠ F.tip := fun h ↦ F.tip_notMem_leg ℓ (h ▸ hyℓ_leg)
  have hxr_not_tip : xr ≠ F.tip := fun h ↦ F.tip_notMem_leg rIdx (h ▸ hxr_leg)
  have hyr_not_tip : yr ≠ F.tip := fun h ↦ F.tip_notMem_leg rIdx (h ▸ hyr_leg)
  have hne_ℓr : ∀ {u v : α}, u ∈ F.leg ℓ → v ∈ F.leg rIdx → u ≠ v :=
    fun hu hv h ↦ hℓr (F.mem_leg_inj hu (h ▸ hv))
  have hxℓ_xr := hne_ℓr hxℓ_leg hxr_leg; have hxℓ_yr := hne_ℓr hxℓ_leg hyr_leg
  have hyℓ_xr := hne_ℓr hyℓ_leg hxr_leg; have hyℓ_yr := hne_ℓr hyℓ_leg hyr_leg
  have ht'2 : F.tip ∉ P'₁.2 := hP'₁.disjoint.notMem_of_mem_left ht'
  have hsp'_all : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P'₁.1 ∩ F.leg i).ncard = 1 :=
    fun i hii₀ hir ↦ by
      by_cases hiℓ : i = ℓ
      · subst hiℓ; exact hsp'ℓ
      · exact hsp'_other i hii₀ hir hiℓ
  have hP'2_other : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P'₁.2 ∩ F.leg i).ncard = 1 :=
    fun i hii₀ hir ↦ by
      have := ncard_inter_leg_add_sdiff_legX F hU' hP'₁.disjoint hii₀
      have := hsp'_all i hii₀ hir; omega
  let Z₁ : Set α := insert (F.legY i₀) (P'₁.2 \ {xr})
  have hZ₁_tr : F.IsTransversalLegSet Z₁ :=
    isTransversalLegSet_insert_legY_sdiff hM i₀ rIdx hrIdx hU' ht' hP'₁.disjoint hrIdx_sub
      hP'2_other hxr_leg hyr_leg hxryr
  by_cases hZ₁_base : M.IsBase Z₁
  · let Q := symmExchange P'₁ (F.legY i₀) xr
    obtain ⟨hQBP, hfeas1, hUQ, htQ, hyQ, hQr, _, hQ_other⟩ :=
      swap_legY_to_leg_elem hM i₀ rIdx hrIdx hP'₁ hU' ht' hy' hrIdx_sub hsp'_all hxr_leg hZ₁_base
    have hstep1 : IsStrictlyMonotoneSeq M P₂ P'₁ [(F.legY i₀, xr)] Q :=
      IsStrictlyMonotoneSeq.single hP'₁ hfeas1 ⟨hy', hy₂⟩ ⟨hxr_2, hxr_P21⟩
    have hcQ : AreCompatible Q P₂ := hfeas1.areCompatible_symmExchange.symm.trans hc'
    have hyℓQ2 : yℓ ∈ Q.2 := Or.inr ⟨hyℓ2, hyℓ_xr⟩
    have hfst : insert yℓ (Q.1 \ {F.tip}) = P₂.1 := by
      refine eq_of_sdiff_legX_and_inter_leg_local F i₀
        (insert_subset (subset_union_right.trans hUQ.le hyℓQ2)
          (sdiff_subset.trans (subset_union_left.trans hUQ.le)))
        (subset_union_left.trans hU₂.le) (by simp [ht₂, hyℓ_not_tip.symm])
        (iff_of_false (by rintro (h | ⟨hx, _⟩); exacts [hyℓ_not_y₀ h.symm, hyQ hx]) hy₂)
        fun i hii₀ ↦ ?_
      by_cases hiℓ : i = ℓ
      · subst hiℓ
        rw [insert_sdiff_inter_of_notMem_left (F.tip_notMem_leg i) hyℓ_leg,
          hQ_other i hii₀ hℓr, hP'ℓ1, pair_comm, ← hlegℓ, inter_eq_self_of_subset_right hℓsub₂]
      · rw [insert_sdiff_inter_of_notMem (F.tip_notMem_leg i) (notMem_leg_of_ne F hyℓ_leg hiℓ)]
        by_cases hir : i = rIdx
        · subst hir; rw [hQr, hP2r1]
        · rw [hQ_other i hii₀ hir]; exact hagree_other i hii₀ hir hiℓ
    have hstep2 := strictlyMonotone_single_to_target hQBP hP₂ hcQ htQ hyℓQ2 hfst
    exact ExchBound.of_strictlyMonotone hM hw ((hmono₁.append hstep1).append hstep2)
  · have hZ₁_C3 : Z₁ ∈ C₃ := by
      simpa [hM.isBase_iff_of_isTransversalLegSet hZ₁_tr] using hZ₁_base
    let Z₂ : Set α := insert (F.legY i₀) (P'₁.2 \ {yr})
    have hZ₂_tr : F.IsTransversalLegSet Z₂ :=
      isTransversalLegSet_insert_legY_sdiff hM i₀ rIdx hrIdx hU' ht' hP'₁.disjoint hrIdx_sub
        hP'2_other hyr_leg hxr_leg hxryr.symm
    have hZ₂_base : M.IsBase Z₂ := (hM.isBase_iff_of_isTransversalLegSet hZ₂_tr).mpr <|
      not_mem_c3_of_sdiff_singleton_subset hM hZ₁_C3
        (fun x hx ↦ hx.1.elim Or.inl fun hx' ↦ Or.inr ⟨hx'.1, fun h ↦ hx.2 (h ▸ rfl)⟩)
        (Or.inr ⟨hyr_2, hxryr.symm⟩)
        (by rintro (h | ⟨_, hne⟩); exacts [hyr_not_y₀ h, hne rfl])
    let Z₃ : Set α := insert xℓ (insert (F.legY i₀) ((P'₁.2 \ {xr}) \ {yℓ}))
    have hZ₃_sub : Z₃ ⊆ F.ground \ {F.legX i₀} :=
      insert_subset ⟨F.leg_subset_ground ℓ hxℓ_leg,
        fun h ↦ hℓi₀ (F.mem_leg_inj hxℓ_leg (h ▸ F.legX_mem_leg i₀))⟩
        (insert_subset ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩
          (sdiff_subset.trans (sdiff_subset.trans (subset_union_right.trans hU'.le))))
    have hZ₃_tr : F.IsTransversalLegSet Z₃ := by
      refine isTransversalLegSet_sdiff_legX hM i₀ hZ₃_sub
        (by rintro (h | h | ⟨⟨hx, _⟩, _⟩)
            exacts [hxℓ_not_tip h.symm, F.tip_ne_legY i₀ h, ht'2 hx])
        (Or.inr (Or.inl rfl)) fun i hii₀ ↦ ?_
      by_cases hiℓ : i = ℓ
      · subst hiℓ
        have heq : Z₃ ∩ F.leg i = {xℓ} := by
          ext x; simp only [Z₃, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
          refine ⟨fun ⟨hx, hxi⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Or.inl rfl, hxℓ_leg⟩⟩
          rcases hx with rfl | hxy | ⟨⟨_, _⟩, hne⟩
          · rfl
          · exact False.elim (hℓi₀ (F.mem_leg_inj hxi (hxy ▸ F.legY_mem_leg i₀)))
          · exact (hlegℓ ▸ hxi).resolve_right hne
        rw [heq, ncard_singleton]
      · by_cases hir : i = rIdx
        · subst hir
          have heq : Z₃ ∩ F.leg i = {yr} := by
            ext x; simp only [Z₃, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            refine ⟨fun ⟨hx, hxi⟩ ↦ ?_,
              fun h ↦ h ▸ ⟨Or.inr (Or.inr ⟨⟨hyr_2, hxryr.symm⟩, hyℓ_yr.symm⟩), hyr_leg⟩⟩
            rcases hx with rfl | hxy | ⟨⟨_, hne⟩, _⟩
            · exact False.elim (hℓr (F.mem_leg_inj hxℓ_leg hxi))
            · exact False.elim (hii₀ (F.mem_leg_inj hxi (hxy ▸ F.legY_mem_leg i₀)))
            · exact (hlegr ▸ hxi).resolve_left hne
          rw [heq, ncard_singleton]
        · have heq : Z₃ ∩ F.leg i = P'₁.2 ∩ F.leg i := by
            ext x; simp only [Z₃, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            refine and_congr_left fun hxi ↦ ⟨?_, fun hx2 ↦ Or.inr (Or.inr
              ⟨⟨hx2, fun h ↦ hir (F.mem_leg_inj hxi (h ▸ hxr_leg))⟩,
                fun h ↦ hiℓ (F.mem_leg_inj hxi (h ▸ hyℓ_leg))⟩)⟩
            rintro (rfl | rfl | ⟨⟨hx2, _⟩, _⟩)
            · exact False.elim (hiℓ (F.mem_leg_inj hxi hxℓ_leg))
            · exact False.elim (hii₀ (F.mem_leg_inj hxi (F.legY_mem_leg i₀)))
            · exact hx2
          rw [heq]; exact hP'2_other i hii₀ hir
    have hZ₃_base : M.IsBase Z₃ := (hM.isBase_iff_of_isTransversalLegSet hZ₃_tr).mpr <|
      not_mem_c3_of_sdiff_singleton_subset hM hZ₁_C3
        (fun x hx ↦ hx.1.elim (fun h ↦ Or.inr (Or.inl h)) fun hx' ↦
          Or.inr (Or.inr ⟨hx', hx.2⟩))
        (Or.inr ⟨hyℓ2, hyℓ_xr⟩)
        (by rintro (h | h | ⟨_, hne⟩); exacts [hxℓyℓ h.symm, hyℓ_not_y₀ h, hne rfl])
    have hy₀_notU : F.legY i₀ ∉ ⋃ i ∈ S, F.leg i :=
      notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀S
    have ht_notU : F.tip ∉ ⋃ i ∈ S, F.leg i := notMem_biUnion_leg_tip F S
    have hxr_notU : xr ∉ ⋃ i ∈ S, F.leg i := notMem_biUnion_leg_of_ne F hxr_leg hrIdxS
    have hyr_notU : yr ∉ ⋃ i ∈ S, F.leg i := notMem_biUnion_leg_of_ne F hyr_leg hrIdxS
    have hxℓ_notU : xℓ ∉ ⋃ i ∈ S, F.leg i := notMem_biUnion_leg_of_ne F hxℓ_leg hℓS
    have hyℓ_notU : yℓ ∉ ⋃ i ∈ S, F.leg i := notMem_biUnion_leg_of_ne F hyℓ_leg hℓS
    have hP1U : P₁.1 ∪ P₁.2 = P'₁.1 ∪ P'₁.2 := hU₁.trans hU'.symm
    have hyr_mem : yr ∈ P₁.1 ∪ P₁.2 := hP1U ▸ Or.inr hyr_2
    have hxℓ_mem : xℓ ∈ P₁.1 ∪ P₁.2 := hP1U ▸ Or.inl hxℓ1
    rcases le_total (w yr) (w xℓ) with hwle | hwlt
    · let Q₁ := symmExchange P'₁ (F.legY i₀) yr
      obtain ⟨hQ₁BP, hfeas1, hUQ₁, htQ₁, hyQ₁, hQ₁r, hQ₁_sp, hQ₁_other⟩ :=
        swap_legY_to_leg_elem hM i₀ rIdx hrIdx hP'₁ hU' ht' hy' hrIdx_sub hsp'_all hyr_leg hZ₂_base
      have hdjQ₁ := hQ₁BP.disjoint
      let Q₂ := symmExchange Q₁ F.tip yℓ
      obtain ⟨hUQ₂, hdjQ₂⟩ :=
        symmExchange_partition_sdiff_legX F i₀ hUQ₁ hdjQ₁ htQ₁ (Or.inr ⟨hyℓ2, hyℓ_yr⟩)
      have htQ₂ : F.tip ∉ Q₂.1 := by rintro (h | ⟨_, hne⟩); exacts [hyℓ_not_tip h.symm, hne rfl]
      have hyQ₂ : F.legY i₀ ∉ Q₂.1 := by
        rintro (h | ⟨hx, _⟩); exacts [hyℓ_not_y₀ h.symm, hyQ₁ hx]
      have hQ₂_ℓ : F.leg ℓ ⊆ Q₂.1 := by
        rw [hlegℓ, pair_subset_iff]
        exact ⟨Or.inr ⟨Or.inr ⟨hxℓ1, hxℓ_not_y₀⟩, hxℓ_not_tip⟩, Or.inl rfl⟩
      have hQ₂_sp : ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Q₂.1 ∩ F.leg i).ncard = 1 := fun i hii₀ hiℓ ↦ by
        rw [symmExchange_fst, insert_sdiff_inter_of_notMem (F.tip_notMem_leg i)
          (notMem_leg_of_ne F hyℓ_leg hiℓ)]
        exact hQ₁_sp i hii₀
      have hQ₂BP : IsBasisPair M Q₂ := (hM.isBasisPair_sdiff_legX_iff i₀ hUQ₂ hdjQ₂).mpr
        (Or.inr (Or.inr (Or.inr ⟨htQ₂, hyQ₂, ℓ, hℓi₀, hQ₂_ℓ, hQ₂_sp⟩)))
      have hfeas2 : IsFeasibleExchange M Q₁ F.tip yℓ :=
        ⟨⟨htQ₁, hdjQ₁.notMem_of_mem_left htQ₁⟩,
          ⟨Or.inr ⟨hyℓ2, hyℓ_yr⟩, hdjQ₁.notMem_of_mem_right (Or.inr ⟨hyℓ2, hyℓ_yr⟩)⟩,
          hQ₂BP.isBase_fst, hQ₂BP.isBase_snd⟩
      have hcQ₂ : AreCompatible Q₂ P₂ :=
        hfeas2.areCompatible_symmExchange.symm.trans
          (hfeas1.areCompatible_symmExchange.symm.trans hc')
      have hyrQ₂ : yr ∈ Q₂.1 := Or.inr ⟨Or.inl rfl, hyr_not_tip⟩
      have hxrQ₂ : xr ∈ Q₂.2 := Or.inr ⟨Or.inr ⟨hxr_2, hxryr⟩, hyℓ_xr.symm⟩
      have hQ₂_fst : insert xr (Q₂.1 \ {yr}) = P₂.1 := by
        refine eq_of_sdiff_legX_and_inter_leg_local F i₀
          (insert_subset (subset_union_right.trans hUQ₂.le hxrQ₂)
            (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
          (subset_union_left.trans hU₂.le) (by simp [htQ₂, ht₂, hxr_not_tip.symm])
          (by simp [hyQ₂, hy₂, hxr_not_y₀.symm]) fun i hii₀ ↦ ?_
        by_cases hir : i = rIdx
        · subst hir
          have hQ₂r : Q₂.1 ∩ F.leg i = {yr} := by
            rw [symmExchange_fst, insert_sdiff_inter_of_notMem (F.tip_notMem_leg i)
              (notMem_leg_of_ne F hyℓ_leg (Ne.symm hℓr)), hQ₁r]
          ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
          refine ⟨fun ⟨hx, hxi⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases hx with hxeq | ⟨hx2, hne⟩
            · rw [hxeq]; exact (Set.ext_iff.mp hP2r1 xr).mpr rfl
            · exact False.elim (hne (mem_singleton_iff.mp ((Set.ext_iff.mp hQ₂r x).mp ⟨hx2, hxi⟩)))
          · have hx' : x = xr := (Set.ext_iff.mp hP2r1 x).mp hx
            subst hx'; exact ⟨Or.inl rfl, hxr_leg⟩
        · by_cases hiℓ : i = ℓ
          · subst hiℓ
            rw [insert_sdiff_inter_of_notMem (notMem_leg_of_ne F hyr_leg hℓr)
              (notMem_leg_of_ne F hxr_leg hℓr),
              inter_eq_self_of_subset_right hQ₂_ℓ, inter_eq_self_of_subset_right hℓsub₂]
          · rw [insert_sdiff_inter_of_notMem (notMem_leg_of_ne F hyr_leg hir)
              (notMem_leg_of_ne F hxr_leg hir), symmExchange_fst,
              insert_sdiff_inter_of_notMem (F.tip_notMem_leg i) (notMem_leg_of_ne F hyℓ_leg hiℓ),
              hQ₁_other i hii₀ hir, hagree_other i hii₀ hir hiℓ]
      have hstep3 :=
        (strictlyMonotone_single_to_target hQ₂BP hP₂ hcQ₂ hyrQ₂ hxrQ₂ hQ₂_fst).isExchangeSeq
      have hseq : IsExchangeSeq M P₁
          (seq₁ ++ [(F.legY i₀, yr), (F.tip, yℓ), (yr, xr)]) P₂ :=
        hmono₁.isExchangeSeq.append (.cons hP'₁ hfeas1 (.cons hQ₁BP hfeas2 hstep3))
      have htail_u : elemUseCount [(F.legY i₀, yr), (F.tip, yℓ), (yr, xr)] yr ≤ 2 := by
        rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
          elemUseCount_cons_of_ne hyr_not_tip.symm hyℓ_yr,
          elemUseCount_cons_of_eq_or_eq (Or.inl rfl), elemUseCount_nil]
      have htail_v : elemUseCount [(F.legY i₀, yr), (F.tip, yℓ), (yr, xr)] xℓ = 0 := by
        rw [elemUseCount_cons_of_ne hxℓ_not_y₀.symm hxℓ_yr.symm,
          elemUseCount_cons_of_ne hxℓ_not_tip.symm hxℓyℓ.symm,
          elemUseCount_cons_of_ne hxℓ_yr.symm hxℓ_xr.symm, elemUseCount_nil]
      have htail_rest : ∀ x, x ≠ yr →
          elemUseCount [(F.legY i₀, yr), (F.tip, yℓ), (yr, xr)] x ≤ 1 := fun x hxyr ↦ by
        by_cases h1 : F.legY i₀ = x
        · subst h1
          rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
            elemUseCount_cons_of_ne (F.tip_ne_legY i₀) hyℓ_not_y₀,
            elemUseCount_cons_of_ne hxyr.symm hxr_not_y₀, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne h1 hxyr.symm]
          by_cases h2 : F.tip = x ∨ yℓ = x
          · have h2' : xr ≠ x := by
              rcases h2 with rfl | rfl
              exacts [hxr_not_tip, hyℓ_xr.symm]
            rw [elemUseCount_cons_of_eq_or_eq h2,
              elemUseCount_cons_of_ne hxyr.symm h2', elemUseCount_nil]
          · push Not at h2
            rw [elemUseCount_cons_of_ne h2.1 h2.2]
            by_cases h3 : yr = x ∨ xr = x
            · rw [elemUseCount_cons_of_eq_or_eq h3, elemUseCount_nil]
            · push Not at h3
              rw [elemUseCount_cons_of_ne h3.1 h3.2, elemUseCount_nil]
              decide
      have hc := elemUseCount_append_three hcnt0 hcnt1 hy₀_notU hyr_notU ht_notU hyℓ_notU hyr_notU
        hxr_notU hyr_notU hxℓ_notU htail_u htail_v htail_rest
      exact hM.exists_isExchangeSeq_of_one_twice_one_unused hseq hyr_mem hxℓ_mem hxℓ_yr.symm
        hc.1 hc.2.1 hc.2.2 hw hwle
    · let Q₁ := symmExchange P'₁ xℓ xr
      obtain ⟨hUQ₁, hdjQ₁⟩ := symmExchange_partition_sdiff_legX F i₀ hU' hP'₁.disjoint hxℓ1 hxr_2
      have htQ₁ : F.tip ∈ Q₁.1 := Or.inr ⟨ht', hxℓ_not_tip.symm⟩
      have hyQ₁ : F.legY i₀ ∈ Q₁.1 := Or.inr ⟨hy', hxℓ_not_y₀.symm⟩
      have hQ₁ℓ : F.leg ℓ ⊆ Q₁.2 := by
        rw [hlegℓ, pair_subset_iff]; exact ⟨Or.inl rfl, Or.inr ⟨hyℓ2, hyℓ_xr⟩⟩
      have hQ₁_sp : ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Q₁.1 ∩ F.leg i).ncard = 1 := fun i hii₀ hiℓ ↦ by
        by_cases hir : i = rIdx
        · subst hir
          have hdis : P'₁.1 ∩ F.leg i = ∅ := (hP'₁.disjoint.mono_right hrIdx_sub).inter_eq
          rw [symmExchange_fst,
            insert_sdiff_inter_of_notMem_left (notMem_leg_of_ne F hxℓ_leg (Ne.symm hℓr)) hxr_leg,
            hdis, insert_empty_eq, ncard_singleton]
        · rw [symmExchange_fst, insert_sdiff_inter_of_notMem (notMem_leg_of_ne F hxℓ_leg hiℓ)
            (notMem_leg_of_ne F hxr_leg hir)]
          exact hsp'_other i hii₀ hir hiℓ
      have hQ₁BP : IsBasisPair M Q₁ := (hM.isBasisPair_sdiff_legX_iff i₀ hUQ₁ hdjQ₁).mpr
        (Or.inl ⟨htQ₁, hyQ₁, ℓ, hℓi₀, hQ₁ℓ, hQ₁_sp⟩)
      have hfeas1 : IsFeasibleExchange M P'₁ xℓ xr :=
        ⟨⟨hxℓ1, hP'₁.disjoint.notMem_of_mem_left hxℓ1⟩,
          ⟨hxr_2, hP'₁.disjoint.notMem_of_mem_right hxr_2⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
      let Q₂ := symmExchange Q₁ (F.legY i₀) yℓ
      obtain ⟨hUQ₂, hdjQ₂⟩ :=
        symmExchange_partition_sdiff_legX F i₀ hUQ₁ hdjQ₁ hyQ₁ (Or.inr ⟨hyℓ2, hyℓ_xr⟩)
      have htQ₂ : F.tip ∈ Q₂.1 := Or.inr ⟨htQ₁, F.tip_ne_legY i₀⟩
      have hyQ₂ : F.legY i₀ ∉ Q₂.1 := by
        rintro (h | ⟨_, hne⟩); exacts [hyℓ_not_y₀ h.symm, hne rfl]
      have hBQ₂1 : M.IsBase Q₂.1 :=
        (hM.isBase_sdiff_legX_iff i₀ (subset_union_left.trans hUQ₂.le)).mpr (Or.inr (Or.inl
          ⟨htQ₂, hyQ₂, fun i hii₀ ↦ by
            by_cases hiℓ : i = ℓ
            · subst hiℓ
              have hdis : Q₁.1 ∩ F.leg i = ∅ := (hdjQ₁.mono_right hQ₁ℓ).inter_eq
              rw [symmExchange_fst, insert_sdiff_inter_of_notMem_left
                (notMem_leg_of_ne F (F.legY_mem_leg i₀) hℓi₀) hyℓ_leg, hdis, insert_empty_eq,
                ncard_singleton]
            · rw [symmExchange_fst, insert_sdiff_inter_of_notMem
                (notMem_leg_of_ne F (F.legY_mem_leg i₀) hii₀) (notMem_leg_of_ne F hyℓ_leg hiℓ)]
              exact hQ₁_sp i hii₀ hiℓ⟩))
      have hQ₂2_eq : Q₂.2 = Z₃ := by
        change insert (F.legY i₀) ((insert xℓ (P'₁.2 \ {xr})) \ {yℓ}) = Z₃
        ext x; simp only [Z₃, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      have hfeas2 : IsFeasibleExchange M Q₁ (F.legY i₀) yℓ :=
        ⟨⟨hyQ₁, hdjQ₁.notMem_of_mem_left hyQ₁⟩,
          ⟨Or.inr ⟨hyℓ2, hyℓ_xr⟩, hdjQ₁.notMem_of_mem_right (Or.inr ⟨hyℓ2, hyℓ_xr⟩)⟩,
          hBQ₂1, by change M.IsBase Q₂.2; rw [hQ₂2_eq]; exact hZ₃_base⟩
      have hQ₂BP : IsBasisPair M Q₂ := hfeas2.isBasisPair_symmExchange hQ₁BP
      have hcQ₂ : AreCompatible Q₂ P₂ :=
        hfeas2.areCompatible_symmExchange.symm.trans
          (hfeas1.areCompatible_symmExchange.symm.trans hc')
      have hxℓQ₂ : xℓ ∈ Q₂.2 := hQ₂2_eq ▸ Or.inl rfl
      have hQ₂_fst : insert xℓ (Q₂.1 \ {F.tip}) = P₂.1 := by
        refine eq_of_sdiff_legX_and_inter_leg_local F i₀
          (insert_subset (subset_union_right.trans hUQ₂.le hxℓQ₂)
            (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
          (subset_union_left.trans hU₂.le) (by simp [ht₂, hxℓ_not_tip.symm])
          (by simp [hyQ₂, hy₂, hxℓ_not_y₀.symm]) fun i hii₀ ↦ ?_
        by_cases hiℓ : i = ℓ
        · subst hiℓ
          have hdis : Q₁.1 ∩ F.leg i = ∅ := (hdjQ₁.mono_right hQ₁ℓ).inter_eq
          have hQ₂ℓ : Q₂.1 ∩ F.leg i = {yℓ} := by
            rw [symmExchange_fst, insert_sdiff_inter_of_notMem_left
              (notMem_leg_of_ne F (F.legY_mem_leg i₀) hℓi₀) hyℓ_leg, hdis, insert_empty_eq]
          rw [insert_sdiff_inter_of_notMem_left (F.tip_notMem_leg i) hxℓ_leg, hQ₂ℓ, ← hlegℓ,
            inter_eq_self_of_subset_right hℓsub₂]
        · rw [insert_sdiff_inter_of_notMem (F.tip_notMem_leg i) (notMem_leg_of_ne F hxℓ_leg hiℓ),
            symmExchange_fst, insert_sdiff_inter_of_notMem
              (notMem_leg_of_ne F (F.legY_mem_leg i₀) hii₀) (notMem_leg_of_ne F hyℓ_leg hiℓ),
            symmExchange_fst]
          by_cases hir : i = rIdx
          · subst hir
            have hdis : P'₁.1 ∩ F.leg i = ∅ := (hP'₁.disjoint.mono_right hrIdx_sub).inter_eq
            rw [insert_sdiff_inter_of_notMem_left (notMem_leg_of_ne F hxℓ_leg (Ne.symm hℓr))
                hxr_leg, hdis, insert_empty_eq, hP2r1]
          · rw [insert_sdiff_inter_of_notMem (notMem_leg_of_ne F hxℓ_leg hiℓ)
              (notMem_leg_of_ne F hxr_leg hir)]
            exact hagree_other i hii₀ hir hiℓ
      have hstep3 :=
        (strictlyMonotone_single_to_target hQ₂BP hP₂ hcQ₂ htQ₂ hxℓQ₂ hQ₂_fst).isExchangeSeq
      have hseq : IsExchangeSeq M P₁
          (seq₁ ++ [(xℓ, xr), (F.legY i₀, yℓ), (F.tip, xℓ)]) P₂ :=
        hmono₁.isExchangeSeq.append (.cons hP'₁ hfeas1 (.cons hQ₁BP hfeas2 hstep3))
      have htail_u : elemUseCount [(xℓ, xr), (F.legY i₀, yℓ), (F.tip, xℓ)] xℓ ≤ 2 := by
        rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
          elemUseCount_cons_of_ne hxℓ_not_y₀.symm hxℓyℓ.symm,
          elemUseCount_cons_of_eq_or_eq (Or.inr rfl), elemUseCount_nil]
      have htail_v : elemUseCount [(xℓ, xr), (F.legY i₀, yℓ), (F.tip, xℓ)] yr = 0 := by
        rw [elemUseCount_cons_of_ne hxℓ_yr hxryr,
          elemUseCount_cons_of_ne hyr_not_y₀.symm hyℓ_yr,
          elemUseCount_cons_of_ne hyr_not_tip.symm hxℓ_yr, elemUseCount_nil]
      have htail_rest : ∀ x, x ≠ xℓ →
          elemUseCount [(xℓ, xr), (F.legY i₀, yℓ), (F.tip, xℓ)] x ≤ 1 := fun x hxxℓ ↦ by
        by_cases hxr : xr = x
        · subst hxr
          rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
            elemUseCount_cons_of_ne hxr_not_y₀.symm hyℓ_xr,
            elemUseCount_cons_of_ne hxr_not_tip.symm hxxℓ.symm, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hxxℓ.symm hxr]
          by_cases h2 : F.legY i₀ = x ∨ yℓ = x
          · have h2' : F.tip ≠ x := by
              rcases h2 with rfl | rfl
              exacts [F.tip_ne_legY i₀, hyℓ_not_tip.symm]
            rw [elemUseCount_cons_of_eq_or_eq h2,
              elemUseCount_cons_of_ne h2' hxxℓ.symm, elemUseCount_nil]
          · push Not at h2
            rw [elemUseCount_cons_of_ne h2.1 h2.2]
            by_cases h3 : F.tip = x ∨ xℓ = x
            · rw [elemUseCount_cons_of_eq_or_eq h3, elemUseCount_nil]
            · push Not at h3
              rw [elemUseCount_cons_of_ne h3.1 h3.2, elemUseCount_nil]
              decide
      have hc := elemUseCount_append_three hcnt0 hcnt1 hxℓ_notU hxr_notU hy₀_notU hyℓ_notU ht_notU
        hxℓ_notU hxℓ_notU hyr_notU htail_u htail_v htail_rest
      exact hM.exists_isExchangeSeq_of_one_twice_one_unused hseq hxℓ_mem hyr_mem hxℓ_yr
        hc.1 hc.2.1 hc.2.2 hw hwlt

private lemma case1_same_color_aux {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (htP₁ : F.tip ∈ P₁.1) (hyP₁ : F.legY i₀ ∈ P₁.1) : ExchBound M r w P₁ P₂ := by
  classical
  have hU₁ := union_eq_sdiff_legX_local hM hP₁ hx₀
  have hU₂ := union_eq_sdiff_legX_local hM hP₂ (hc ▸ hx₀)
  obtain ⟨rIdx, hrIdx, hrIdx_sub₁, hsp₁⟩ : ∃ k : Fin r, k ≠ i₀ ∧ F.leg k ⊆ P₁.2 ∧
      ∀ i : Fin r, i ≠ i₀ → i ≠ k → (P₁.1 ∩ F.leg i).ncard = 1 := by
    rcases (hM.isBasisPair_sdiff_legX_iff i₀ hU₁ hP₁.disjoint).mp hP₁ with
      ⟨_, _, k, hki₀, hk, hsp⟩ | ⟨_, hy, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
    · exact ⟨k, hki₀, hk, hsp⟩
    · exact False.elim (hy hyP₁)
    · exact False.elim (ht htP₁)
    · exact False.elim (ht htP₁)
  let S : Finset (Fin r) := ((Finset.univ.erase i₀).erase rIdx).filter
    fun i ↦ (P₂.1 ∩ F.leg i).ncard = 1 ∧ (P₂.2 ∩ F.leg i).ncard = 1
  have hS_sp₁ : ∀ i ∈ S, (P₁.1 ∩ F.leg i).ncard = 1 ∧ (P₁.2 ∩ F.leg i).ncard = 1 := fun i hi ↦ by
    have hm := (Finset.mem_filter.mp hi).1
    obtain ⟨hir, hii₀⟩ := Finset.mem_erase.mp hm
    have hii₀' := (Finset.mem_erase.mp hii₀).1
    have h1 := hsp₁ i hii₀' hir
    have h2 := ncard_inter_leg_add_sdiff_legX F hU₁ hP₁.disjoint hii₀'
    exact ⟨h1, by omega⟩
  have hS_sp₂ : ∀ i ∈ S, (P₂.1 ∩ F.leg i).ncard = 1 ∧ (P₂.2 ∩ F.leg i).ncard = 1 :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  obtain ⟨P'₁, seq₁, hP'₁, hmono₁, _, htP'₁, hyP'₁, hagree, hkeep, hcnt0, hcnt1⟩ :=
    hM.exists_legSwap_missing_legX_sameColor i₀ hP₁ hc hx₀ (iff_of_true htP₁ hyP₁) S
      hS_sp₁ hS_sp₂
  have hc' : AreCompatible P'₁ P₂ := hmono₁.isExchangeSeq.areCompatible.symm.trans hc
  have hU' : P'₁.1 ∪ P'₁.2 = F.ground \ {F.legX i₀} := Eq.trans hc' hU₂
  have ht' : F.tip ∈ P'₁.1 := htP'₁.mpr htP₁
  have hy' : F.legY i₀ ∈ P'₁.1 := hyP'₁.mpr hyP₁
  have hi₀S : i₀ ∉ S := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)).1 rfl
  have hrIdxS : rIdx ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hrIdx_sub : F.leg rIdx ⊆ P'₁.2 := fun x hx ↦
    ((Set.ext_iff.mp (hkeep rIdx hrIdxS).2 x).mpr ⟨hrIdx_sub₁ hx, hx⟩).1
  have hsp' : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx →
      (P₂.1 ∩ F.leg i).ncard = 1 → P'₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i := fun i hii₀ hir hsp₂ ↦ by
    have h2 := ncard_inter_leg_add_sdiff_legX F hU₂ hP₂.disjoint hii₀
    exact (hagree i (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hir, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩, hsp₂, by omega⟩)).1
  have hsp'_1 : ∀ i : Fin r, i ≠ i₀ → i ≠ rIdx → (P'₁.1 ∩ F.leg i).ncard = 1 :=
    fun i hii₀ hir ↦ by
      by_cases hiS : i ∈ S
      · rw [(hagree i hiS).1]; exact (hS_sp₂ i hiS).1
      · rw [(hkeep i hiS).1]; exact hsp₁ i hii₀ hir
  rcases (hM.isBasisPair_sdiff_legX_iff i₀ hU₂ hP₂.disjoint).mp hP₂ with
    ⟨ht₂, hy₂, ℓ, hℓi₀, hℓsub₂, hsp₂⟩ | ⟨ht₂, hy₂, hsp₂, _⟩ |
      ⟨ht₂, hy₂, hsp₂, _⟩ | ⟨ht₂, hy₂, ℓ, hℓi₀, hℓsub₂, hsp₂⟩
  · by_cases hℓr : ℓ = rIdx
    · subst hℓr
      have hPeq : P'₁ = P₂ := pair_eq_of_fst_eq_local hP'₁.disjoint hP₂.disjoint hc' <|
        eq_of_sdiff_legX_and_inter_leg_local F i₀ (subset_union_left.trans hU'.le)
          (subset_union_left.trans hU₂.le) (iff_of_true ht' ht₂) (iff_of_true hy' hy₂)
          fun i hii₀ ↦ by
            by_cases hir : i = ℓ
            · subst hir
              rw [(hP'₁.disjoint.mono_right hrIdx_sub).inter_eq,
                (hP₂.disjoint.mono_right hℓsub₂).inter_eq]
            · exact hsp' i hii₀ hir (hsp₂ i hii₀ hir)
      exact ExchBound.of_strictlyMonotone hM hw (hPeq ▸ hmono₁)
    · have hsp'ℓ : (P'₁.1 ∩ F.leg ℓ).ncard = 1 := hsp'_1 ℓ hℓi₀ hℓr
      obtain ⟨e, _, he_1, _, heleg, _, _, hP'e, _, _⟩ :=
        exists_pair_inter_leg_eq_one F hU' hP'₁.disjoint hℓi₀ hsp'ℓ
      obtain ⟨f, _, hf_1, _, hfleg, _, _, hP₂f, _, _⟩ :=
        exists_pair_inter_leg_eq_one F hU₂ hP₂.disjoint hrIdx (hsp₂ rIdx hrIdx (Ne.symm hℓr))
      have hfst : insert f (P'₁.1 \ {e}) = P₂.1 := by
        refine eq_of_sdiff_legX_and_inter_leg_local F i₀
          (insert_subset (subset_union_right.trans hU'.le (hrIdx_sub hfleg))
            (sdiff_subset.trans (subset_union_left.trans hU'.le)))
          (subset_union_left.trans hU₂.le)
          (iff_of_true (Or.inr ⟨ht', fun h ↦ F.tip_notMem_leg ℓ (h.symm ▸ heleg)⟩) ht₂)
          (iff_of_true (Or.inr ⟨hy',
            fun h ↦ hℓi₀ (F.mem_leg_inj heleg (h.symm ▸ F.legY_mem_leg i₀))⟩) hy₂)
          fun i hii₀ ↦ ?_
        by_cases hiℓ : i = ℓ
        · subst hiℓ
          rw [insert_sdiff_inter_of_notMem_right (notMem_leg_of_ne F hfleg hℓr), hP'e,
            Set.sdiff_self, (hP₂.disjoint.mono_right hℓsub₂).inter_eq]
        · by_cases hir : i = rIdx
          · subst hir
            rw [insert_sdiff_inter_of_notMem_left (notMem_leg_of_ne F heleg (Ne.symm hℓr)) hfleg,
              (hP'₁.disjoint.mono_right hrIdx_sub).inter_eq, insert_empty_eq, hP₂f]
          · rw [insert_sdiff_inter_of_notMem (notMem_leg_of_ne F heleg hiℓ)
              (notMem_leg_of_ne F hfleg hir)]
            exact hsp' i hii₀ hir (hsp₂ i hii₀ hiℓ)
      exact ExchBound.of_strictlyMonotone hM hw
        (hmono₁.append (strictlyMonotone_single_to_target hP'₁ hP₂ hc' he_1 (hrIdx_sub hfleg) hfst))
  · exact case12_aux hM i₀ rIdx hrIdx hP'₁ hP₂ hc' hU' hU₂ hmono₁ ht' hy' hrIdx_sub
      (fun i hii₀ hir ↦ hsp' i hii₀ hir (hsp₂ i hii₀))
      (fun h ↦ hy₂ (h.mp ht₂)) (hsp₂ rIdx hrIdx) hw
  · exact case12_aux hM i₀ rIdx hrIdx hP'₁ hP₂ hc' hU' hU₂ hmono₁ ht' hy' hrIdx_sub
      (fun i hii₀ hir ↦ hsp' i hii₀ hir (hsp₂ i hii₀))
      (fun h ↦ ht₂ (h.mpr hy₂)) (hsp₂ rIdx hrIdx) hw
  · by_cases hℓr : ℓ = rIdx
    · subst hℓr
      have hagree_all : ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → P'₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i :=
        fun i hii₀ hiℓ ↦ hsp' i hii₀ hiℓ (hsp₂ i hii₀ hiℓ)
      have hP'2_other : ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (P'₁.2 ∩ F.leg i).ncard = 1 :=
        fun i hii₀ hiℓ ↦ by
          have := ncard_inter_leg_add_sdiff_legX F hU' hP'₁.disjoint hii₀
          have := hsp'_1 i hii₀ hiℓ; omega
      let xr := F.legX ℓ; let yr := F.legY ℓ
      have hxryr : xr ≠ yr := F.legX_ne_legY ℓ ℓ
      have hxr_leg : xr ∈ F.leg ℓ := F.legX_mem_leg ℓ
      have hyr_leg : yr ∈ F.leg ℓ := F.legY_mem_leg ℓ
      have hyr_not_y₀ : yr ≠ F.legY i₀ :=
        fun h ↦ hℓi₀ (F.mem_leg_inj hyr_leg (h ▸ F.legY_mem_leg i₀))
      have htr1 := isTransversalLegSet_insert_legY_sdiff hM i₀ ℓ hℓi₀ hU' ht' hP'₁.disjoint
        hrIdx_sub hP'2_other hxr_leg hyr_leg hxryr
      have htr2 := isTransversalLegSet_insert_legY_sdiff hM i₀ ℓ hℓi₀ hU' ht' hP'₁.disjoint
        hrIdx_sub hP'2_other hyr_leg hxr_leg hxryr.symm
      by_cases hB1 : M.IsBase (insert (F.legY i₀) (P'₁.2 \ {xr}))
      · exact case13_same_leg hM i₀ ℓ hℓi₀ hP'₁ hP₂ hc' hU' hU₂ hmono₁ ht' hy' hrIdx_sub
          hagree_all hsp'_1 ht₂ hy₂ hℓsub₂ hxr_leg hyr_leg hxryr hB1 hw
      · have hC3_1 : insert (F.legY i₀) (P'₁.2 \ {xr}) ∈ C₃ := by
          simpa [hM.isBase_iff_of_isTransversalLegSet htr1] using hB1
        have hB2 : M.IsBase (insert (F.legY i₀) (P'₁.2 \ {yr})) :=
          (hM.isBase_iff_of_isTransversalLegSet htr2).mpr <|
            not_mem_c3_of_sdiff_singleton_subset hM hC3_1
              (fun x hx ↦ hx.1.elim Or.inl fun hx' ↦ Or.inr ⟨hx'.1, fun h ↦ hx.2 (h ▸ rfl)⟩)
              (Or.inr ⟨hrIdx_sub hyr_leg, hxryr.symm⟩)
              (by rintro (h | ⟨_, hne⟩); exacts [hyr_not_y₀ h, hne rfl])
        exact case13_same_leg hM i₀ ℓ hℓi₀ hP'₁ hP₂ hc' hU' hU₂ hmono₁ ht' hy' hrIdx_sub
          hagree_all hsp'_1 ht₂ hy₂ hℓsub₂ hyr_leg hxr_leg hxryr.symm hB2 hw
    · have hℓS : ℓ ∉ S := fun h ↦ by
        have h1 := (hS_sp₂ ℓ h).1
        rw [inter_eq_self_of_subset_right hℓsub₂, F.ncard_leg] at h1; omega
      exact case13_diff_leg hM i₀ rIdx ℓ hrIdx hℓi₀ hℓr hi₀S hrIdxS hℓS hP'₁ hP₂ hc' hU₁ hU' hU₂
        hmono₁ hcnt0 hcnt1 ht' hy' hrIdx_sub (hsp'_1 ℓ hℓi₀ hℓr)
        (fun i hii₀ hir hiℓ ↦ hsp' i hii₀ hir (hsp₂ i hii₀ hiℓ))
        (fun i hii₀ hir _ ↦ hsp'_1 i hii₀ hir)
        ht₂ hy₂ hℓsub₂ (hsp₂ rIdx hrIdx (Ne.symm hℓr)) hw

/-- Weighted exchange bound missing `F.legX i₀` when `F.tip` and `F.legY i₀` have the same
color in at least one of `P₁` and `P₂`: there exists a valid exchange sequence of length at most
`r`, total weight at most `setWeight w (P₁.1 ∪ P₁.2)`, and multiplicity at most `2`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_legX_sameColor {M : Matroid α}
    {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2)
    (hsame : (F.tip ∈ P₁.1 ↔ F.legY i₀ ∈ P₁.1) ∨ (F.tip ∈ P₂.1 ↔ F.legY i₀ ∈ P₂.1))
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  have wlog_fst : ∀ {Q₁ Q₂ : Set α × Set α}, IsBasisPair M Q₁ → IsBasisPair M Q₂ →
      AreCompatible Q₁ Q₂ → F.legX i₀ ∉ Q₁.1 ∪ Q₁.2 → (∀ x ∈ Q₁.1 ∪ Q₁.2, 0 ≤ w x) →
      (F.tip ∈ Q₁.1 ↔ F.legY i₀ ∈ Q₁.1) → ExchBound M r w Q₁ Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hcQ hxQ hwQ hsameQ
    by_cases ht : F.tip ∈ Q₁.1
    · exact case1_same_color_aux hM i₀ hQ₁ hQ₂ hcQ hxQ hwQ ht (hsameQ.mp ht)
    · have hy : F.legY i₀ ∉ Q₁.1 := mt hsameQ.mpr ht
      have hU := union_eq_sdiff_legX_local hM hQ₁ hxQ
      have ht2 : F.tip ∈ Q₁.2 :=
        (hU.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩ : F.tip ∈ Q₁.1 ∪ Q₁.2).resolve_left ht
      have hy2 : F.legY i₀ ∈ Q₁.2 :=
        (hU.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩ :
          F.legY i₀ ∈ Q₁.1 ∪ Q₁.2).resolve_left hy
      exact ExchBound.of_swap_colors <|
        case1_same_color_aux hM i₀ hQ₁.swap hQ₂.swap hcQ.swap (union_comm Q₁.1 Q₁.2 ▸ hxQ)
          (fun x hx ↦ hwQ x (union_comm Q₁.2 Q₁.1 ▸ hx)) ht2 hy2
  rcases hsame with h₁ | h₂
  · exact wlog_fst hP₁ hP₂ hc hx₀ hw h₁
  · exact ExchBound.symm hc (wlog_fst hP₂ hP₁ hc.symm (hc ▸ hx₀) (hc ▸ hw) h₂)

end MissingLegXSameColor

/-! ### 3. Full Lemma 9 and arbitrary non-tip missing element -/

section FullLemmaNine

variable {α : Type*} {r : ℕ}

/-- Weighted exchange bound for compatible basis pairs `P₁` and `P₂` of a rank-`r` spike `M`
missing `F.legX i₀`: for any weight function `w` nonnegative on `P₁.1 ∪ P₁.2`, there exists a
valid exchange sequence transforming `P₁` into `P₂` of length at most `r` and weight at most
`setWeight w (P₁.1 ∪ P₁.2)` using each element at most twice. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_legX {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  by_cases h1 : F.tip ∈ P₁.1 ↔ F.legY i₀ ∈ P₁.1
  · exact hM.exists_isExchangeSeq_missing_legX_sameColor i₀ hP₁ hP₂ hc hx₀ (Or.inl h1) hw
  · by_cases h2 : F.tip ∈ P₂.1 ↔ F.legY i₀ ∈ P₂.1
    · exact hM.exists_isExchangeSeq_missing_legX_sameColor i₀ hP₁ hP₂ hc hx₀ (Or.inr h2) hw
    · exact hM.exists_isExchangeSeq_missing_legX_diffColor i₀ hP₁ hP₂ hc hx₀ h1 h2 hw

/-- Form of `IsSpikeWith.exists_isExchangeSeq_missing_legX` with weight bound
`setWeight w (M.E \ {F.legX i₀})`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_legX_sdiff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2)
    (hw : ∀ x ∈ M.E \ {F.legX i₀}, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (M.E \ {F.legX i₀}) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  have hU : P₁.1 ∪ P₁.2 = M.E \ {F.legX i₀} :=
    hM.union_eq_ground_sdiff_of_notMem hP₁ (hM.ground_eq ▸ F.legX_mem_ground i₀) hx₀
  rw [← hU] at hw ⊢
  exact hM.exists_isExchangeSeq_missing_legX i₀ hP₁ hP₂ hc hx₀ hw

/-- Exchange bound for compatible basis pairs `P₁` and `P₂` of a rank-`r` spike `M` missing an
arbitrary non-tip element `s ∈ M.E \ {F.tip}`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_nonTip {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    {s : α} (hsE : s ∈ M.E) (hst : s ≠ F.tip) (hsnot : s ∉ P₁.1 ∪ P₁.2)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  classical
  have hr := hM.three_le
  obtain ⟨k, hk⟩ : ∃ k : Fin r, s ∈ F.leg k := by
    rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hM.ground_eq ▸ hsE) with rfl | h
    exacts [False.elim (hst rfl), mem_iUnion.mp h]
  let i₀ : Fin r := ⟨0, by omega⟩
  let F' := F.reindex (Equiv.swap i₀ k) (fun i ↦ if i = i₀ then decide (s = F.legY k) else false)
  have hsF' : F'.legX i₀ = s := by
    simp only [F', SpikeFrame.reindex_legX, ite_true, Equiv.swap_apply_left]
    rcases hk with rfl | rfl <;> simp [F.legX_ne_legY k k]
  exact (hM.reindex _ _).exists_isExchangeSeq_missing_legX i₀ hP₁ hP₂ hc (hsF'.symm ▸ hsnot) hw

/-- Form of `IsSpikeWith.exists_isExchangeSeq_missing_nonTip` with weight bound
`setWeight w (M.E \ {s})`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_nonTip_sdiff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    {s : α} (hsE : s ∈ M.E) (hst : s ≠ F.tip) (hsnot : s ∉ P₁.1 ∪ P₁.2)
    (hw : ∀ x ∈ M.E \ {s}, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (M.E \ {s}) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  have hU : P₁.1 ∪ P₁.2 = M.E \ {s} := hM.union_eq_ground_sdiff_of_notMem hP₁ hsE hsnot
  rw [← hU] at hw ⊢
  exact hM.exists_isExchangeSeq_missing_nonTip hP₁ hP₂ hc hsE hst hsnot hw

end FullLemmaNine

/-! ### 4. Main spike theorem and conjecture consequences -/

section MainSpikeTheorem

variable {α : Type*} {r : ℕ}

/-- Weighted exchange bound for any two compatible basis pairs `P₁` and `P₂` of a spike
`IsSpikeWith M r F C₃` and any weight function nonnegative on `P₁.1 ∪ P₁.2`. -/
theorem IsSpikeWith.exists_isExchangeSeq {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨s, hsE, hU⟩ := hM.exists_missing_elem_of_isBasisPair hP₁
  have hsnot : s ∉ P₁.1 ∪ P₁.2 := by rw [hU]; simp
  by_cases hst : s = F.tip
  · subst hst; exact hM.exists_isExchangeSeq_missing_tip hP₁ hP₂ hc hsnot hw
  · exact hM.exists_isExchangeSeq_missing_nonTip hP₁ hP₂ hc hsE hst hsnot hw

/-- Ground-weight form of `IsSpikeWith.exists_isExchangeSeq`. -/
theorem IsSpikeWith.exists_isExchangeSeq_ground {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (hw : ∀ x ∈ M.E, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w M.E ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨seq, hseq, hlen, hwt, hcnt⟩ := hM.exists_isExchangeSeq hP₁ hP₂ hc
    fun x hx ↦ hw x (hP₁.union_subset_ground hx)
  exact ⟨seq, hseq, hlen, hwt.trans (setWeight_mono hP₁.union_subset_ground
    (hM.ground_eq ▸ F.ground_finite) hw), hcnt⟩

/-- Weighted exchange bound for any two compatible basis pairs `P₁` and `P₂` of an arbitrary spike
`M` and any weight function nonnegative on `P₁.1 ∪ P₁.2`. -/
theorem IsSpike.exists_isExchangeSeq {M : Matroid α} {w : α → ℝ} (hM : IsSpike M)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ M.rank ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨r, F, C₃, hM'⟩ := hM
  simpa [hM'.rank_eq] using hM'.exists_isExchangeSeq hP₁ hP₂ hc hw

/-- Ground-weight form of `IsSpike.exists_isExchangeSeq`. -/
theorem IsSpike.exists_isExchangeSeq_ground {M : Matroid α} {w : α → ℝ} (hM : IsSpike M)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hw : ∀ x ∈ M.E, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ M.rank ∧
      seqWeight w seq ≤ setWeight w M.E ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨r, F, C₃, hM'⟩ := hM
  simpa [hM'.rank_eq] using hM'.exists_isExchangeSeq_ground hP₁ hP₂ hc hw

/-- Every spike satisfies the Weighted Hamidoune Conjecture. -/
theorem IsSpike.weightedHamidouneConjecture {M : Matroid α} (hM : IsSpike M) :
    WeightedHamidouneConjecture M := by
  intro P₁ P₂ w hP₁ hP₂ hc hw
  obtain ⟨seq, hseq, _, hwt, _⟩ := hM.exists_isExchangeSeq hP₁ hP₂ hc
    fun x hx ↦ hw x (hP₁.union_subset_ground hx)
  exact (weightedExchangeDist_le_of_isExchangeSeq w hseq).trans (ENNReal.ofReal_le_ofReal hwt)

/-- Every spike satisfies Hamidoune's Conjecture. -/
theorem IsSpike.hamidouneConjecture {M : Matroid α} (hM : IsSpike M) :
    HamidouneConjecture M := by
  have := hM.rankFinite
  exact hM.weightedHamidouneConjecture.hamidouneConjecture

/-- Every spike satisfies White's Conjecture. -/
theorem IsSpike.whiteConjecture {M : Matroid α} (hM : IsSpike M) : WhiteConjecture M :=
  hM.hamidouneConjecture.whiteConjecture

/-- Every spike satisfies Gabow's Conjecture. -/
theorem IsSpike.gabowConjecture {M : Matroid α} (hM : IsSpike M) : GabowConjecture M := by
  have := hM.rankFinite
  exact hM.hamidouneConjecture.gabowConjecture

end MainSpikeTheorem

/-! ### 5. Concrete `Fin 7` non-vacuity and sharpness witness -/

section Fin7Witness

/-- Concrete rank-`3` binary spike witness on `Fin 7` exhibiting two distinct compatible basis
pairs `P₁ ≠ P₂` missing `F.legX 0` belonging to `IsBinarySpikeEvenColoring F 0` between which no
strictly monotone exchange sequence exists, while `IsSpike.exists_isExchangeSeq` furnishes valid
exchange sequences of length at most `3`, weight at most `setWeight w (P₁.1 ∪ P₁.2)`, and element
multiplicity at most `2`. -/
theorem binarySpike_fin7_exchange_not_strictlyMonotone :
    let F : SpikeFrame (Fin 7) 3 :=
      { emb :=
          { toFun := fun
              | none => ⟨0, by omega⟩
              | some (i, false) => ⟨i.1 + 1, by omega⟩
              | some (i, true) => ⟨i.1 + 4, by omega⟩
            inj' := by intro a b h; revert a b h; decide } }
    let M := binarySpikeMatroid F (by omega)
    let P₁ : Set (Fin 7) × Set (Fin 7) :=
      ({F.legY 0, F.legX 1, F.legX 2}, {F.tip, F.legY 1, F.legY 2})
    let P₂ : Set (Fin 7) × Set (Fin 7) :=
      ({F.legY 0, F.legY 1, F.legY 2}, {F.tip, F.legX 1, F.legX 2})
    P₁ ≠ P₂ ∧ IsBasisPair M P₁ ∧ IsBasisPair M P₂ ∧ AreCompatible P₁ P₂ ∧
      F.legX 0 ∉ P₁.1 ∪ P₁.2 ∧
      IsBinarySpikeEvenColoring F 0 P₁ ∧ IsBinarySpikeEvenColoring F 0 P₂ ∧
      (¬ ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) ∧
      ∀ w : Fin 7 → ℝ, (∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) →
        ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ 3 ∧
          seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  intro F M P₁ P₂
  have hM := isSpikeWith_binarySpikeMatroid F (by omega)
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hmem : F.legX 1 ∈ P₂.1 := (congrArg Prod.fst h) ▸ Or.inr (Or.inl rfl)
    rcases hmem with h0 | h1 | h2
    exacts [F.legX_ne_legY 1 0 h0, F.legX_ne_legY 1 1 h1, F.legX_ne_legY 1 2 h2]
  have hdj₁ : Disjoint P₁.1 P₁.2 := by
    rw [disjoint_left]; rintro x (rfl | rfl | rfl) (h | h | h)
    exacts [F.tip_ne_legY 0 h.symm, absurd (F.legY_inj.mp h) (by decide),
      absurd (F.legY_inj.mp h) (by decide), F.tip_ne_legX 1 h.symm,
      F.legX_ne_legY 1 1 h, F.legX_ne_legY 1 2 h, F.tip_ne_legX 2 h.symm,
      F.legX_ne_legY 2 1 h, F.legX_ne_legY 2 2 h]
  have hdj₂ : Disjoint P₂.1 P₂.2 := by
    rw [disjoint_left]; rintro x (rfl | rfl | rfl) (h | h | h)
    exacts [F.tip_ne_legY 0 h.symm, F.legX_ne_legY 1 0 h.symm,
      F.legX_ne_legY 2 0 (mem_singleton_iff.mp h).symm, F.tip_ne_legY 1 h.symm,
      F.legX_ne_legY 1 1 h.symm, F.legX_ne_legY 2 1 (mem_singleton_iff.mp h).symm,
      F.tip_ne_legY 2 h.symm, F.legX_ne_legY 1 2 h.symm,
      F.legX_ne_legY 2 2 (mem_singleton_iff.mp h).symm]
  have hU₁ : P₁.1 ∪ P₁.2 = F.ground \ {F.legX 0} := by
    ext x
    simp only [P₁, mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff,
      F.ground_eq_insert_iUnion_leg, mem_iUnion, SpikeFrame.leg_def]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨Or.inr ⟨0, Or.inr rfl⟩, (F.legX_ne_legY 0 0).symm⟩
      · exact ⟨Or.inr ⟨1, Or.inl rfl⟩, fun h ↦ absurd (F.legX_inj.mp h) (by decide)⟩
      · exact ⟨Or.inr ⟨2, Or.inl rfl⟩, fun h ↦ absurd (F.legX_inj.mp h) (by decide)⟩
      · exact ⟨Or.inl rfl, F.tip_ne_legX 0⟩
      · exact ⟨Or.inr ⟨1, Or.inr rfl⟩, (F.legX_ne_legY 0 1).symm⟩
      · exact ⟨Or.inr ⟨2, Or.inr rfl⟩, (F.legX_ne_legY 0 2).symm⟩
    · rintro ⟨rfl | ⟨i, rfl | rfl⟩, hne0⟩
      · exact Or.inr (Or.inl rfl)
      · fin_cases i
        · exact False.elim (hne0 rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
      · fin_cases i
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  have hU₂ : P₂.1 ∪ P₂.2 = F.ground \ {F.legX 0} := by
    ext x
    simp only [P₂, mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff,
      F.ground_eq_insert_iUnion_leg, mem_iUnion, SpikeFrame.leg_def]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨Or.inr ⟨0, Or.inr rfl⟩, (F.legX_ne_legY 0 0).symm⟩
      · exact ⟨Or.inr ⟨1, Or.inr rfl⟩, (F.legX_ne_legY 0 1).symm⟩
      · exact ⟨Or.inr ⟨2, Or.inr rfl⟩, (F.legX_ne_legY 0 2).symm⟩
      · exact ⟨Or.inl rfl, F.tip_ne_legX 0⟩
      · exact ⟨Or.inr ⟨1, Or.inl rfl⟩, fun h ↦ absurd (F.legX_inj.mp h) (by decide)⟩
      · exact ⟨Or.inr ⟨2, Or.inl rfl⟩, fun h ↦ absurd (F.legX_inj.mp h) (by decide)⟩
    · rintro ⟨rfl | ⟨i, rfl | rfl⟩, hne0⟩
      · exact Or.inr (Or.inl rfl)
      · fin_cases i
        · exact False.elim (hne0 rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · fin_cases i
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
  have hc : AreCompatible P₁ P₂ := hU₁.trans hU₂.symm
  have hx₀ : F.legX 0 ∉ P₁.1 ∪ P₁.2 := by rw [hU₁]; simp
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by
    intro j; fin_cases j <;> simp
  have hleg₁ : ∀ i ≠ 0, (P₁.1 ∩ F.leg i).ncard = 1 ∧ (P₁.2 ∩ F.leg i).ncard = 1 := by
    intro i hi
    have h1 : (P₁.1 ∩ F.leg i).ncard = 1 := by
      have heq : P₁.1 ∩ F.leg i = {F.legX i} := by
        ext x
        simp only [P₁, mem_inter_iff, mem_insert_iff, mem_singleton_iff, SpikeFrame.leg_def]
        rcases hfin3 i with rfl | rfl | rfl
        · exact False.elim (hi rfl)
        · refine ⟨fun ⟨hx, hl⟩ ↦ hl.elim id fun hl ↦ ?_,
            fun h ↦ ⟨Or.inr (Or.inl h), h ▸ Or.inl rfl⟩⟩
          rcases hx with h0 | h1 | h2
          exacts [absurd (F.legY_inj.mp (h0.symm.trans hl)) (by decide),
            absurd (h1.symm.trans hl) (F.legX_ne_legY 1 1),
            absurd (h2.symm.trans hl) (F.legX_ne_legY 2 1)]
        · refine ⟨fun ⟨hx, hl⟩ ↦ hl.elim id fun hl ↦ ?_,
            fun h ↦ ⟨Or.inr (Or.inr h), h ▸ Or.inl rfl⟩⟩
          rcases hx with h0 | h1 | h2
          exacts [absurd (F.legY_inj.mp (h0.symm.trans hl)) (by decide),
            absurd (h1.symm.trans hl) (F.legX_ne_legY 1 2),
            absurd (h2.symm.trans hl) (F.legX_ne_legY 2 2)]
      rw [heq, ncard_singleton]
    exact ⟨h1, by have := ncard_inter_leg_add_sdiff_legX F hU₁ hdj₁ hi; omega⟩
  have hleg₂ : ∀ i ≠ 0, (P₂.1 ∩ F.leg i).ncard = 1 ∧ (P₂.2 ∩ F.leg i).ncard = 1 := by
    intro i hi
    have h1 : (P₂.1 ∩ F.leg i).ncard = 1 := by
      have heq : P₂.1 ∩ F.leg i = {F.legY i} := by
        ext x
        simp only [P₂, mem_inter_iff, mem_insert_iff, mem_singleton_iff, SpikeFrame.leg_def]
        rcases hfin3 i with rfl | rfl | rfl
        · exact False.elim (hi rfl)
        · refine ⟨fun ⟨hx, hl⟩ ↦ hl.elim (fun hl ↦ ?_) id,
            fun h ↦ ⟨Or.inr (Or.inl h), h ▸ Or.inr rfl⟩⟩
          rcases hx with h0 | h1 | h2
          exacts [absurd (hl ▸ h0) (F.legX_ne_legY 1 0),
            absurd (hl ▸ h1) (F.legX_ne_legY 1 1),
            absurd (hl ▸ h2) (F.legX_ne_legY 1 2)]
        · refine ⟨fun ⟨hx, hl⟩ ↦ hl.elim (fun hl ↦ ?_) id,
            fun h ↦ ⟨Or.inr (Or.inr h), h ▸ Or.inr rfl⟩⟩
          rcases hx with h0 | h1 | h2
          exacts [absurd (hl ▸ h0) (F.legX_ne_legY 2 0),
            absurd (hl ▸ h1) (F.legX_ne_legY 2 1),
            absurd (hl ▸ h2) (F.legX_ne_legY 2 2)]
      rw [heq, ncard_singleton]
    exact ⟨h1, by have := ncard_inter_leg_add_sdiff_legX F hU₂ hdj₂ hi; omega⟩
  have hev₁ : Even (P₁.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0})).ncard := by
    have heq : P₁.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0}) = {F.legX 1, F.legX 2} := by
      ext x
      simp only [P₁, mem_inter_iff, mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨_, i, hi, hix⟩ ↦ ?_, fun hx ↦ ?_⟩
      · fin_cases i
        · exact False.elim (hi rfl)
        · exact Or.inl hix.symm
        · exact Or.inr hix.symm
      · rcases hx with rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), 1, by decide, rfl⟩
        · exact ⟨Or.inr (Or.inr rfl), 2, by decide, rfl⟩
    rw [heq, ncard_pair (fun h ↦ absurd (F.legX_inj.mp h) (by decide))]; exact ⟨1, rfl⟩
  have hev₂ : Even (P₂.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0})).ncard := by
    have heq : P₂.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0}) = ∅ := by
      ext x
      simp only [P₂, mem_inter_iff, mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro (rfl | rfl | rfl) i _ hi
      exacts [F.legX_ne_legY i 0 hi, F.legX_ne_legY i 1 hi, F.legX_ne_legY i 2 hi]
    rw [heq, ncard_empty]; exact ⟨0, rfl⟩
  have hEv₁ : IsBinarySpikeEvenColoring F 0 P₁ := isBinarySpikeEvenColoring_iff.mpr
    ⟨Or.inl rfl, Or.inl rfl, hdj₁, hU₁, hleg₁, hev₁⟩
  have hEv₂ : IsBinarySpikeEvenColoring F 0 P₂ := isBinarySpikeEvenColoring_iff.mpr
    ⟨Or.inl rfl, Or.inl rfl, hdj₂, hU₂, hleg₂, hev₂⟩
  have hnotC3₁ : P₁.1 ∉ binarySpikeC3 F := fun hC ↦ by
    have hodd := (mem_binarySpikeC3_iff.mp hC).2
    have heq : P₁.1 ∩ Set.range F.legX = P₁.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0}) := by
      ext x; simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨hx, i, hix⟩ ↦ ⟨hx, i, fun hi ↦ hx₀ (Or.inl (hi ▸ hix ▸ hx)), hix⟩,
        fun ⟨hx, i, _, hix⟩ ↦ ⟨hx, i, hix⟩⟩
    exact Nat.not_odd_iff_even.mpr hev₁ (heq ▸ hodd)
  have hnotC3₂ : P₂.1 ∉ binarySpikeC3 F := fun hC ↦ by
    have hodd := (mem_binarySpikeC3_iff.mp hC).2
    have heq : P₂.1 ∩ Set.range F.legX = P₂.1 ∩ (F.legX '' {i : Fin 3 | i ≠ 0}) := by
      ext x; simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨hx, i, hix⟩ ↦ ⟨hx, i, fun hi ↦ hx₀ (hc ▸ Or.inl (hi ▸ hix ▸ hx)), hix⟩,
        fun ⟨hx, i, _, hix⟩ ↦ ⟨hx, i, hix⟩⟩
    exact Nat.not_odd_iff_even.mpr hev₂ (heq ▸ hodd)
  have hBP₁ : IsBasisPair M P₁ := (hM.isBasisPair_sdiff_legX_iff 0 hU₁ hdj₁).mpr
    (Or.inr (Or.inr (Or.inl ⟨hdj₁.notMem_of_mem_right (Or.inl rfl), Or.inl rfl,
      fun i hi ↦ (hleg₁ i hi).1, hnotC3₁⟩)))
  have hBP₂ : IsBasisPair M P₂ := (hM.isBasisPair_sdiff_legX_iff 0 hU₂ hdj₂).mpr
    (Or.inr (Or.inr (Or.inl ⟨hdj₂.notMem_of_mem_right (Or.inl rfl), Or.inl rfl,
      fun i hi ↦ (hleg₂ i hi).1, hnotC3₂⟩)))
  have hno_mono : ¬ ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ := by
    rintro ⟨seq, hmono⟩
    have _ := hM.rankFinite
    have hdel_eq : M ＼ {F.legX 0} = M ↾ (P₁.1 ∪ P₁.2) := by
      rw [Matroid.delete_eq_restrict, binarySpikeMatroid_ground, hU₁]
    have _ : (M ＼ {F.legX 0}).RankFinite := inferInstance
    obtain ⟨hseq, hlen⟩ := isStrictlyMonotoneSeq_iff_length_eq.mp hmono
    have hseq' : IsExchangeSeq (M ＼ {F.legX 0}) P₁ seq P₂ := by
      rw [hdel_eq]; exact (IsExchangeSeq.restrict_iff hBP₁).mpr hseq
    have hlen' : seq.length = (M ＼ {F.legX 0}).rank - (P₁.1 ∩ P₂.1).ncard := by
      rw [hdel_eq, hBP₁.rank_restrict]; exact hlen
    exact not_exists_isStrictlyMonotoneSeq_binarySpikeEvenColoring (Nat.le_refl 3) hEv₁ hEv₂ hne
      ⟨seq, isStrictlyMonotoneSeq_iff_length_eq.mpr ⟨hseq', hlen'⟩⟩
  refine ⟨hne, hBP₁, hBP₂, hc, hx₀, hEv₁, hEv₂, hno_mono, fun w hw ↦ ?_⟩
  simpa [M, binarySpikeMatroid_rank] using hM.isSpike.exists_isExchangeSeq hBP₁ hBP₂ hc hw

end Fin7Witness

end Papers.arxiv_2211_12750

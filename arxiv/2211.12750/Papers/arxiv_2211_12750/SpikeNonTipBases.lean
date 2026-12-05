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

public import Papers.arxiv_2211_12750.SpikeTip

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spike Basis Pairs Missing a Non-Tip Element: Characterization and Case 2

This module formalizes the basis classification on `F.ground \ {F.legX i₀}`, the complementary
four-type basis-pair classification, the split-leg swap helper missing `F.legX i₀`, and Case 2 of
Lemma 9 from Section 5 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás
Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2211_12750.isStrictlyMonotoneSeq_elemUseCount_bounds`: support and single-use
  bound for any partial strictly monotone exchange sequence.
- `Papers.arxiv_2211_12750.IsSpikeWith.isBase_sdiff_legX_iff`: complete five-type
  characterization of spike bases `Z ⊆ F.ground \ {F.legX i₀}`.
- `Papers.arxiv_2211_12750.spike_isBase_sdiff_legX_not_fourTypes_fin7`: concrete `Fin 7`
  counterexample showing that single bases in `F.ground \ {F.legX 0}` can realize the fifth type
  `F.tip ∉ Z ∧ F.legY 0 ∈ Z` with a full leg and a missing leg.
- `Papers.arxiv_2211_12750.IsSpikeWith.isBase_sdiff_legX_fourTypes_of_compl`,
  `Papers.arxiv_2211_12750.IsSpikeWith.isBasisPair_sdiff_legX_iff`: four-type characterization
  for complementary basis pairs missing `F.legX i₀` (where the fifth type cannot occur).
- `Papers.arxiv_2211_12750.IsSpikeWith.exists_legSwap_missing_legX_sameColor`: strictly
  monotone split-leg swaps when `F.tip` and `F.legY i₀` share a color in `P`.
- `Papers.arxiv_2211_12750.IsSpikeWith.exists_isExchangeSeq_missing_legX_diffColor`: Case 2 of
  Lemma 9 (when `F.tip` and `F.legY i₀` have opposite colors in both `P₁` and `P₂`).

## Source correspondence

In `weighted.tex`:
- Section 5, Lemma 9 (, lines 632–638 and Case 2, lines 671–687):
  `IsSpikeWith.isBase_sdiff_legX_iff`, `IsSpikeWith.isBasisPair_sdiff_legX_iff`,
  `IsSpikeWith.exists_legSwap_missing_legX_sameColor`,
  `IsSpikeWith.exists_isExchangeSeq_missing_legX_diffColor`.

## Formalization Notes

In Section 5, Lemma 9 (`weighted.tex`, lines 632–638, `arXiv:2211.12750v1`), the four-type basis
characterization of `Z ⊆ S - x₁` omits a fifth basis type (`t ∉ Z`, `y₁ ∈ Z`, `{x_k, y_k} ⊆ Z`,
`{x_ℓ, y_ℓ} ∩ Z = ∅` for distinct `k, ℓ ≥ 2`), as witnessed by `{y₀, x₁, y₁}` on `Fin 7`
(`spike_isBase_sdiff_legX_not_fourTypes_fin7`). This fifth type cannot occur when `(S - x₁) \ Z`
is also a basis (`IsSpikeWith.isBasisPair_sdiff_legX_iff`), so the remainder of Lemma 9 is
unaffected.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid

/-! ### 1. Partial strict monotonicity, partitions missing `F.legX i₀`, and leg helpers -/

section NonTipHelpers

variable {α : Type*} {r : ℕ}

/-- Every partial strictly monotone sequence `IsStrictlyMonotoneSeq M T P₁ seq P₂` uses only
elements of `(P₁.1 \ T.1) ∪ (P₁.2 ∩ T.1)` and uses each element at most once. -/
theorem isStrictlyMonotoneSeq_elemUseCount_bounds {M : Matroid α} {T P₁ P₂ : Set α × Set α}
    {seq : List (α × α)} (h : IsStrictlyMonotoneSeq M T P₁ seq P₂) :
    (∀ x ∉ (P₁.1 \ T.1) ∪ (P₁.2 ∩ T.1), elemUseCount seq x = 0) ∧
      ∀ x, elemUseCount seq x ≤ 1 := by
  induction h with
  | nil => exact ⟨fun _ _ ↦ elemUseCount_nil _, fun _ ↦ Nat.zero_le 1⟩
  | @cons P Q e f rest hP hf he hfT _ ih =>
    have hDsub : ((symmExchange P e f).1 \ T.1) ∪ ((symmExchange P e f).2 ∩ T.1) =
        ((P.1 \ T.1) ∪ (P.2 ∩ T.1)) \ {e, f} := by
      ext x
      simp only [symmExchange_fst, symmExchange_snd, mem_union, mem_sdiff, mem_inter_iff,
        mem_insert_iff, mem_singleton_iff]
      have he2 : e ∉ P.2 := hf.notMem_snd; have hf1 : f ∉ P.1 := hf.notMem_fst
      have heT : e ∉ T.1 := he.2; have hfT1 : f ∈ T.1 := hfT.2
      grind
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hex : e ≠ x := fun hxe ↦ hx (Or.inl (hxe ▸ he))
      have hfx : f ≠ x := fun hxf ↦ hx (Or.inr (hxf ▸ hfT))
      rw [elemUseCount_cons_of_ne (p := (e, f)) hex hfx]
      exact ih.1 x (hDsub ▸ fun hm ↦ hx hm.1)
    · by_cases hxef : e = x ∨ f = x
      · rw [elemUseCount_cons_of_eq_or_eq hxef,
          ih.1 x (hDsub ▸ fun hm ↦ hm.2 (hxef.imp Eq.symm Eq.symm))]
      · push Not at hxef
        rw [elemUseCount_cons_of_ne (p := (e, f)) hxef.1 hxef.2]
        exact ih.2 x

private lemma sum_eq_card_imp_eq_one_local {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ 1) (hsum : ∑ i ∈ s, f i = s.card) : ∀ i ∈ s, f i = 1 := by
  classical
  intro i₀ hi₀; by_contra hne
  have hzero : f i₀ = 0 := by have := hle i₀ hi₀; omega
  have herase := Finset.add_sum_erase s f hi₀
  have hbound : ∑ i ∈ s.erase i₀, f i ≤ ∑ _ ∈ s.erase i₀, 1 :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi₀] at hbound
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  omega

private lemma exists_eq_zero_of_sum_lt_card {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hsum : ∑ i ∈ s, f i < s.card) : ∃ i ∈ s, f i = 0 := by
  by_contra! hpos
  have hle : ∑ _ ∈ s, 1 ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (hpos i hi)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle; omega

private lemma exists_eq_two_of_card_lt_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : s.card < ∑ i ∈ s, f i) : ∃ i ∈ s, f i = 2 := by
  by_contra! hne
  have hle_sum : ∑ i ∈ s, f i ≤ ∑ _ ∈ s, 1 :=
    Finset.sum_le_sum fun i hi ↦ by have := hle i hi; have := hne i hi; omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum; omega

private lemma ncard_inter_leg_le_one_of_not_subset_local (F : SpikeFrame α r) {X : Set α}
    {i : Fin r} (hnot : ¬ F.leg i ⊆ X) : (X ∩ F.leg i).ncard ≤ 1 := by
  have hlt := ncard_lt_ncard ((inter_subset_right : X ∩ F.leg i ⊆ F.leg i).ssubset_of_ne fun heq ↦
    hnot (heq ▸ inter_subset_left)) (F.leg_finite i)
  rw [F.ncard_leg] at hlt; omega

private lemma inter_legX_eq_of_subset_sdiff (F : SpikeFrame α r) {i₀ : Fin r} {Z : Set α}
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

private lemma eq_of_sdiff_legX_and_inter_leg (F : SpikeFrame α r) (i₀ : Fin r) {X Y : Set α}
    (hX : X ⊆ F.ground \ {F.legX i₀}) (hY : Y ⊆ F.ground \ {F.legX i₀})
    (ht : F.tip ∈ X ↔ F.tip ∈ Y) (hy₀ : F.legY i₀ ∈ X ↔ F.legY i₀ ∈ Y)
    (hleg : ∀ i : Fin r, i ≠ i₀ → X ∩ F.leg i = Y ∩ F.leg i) : X = Y := by
  refine F.eq_of_tip_and_inter_leg (hX.trans sdiff_subset) (hY.trans sdiff_subset) ht fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    by_cases hy : F.legY i ∈ X
    · rw [((inter_legX_eq_of_subset_sdiff F hX).1 hy).1,
        ((inter_legX_eq_of_subset_sdiff F hY).1 (hy₀.mp hy)).1]
    · rw [((inter_legX_eq_of_subset_sdiff F hX).2 hy).1.symm.inter_eq,
        ((inter_legX_eq_of_subset_sdiff F hY).2 (mt hy₀.mpr hy)).1.symm.inter_eq]
  · exact hleg i hi

private lemma pair_eq_of_fst_eq_local {P Q : Set α × Set α} (hdjP : Disjoint P.1 P.2)
    (hdjQ : Disjoint Q.1 Q.2) (hc : AreCompatible P Q) (h1 : P.1 = Q.1) : P = Q := by
  refine Prod.ext h1 ?_
  have hU : P.1 ∪ P.2 = Q.1 ∪ Q.2 := hc
  calc P.2 = (P.1 ∪ P.2) \ P.1 := by rw [union_sdiff_left, hdjP.sdiff_eq_right]
    _ = (Q.1 ∪ Q.2) \ Q.1 := by rw [hU, h1]
    _ = Q.2 := by rw [union_sdiff_left, hdjQ.sdiff_eq_right]

private lemma union_eq_sdiff_legX_of_notMem {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {i₀ : Fin r} {P : Set α × Set α}
    (hP : IsBasisPair M P) (hx₀ : F.legX i₀ ∉ P.1 ∪ P.2) :
    P.1 ∪ P.2 = F.ground \ {F.legX i₀} := by
  rw [← hM.ground_eq]
  exact hM.union_eq_ground_sdiff_of_notMem hP (hM.ground_eq ▸ F.legX_mem_ground i₀) hx₀

private lemma inter_leg_union_of_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r} {Q : Set α × Set α}
    (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) {i : Fin r} (hi : i ≠ i₀) :
    (Q.1 ∩ F.leg i) ∪ (Q.2 ∩ F.leg i) = F.leg i := by
  rw [← union_inter_distrib_right, hU]
  exact inter_eq_self_of_subset_right
    (subset_sdiff_singleton (F.leg_subset_ground i) fun h ↦
      hi (F.mem_leg_inj h (F.legX_mem_leg i₀)))

private lemma ncard_inter_leg_add_of_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r}
    {Q : Set α × Set α} (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint Q.1 Q.2)
    {i : Fin r} (hi : i ≠ i₀) : (Q.1 ∩ F.leg i).ncard + (Q.2 ∩ F.leg i).ncard = 2 := by
  have h := ncard_union_eq (hdj.mono inter_subset_left inter_subset_left)
    ((F.leg_finite i).subset inter_subset_right) ((F.leg_finite i).subset inter_subset_right)
  rw [inter_leg_union_of_sdiff_legX F hU hi, F.ncard_leg] at h; exact h.symm

private lemma leg_subset_snd_iff_disjoint_fst_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r}
    {Q : Set α × Set α} (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint Q.1 Q.2)
    {i : Fin r} (hi : i ≠ i₀) : F.leg i ⊆ Q.2 ↔ Disjoint (F.leg i) Q.1 := by
  refine ⟨fun hsub ↦ disjoint_left.mpr fun _ hxi hx1 ↦ hdj.notMem_of_mem_left hx1 (hsub hxi),
    fun hdis x hxi ↦ ?_⟩
  have hsubU : F.leg i ⊆ Q.1 ∪ Q.2 :=
    (inter_leg_union_of_sdiff_legX F hU hi) ▸
      union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)
  exact (hsubU hxi).resolve_left (hdis.notMem_of_mem_left hxi)

private lemma exists_pair_of_ncard_inter_leg_eq_one_sdiff_legX (F : SpikeFrame α r) {i₀ : Fin r}
    {Q : Set α × Set α} (hU : Q.1 ∪ Q.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint Q.1 Q.2)
    {i : Fin r} (hi : i ≠ i₀) (h1 : (Q.1 ∩ F.leg i).ncard = 1) :
    ∃ e f, e ∈ Q.1 ∧ f ∈ Q.2 ∧ e ∈ F.leg i ∧ f ∈ F.leg i ∧ e ≠ f ∧
      Q.1 ∩ F.leg i = {e} ∧ Q.2 ∩ F.leg i = {f} ∧ F.leg i = {e, f} := by
  have h2 : (Q.2 ∩ F.leg i).ncard = 1 := by
    have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; omega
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
    by rw [← inter_leg_union_of_sdiff_legX F hU hi, hQe, hQf, singleton_union]⟩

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

private lemma insert_sdiff_inter_leg_of_ne_local (F : SpikeFrame α r) (X : Set α) {e f : α}
    {a b j : Fin r} (he : e ∈ F.leg a) (hf : f ∈ F.leg b) (hja : j ≠ a) (hjb : j ≠ b) :
    insert f (X \ {e}) ∩ F.leg j = X ∩ F.leg j := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact and_congr_left fun hxj ↦
    ⟨fun h ↦ h.elim (fun hxf ↦ False.elim (hjb (F.mem_leg_inj (hxf ▸ hxj) hf))) And.left,
      fun hxX ↦ Or.inr ⟨hxX, fun hxe ↦ hja (F.mem_leg_inj (hxe ▸ hxj) he)⟩⟩

private lemma insert_sdiff_inter_leg_left_local (F : SpikeFrame α r) (X : Set α) {e f : α}
    {a b : Fin r} (hf : f ∈ F.leg b) (hab : a ≠ b) :
    insert f (X \ {e}) ∩ F.leg a = (X ∩ F.leg a) \ {e} := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨h, hxa⟩ ↦ h.elim (fun hxf ↦ False.elim (hab (F.mem_leg_inj (hxf ▸ hxa) hf)))
      fun ⟨hxX, hxe⟩ ↦ ⟨⟨hxX, hxa⟩, hxe⟩,
    fun ⟨⟨hxX, hxa⟩, hxe⟩ ↦ ⟨Or.inr ⟨hxX, hxe⟩, hxa⟩⟩

private lemma insert_sdiff_inter_leg_tip_left (F : SpikeFrame α r) (X : Set α) {f : α}
    {b j : Fin r} (hf : f ∈ F.leg b) (hjb : j ≠ b) :
    insert f (X \ {F.tip}) ∩ F.leg j = X ∩ F.leg j := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact and_congr_left fun hxj ↦
    ⟨fun h ↦ h.elim (fun hxf ↦ False.elim (hjb (F.mem_leg_inj (hxf ▸ hxj) hf))) And.left,
      fun hxX ↦ Or.inr ⟨hxX, fun hxt ↦ F.tip_notMem_leg j (hxt ▸ hxj)⟩⟩

private lemma insert_sdiff_inter_leg_tip_right (F : SpikeFrame α r) (X : Set α) {e : α}
    {a j : Fin r} (he : e ∈ F.leg a) (hja : j ≠ a) :
    insert F.tip (X \ {e}) ∩ F.leg j = X ∩ F.leg j := by
  ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact and_congr_left fun hxj ↦
    ⟨fun h ↦ h.elim (fun hxt ↦ False.elim (F.tip_notMem_leg j (hxt ▸ hxj))) And.left,
      fun hxX ↦ Or.inr ⟨hxX, fun hxe ↦ hja (F.mem_leg_inj (hxe ▸ hxj) he)⟩⟩

private lemma notMem_biUnion_leg_of_ne (F : SpikeFrame α r) {S : Finset (Fin r)} {a : Fin r}
    {x : α} (hx : x ∈ F.leg a) (ha : a ∉ S) : x ∉ ⋃ i ∈ S, F.leg i := fun h ↦ by
  obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp h
  exact ha (F.mem_leg_inj hxi hx ▸ hiS)

private lemma notMem_biUnion_leg_tip (F : SpikeFrame α r) (S : Finset (Fin r)) :
    F.tip ∉ ⋃ i ∈ S, F.leg i := fun h ↦ by
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h; exact F.tip_notMem_leg i hi

end NonTipHelpers

/-! ### 2. Basis and basis-pair characterization missing `F.legX i₀` -/

section MissingLegXBases

variable {α : Type*} {r : ℕ}

private lemma sum_ncard_erase_eq (F : SpikeFrame α r) {i₀ : Fin r} {Z : Set α}
    (hZ : Z ⊆ F.ground) :
    (Z \ {F.tip}).ncard =
      (Z ∩ F.leg i₀).ncard + ∑ i ∈ Finset.univ.erase i₀, (Z ∩ F.leg i).ncard := by
  classical
  rw [F.ncard_sdiff_tip_eq_sum_leg hZ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]

private lemma sum_ones_erase_one (r : ℕ) (i₀ ℓ : Fin r) (hℓi₀ : ℓ ≠ i₀) {f : Fin r → ℕ}
    (hsplit : ∀ i, i ≠ i₀ → i ≠ ℓ → f i = 1) :
    ∑ i ∈ (Finset.univ.erase i₀).erase ℓ, f i = r - 2 := by
  classical
  have hℓ_mem : ℓ ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hℓi₀, Finset.mem_univ _⟩
  have hcongr : ∑ i ∈ (Finset.univ.erase i₀).erase ℓ, f i =
      ∑ _ ∈ (Finset.univ.erase i₀).erase ℓ, 1 := Finset.sum_congr rfl fun i hi ↦ by
    obtain ⟨hiℓ, hii₀⟩ := Finset.mem_erase.mp hi
    exact hsplit i (Finset.mem_erase.mp hii₀).1 hiℓ
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hℓ_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  omega

/-- Complete classification of bases `Z ⊆ F.ground \ {F.legX i₀}` of a spike
`IsSpikeWith M r F C₃` into five mutually exclusive types (extending the four complementary-pair
types with the fifth single-basis type `F.tip ∉ Z ∧ F.legY i₀ ∈ Z` containing one full leg and
missing another). -/
theorem IsSpikeWith.isBase_sdiff_legX_iff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {Z : Set α}
    (hZsub : Z ⊆ F.ground \ {F.legX i₀}) :
    M.IsBase Z ↔
      (F.tip ∈ Z ∧ F.legY i₀ ∈ Z ∧ ∃ ℓ : Fin r, ℓ ≠ i₀ ∧ Disjoint (F.leg ℓ) Z ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.tip ∈ Z ∧ F.legY i₀ ∉ Z ∧ ∀ i : Fin r, i ≠ i₀ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.tip ∉ Z ∧ F.legY i₀ ∈ Z ∧ (∀ i : Fin r, i ≠ i₀ → (Z ∩ F.leg i).ncard = 1) ∧
        Z ∉ C₃) ∨
      (F.tip ∉ Z ∧ F.legY i₀ ∉ Z ∧ ∃ ℓ : Fin r, ℓ ≠ i₀ ∧ F.leg ℓ ⊆ Z ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.tip ∉ Z ∧ F.legY i₀ ∈ Z ∧ ∃ k ℓ : Fin r, k ≠ i₀ ∧ ℓ ≠ i₀ ∧ k ≠ ℓ ∧
        F.leg k ⊆ Z ∧ Disjoint (F.leg ℓ) Z ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ k → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) := by
  classical
  have hr := hM.three_le
  have hZfin : Z.Finite := F.ground_finite.subset (hZsub.trans sdiff_subset)
  have hsum := sum_ncard_erase_eq F (i₀ := i₀) (hZsub.trans sdiff_subset)
  have hs0_card : (Finset.univ.erase i₀ : Finset (Fin r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  refine ⟨fun hZ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hZind, hZcard⟩ := hM.isBase_iff.mp hZ
    by_cases ht : F.tip ∈ Z
    · have h1 := ncard_sdiff_singleton_add_one ht hZfin
      have hle1 : ∀ i : Fin r, (Z ∩ F.leg i).ncard ≤ 1 := fun i ↦
        ncard_inter_leg_le_one_of_not_subset_local F fun hsub ↦
          hZind.2.2 _ (Or.inl (Or.inl ⟨i, rfl⟩)) (insert_subset ht hsub)
      by_cases hy₀ : F.legY i₀ ∈ Z
      · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).1 hy₀).2
        obtain ⟨ℓ, hℓs, hℓ0⟩ := exists_eq_zero_of_sum_lt_card (s := Finset.univ.erase i₀)
          (f := fun i ↦ (Z ∩ F.leg i).ncard) (by omega)
        have hs := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard) hℓs
        have hall1 := sum_eq_card_imp_eq_one_local (s := (Finset.univ.erase i₀).erase ℓ)
          (fun i _ ↦ hle1 i) (by rw [Finset.card_erase_of_mem hℓs]; omega)
        refine Or.inl ⟨ht, hy₀, ℓ, (Finset.mem_erase.mp hℓs).1,
          disjoint_left.mpr fun x hx hxZ ↦ by
            have := (ncard_eq_zero ((F.leg_finite ℓ).subset inter_subset_right)).mp hℓ0
            exact notMem_empty x (this ▸ ⟨hxZ, hx⟩),
          fun i hii₀ hiℓ ↦ hall1 i (Finset.mem_erase.mpr
            ⟨hiℓ, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩)⟩
      · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).2
        have hall1 := sum_eq_card_imp_eq_one_local (s := Finset.univ.erase i₀)
          (fun i _ ↦ hle1 i) (by omega)
        exact Or.inr (Or.inl ⟨ht, hy₀, fun i hii₀ ↦
          hall1 i (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩)⟩)
    · rw [sdiff_singleton_eq_self ht, hZcard] at hsum
      by_cases hy₀ : F.legY i₀ ∈ Z
      · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).1 hy₀).2
        by_cases hex : ∃ k : Fin r, k ≠ i₀ ∧ F.leg k ⊆ Z
        · obtain ⟨k, hki₀, hk⟩ := hex
          have hk_mem : k ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
            Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ _⟩
          have hk2 : (Z ∩ F.leg k).ncard = 2 := by
            rw [inter_eq_self_of_subset_right hk, F.ncard_leg]
          have hle1 : ∀ i, i ≠ k → (Z ∩ F.leg i).ncard ≤ 1 := fun i hik ↦
            ncard_inter_leg_le_one_of_not_subset_local F fun hi ↦
              hZind.2.2 _ (Or.inl (Or.inr ⟨k, i, hik.symm, rfl⟩)) (union_subset hk hi)
          have hs1 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard)
            hk_mem
          obtain ⟨ℓ, hℓs, hℓ0⟩ := exists_eq_zero_of_sum_lt_card
            (s := (Finset.univ.erase i₀).erase k) (f := fun i ↦ (Z ∩ F.leg i).ncard)
            (by rw [Finset.card_erase_of_mem hk_mem]; omega)
          have hs2 := Finset.add_sum_erase ((Finset.univ.erase i₀).erase k)
            (fun i ↦ (Z ∩ F.leg i).ncard) hℓs
          have hall1 := sum_eq_card_imp_eq_one_local
            (fun i hi ↦ hle1 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1)
            (by rw [Finset.card_erase_of_mem hℓs, Finset.card_erase_of_mem hk_mem]; omega)
          obtain ⟨hℓk, hℓs'⟩ := Finset.mem_erase.mp hℓs
          have hdjℓ : Disjoint (F.leg ℓ) Z := disjoint_iff_inter_eq_empty.mpr <|
            inter_comm Z (F.leg ℓ) ▸ (ncard_eq_zero ((F.leg_finite ℓ).subset
              inter_subset_right)).mp hℓ0
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hy₀, k, ℓ, hki₀,
            (Finset.mem_erase.mp hℓs').1, hℓk.symm, hk, hdjℓ, fun i hii₀ hik hiℓ ↦
              hall1 i (Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_erase.mpr
                ⟨hik, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩⟩)⟩)))
        · push Not at hex
          have hall1 := sum_eq_card_imp_eq_one_local (s := Finset.univ.erase i₀)
            (fun i hi ↦ ncard_inter_leg_le_one_of_not_subset_local F
              (hex i (Finset.mem_erase.mp hi).1)) (by omega)
          have htr : F.IsTransversalLegSet Z := ⟨hZsub.trans sdiff_subset, hZcard, fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; exact hi₀
            · exact hall1 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)⟩
          exact Or.inr (Or.inr (Or.inl ⟨ht, hy₀,
            fun i hii₀ ↦ hall1 i (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩),
            (hM.isBase_iff_of_isTransversalLegSet htr).mp hZ⟩))
      · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).2
        obtain ⟨ℓ, hℓs, hℓ2⟩ := exists_eq_two_of_card_lt_sum (s := Finset.univ.erase i₀)
          (f := fun i ↦ (Z ∩ F.leg i).ncard)
          (fun i _ ↦ (ncard_le_ncard inter_subset_right (F.leg_finite i)).trans_eq
            (F.ncard_leg i))
          (by omega)
        have hℓsub : F.leg ℓ ⊆ Z :=
          (eq_of_subset_of_ncard_le inter_subset_right (by rw [F.ncard_leg, hℓ2])
            (F.leg_finite ℓ)) ▸ inter_subset_left
        have hle1 : ∀ i, i ≠ ℓ → (Z ∩ F.leg i).ncard ≤ 1 := fun i hiℓ ↦
          ncard_inter_leg_le_one_of_not_subset_local F fun hi ↦
            hZind.2.2 _ (Or.inl (Or.inr ⟨ℓ, i, hiℓ.symm, rfl⟩)) (union_subset hℓsub hi)
        have hs := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard) hℓs
        have hall1 := sum_eq_card_imp_eq_one_local (fun i hi ↦ hle1 i (Finset.mem_erase.mp hi).1)
          (by rw [Finset.card_erase_of_mem hℓs]; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hy₀, ℓ, (Finset.mem_erase.mp hℓs).1, hℓsub,
          fun i hii₀ hiℓ ↦ hall1 i (Finset.mem_erase.mpr
            ⟨hiℓ, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩)⟩)))
  · rcases h with ⟨ht, hy₀, ℓ, hℓi₀, hℓ, hsplit⟩ | ⟨ht, hy₀, hsplit⟩ | ⟨ht, hy₀, hsplit, hnot⟩ |
      ⟨ht, hy₀, ℓ, hℓi₀, hℓ, hsplit⟩ | ⟨ht, hy₀, k, ℓ, hki₀, hℓi₀, hkℓ, hk, hℓ, hsplit⟩
    · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).1 hy₀).2
      have hℓ0 : (Z ∩ F.leg ℓ).ncard = 0 := by rw [hℓ.symm.inter_eq, ncard_empty]
      have h1 := ncard_sdiff_singleton_add_one ht hZfin
      have hℓ_mem : ℓ ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
        Finset.mem_erase.mpr ⟨hℓi₀, Finset.mem_univ _⟩
      have hs := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard) hℓ_mem
      have hr2 := sum_ones_erase_one r i₀ ℓ hℓi₀ hsplit
      refine isBase_tip_miss_leg hM (hZsub.trans sdiff_subset) (by omega) hℓ fun i hiℓ ↦ ?_
      by_cases hii₀ : i = i₀ <;> [subst hii₀; exact (hsplit i hii₀ hiℓ).le]
      rw [hi₀]
    · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).2
      have h1 := ncard_sdiff_singleton_add_one ht hZfin
      have hr1 : ∑ i ∈ Finset.univ.erase i₀, (Z ∩ F.leg i).ncard = r - 1 := by
        rw [Finset.sum_congr rfl fun i hi ↦ hsplit i (Finset.mem_erase.mp hi).1,
          Finset.sum_const, smul_eq_mul, mul_one, hs0_card]
      refine isBase_tip_miss_leg hM (hZsub.trans sdiff_subset) (by omega)
        ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).1 fun i hii₀ ↦ (hsplit i hii₀).le
    · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).1 hy₀).2
      have hr1 : ∑ i ∈ Finset.univ.erase i₀, (Z ∩ F.leg i).ncard = r - 1 := by
        rw [Finset.sum_congr rfl fun i hi ↦ hsplit i (Finset.mem_erase.mp hi).1,
          Finset.sum_const, smul_eq_mul, mul_one, hs0_card]
      rw [sdiff_singleton_eq_self ht] at hsum
      have htr : F.IsTransversalLegSet Z := ⟨hZsub.trans sdiff_subset, by omega, fun i ↦ by
        by_cases hii₀ : i = i₀
        · subst hii₀; exact hi₀
        · exact hsplit i hii₀⟩
      exact (hM.isBase_iff_of_isTransversalLegSet htr).mpr hnot
    · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).2
      have hℓ2 : (Z ∩ F.leg ℓ).ncard = 2 := by rw [inter_eq_self_of_subset_right hℓ, F.ncard_leg]
      have hℓ_mem : ℓ ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
        Finset.mem_erase.mpr ⟨hℓi₀, Finset.mem_univ _⟩
      have hs := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard) hℓ_mem
      have hr2 := sum_ones_erase_one r i₀ ℓ hℓi₀ hsplit
      rw [sdiff_singleton_eq_self ht] at hsum
      exact isBase_full_leg_miss_leg (k := ℓ) (ℓ := i₀) hM
        (subset_sdiff_singleton (hZsub.trans sdiff_subset) ht) (by omega)
        ((inter_legX_eq_of_subset_sdiff F hZsub).2 hy₀).1 fun i hiℓ hii₀ ↦ hsplit i hii₀ hiℓ
    · have hi₀ := ((inter_legX_eq_of_subset_sdiff F hZsub).1 hy₀).2
      have hk2 : (Z ∩ F.leg k).ncard = 2 := by rw [inter_eq_self_of_subset_right hk, F.ncard_leg]
      have hℓ0 : (Z ∩ F.leg ℓ).ncard = 0 := by rw [hℓ.symm.inter_eq, ncard_empty]
      have hk_mem : k ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
        Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ _⟩
      have hℓ_mem : ℓ ∈ (Finset.univ.erase i₀).erase k :=
        Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_erase.mpr ⟨hℓi₀, Finset.mem_univ _⟩⟩
      have hs1 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ (Z ∩ F.leg i).ncard) hk_mem
      have hs2 := Finset.add_sum_erase ((Finset.univ.erase i₀).erase k)
        (fun i ↦ (Z ∩ F.leg i).ncard) hℓ_mem
      have hr3 : ∑ i ∈ ((Finset.univ.erase i₀).erase k).erase ℓ, (Z ∩ F.leg i).ncard = r - 3 := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
            obtain ⟨hiℓ, hik'⟩ := Finset.mem_erase.mp hi
            exact hsplit i (Finset.mem_erase.mp (Finset.mem_erase.mp hik').2).1
              (Finset.mem_erase.mp hik').1 hiℓ,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hℓ_mem,
          Finset.card_erase_of_mem hk_mem, hs0_card]
        omega
      rw [sdiff_singleton_eq_self ht] at hsum
      refine isBase_full_leg_miss_leg (k := k) (ℓ := ℓ) hM
        (subset_sdiff_singleton (hZsub.trans sdiff_subset) ht) (by omega) hℓ fun i hik hiℓ ↦ ?_
      by_cases hii₀ : i = i₀ <;> [subst hii₀; exact hsplit i hii₀ hik hiℓ]
      exact hi₀

/-- Concrete `Fin 7` counterexample demonstrating that a single basis `Z ⊆ F.ground \ {F.legX 0}`
of a rank-3 spike can fail all four complementary-pair basis types (satisfying the fifth
single-basis type `{F.legY 0, F.legX 1, F.legY 1}` instead). -/
theorem spike_isBase_sdiff_legX_not_fourTypes_fin7 :
    let F : SpikeFrame (Fin 7) 3 :=
      { emb :=
          { toFun := fun
              | none => ⟨0, by omega⟩
              | some (i, false) => ⟨i.1 + 1, by omega⟩
              | some (i, true) => ⟨i.1 + 4, by omega⟩
            inj' := by intro a b h; revert a b h; decide } }
    let C₃ : Set (Set (Fin 7)) := {{F.legX 0, F.legX 1, F.legX 2}}
    let hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z := by
      rintro Z rfl
      have heq : ({F.legX 0, F.legX 1, F.legX 2} : Set (Fin 7)) =
          F.transversalSet (fun _ ↦ false) := by
        ext x
        rw [SpikeFrame.transversalSet_def]
        simp only [mem_insert_iff, mem_singleton_iff, mem_range, Bool.false_eq_true, ite_false]
        refine ⟨fun h ↦ ?_, ?_⟩
        · rcases h with rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        · rintro ⟨i, rfl⟩
          fin_cases i
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      exact heq ▸ F.isTransversalLegSet_transversalSet _
    let hC₃_inter : ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ 3 - 2 := by
      rintro Z₁ rfl Z₂ rfl hne; exact absurd rfl hne
    let M := spikeMatroid F (by omega) C₃ hC₃_sub hC₃_inter
    let Z : Set (Fin 7) := {F.legY 0, F.legX 1, F.legY 1}
    Z ⊆ F.ground \ {F.legX 0} ∧ Z.ncard = 3 ∧ M.IsBase Z ∧
      ¬ ((F.tip ∈ Z ∧ F.legY 0 ∈ Z ∧ ∃ ℓ : Fin 3, ℓ ≠ 0 ∧ Disjoint (F.leg ℓ) Z ∧
            ∀ i : Fin 3, i ≠ 0 → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) ∨
          (F.tip ∈ Z ∧ F.legY 0 ∉ Z ∧ ∀ i : Fin 3, i ≠ 0 → (Z ∩ F.leg i).ncard = 1) ∨
          (F.tip ∉ Z ∧ F.legY 0 ∈ Z ∧ (∀ i : Fin 3, i ≠ 0 → (Z ∩ F.leg i).ncard = 1) ∧
            Z ∉ C₃) ∨
          (F.tip ∉ Z ∧ F.legY 0 ∉ Z ∧ ∃ ℓ : Fin 3, ℓ ≠ 0 ∧ F.leg ℓ ⊆ Z ∧
            ∀ i : Fin 3, i ≠ 0 → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1)) := by
  intro F C₃ hC₃_sub hC₃_inter M Z
  have hM := isSpikeWith_spikeMatroid F (by omega) C₃ hC₃_sub hC₃_inter
  have hZsub : Z ⊆ F.ground \ {F.legX 0} := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨F.legY_mem_ground 0, (F.legX_ne_legY 0 0).symm⟩
    · exact ⟨F.legX_mem_ground 1, fun h ↦ by have := F.legX_inj.mp h; contradiction⟩
    · exact ⟨F.legY_mem_ground 1, (F.legX_ne_legY 0 1).symm⟩
  have hdj : Disjoint (F.leg 2) Z := by
    rw [disjoint_left]; rintro x (rfl | rfl) (hx | hx | hx)
    exacts [F.legX_ne_legY 2 0 hx, absurd (F.legX_inj.mp hx) (by decide),
      F.legX_ne_legY 2 1 hx, absurd (F.legY_inj.mp hx) (by decide),
      F.legX_ne_legY 1 2 hx.symm, absurd (F.legY_inj.mp hx) (by decide)]
  have hZ_type5 : F.tip ∉ Z ∧ F.legY 0 ∈ Z ∧ ∃ k ℓ : Fin 3, k ≠ 0 ∧ ℓ ≠ 0 ∧ k ≠ ℓ ∧
      F.leg k ⊆ Z ∧ Disjoint (F.leg ℓ) Z ∧
      ∀ i : Fin 3, i ≠ 0 → i ≠ k → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1 := by
    refine ⟨?_, Or.inl rfl, 1, 2, by decide, by decide, by decide, ?_, hdj, ?_⟩
    · rintro (h | h | h); exacts [F.tip_ne_legY 0 h, F.tip_ne_legX 1 h, F.tip_ne_legY 1 h]
    · rintro x (rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · intro i hi0 hi1 hi2; fin_cases i <;> contradiction
  have hZ_base : M.IsBase Z :=
    (hM.isBase_sdiff_legX_iff 0 hZsub).mpr (Or.inr (Or.inr (Or.inr (Or.inr hZ_type5))))
  refine ⟨hZsub, hZ_base.ncard_eq_rank.trans hM.rank_eq, hZ_base, ?_⟩
  rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, _, hall, _⟩ | ⟨_, hy₀, _⟩)
  · exact hZ_type5.1 ht
  · exact hZ_type5.1 ht
  · have h2 := hall 2 (by decide)
    rw [hdj.symm.inter_eq, ncard_empty] at h2; omega
  · exact hy₀ hZ_type5.2.1

/-- When both `Z` and `(F.ground \ {F.legX i₀}) \ Z` are bases of `M`, `Z` belongs to one of the
four mutually exclusive types (Types 1–4; Type 5 cannot occur). -/
theorem IsSpikeWith.isBase_sdiff_legX_fourTypes_of_compl {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {Z : Set α}
    (hZsub : Z ⊆ F.ground \ {F.legX i₀}) (hZc : M.IsBase ((F.ground \ {F.legX i₀}) \ Z)) :
    M.IsBase Z ↔
      (F.tip ∈ Z ∧ F.legY i₀ ∈ Z ∧ ∃ ℓ : Fin r, ℓ ≠ i₀ ∧ Disjoint (F.leg ℓ) Z ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.tip ∈ Z ∧ F.legY i₀ ∉ Z ∧ ∀ i : Fin r, i ≠ i₀ → (Z ∩ F.leg i).ncard = 1) ∨
      (F.tip ∉ Z ∧ F.legY i₀ ∈ Z ∧ (∀ i : Fin r, i ≠ i₀ → (Z ∩ F.leg i).ncard = 1) ∧
        Z ∉ C₃) ∨
      (F.tip ∉ Z ∧ F.legY i₀ ∉ Z ∧ ∃ ℓ : Fin r, ℓ ≠ i₀ ∧ F.leg ℓ ⊆ Z ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) := by
  rw [hM.isBase_sdiff_legX_iff i₀ hZsub]
  refine ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h ↦
      h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inr) fun h5 ↦ ?_,
    fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h ↦
      h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩
  exfalso
  obtain ⟨ht, _, k, ℓ, _, hℓi₀, _, _, hdj, _⟩ := h5
  have hsub_c1 : insert F.tip (F.leg ℓ) ⊆ (F.ground \ {F.legX i₀}) \ Z := by
    refine insert_subset ⟨⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩, ht⟩ fun x hx ↦
      ⟨⟨F.leg_subset_ground ℓ hx, fun h ↦ hℓi₀ (F.mem_leg_inj hx (h ▸ F.legX_mem_leg i₀))⟩,
        hdj.notMem_of_mem_left hx⟩
  exact (hM.indep_iff.mp hZc.indep).2.2 _ (Or.inl (Or.inl ⟨ℓ, rfl⟩)) hsub_c1

/-- Four-type characterization of disjoint basis pairs `P` partitioning
`F.ground \ {F.legX i₀}`. -/
theorem IsSpikeWith.isBasisPair_sdiff_legX_iff {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {P : Set α × Set α}
    (hU : P.1 ∪ P.2 = F.ground \ {F.legX i₀}) (hdj : Disjoint P.1 P.2) :
    IsBasisPair M P ↔
      (F.tip ∈ P.1 ∧ F.legY i₀ ∈ P.1 ∧ ∃ k : Fin r, k ≠ i₀ ∧ F.leg k ⊆ P.2 ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ k → (P.1 ∩ F.leg i).ncard = 1) ∨
      (F.tip ∈ P.1 ∧ F.legY i₀ ∉ P.1 ∧ (∀ i : Fin r, i ≠ i₀ → (P.1 ∩ F.leg i).ncard = 1) ∧
        P.2 ∉ C₃) ∨
      (F.tip ∉ P.1 ∧ F.legY i₀ ∈ P.1 ∧ (∀ i : Fin r, i ≠ i₀ → (P.1 ∩ F.leg i).ncard = 1) ∧
        P.1 ∉ C₃) ∨
      (F.tip ∉ P.1 ∧ F.legY i₀ ∉ P.1 ∧ ∃ k : Fin r, k ≠ i₀ ∧ F.leg k ⊆ P.1 ∧
        ∀ i : Fin r, i ≠ i₀ → i ≠ k → (P.1 ∩ F.leg i).ncard = 1) := by
  have hsub1 : P.1 ⊆ F.ground \ {F.legX i₀} := subset_union_left.trans hU.le
  have hsub2 : P.2 ⊆ F.ground \ {F.legX i₀} := subset_union_right.trans hU.le
  have hP2eq : P.2 = (F.ground \ {F.legX i₀}) \ P.1 := by
    rw [← hU, union_sdiff_left, hdj.sdiff_eq_right]
  constructor
  · intro hBP
    rcases (hM.isBase_sdiff_legX_fourTypes_of_compl i₀ hsub1
        (hP2eq ▸ hBP.isBase_snd)).mp hBP.isBase_fst with
      ⟨ht, hy₀, k, hki₀, hmiss, hsplit⟩ | ⟨ht, hy₀, hsplit⟩ |
        ⟨ht, hy₀, hsplit, hnot⟩ | ⟨ht, hy₀, k, hki₀, hk, hsplit⟩
    · exact Or.inl ⟨ht, hy₀, k, hki₀,
        (leg_subset_snd_iff_disjoint_fst_sdiff_legX F hU hdj hki₀).mpr hmiss, hsplit⟩
    · have hP2_t : F.tip ∉ P.2 := hdj.notMem_of_mem_left ht
      have hP2_y₀ : F.legY i₀ ∈ P.2 :=
        ((hU.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩ :
          F.legY i₀ ∈ P.1 ∪ P.2)).resolve_left hy₀
      have hP2_card : P.2.ncard = r := by
        have hr := hM.three_le
        have hsum := sum_ncard_erase_eq F (i₀ := i₀) (hsub2.trans sdiff_subset)
        have hi₀ := ((inter_legX_eq_of_subset_sdiff F hsub2).1 hP2_y₀).2
        have hr1 : ∑ i ∈ Finset.univ.erase i₀, (P.2 ∩ F.leg i).ncard = r - 1 := by
          have hcongr : ∑ i ∈ Finset.univ.erase i₀, (P.2 ∩ F.leg i).ncard =
              ∑ _ ∈ Finset.univ.erase i₀, 1 := Finset.sum_congr rfl fun i hi ↦ by
            have h2 := ncard_inter_leg_add_of_sdiff_legX F hU hdj (Finset.mem_erase.mp hi).1
            have h1 := hsplit i (Finset.mem_erase.mp hi).1; omega
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        rw [sdiff_singleton_eq_self hP2_t] at hsum; omega
      have htr2 : F.IsTransversalLegSet P.2 := ⟨hsub2.trans sdiff_subset, hP2_card, fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; exact ((inter_legX_eq_of_subset_sdiff F hsub2).1 hP2_y₀).2
        · have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; have := hsplit i hi; omega⟩
      exact Or.inr (Or.inl ⟨ht, hy₀, hsplit,
        (hM.isBase_iff_of_isTransversalLegSet htr2).mp hBP.isBase_snd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ht, hy₀, hsplit, hnot⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht, hy₀, k, hki₀, hk, hsplit⟩))
  · intro h
    have ht_mem : F.tip ∈ P.1 ∪ P.2 := hU.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩
    have hy₀_mem : F.legY i₀ ∈ P.1 ∪ P.2 :=
      hU.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩
    rcases h with ⟨ht, hy₀, k, hki₀, hk, hsplit⟩ | ⟨ht, hy₀, hsplit, hnot2⟩ |
        ⟨ht, hy₀, hsplit, hnot1⟩ | ⟨ht, hy₀, k, hki₀, hk, hsplit⟩
    · refine ⟨(hM.isBase_sdiff_legX_iff i₀ hsub1).mpr (Or.inl ⟨ht, hy₀, k, hki₀,
          (leg_subset_snd_iff_disjoint_fst_sdiff_legX F hU hdj hki₀).mp hk, hsplit⟩),
        (hM.isBase_sdiff_legX_iff i₀ hsub2).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hdj.notMem_of_mem_left ht, hdj.notMem_of_mem_left hy₀, k, hki₀, hk,
            fun i hi hik ↦ ?_⟩)))),
        hdj⟩
      have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; have := hsplit i hi hik; omega
    · refine ⟨(hM.isBase_sdiff_legX_iff i₀ hsub1).mpr (Or.inr (Or.inl ⟨ht, hy₀, hsplit⟩)),
        (hM.isBase_sdiff_legX_iff i₀ hsub2).mpr (Or.inr (Or.inr (Or.inl
          ⟨hdj.notMem_of_mem_left ht, hy₀_mem.resolve_left hy₀, fun i hi ↦ ?_, hnot2⟩))), hdj⟩
      have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; have := hsplit i hi; omega
    · refine ⟨(hM.isBase_sdiff_legX_iff i₀ hsub1).mpr (Or.inr (Or.inr (Or.inl
          ⟨ht, hy₀, hsplit, hnot1⟩))),
        (hM.isBase_sdiff_legX_iff i₀ hsub2).mpr (Or.inr (Or.inl
          ⟨ht_mem.resolve_left ht, hdj.notMem_of_mem_left hy₀, fun i hi ↦ ?_⟩)), hdj⟩
      have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; have := hsplit i hi; omega
    · refine ⟨(hM.isBase_sdiff_legX_iff i₀ hsub1).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ht, hy₀, k, hki₀, hk, hsplit⟩)))),
        (hM.isBase_sdiff_legX_iff i₀ hsub2).mpr (Or.inl
          ⟨ht_mem.resolve_left ht, hy₀_mem.resolve_left hy₀, k, hki₀,
            (leg_subset_snd_iff_disjoint_fst_sdiff_legX F (Q := (P.2, P.1))
              (union_comm P.1 P.2 ▸ hU) hdj.symm hki₀).mp hk,
            fun i hi hik ↦ ?_⟩), hdj⟩
      have := ncard_inter_leg_add_of_sdiff_legX F hU hdj hi; have := hsplit i hi hik; omega

end MissingLegXBases

/-! ### 3. Split-leg swaps and Case 2 of Lemma 9 missing `F.legX i₀` -/

section MissingLegXDiffColor

variable {α : Type*} {r : ℕ}

/-- Split-leg strictly monotone swap helper for basis pairs `P` missing `F.legX i₀` in which
`F.tip` and `F.legY i₀` have the same color (Types 1 and 4, hence both sides non-transversal). -/
theorem IsSpikeWith.exists_legSwap_missing_legX_sameColor {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {P T : Set α × Set α}
    (hP : IsBasisPair M P) (hc : AreCompatible P T) (hx₀ : F.legX i₀ ∉ P.1 ∪ P.2)
    (hsame : F.tip ∈ P.1 ↔ F.legY i₀ ∈ P.1) (S : Finset (Fin r))
    (hsplitP : ∀ i ∈ S, (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1)
    (hsplitT : ∀ i ∈ S, (T.1 ∩ F.leg i).ncard = 1 ∧ (T.2 ∩ F.leg i).ncard = 1) :
    ∃ P' seq, IsBasisPair M P' ∧ IsStrictlyMonotoneSeq M T P seq P' ∧
      F.legX i₀ ∉ P'.1 ∪ P'.2 ∧
      (F.tip ∈ P'.1 ↔ F.tip ∈ P.1) ∧ (F.legY i₀ ∈ P'.1 ↔ F.legY i₀ ∈ P.1) ∧
      (∀ i ∈ S, P'.1 ∩ F.leg i = T.1 ∩ F.leg i ∧ P'.2 ∩ F.leg i = T.2 ∩ F.leg i) ∧
      (∀ i, i ∉ S → P'.1 ∩ F.leg i = P.1 ∩ F.leg i ∧ P'.2 ∩ F.leg i = P.2 ∩ F.leg i) ∧
      (∀ x ∉ ⋃ i ∈ S, F.leg i, elemUseCount seq x = 0) ∧
      (∀ x, elemUseCount seq x ≤ 1) := by
  have hU := union_eq_sdiff_legX_of_notMem hM hP hx₀
  have hsub1 : P.1 ⊆ F.ground \ {F.legX i₀} := subset_union_left.trans hU.le
  have hsub2 : P.2 ⊆ F.ground \ {F.legX i₀} := subset_union_right.trans hU.le
  have hn1 : ¬ F.IsTransversalLegSet P.1 := by
    by_cases hy₀ : F.legY i₀ ∈ P.1
    · exact fun htr ↦ htr.tip_notMem (hsame.mpr hy₀)
    · exact not_isTransversalLegSet_of_disjoint_leg F
        ((inter_legX_eq_of_subset_sdiff F hsub1).2 hy₀).1
  have hn2 : ¬ F.IsTransversalLegSet P.2 := by
    by_cases hy₀ : F.legY i₀ ∈ P.1
    · exact not_isTransversalLegSet_of_disjoint_leg F
        ((inter_legX_eq_of_subset_sdiff F hsub2).2 (hP.disjoint.notMem_of_mem_left hy₀)).1
    · exact fun htr ↦ htr.tip_notMem
        (((hU.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩ : F.tip ∈ P.1 ∪ P.2)).resolve_left
          (mt hsame.mp hy₀))
  obtain ⟨P', seq, hP', _, _, hmono, hagree, hout, hcnt⟩ :=
    hM.exists_legSwap_strictlyMonotoneSeq hP hc hn1 hn2 S hsplitP hsplitT
  have hi₀_notS : i₀ ∉ S := fun hiS ↦ by
    have h1 := (hsplitP i₀ hiS).1; have h2 := (hsplitP i₀ hiS).2
    by_cases hy₀ : F.legY i₀ ∈ P.1
    · have h20 := ((inter_legX_eq_of_subset_sdiff F hsub2).2
        (hP.disjoint.notMem_of_mem_left hy₀)).2; omega
    · have h10 := ((inter_legX_eq_of_subset_sdiff F hsub1).2 hy₀).2; omega
  have hx₀_notU := notMem_biUnion_leg_of_ne F (F.legX_mem_leg i₀) hi₀_notS
  have hy₀_notU := notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀_notS
  refine ⟨P', seq, hP', hmono, ?_, (hout F.tip (notMem_biUnion_leg_tip F S)).1,
    (hout (F.legY i₀) hy₀_notU).1, hagree, fun i hiS ↦ ?_, hcnt,
    (isStrictlyMonotoneSeq_elemUseCount_bounds hmono).2⟩
  · intro hmem; rcases hmem with h1 | h2
    · exact hx₀ (Or.inl ((hout _ hx₀_notU).1.mp h1))
    · exact hx₀ (Or.inr ((hout _ hx₀_notU).2.mp h2))
  · exact ⟨by ext x; exact and_congr_left fun hx ↦ (hout x (notMem_biUnion_leg_of_ne F hx hiS)).1,
      by ext x; exact and_congr_left fun hx ↦ (hout x (notMem_biUnion_leg_of_ne F hx hiS)).2⟩

private lemma elemUseCount_sandwich_twice {α : Type*} {seq_mid : List (α × α)}
    {a b c d u v : α} (hu_pair1 : u = a ∨ u = b) (hu_pair2 : u = c ∨ u = d)
    (hv1 : v ≠ a) (hv2 : v ≠ b) (hv3 : v ≠ c) (hv4 : v ≠ d)
    (hdiff_ac : a = c → a = u) (hdiff_ad : a = d → a = u)
    (hdiff_bc : b = c → b = u) (hdiff_bd : b = d → b = u)
    (hcnt0 : ∀ z ∈ ({a, b, c, d, u, v} : Set α), elemUseCount seq_mid z = 0)
    (hcnt1 : ∀ x, elemUseCount seq_mid x ≤ 1) :
    let seq := [(a, b)] ++ seq_mid ++ [(c, d)]
    elemUseCount seq u ≤ 2 ∧ elemUseCount seq v = 0 ∧ ∀ x, x ≠ u → elemUseCount seq x ≤ 1 := by
  intro seq
  have hmid0 : ∀ z ∈ ({a, b, c, d, u, v} : Set α), elemUseCount seq_mid z = 0 := hcnt0
  refine ⟨?_, ?_, fun x hxu ↦ ?_⟩
  · simp only [seq, elemUseCount_append]
    rw [elemUseCount_cons_of_eq_or_eq (p := (a, b)) (hu_pair1.imp Eq.symm Eq.symm),
      elemUseCount_cons_of_eq_or_eq (p := (c, d)) (hu_pair2.imp Eq.symm Eq.symm),
      hmid0 u (by simp), elemUseCount_nil]
  · simp only [seq, elemUseCount_append]
    rw [elemUseCount_cons_of_ne (p := (a, b)) hv1.symm hv2.symm,
      elemUseCount_cons_of_ne (p := (c, d)) hv3.symm hv4.symm,
      hmid0 v (by simp), elemUseCount_nil]
  · simp only [seq, elemUseCount_append]
    by_cases h1 : a = x ∨ b = x
    · have h0 := hmid0 x (by rcases h1 with rfl | rfl <;> simp)
      have hcd : c ≠ x ∧ d ≠ x := by
        rcases h1 with rfl | rfl
        · exact ⟨fun h ↦ hxu (hdiff_ac h.symm), fun h ↦ hxu (hdiff_ad h.symm)⟩
        · exact ⟨fun h ↦ hxu (hdiff_bc h.symm), fun h ↦ hxu (hdiff_bd h.symm)⟩
      rw [h0, elemUseCount_cons_of_eq_or_eq h1, elemUseCount_cons_of_ne (p := (c, d)) hcd.1 hcd.2,
        elemUseCount_nil]
    · push Not at h1
      rw [elemUseCount_cons_of_ne (p := (a, b)) h1.1 h1.2, elemUseCount_nil, zero_add]
      by_cases h2 : c = x ∨ d = x
      · have h0 := hmid0 x (by rcases h2 with rfl | rfl <;> simp)
        rw [h0, elemUseCount_cons_of_eq_or_eq h2, elemUseCount_nil]
      · push Not at h2
        rw [elemUseCount_cons_of_ne (p := (c, d)) h2.1 h2.2, elemUseCount_nil, add_zero]
        exact hcnt1 x

private lemma exists_seq_diffColor_aux {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r) {P₁ P₂ : Set α × Set α}
    (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (htP₁ : F.tip ∉ P₁.1) (hyP₁ : F.legY i₀ ∈ P₁.1)
    (hdiff₂ : ¬ (F.tip ∈ P₂.1 ↔ F.legY i₀ ∈ P₂.1)) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  classical
  have _ := hM.rankFinite
  have hU₁ := union_eq_sdiff_legX_of_notMem hM hP₁ hx₀
  have hU₂ := union_eq_sdiff_legX_of_notMem hM hP₂ (hc ▸ hx₀)
  have htP₁_2 : F.tip ∈ P₁.2 :=
    ((hU₁.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩ : F.tip ∈ P₁.1 ∪ P₁.2)).resolve_left htP₁
  have hsp₁ : ∀ i : Fin r, i ≠ i₀ → (P₁.1 ∩ F.leg i).ncard = 1 ∧ (P₁.2 ∩ F.leg i).ncard = 1 := by
    rcases (hM.isBasisPair_sdiff_legX_iff i₀ hU₁ hP₁.disjoint).mp hP₁ with
      ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, _, hsplit, _⟩ | ⟨_, hy, _⟩
    · exact False.elim (htP₁ ht)
    · exact False.elim (htP₁ ht)
    · intro i hi; have h2 := ncard_inter_leg_add_of_sdiff_legX F hU₁ hP₁.disjoint hi
      exact ⟨hsplit i hi, by have := hsplit i hi; omega⟩
    · exact False.elim (hy hyP₁)
  have hsp₂ : ∀ i : Fin r, i ≠ i₀ → (P₂.1 ∩ F.leg i).ncard = 1 ∧ (P₂.2 ∩ F.leg i).ncard = 1 := by
    rcases (hM.isBasisPair_sdiff_legX_iff i₀ hU₂ hP₂.disjoint).mp hP₂ with
      ⟨ht, hy, _⟩ | ⟨_, _, hsplit, _⟩ | ⟨_, _, hsplit, _⟩ | ⟨ht, hy, _⟩
    · exact False.elim (hdiff₂ (iff_of_true ht hy))
    · intro i hi; have h2 := ncard_inter_leg_add_of_sdiff_legX F hU₂ hP₂.disjoint hi
      exact ⟨hsplit i hi, by have := hsplit i hi; omega⟩
    · intro i hi; have h2 := ncard_inter_leg_add_of_sdiff_legX F hU₂ hP₂.disjoint hi
      exact ⟨hsplit i hi, by have := hsplit i hi; omega⟩
    · exact False.elim (hdiff₂ (iff_of_false ht hy))
  by_cases hall_eq : ∀ i : Fin r, i ≠ i₀ → P₁.1 ∩ F.leg i = P₂.1 ∩ F.leg i
  · by_cases hyP₂ : F.legY i₀ ∈ P₂.1
    · have htP₂ : F.tip ∉ P₂.1 := fun ht ↦ hdiff₂ (iff_of_true ht hyP₂)
      have hPeq : P₁ = P₂ := pair_eq_of_fst_eq_local hP₁.disjoint hP₂.disjoint hc <|
        eq_of_sdiff_legX_and_inter_leg F i₀ (subset_union_left.trans hU₁.le)
          (subset_union_left.trans hU₂.le) (iff_of_false htP₁ htP₂)
          (iff_of_true hyP₁ hyP₂) hall_eq
      subst hPeq
      have hm : IsStrictlyMonotoneSeq M P₁ P₁ [] P₁ := .nil hP₁
      exact ⟨[], hm.isExchangeSeq, hM.rank_eq ▸ hm.length_le_rank,
        hm.seqWeight_le_setWeight_union hw, hm.elemUseCount_le_two⟩
    · have htP₂ : F.tip ∈ P₂.1 := by_contra fun ht ↦ hdiff₂ (iff_of_false ht hyP₂)
      have hfst : insert F.tip (P₁.1 \ {F.legY i₀}) = P₂.1 :=
        eq_of_sdiff_legX_and_inter_leg F i₀
          (insert_subset (subset_union_right.trans hU₁.le htP₁_2)
            (sdiff_subset.trans (subset_union_left.trans hU₁.le)))
          (subset_union_left.trans hU₂.le) (iff_of_true (mem_insert _ _) htP₂)
          (iff_of_false
            (by rintro (h | ⟨_, hne⟩); exacts [F.tip_ne_legY i₀ h.symm, hne rfl]) hyP₂)
          fun i hii₀ ↦ by
            rw [← hall_eq i hii₀]
            exact insert_sdiff_inter_leg_tip_right F P₁.1 (F.legY_mem_leg i₀) hii₀
      have hm := strictlyMonotone_single_to_target hP₁ hP₂ hc hyP₁ htP₁_2 hfst
      exact ⟨[(F.legY i₀, F.tip)], hm.isExchangeSeq, hM.rank_eq ▸ hm.length_le_rank,
        hm.seqWeight_le_setWeight_union hw, hm.elemUseCount_le_two⟩
  · push Not at hall_eq
    obtain ⟨j, hji₀, hdiffj⟩ := hall_eq
    obtain ⟨rj, bj, hrj1, hbj2, hrjleg, hbjleg, hrjbj, hP₁r, _, hlegj⟩ :=
      exists_pair_of_ncard_inter_leg_eq_one_sdiff_legX F hU₁ hP₁.disjoint hji₀ (hsp₁ j hji₀).1
    obtain ⟨bj', _, _, _, hbj'leg, _, _, hP₂b, _, _⟩ :=
      exists_pair_of_ncard_inter_leg_eq_one_sdiff_legX F hU₂ hP₂.disjoint hji₀ (hsp₂ j hji₀).1
    have hbj'_eq : bj' = bj := by
      rcases hlegj ▸ hbj'leg with rfl | rfl
      · exact False.elim (hdiffj (hP₁r.trans hP₂b.symm))
      · rfl
    subst bj'
    let S : Finset (Fin r) := (Finset.univ.erase i₀).erase j
    have hy₀_ne_rj : F.legY i₀ ≠ rj := fun h ↦ hji₀ (F.mem_leg_inj hrjleg (h ▸ F.legY_mem_leg i₀))
    have hy₀_ne_bj : F.legY i₀ ≠ bj := fun h ↦ hji₀ (F.mem_leg_inj hbjleg (h ▸ F.legY_mem_leg i₀))
    have ht_ne_rj : F.tip ≠ rj := fun h ↦ F.tip_notMem_leg j (h ▸ hrjleg)
    have ht_ne_bj : F.tip ≠ bj := fun h ↦ F.tip_notMem_leg j (h ▸ hbjleg)
    have ht_ne_y₀ : F.tip ≠ F.legY i₀ := F.tip_ne_legY i₀
    have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hi₀S : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    let Q₁a := symmExchange P₁ (F.legY i₀) bj
    obtain ⟨hUQ₁a, hdjQ₁a⟩ := symmExchange_partition_sdiff_legX F i₀ hU₁ hP₁.disjoint hyP₁ hbj2
    have htQ₁a : F.tip ∉ Q₁a.1 := by rintro (h | ⟨hx, _⟩); exacts [ht_ne_bj h, htP₁ hx]
    have hyQ₁a : F.legY i₀ ∉ Q₁a.1 := by rintro (h | ⟨_, hne⟩); exacts [hy₀_ne_bj h, hne rfl]
    have hjQ₁a : F.leg j ⊆ Q₁a.1 := by
      rw [hlegj]; rintro x (rfl | rfl); exacts [Or.inr ⟨hrj1, hy₀_ne_rj.symm⟩, Or.inl rfl]
    have hspQ₁a : ∀ i, i ≠ i₀ → i ≠ j → (Q₁a.1 ∩ F.leg i).ncard = 1 := fun i hii₀ hij ↦ by
      change (insert bj (P₁.1 \ {F.legY i₀}) ∩ F.leg i).ncard = 1
      rw [insert_sdiff_inter_leg_of_ne_local F P₁.1 (F.legY_mem_leg i₀) hbjleg hii₀ hij]
      exact (hsp₁ i hii₀).1
    have hQ₁aBP : IsBasisPair M Q₁a := (hM.isBasisPair_sdiff_legX_iff i₀ hUQ₁a hdjQ₁a).mpr
      (Or.inr (Or.inr (Or.inr ⟨htQ₁a, hyQ₁a, j, hji₀, hjQ₁a, hspQ₁a⟩)))
    have hfeas1a : IsFeasibleExchange M P₁ (F.legY i₀) bj :=
      ⟨⟨hyP₁, hP₁.disjoint.notMem_of_mem_left hyP₁⟩,
        ⟨hbj2, hP₁.disjoint.notMem_of_mem_right hbj2⟩, hQ₁aBP.isBase_fst, hQ₁aBP.isBase_snd⟩
    have hcQ₁a : AreCompatible Q₁a P₂ := hfeas1a.areCompatible_symmExchange.symm.trans hc
    have hx₀Q₁a : F.legX i₀ ∉ Q₁a.1 ∪ Q₁a.2 := by rw [hUQ₁a]; simp
    have hspQ₁aS : ∀ i ∈ S, (Q₁a.1 ∩ F.leg i).ncard = 1 ∧ (Q₁a.2 ∩ F.leg i).ncard = 1 :=
      fun i hi ↦ by
        obtain ⟨hij, hii₀⟩ := Finset.mem_erase.mp hi
        have h1 := hspQ₁a i (Finset.mem_erase.mp hii₀).1 hij
        have h2 : (Q₁a.1 ∩ F.leg i).ncard + (Q₁a.2 ∩ F.leg i).ncard = 2 :=
          ncard_inter_leg_add_of_sdiff_legX F hUQ₁a hdjQ₁a (Finset.mem_erase.mp hii₀).1
        exact ⟨h1, by omega⟩
    by_cases hyP₂ : F.legY i₀ ∈ P₂.1
    · have htP₂ : F.tip ∉ P₂.1 := fun ht ↦ hdiff₂ (iff_of_true ht hyP₂)
      rcases le_total (w (F.legY i₀)) (w F.tip) with hwle | hwlt
      · obtain ⟨Q₂, seq_mid, hQ₂, hmono_mid, _, htQ₂, hyQ₂, hagree, hkeep, hcnt0, hcnt1⟩ :=
          hM.exists_legSwap_missing_legX_sameColor i₀ hQ₁aBP hcQ₁a hx₀Q₁a
            (iff_of_false htQ₁a hyQ₁a) S hspQ₁aS
            fun i hi ↦ hsp₂ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        have hcQ₂ : AreCompatible Q₂ P₂ := hmono_mid.isExchangeSeq.areCompatible.symm.trans hcQ₁a
        have hUQ₂ : Q₂.1 ∪ Q₂.2 = F.ground \ {F.legX i₀} := Eq.trans hcQ₂ hU₂
        have hyQ₂_2 : F.legY i₀ ∈ Q₂.2 :=
          ((hUQ₂.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩ :
            F.legY i₀ ∈ Q₂.1 ∪ Q₂.2)).resolve_left (mt hyQ₂.mp hyQ₁a)
        have hrjQ₂_1 : rj ∈ Q₂.1 := by
          have h : rj ∈ Q₂.1 ∩ F.leg j := by rw [(hkeep j hjS).1]; exact ⟨hjQ₁a hrjleg, hrjleg⟩
          exact h.1
        have hfst : insert (F.legY i₀) (Q₂.1 \ {rj}) = P₂.1 := by
          refine eq_of_sdiff_legX_and_inter_leg F i₀
            (insert_subset (subset_union_right.trans hUQ₂.le hyQ₂_2)
              (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
            (subset_union_left.trans hU₂.le) (by simp [htQ₂.not.mpr htQ₁a, htP₂, ht_ne_y₀])
            (by simp [hyP₂]) fun i hii₀ ↦ ?_
          by_cases hij : i = j
          · subst hij
            rw [insert_sdiff_inter_leg_left_local F Q₂.1 (F.legY_mem_leg i₀) hji₀,
              (hkeep i hjS).1, inter_eq_self_of_subset_right hjQ₁a, hP₂b, hlegj]
            ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hrjbj.symm⟩⟩
          · rw [insert_sdiff_inter_leg_of_ne_local F Q₂.1 hrjleg (F.legY_mem_leg i₀) hij hii₀]
            exact (hagree i (Finset.mem_erase.mpr
              ⟨hij, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩)).1
        have hstep3 := strictlyMonotone_single_to_target hQ₂ hP₂ hcQ₂ hrjQ₂_1 hyQ₂_2 hfst
        have hseq : IsExchangeSeq M P₁ ([(F.legY i₀, bj)] ++ seq_mid ++ [(rj, F.legY i₀)]) P₂ :=
          (IsExchangeSeq.single hP₁ hfeas1a).append
            (hmono_mid.isExchangeSeq.append hstep3.isExchangeSeq)
        have hcnt := elemUseCount_sandwich_twice (seq_mid := seq_mid) (u := F.legY i₀)
          (v := F.tip) (Or.inl rfl) (Or.inr rfl) ht_ne_y₀ ht_ne_bj ht_ne_rj ht_ne_y₀
          (fun h ↦ absurd h hy₀_ne_rj) (fun _ ↦ rfl) (fun h ↦ absurd h hrjbj.symm)
          (fun h ↦ absurd h hy₀_ne_bj.symm)
          (fun z hz ↦ by
            refine hcnt0 z ?_
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            exacts [notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀S,
              notMem_biUnion_leg_of_ne F hbjleg hjS, notMem_biUnion_leg_of_ne F hrjleg hjS,
              notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀S,
              notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀S, notMem_biUnion_leg_tip F S])
          hcnt1
        exact hM.exists_isExchangeSeq_of_one_twice_one_unused hseq (Or.inl hyP₁) (Or.inr htP₁_2)
          ht_ne_y₀.symm hcnt.1 hcnt.2.1 hcnt.2.2 hw hwle
      · let Q₁ := symmExchange P₁ rj F.tip
        obtain ⟨hUQ₁, hdjQ₁⟩ :=
          symmExchange_partition_sdiff_legX F i₀ hU₁ hP₁.disjoint hrj1 htP₁_2
        have htQ₁ : F.tip ∈ Q₁.1 := Or.inl rfl
        have hyQ₁ : F.legY i₀ ∈ Q₁.1 := Or.inr ⟨hyP₁, hy₀_ne_rj⟩
        have hjQ₁ : F.leg j ⊆ Q₁.2 := by
          rw [hlegj]; rintro x (rfl | rfl); exacts [Or.inl rfl, Or.inr ⟨hbj2, ht_ne_bj.symm⟩]
        have hspQ₁ : ∀ i, i ≠ i₀ → i ≠ j → (Q₁.1 ∩ F.leg i).ncard = 1 := fun i hii₀ hij ↦ by
          change (insert F.tip (P₁.1 \ {rj}) ∩ F.leg i).ncard = 1
          rw [insert_sdiff_inter_leg_tip_right F P₁.1 hrjleg hij]; exact (hsp₁ i hii₀).1
        have hQ₁BP : IsBasisPair M Q₁ := (hM.isBasisPair_sdiff_legX_iff i₀ hUQ₁ hdjQ₁).mpr
          (Or.inl ⟨htQ₁, hyQ₁, j, hji₀, hjQ₁, hspQ₁⟩)
        have hfeas1 : IsFeasibleExchange M P₁ rj F.tip :=
          ⟨⟨hrj1, hP₁.disjoint.notMem_of_mem_left hrj1⟩,
            ⟨htP₁_2, hP₁.disjoint.notMem_of_mem_right htP₁_2⟩, hQ₁BP.isBase_fst, hQ₁BP.isBase_snd⟩
        have hcQ₁ : AreCompatible Q₁ P₂ := hfeas1.areCompatible_symmExchange.symm.trans hc
        have hx₀Q₁ : F.legX i₀ ∉ Q₁.1 ∪ Q₁.2 := by rw [hUQ₁]; simp
        obtain ⟨Q₂, seq_mid, hQ₂, hmono_mid, _, htQ₂, hyQ₂, hagree, hkeep, hcnt0, hcnt1⟩ :=
          hM.exists_legSwap_missing_legX_sameColor i₀ hQ₁BP hcQ₁ hx₀Q₁
            (iff_of_true htQ₁ hyQ₁) S
            (fun i hi ↦ by
              obtain ⟨hij, hii₀⟩ := Finset.mem_erase.mp hi
              have h1 := hspQ₁ i (Finset.mem_erase.mp hii₀).1 hij
              have h2 : (Q₁.1 ∩ F.leg i).ncard + (Q₁.2 ∩ F.leg i).ncard = 2 :=
                ncard_inter_leg_add_of_sdiff_legX F hUQ₁ hdjQ₁ (Finset.mem_erase.mp hii₀).1
              exact ⟨h1, by omega⟩)
            fun i hi ↦ hsp₂ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        have hcQ₂ : AreCompatible Q₂ P₂ := hmono_mid.isExchangeSeq.areCompatible.symm.trans hcQ₁
        have hUQ₂ : Q₂.1 ∪ Q₂.2 = F.ground \ {F.legX i₀} := Eq.trans hcQ₂ hU₂
        have htQ₂_1 : F.tip ∈ Q₂.1 := htQ₂.mpr htQ₁
        have hbjQ₂_2 : bj ∈ Q₂.2 := by
          have h : bj ∈ Q₂.2 ∩ F.leg j := by rw [(hkeep j hjS).2]; exact ⟨hjQ₁ hbjleg, hbjleg⟩
          exact h.1
        have hfst : insert bj (Q₂.1 \ {F.tip}) = P₂.1 := by
          refine eq_of_sdiff_legX_and_inter_leg F i₀
            (insert_subset (subset_union_right.trans hUQ₂.le hbjQ₂_2)
              (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
            (subset_union_left.trans hU₂.le) (by simp [htP₂, ht_ne_bj])
            (by simp [hyQ₂.mpr hyQ₁, hyP₂, ht_ne_y₀.symm]) fun i hii₀ ↦ ?_
          by_cases hij : i = j
          · subst hij
            have hQ₂j0 : Q₂.1 ∩ F.leg i = ∅ := by
              rw [(hkeep i hjS).1, ((leg_subset_snd_iff_disjoint_fst_sdiff_legX F hUQ₁ hdjQ₁
                hji₀).mp hjQ₁).symm.inter_eq]
            have heq : insert bj (Q₂.1 \ {F.tip}) ∩ F.leg i = insert bj (Q₂.1 ∩ F.leg i) := by
              ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
              refine ⟨fun ⟨h, hxi⟩ ↦ h.elim Or.inl fun ⟨hx, _⟩ ↦ Or.inr ⟨hx, hxi⟩, ?_⟩
              rintro (rfl | ⟨hx, hxi⟩); exacts [⟨Or.inl rfl, hbjleg⟩,
                ⟨Or.inr ⟨hx, fun hxt ↦ F.tip_notMem_leg i (hxt ▸ hxi)⟩, hxi⟩]
            rw [heq, hQ₂j0, insert_empty_eq, hP₂b]
          · rw [insert_sdiff_inter_leg_tip_left F Q₂.1 hbjleg hij]
            exact (hagree i (Finset.mem_erase.mpr
              ⟨hij, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩)).1
        have hstep3 := strictlyMonotone_single_to_target hQ₂ hP₂ hcQ₂ htQ₂_1 hbjQ₂_2 hfst
        have hseq : IsExchangeSeq M P₁ ([(rj, F.tip)] ++ seq_mid ++ [(F.tip, bj)]) P₂ :=
          (IsExchangeSeq.single hP₁ hfeas1).append
            (hmono_mid.isExchangeSeq.append hstep3.isExchangeSeq)
        have hcnt := elemUseCount_sandwich_twice (seq_mid := seq_mid) (u := F.tip)
          (v := F.legY i₀) (Or.inr rfl) (Or.inl rfl)
          hy₀_ne_rj ht_ne_y₀.symm ht_ne_y₀.symm hy₀_ne_bj
          (fun h ↦ absurd h ht_ne_rj.symm) (fun h ↦ absurd h hrjbj) (fun _ ↦ rfl)
          (fun h ↦ absurd h ht_ne_bj)
          (fun z hz ↦ by
            refine hcnt0 z ?_
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            exacts [notMem_biUnion_leg_of_ne F hrjleg hjS, notMem_biUnion_leg_tip F S,
              notMem_biUnion_leg_tip F S, notMem_biUnion_leg_of_ne F hbjleg hjS,
              notMem_biUnion_leg_tip F S, notMem_biUnion_leg_of_ne F (F.legY_mem_leg i₀) hi₀S])
          hcnt1
        exact hM.exists_isExchangeSeq_of_one_twice_one_unused hseq (Or.inr htP₁_2) (Or.inl hyP₁)
          ht_ne_y₀ hcnt.1 hcnt.2.1 hcnt.2.2 hw hwlt
    · have htP₂ : F.tip ∈ P₂.1 := by_contra fun ht ↦ hdiff₂ (iff_of_false ht hyP₂)
      have hstep1 : IsStrictlyMonotoneSeq M P₂ P₁ [(F.legY i₀, bj)] Q₁a :=
        IsStrictlyMonotoneSeq.single hP₁ hfeas1a ⟨hyP₁, hyP₂⟩ ⟨hbj2, (hP₂b ▸ mem_singleton bj).1⟩
      obtain ⟨Q₂, seq_mid, hQ₂, hmono_mid, _, htQ₂, hyQ₂, hagree, hkeep, _, _⟩ :=
        hM.exists_legSwap_missing_legX_sameColor i₀ hQ₁aBP hcQ₁a hx₀Q₁a
          (iff_of_false htQ₁a hyQ₁a) S hspQ₁aS
          fun i hi ↦ hsp₂ i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
      have hcQ₂ : AreCompatible Q₂ P₂ := hmono_mid.isExchangeSeq.areCompatible.symm.trans hcQ₁a
      have hUQ₂ : Q₂.1 ∪ Q₂.2 = F.ground \ {F.legX i₀} := Eq.trans hcQ₂ hU₂
      have hrjQ₂_1 : rj ∈ Q₂.1 := by
        have h : rj ∈ Q₂.1 ∩ F.leg j := by rw [(hkeep j hjS).1]; exact ⟨hjQ₁a hrjleg, hrjleg⟩
        exact h.1
      have htQ₂_2 : F.tip ∈ Q₂.2 :=
        ((hUQ₂.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩ : F.tip ∈ Q₂.1 ∪ Q₂.2)).resolve_left
          (mt htQ₂.mp htQ₁a)
      have hfst : insert F.tip (Q₂.1 \ {rj}) = P₂.1 := by
        refine eq_of_sdiff_legX_and_inter_leg F i₀
          (insert_subset (subset_union_right.trans hUQ₂.le htQ₂_2)
            (sdiff_subset.trans (subset_union_left.trans hUQ₂.le)))
          (subset_union_left.trans hU₂.le) (iff_of_true (mem_insert _ _) htP₂)
          (by simp [hyQ₂.not.mpr hyQ₁a, hyP₂, ht_ne_y₀.symm]) fun i hii₀ ↦ ?_
        by_cases hij : i = j
        · subst hij
          have heq : insert F.tip (Q₂.1 \ {rj}) ∩ F.leg i = (Q₂.1 ∩ F.leg i) \ {rj} := by
            ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            exact ⟨fun ⟨h, hxi⟩ ↦ h.elim (fun hxt ↦ False.elim (F.tip_notMem_leg i (hxt ▸ hxi)))
              fun ⟨hx, hne⟩ ↦ ⟨⟨hx, hxi⟩, hne⟩, fun ⟨⟨hx, hxi⟩, hne⟩ ↦ ⟨Or.inr ⟨hx, hne⟩, hxi⟩⟩
          rw [heq, (hkeep i hjS).1, inter_eq_self_of_subset_right hjQ₁a, hP₂b, hlegj]
          ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hrjbj.symm⟩⟩
        · rw [insert_sdiff_inter_leg_tip_right F Q₂.1 hrjleg hij]
          exact (hagree i (Finset.mem_erase.mpr
            ⟨hij, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ _⟩⟩)).1
      have hstep3 := strictlyMonotone_single_to_target hQ₂ hP₂ hcQ₂ hrjQ₂_1 htQ₂_2 hfst
      have hmono := (hstep1.append hmono_mid).append hstep3
      exact ⟨_, hmono.isExchangeSeq, hM.rank_eq ▸ hmono.length_le_rank,
        hmono.seqWeight_le_setWeight_union hw, hmono.elemUseCount_le_two⟩

/-- Weighted exchange bound missing `F.legX i₀` when `F.tip` and `F.legY i₀` have opposite
colors in both `P₁` and `P₂`: there exists a valid exchange sequence of length at most `r`, total
weight at most `setWeight w (P₁.1 ∪ P₁.2)`, and multiplicity at most `2`. -/
theorem IsSpikeWith.exists_isExchangeSeq_missing_legX_diffColor {M : Matroid α}
    {F : SpikeFrame α r} {C₃ : Set (Set α)} {w : α → ℝ} (hM : IsSpikeWith M r F C₃) (i₀ : Fin r)
    {P₁ P₂ : Set α × Set α} (hP₁ : IsBasisPair M P₁) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) (hx₀ : F.legX i₀ ∉ P₁.1 ∪ P₁.2)
    (hdiff₁ : ¬ (F.tip ∈ P₁.1 ↔ F.legY i₀ ∈ P₁.1))
    (hdiff₂ : ¬ (F.tip ∈ P₂.1 ↔ F.legY i₀ ∈ P₂.1))
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length ≤ r ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧ ∀ x, elemUseCount seq x ≤ 2 := by
  have hU₁ := union_eq_sdiff_legX_of_notMem hM hP₁ hx₀
  by_cases hyP₁ : F.legY i₀ ∈ P₁.1
  · exact exists_seq_diffColor_aux hM i₀ hP₁ hP₂ hc hx₀ hw (fun ht ↦ hdiff₁ (iff_of_true ht hyP₁))
      hyP₁ hdiff₂
  · have htP₁ : F.tip ∈ P₁.1 := by_contra fun ht ↦ hdiff₁ (iff_of_false ht hyP₁)
    have htP₁_2 : F.tip ∉ P₁.2 := hP₁.disjoint.notMem_of_mem_left htP₁
    have hyP₁_2 : F.legY i₀ ∈ P₁.2 :=
      ((hU₁.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩ :
        F.legY i₀ ∈ P₁.1 ∪ P₁.2)).resolve_left hyP₁
    have hx₀s : F.legX i₀ ∉ P₁.2 ∪ P₁.1 := union_comm P₁.1 P₁.2 ▸ hx₀
    have hws : ∀ x ∈ P₁.2 ∪ P₁.1, 0 ≤ w x := fun x hx ↦ hw x (union_comm P₁.2 P₁.1 ▸ hx)
    have hdiff₂_s : ¬ (F.tip ∈ P₂.2 ↔ F.legY i₀ ∈ P₂.2) := by
      have hU₂ := union_eq_sdiff_legX_of_notMem hM hP₂ (hc ▸ hx₀)
      have htU : F.tip ∈ P₂.1 ∪ P₂.2 := hU₂.symm ▸ ⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩
      have hyU : F.legY i₀ ∈ P₂.1 ∪ P₂.2 :=
        hU₂.symm ▸ ⟨F.legY_mem_ground i₀, (F.legX_ne_legY i₀ i₀).symm⟩
      intro hiff; apply hdiff₂; constructor <;> intro h <;> by_contra hn
      · exact hP₂.disjoint.notMem_of_mem_left h (hiff.mpr (hyU.resolve_left hn))
      · exact hP₂.disjoint.notMem_of_mem_left h (hiff.mp (htU.resolve_left hn))
    obtain ⟨seq, hseq, hlen, hwt, hcnt⟩ :=
      exists_seq_diffColor_aux hM i₀ hP₁.swap hP₂.swap hc.swap hx₀s hws htP₁_2 hyP₁_2 hdiff₂_s
    refine ⟨seq.map Prod.swap, ?_, by simpa using hlen,
      by simpa [union_comm P₁.2 P₁.1] using hwt, fun x ↦ by simpa using hcnt x⟩
    simpa using hseq.swap_colors

end MissingLegXDiffColor

end Papers.arxiv_2211_12750

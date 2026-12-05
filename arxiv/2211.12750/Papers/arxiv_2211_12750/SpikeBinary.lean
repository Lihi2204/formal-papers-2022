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
public import Papers.arxiv_2211_12750.WheelStructure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Binary Spikes, Pairwise Non-Monotone Colorings, and the `K₄` Isomorphism

This module formalizes Remark 11 (arbitrarily large families of colorings of a single-element
deletion of the binary spike with no strictly monotone exchange sequence between any pair) and
the Section 6 `K₄` isomorphism showing that the graphic matroid of `K₄` is isomorphic both to
`wheelMatroid 3` and to the tip deletion of the rank-`3` binary spike, from Kristóf Bérczi,
Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs*
(`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.binarySpikeC3`, `Papers.arxiv_2211_12750.binarySpikeMatroid`,
  `Papers.arxiv_2211_12750.isSpikeWith_binarySpikeMatroid`: the binary spike circuit family and
  matroid construction.
- `Papers.arxiv_2211_12750.IsBinarySpikeEvenColoring`,
  `Papers.arxiv_2211_12750.IsBinarySpikeEvenColoring.isColoring`,
  `Papers.arxiv_2211_12750.ncard_isBinarySpikeEvenColoring`,
  `Papers.arxiv_2211_12750.IsBinarySpikeEvenColoring.mem_pair_of_isFeasibleExchange`,
  `Papers.arxiv_2211_12750.not_exists_isStrictlyMonotoneSeq_binarySpikeEvenColoring`: the
  `2 ^ (r - 2)` colorings on `binarySpikeMatroid F hr ＼ {F.legX i₀}` with no strictly monotone
  exchange sequence between any two distinct colorings.
- `Papers.arxiv_2211_12750.wheelGraphThreeIsoCompleteFin4`,
  `Papers.arxiv_2211_12750.wheelMatroidThreeIsoK4`,
  `Papers.arxiv_2211_12750.k4SpikeFrame`,
  `Papers.arxiv_2211_12750.k4IsoDeleteTipBinarySpike`,
  `Papers.arxiv_2211_12750.wheelMatroidThreeIsoDeleteTipBinarySpike`: isomorphisms identifying
  `wheelMatroid 3`, `graphicMatroid (⊤ : SimpleGraph (Fin 4))`, and the tip-deleted rank-`3`
  binary spike.

## Source correspondence

In `weighted.tex`:
- Section 5, Remark 11 (lines 699–704): `binarySpikeC3`, `binarySpikeMatroid`,
  `isSpikeWith_binarySpikeMatroid`, `IsBinarySpikeEvenColoring`,
  `IsBinarySpikeEvenColoring.isColoring`, `ncard_isBinarySpikeEvenColoring`,
  `IsBinarySpikeEvenColoring.mem_pair_of_isFeasibleExchange`,
  `not_exists_isStrictlyMonotoneSeq_binarySpikeEvenColoring`.
- Section 6 (, lines 713–714): `wheelGraphThreeIsoCompleteFin4`,
  `wheelMatroidThreeIsoK4`, `k4SpikeFrame`, `k4IsoDeleteTipBinarySpike`,
  `wheelMatroidThreeIsoDeleteTipBinarySpike`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid
open scoped Graph Sym2

/-! ### 1. Binary spikes and `2 ^ (r - 2)` pairwise non-monotone colorings (Remark 11) -/

section BinarySpike

variable {α : Type*} {r : ℕ}

private lemma ncard_sdiff_singleton_mem_bin {X : Set α} {x : α} (hx : x ∈ X) (hfin : X.Finite) :
    (X \ {x}).ncard + 1 = X.ncard := by
  have h := ncard_insert_of_notMem (show x ∉ X \ {x} by simp) hfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem hx] at h
  exact h.symm

/-- Transversal circuit family `C₃` of the rank-`r` binary spike on `F : SpikeFrame α r`: all
transversal leg sets meeting `Set.range F.legX` in an odd number of elements. -/
def binarySpikeC3 (F : SpikeFrame α r) : Set (Set α) :=
  {Z | F.IsTransversalLegSet Z ∧ Odd (Z ∩ Set.range F.legX).ncard}

lemma binarySpikeC3_def (F : SpikeFrame α r) :
    binarySpikeC3 F = {Z | F.IsTransversalLegSet Z ∧ Odd (Z ∩ Set.range F.legX).ncard} := by
  rw [binarySpikeC3]

@[simp] lemma mem_binarySpikeC3_iff {F : SpikeFrame α r} {Z : Set α} :
    Z ∈ binarySpikeC3 F ↔ F.IsTransversalLegSet Z ∧ Odd (Z ∩ Set.range F.legX).ncard := by
  rw [binarySpikeC3_def]; rfl

/-- Every set in `binarySpikeC3 F` is a transversal leg set of `F`. -/
theorem binarySpikeC3_subset_transversal (F : SpikeFrame α r) :
    ∀ Z ∈ binarySpikeC3 F, F.IsTransversalLegSet Z := fun _ hZ ↦
  (mem_binarySpikeC3_iff.mp hZ).1

private lemma legX_mem_iff_legY_notMem_of_transversal {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) (i : Fin r) : F.legX i ∈ Z ↔ F.legY i ∉ Z := by
  constructor
  · intro hx hy
    have hsub : F.leg i ⊆ Z ∩ F.leg i := by
      rintro z (rfl | rfl) <;> exact ⟨‹_›, by simp [SpikeFrame.leg_def]⟩
    have hle := ncard_le_ncard hsub (hZ.finite.subset inter_subset_left)
    rw [F.ncard_leg, hZ.ncard_inter_leg i] at hle
    omega
  · intro hny
    by_contra hnx
    have hemp : Z ∩ F.leg i = ∅ := by
      ext z; simp only [mem_inter_iff, SpikeFrame.leg_def, mem_insert_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro hz (rfl | rfl)
      exacts [hnx hz, hny hz]
    have h1 := hZ.ncard_inter_leg i
    rw [hemp, ncard_empty] at h1
    omega

private lemma inter_range_legX_eq_image (F : SpikeFrame α r) (Z : Set α) :
    Z ∩ Set.range F.legX = F.legX '' {i : Fin r | F.legX i ∈ Z} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨i, hi.symm ▸ hx, hi⟩, fun ⟨i, hi, hix⟩ ↦ ⟨hix ▸ hi, i, hix⟩⟩

private lemma eq_of_transversal_legX_iff {F : SpikeFrame α r} {Z₁ Z₂ : Set α}
    (hZ₁ : F.IsTransversalLegSet Z₁) (hZ₂ : F.IsTransversalLegSet Z₂)
    (hiff : ∀ i : Fin r, F.legX i ∈ Z₁ ↔ F.legX i ∈ Z₂) : Z₁ = Z₂ := by
  refine F.eq_of_tip_and_inter_leg hZ₁.subset_ground hZ₂.subset_ground
    (iff_of_false hZ₁.tip_notMem hZ₂.tip_notMem) fun i ↦ ?_
  have hy_iff : F.legY i ∈ Z₁ ↔ F.legY i ∈ Z₂ := by
    rw [← not_iff_not, ← legX_mem_iff_legY_notMem_of_transversal hZ₁,
      ← legX_mem_iff_legY_notMem_of_transversal hZ₂]
    exact hiff i
  ext x
  simp only [mem_inter_iff, SpikeFrame.leg_def, mem_insert_iff, mem_singleton_iff]
  constructor <;> rintro ⟨hx, rfl | rfl⟩
  · exact ⟨(hiff i).mp hx, Or.inl rfl⟩
  · exact ⟨hy_iff.mp hx, Or.inr rfl⟩
  · exact ⟨(hiff i).mpr hx, Or.inl rfl⟩
  · exact ⟨hy_iff.mpr hx, Or.inr rfl⟩

/-- Distinct circuits `Z₁, Z₂ ∈ binarySpikeC3 F` intersect in at most `r - 2` elements. -/
theorem binarySpikeC3_ncard_inter_le (F : SpikeFrame α r) {Z₁ Z₂ : Set α}
    (hZ₁ : Z₁ ∈ binarySpikeC3 F) (hZ₂ : Z₂ ∈ binarySpikeC3 F) (hne : Z₁ ≠ Z₂) :
    (Z₁ ∩ Z₂).ncard ≤ r - 2 := by
  classical
  rw [mem_binarySpikeC3_iff] at hZ₁ hZ₂
  have htr₁ := hZ₁.1
  have htr₂ := hZ₂.1
  let S₁ : Set (Fin r) := {i | F.legX i ∈ Z₁}
  let S₂ : Set (Fin r) := {i | F.legX i ∈ Z₂}
  have hS₁_odd : Odd S₁.ncard := by
    simpa [S₁, inter_range_legX_eq_image,
      Set.ncard_image_of_injective _ F.legX_injective] using hZ₁.2
  have hS₂_odd : Odd S₂.ncard := by
    simpa [S₂, inter_range_legX_eq_image,
      Set.ncard_image_of_injective _ F.legX_injective] using hZ₂.2
  have hS_ne : S₁ ≠ S₂ := fun heq ↦ hne <|
    eq_of_transversal_legX_iff htr₁ htr₂ fun i ↦ by
      have h := congrArg (i ∈ ·) heq
      simpa [S₁, S₂] using h
  have hsym_pos : 1 ≤ (symmDiff S₁ S₂).ncard := by
    refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty, symmDiff_eq_empty] at hno
    exact hS_ne hno
  have hsym_even : Even (symmDiff S₁ S₂).ncard := by
    have hdj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := disjoint_sdiff_sdiff
    have hu : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := rfl
    have h1 := ncard_inter_add_ncard_sdiff_eq_ncard S₁ S₂ (Set.toFinite _)
    have h2 := ncard_inter_add_ncard_sdiff_eq_ncard S₂ S₁ (Set.toFinite _)
    rw [inter_comm S₂ S₁] at h2
    rw [hu, ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)]
    obtain ⟨k₁, hk₁⟩ := hS₁_odd
    obtain ⟨k₂, hk₂⟩ := hS₂_odd
    exact ⟨k₁ + k₂ + 1 - (S₁ ∩ S₂).ncard, by omega⟩
  have hsym_ge2 : 2 ≤ (symmDiff S₁ S₂).ncard := by
    obtain ⟨m, hm⟩ := hsym_even
    omega
  have hsub : Z₁ ∩ Z₂ ⊆ F.ground := inter_subset_left.trans htr₁.subset_ground
  have htip : F.tip ∉ Z₁ ∩ Z₂ := fun h ↦ htr₁.tip_notMem h.1
  have hsum := F.ncard_sdiff_tip_eq_sum_leg hsub
  rw [sdiff_singleton_eq_self htip] at hsum
  let D : Finset (Fin r) := Finset.univ.filter fun i ↦ i ∈ symmDiff S₁ S₂
  have hD_set : (D : Set (Fin r)) = symmDiff S₁ S₂ := by ext i; simp [D]
  have hD_card : D.card = (symmDiff S₁ S₂).ncard := by
    rw [← Set.ncard_coe_finset, hD_set]
  have hD_zero : ∀ i ∈ D, ((Z₁ ∩ Z₂) ∩ F.leg i).ncard = 0 := fun i hi ↦ by
    have him : i ∈ symmDiff S₁ S₂ := hD_set ▸ hi
    have hemp : (Z₁ ∩ Z₂) ∩ F.leg i = ∅ := by
      ext x
      simp only [mem_inter_iff, SpikeFrame.leg_def, mem_insert_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hx₁, hx₂⟩ (rfl | rfl)
      · rcases him with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact h2 hx₂
        · exact h1 hx₁
      · rcases him with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact (legX_mem_iff_legY_notMem_of_transversal htr₁ i).mp h1 hx₁
        · exact (legX_mem_iff_legY_notMem_of_transversal htr₂ i).mp h2 hx₂
    rw [hemp, ncard_empty]
  have hrest_le : ∑ i ∈ Finset.univ \ D, ((Z₁ ∩ Z₂) ∩ F.leg i).ncard ≤
      ∑ _ ∈ Finset.univ \ D, 1 := Finset.sum_le_sum fun i _ ↦ by
    calc
      ((Z₁ ∩ Z₂) ∩ F.leg i).ncard ≤ (Z₁ ∩ F.leg i).ncard :=
        ncard_le_ncard (inter_subset_inter_left _ inter_subset_left)
          (htr₁.finite.subset inter_subset_left)
      _ = 1 := htr₁.ncard_inter_leg i
  rw [← Finset.sum_sdiff (Finset.subset_univ D), Finset.sum_eq_zero hD_zero, add_zero] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
    Fintype.card_fin] at hrest_le
  omega

/-- The rank-`r` binary spike matroid on `F : SpikeFrame α r` (`3 ≤ r`). -/
def binarySpikeMatroid (F : SpikeFrame α r) (hr : 3 ≤ r) : Matroid α :=
  spikeMatroid F hr (binarySpikeC3 F) (binarySpikeC3_subset_transversal F)
    (fun _ h₁ _ h₂ hne ↦ binarySpikeC3_ncard_inter_le F h₁ h₂ hne)

lemma binarySpikeMatroid_def (F : SpikeFrame α r) (hr : 3 ≤ r) :
    binarySpikeMatroid F hr = spikeMatroid F hr (binarySpikeC3 F)
      (binarySpikeC3_subset_transversal F)
      (fun _ h₁ _ h₂ hne ↦ binarySpikeC3_ncard_inter_le F h₁ h₂ hne) := by
  rw [binarySpikeMatroid]

@[simp] theorem binarySpikeMatroid_ground (F : SpikeFrame α r) (hr : 3 ≤ r) :
    (binarySpikeMatroid F hr).E = F.ground := by
  rw [binarySpikeMatroid_def]; rfl

@[simp] theorem binarySpikeMatroid_indep_iff (F : SpikeFrame α r) (hr : 3 ≤ r) {I : Set α} :
    (binarySpikeMatroid F hr).Indep I ↔ spikeIndep F (binarySpikeC3 F) I := by
  rw [binarySpikeMatroid_def]; rfl

@[simp] theorem binarySpikeMatroid_isCircuit_iff (F : SpikeFrame α r) (hr : 3 ≤ r)
    {C : Set α} :
    (binarySpikeMatroid F hr).IsCircuit C ↔ C ∈ spikeCircuitFamily F (binarySpikeC3 F) := by
  rw [binarySpikeMatroid_def]
  exact spikeMatroid_isCircuit_iff F hr (binarySpikeC3 F) _ _

/-- `binarySpikeMatroid F hr` gives a spike satisfying
`IsSpikeWith (binarySpikeMatroid F hr) r F (binarySpikeC3 F)`. -/
theorem isSpikeWith_binarySpikeMatroid (F : SpikeFrame α r) (hr : 3 ≤ r) :
    IsSpikeWith (binarySpikeMatroid F hr) r F (binarySpikeC3 F) := by
  rw [binarySpikeMatroid_def]
  exact isSpikeWith_spikeMatroid F hr (binarySpikeC3 F) (binarySpikeC3_subset_transversal F)
    (fun _ h₁ _ h₂ hne ↦ binarySpikeC3_ncard_inter_le F h₁ h₂ hne)

@[simp] theorem binarySpikeMatroid_rank (F : SpikeFrame α r) (hr : 3 ≤ r) :
    (binarySpikeMatroid F hr).rank = r :=
  (isSpikeWith_binarySpikeMatroid F hr).rank_eq

/-- Family of `2 ^ (r - 2)` colorings of `binarySpikeMatroid F hr ＼ {F.legX i₀}`: disjoint
partitions `P = (R, B)` of `F.ground \ {F.legX i₀}` with `F.legY i₀ ∈ R`, `F.tip ∈ B`, each
remaining leg split `1 + 1`, and an even number of `F.legX i` (`i ≠ i₀`) in `R`. -/
def IsBinarySpikeEvenColoring (F : SpikeFrame α r) (i₀ : Fin r) (P : Set α × Set α) : Prop :=
  F.legY i₀ ∈ P.1 ∧ F.tip ∈ P.2 ∧ Disjoint P.1 P.2 ∧ P.1 ∪ P.2 = F.ground \ {F.legX i₀} ∧
    (∀ i ≠ i₀, (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1) ∧
    Even (P.1 ∩ (F.legX '' {i : Fin r | i ≠ i₀})).ncard

lemma isBinarySpikeEvenColoring_def (F : SpikeFrame α r) (i₀ : Fin r) (P : Set α × Set α) :
    IsBinarySpikeEvenColoring F i₀ P =
      (F.legY i₀ ∈ P.1 ∧ F.tip ∈ P.2 ∧ Disjoint P.1 P.2 ∧
        P.1 ∪ P.2 = F.ground \ {F.legX i₀} ∧
        (∀ i ≠ i₀, (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1) ∧
        Even (P.1 ∩ (F.legX '' {i : Fin r | i ≠ i₀})).ncard) := by
  rw [IsBinarySpikeEvenColoring]

lemma isBinarySpikeEvenColoring_iff {F : SpikeFrame α r} {i₀ : Fin r} {P : Set α × Set α} :
    IsBinarySpikeEvenColoring F i₀ P ↔
      F.legY i₀ ∈ P.1 ∧ F.tip ∈ P.2 ∧ Disjoint P.1 P.2 ∧
        P.1 ∪ P.2 = F.ground \ {F.legX i₀} ∧
        (∀ i ≠ i₀, (P.1 ∩ F.leg i).ncard = 1 ∧ (P.2 ∩ F.leg i).ncard = 1) ∧
        Even (P.1 ∩ (F.legX '' {i : Fin r | i ≠ i₀})).ncard := by
  rw [isBinarySpikeEvenColoring_def]

private lemma isBinarySpikeEvenColoring_aux {F : SpikeFrame α r} {i₀ : Fin r} {P : Set α × Set α}
    (hP : IsBinarySpikeEvenColoring F i₀ P) :
    P.1 ⊆ F.ground ∧ P.2 ⊆ F.ground ∧ F.tip ∉ P.1 ∧ F.legX i₀ ∉ P.1 ∧
      F.legX i₀ ∉ P.2 ∧ F.legY i₀ ∉ P.2 ∧ Disjoint (F.leg i₀) P.2 ∧
      F.IsTransversalLegSet P.1 ∧ P.2.ncard = r := by
  rw [isBinarySpikeEvenColoring_iff] at hP
  have hU : P.1 ∪ P.2 = F.ground \ {F.legX i₀} := hP.2.2.2.1
  have hdj : Disjoint P.1 P.2 := hP.2.2.1
  have hsub1 : P.1 ⊆ F.ground := subset_union_left.trans (hU.le.trans sdiff_subset)
  have hsub2 : P.2 ⊆ F.ground := subset_union_right.trans (hU.le.trans sdiff_subset)
  have htip1 : F.tip ∉ P.1 := hdj.notMem_of_mem_right hP.2.1
  have hx0_U : F.legX i₀ ∉ P.1 ∪ P.2 := by rw [hU]; simp
  have hx0_1 : F.legX i₀ ∉ P.1 := fun h ↦ hx0_U (Or.inl h)
  have hx0_2 : F.legX i₀ ∉ P.2 := fun h ↦ hx0_U (Or.inr h)
  have hy0_2 : F.legY i₀ ∉ P.2 := hdj.notMem_of_mem_left hP.1
  have hdj0 : Disjoint (F.leg i₀) P.2 := by
    rw [disjoint_left]; rintro x (rfl | rfl) hx2; exacts [hx0_2 hx2, hy0_2 hx2]
  have hleg1 : ∀ i : Fin r, (P.1 ∩ F.leg i).ncard = 1 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have heq : P.1 ∩ F.leg i = {F.legY i} := by
        ext x
        simp only [mem_inter_iff, SpikeFrame.leg_def, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨hx1, hx⟩ ↦ hx.elim (fun h ↦ False.elim (hx0_1 (h ▸ hx1))) id,
          fun h ↦ ⟨h ▸ hP.1, Or.inr h⟩⟩
      rw [heq, ncard_singleton]
    · exact (hP.2.2.2.2.1 i hi).1
  have hcard1 : P.1.ncard = r := by
    have hsum1 := F.ncard_sdiff_tip_eq_sum_leg hsub1
    rw [sdiff_singleton_eq_self htip1] at hsum1
    simp only [hleg1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum1
    exact hsum1
  have hcard2 : P.2.ncard = r := by
    have hfin2 : P.2.Finite := F.ground_finite.subset hsub2
    have hsdiff := ncard_sdiff_singleton_mem_bin hP.2.1 hfin2
    have hsum2 := F.ncard_sdiff_tip_eq_sum_leg hsub2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      hdj0.symm.inter_eq, ncard_empty, zero_add] at hsum2
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, (P.2 ∩ F.leg i).ncard =
        ∑ _ ∈ Finset.univ.erase i₀, 1 :=
      Finset.sum_congr rfl fun i hi ↦ (hP.2.2.2.2.1 i (Finset.mem_erase.mp hi).1).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hsum2
    have : 0 < r := i₀.pos
    omega
  exact ⟨hsub1, hsub2, htip1, hx0_1, hx0_2, hy0_2, hdj0, ⟨hsub1, hcard1, hleg1⟩, hcard2⟩

private lemma isBasisPair_of_isBinarySpikeEvenColoring {F : SpikeFrame α r} {i₀ : Fin r}
    {P : Set α × Set α} (hr : 3 ≤ r) (hP : IsBinarySpikeEvenColoring F i₀ P) :
    IsBasisPair (binarySpikeMatroid F hr) P := by
  have hM := isSpikeWith_binarySpikeMatroid F hr
  obtain ⟨_, hsub2, _, hx0_1, _, _, hdj0, htr1, hcard2⟩ := isBinarySpikeEvenColoring_aux hP
  rw [isBinarySpikeEvenColoring_iff] at hP
  have hB1 : (binarySpikeMatroid F hr).IsBase P.1 := by
    refine (hM.isBase_iff_of_isTransversalLegSet htr1).mpr fun hC3 ↦ ?_
    rw [mem_binarySpikeC3_iff] at hC3
    have heq : P.1 ∩ Set.range F.legX = P.1 ∩ (F.legX '' {i : Fin r | i ≠ i₀}) := by
      ext x
      simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨hx1, i, hix⟩ ↦ ⟨hx1, i, fun hi ↦ hx0_1 (hi ▸ hix ▸ hx1), hix⟩,
        fun ⟨hx1, i, _, hix⟩ ↦ ⟨hx1, i, hix⟩⟩
    rw [heq] at hC3
    exact Nat.not_odd_iff_even.mpr hP.2.2.2.2.2 hC3.2
  have hB2 : (binarySpikeMatroid F hr).IsBase P.2 :=
    isBase_tip_miss_leg hM hsub2 hcard2 hdj0 fun i hi ↦ (hP.2.2.2.2.1 i hi).2.le
  exact ⟨hB1, hB2, hP.2.2.1⟩

/-- Every pair `P` satisfying `IsBinarySpikeEvenColoring F i₀ P` is a coloring of
`binarySpikeMatroid F hr ＼ {F.legX i₀}`. -/
theorem IsBinarySpikeEvenColoring.isColoring {F : SpikeFrame α r} {i₀ : Fin r}
    {P : Set α × Set α} (hr : 3 ≤ r) (hP : IsBinarySpikeEvenColoring F i₀ P) :
    IsColoring (binarySpikeMatroid F hr ＼ {F.legX i₀}) P := by
  have hM := isSpikeWith_binarySpikeMatroid F hr
  have hBP := isBasisPair_of_isBinarySpikeEvenColoring hr hP
  rw [isBinarySpikeEvenColoring_iff] at hP
  exact hM.isColoring_deleteElem_of_notMem hBP (hM.ground_eq ▸ F.legX_mem_ground i₀)
    (by rw [hP.2.2.2.1]; simp)

private lemma even_card_filter_split {p : Fin r → Prop} [DecidablePred p]
    {i₀ i₁ : Fin r} (hi₀₁ : i₀ ≠ i₁) :
    Even (Finset.univ.filter fun i : Fin r ↦ i ≠ i₀ ∧ p i).card ↔
      (p i₁ ↔ Odd (Finset.univ.filter fun i : Fin r ↦ (i ≠ i₀ ∧ i ≠ i₁) ∧ p i).card) := by
  let F_all := Finset.univ.filter fun i : Fin r ↦ i ≠ i₀ ∧ p i
  let F_mid := Finset.univ.filter fun i : Fin r ↦ (i ≠ i₀ ∧ i ≠ i₁) ∧ p i
  change Even F_all.card ↔ (p i₁ ↔ Odd F_mid.card)
  by_cases hp1 : p i₁
  · have hsplit : F_all = insert i₁ F_mid := by
      ext i
      simp only [F_all, F_mid, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i = i₁
      · subst hi1; exact iff_of_true ⟨hi₀₁.symm, hp1⟩ (Or.inl rfl)
      · simp [hi1]
    have hnot : i₁ ∉ F_mid := by simp [F_mid]
    rw [hsplit, Finset.card_insert_of_notMem hnot, Nat.even_add_one, Nat.not_even_iff_odd]
    simp [hp1]
  · have hsplit : F_all = F_mid := by
      ext i
      simp only [F_all, F_mid, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i = i₁
      · subst hi1; simp [hp1]
      · simp [hi1]
    rw [hsplit, ← Nat.not_even_iff_odd]
    simp [hp1]

/-- There are exactly `2 ^ (r - 2)` colorings satisfying `IsBinarySpikeEvenColoring F i₀` for
`3 ≤ r`. -/
theorem ncard_isBinarySpikeEvenColoring (F : SpikeFrame α r) (i₀ : Fin r) (hr : 3 ≤ r) :
    {P : Set α × Set α | IsBinarySpikeEvenColoring F i₀ P}.ncard = 2 ^ (r - 2) := by
  classical
  have hr2' : 2 ≤ r := by omega
  let i₁ : Fin r := if i₀.val = 0 then ⟨1, hr2'⟩ else ⟨0, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    dsimp only [i₁]
    split_ifs with h0
    · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · intro h; have hv := congrArg Fin.val h; exact h0 hv
  let J := {i : Fin r // i ≠ i₀ ∧ i ≠ i₁}
  have hJ_card : Fintype.card J = r - 2 := by
    have hfi : (Finset.univ.filter fun i : Fin r ↦ i ≠ i₀ ∧ i ≠ i₁) =
        (Finset.univ.erase i₀).erase i₁ := by
      ext i; simp [and_comm]
    rw [Fintype.card_subtype, hfi,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  let redX (b : J → Bool) (i : Fin r) : Bool :=
    if h0 : i = i₀ then false
    else if h1 : i = i₁ then decide (Odd (Finset.univ.filter fun j : J ↦ b j = true).card)
    else b ⟨i, h0, h1⟩
  let Φ (b : J → Bool) : Set α × Set α :=
    let R := F.transversalSet fun i ↦ !(redX b i)
    (R, (F.ground \ {F.legX i₀}) \ R)
  have hX_mem : ∀ (b : J → Bool) (i : Fin r), F.legX i ∈ (Φ b).1 ↔ redX b i = true := by
    intro b i
    simp only [Φ, SpikeFrame.transversalSet_def, mem_range]
    constructor
    · rintro ⟨j, hj⟩
      cases hrb : redX b j
      · simp only [hrb, Bool.not_false, ↓reduceIte] at hj
        exact False.elim (F.legX_ne_legY i j hj.symm)
      · simp only [hrb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hj
        rw [F.legX_inj.mp hj] at hrb
        exact hrb
    · intro hrb; exact ⟨i, by simp [hrb]⟩
  have hY_mem : ∀ (b : J → Bool) (i : Fin r), F.legY i ∈ (Φ b).1 ↔ redX b i = false := by
    intro b i
    have htr := F.isTransversalLegSet_transversalSet (fun j ↦ !(redX b j))
    change F.legY i ∈ (Φ b).1 ↔ redX b i = false
    rw [← not_iff_not, ← legX_mem_iff_legY_notMem_of_transversal htr i, hX_mem b i]
    cases redX b i <;> simp
  have hΦ_mem : ∀ b : J → Bool, IsBinarySpikeEvenColoring F i₀ (Φ b) := by
    intro b
    have htr := F.isTransversalLegSet_transversalSet (fun j ↦ !(redX b j))
    have hx0_not : F.legX i₀ ∉ (Φ b).1 := by rw [hX_mem]; simp [redX]
    have hU : (Φ b).1 ∪ (Φ b).2 = F.ground \ {F.legX i₀} :=
      union_sdiff_cancel (subset_sdiff_singleton htr.subset_ground hx0_not)
    have hdj : Disjoint (Φ b).1 (Φ b).2 := disjoint_sdiff_self_right
    refine isBinarySpikeEvenColoring_iff.mpr ⟨?_, ?_, hdj, hU, ?_, ?_⟩
    · rw [hY_mem]; simp [redX]
    · exact ⟨⟨F.tip_mem_ground, F.tip_ne_legX i₀⟩, htr.tip_notMem⟩
    · intro i hi
      have h1 : ((Φ b).1 ∩ F.leg i).ncard = 1 := htr.ncard_inter_leg i
      have hleg_sub : F.leg i ⊆ F.ground \ {F.legX i₀} :=
        subset_sdiff_singleton (F.leg_subset_ground i) fun hmem ↦
          hi (F.mem_leg_inj hmem (F.legX_mem_leg i₀))
      have hu_leg : ((Φ b).1 ∩ F.leg i) ∪ ((Φ b).2 ∩ F.leg i) = F.leg i := by
        rw [← union_inter_distrib_right, hU, inter_eq_self_of_subset_right hleg_sub]
      have hsum := ncard_union_eq (hdj.mono inter_subset_left inter_subset_left)
        ((F.leg_finite i).subset inter_subset_right)
        ((F.leg_finite i).subset inter_subset_right)
      rw [hu_leg, F.ncard_leg] at hsum
      omega
    · have heq : (Φ b).1 ∩ (F.legX '' {i : Fin r | i ≠ i₀}) =
          F.legX '' {i : Fin r | i ≠ i₀ ∧ redX b i = true} := by
        ext x
        simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨hx, i, hi, rfl⟩; exact ⟨i, ⟨hi, (hX_mem b i).mp hx⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hr⟩, rfl⟩; exact ⟨(hX_mem b i).mpr hr, i, hi, rfl⟩
      let F_J := Finset.univ.filter fun j : J ↦ b j = true
      let F_all := Finset.univ.filter fun i : Fin r ↦ i ≠ i₀ ∧ redX b i = true
      let F_mid := Finset.univ.filter fun i : Fin r ↦ (i ≠ i₀ ∧ i ≠ i₁) ∧ redX b i = true
      have hF_set : ({i : Fin r | i ≠ i₀ ∧ redX b i = true} : Set (Fin r)) =
          (F_all : Set (Fin r)) := by ext i; simp [F_all]
      rw [heq, Set.ncard_image_of_injective _ F.legX_injective, hF_set, Set.ncard_coe_finset]
      have hmid_eq : F_mid.card = F_J.card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.1⟩)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            simp only [F_J, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [redX, h.1.1, h.1.2] using h.2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, by
            simpa [redX, j.2.1, j.2.2] using (Finset.mem_filter.mp hj).2⟩, rfl⟩)
      have hev := even_card_filter_split (p := fun i ↦ redX b i = true) hi₀₁
      change Even F_all.card ↔ (redX b i₁ = true ↔ Odd F_mid.card) at hev
      rw [hev, hmid_eq]
      simp [redX, hi₀₁.symm, F_J]
  have hΦ_inj : Injective Φ := by
    intro b₁ b₂ heq
    funext j
    have h1 : (Φ b₁).1 = (Φ b₂).1 := congrArg Prod.fst heq
    have hiff : F.legX j.1 ∈ (Φ b₁).1 ↔ F.legX j.1 ∈ (Φ b₂).1 := by rw [h1]
    rw [hX_mem, hX_mem] at hiff
    have hr1 : redX b₁ j.1 = b₁ j := by simp [redX, j.2.1, j.2.2]
    have hr2 : redX b₂ j.1 = b₂ j := by simp [redX, j.2.1, j.2.2]
    rw [hr1, hr2] at hiff
    cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all
  have hΦ_range : Set.range Φ = {P : Set α × Set α | IsBinarySpikeEvenColoring F i₀ P} := by
    ext P
    constructor
    · rintro ⟨b, rfl⟩; exact hΦ_mem b
    · intro hP
      dsimp only [mem_ofPred_eq] at hP
      obtain ⟨hsub1, _, htip1, hx0_1, _, _, _, htr1, _⟩ := isBinarySpikeEvenColoring_aux hP
      rw [isBinarySpikeEvenColoring_iff] at hP
      let b : J → Bool := fun j ↦ decide (F.legX j.1 ∈ P.1)
      refine ⟨b, ?_⟩
      have htrΦ := F.isTransversalLegSet_transversalSet (fun j ↦ !(redX b j))
      have hP1_eq : (Φ b).1 = P.1 := by
        refine eq_of_transversal_legX_iff htrΦ htr1 fun i ↦ ?_
        rw [hX_mem]
        by_cases hi0 : i = i₀
        · subst hi0; simp [redX, hx0_1]
        · by_cases hi1 : i = i₁
          · subst hi1
            simp only [redX, hi0, ↓reduceDIte, decide_eq_true_eq]
            let F_J := Finset.univ.filter fun j : J ↦ b j = true
            let F_P := Finset.univ.filter fun k : Fin r ↦ k ≠ i₀ ∧ F.legX k ∈ P.1
            let F_Pmid := Finset.univ.filter fun k : Fin r ↦
              (k ≠ i₀ ∧ k ≠ i₁) ∧ F.legX k ∈ P.1
            have hmid_eq : F_Pmid.card = F_J.card := by
              refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2.1⟩)
                (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp [b, (Finset.mem_filter.mp hk).2.2]⟩)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, by
                  simpa [b] using (Finset.mem_filter.mp hj).2⟩, rfl⟩)
            have hP_even : Even F_P.card := by
              have heq : P.1 ∩ (F.legX '' {k : Fin r | k ≠ i₀}) =
                  F.legX '' {k : Fin r | k ≠ i₀ ∧ F.legX k ∈ P.1} := by
                ext x; simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
                refine ⟨?_, ?_⟩
                · rintro ⟨hx, k, hk, rfl⟩; exact ⟨k, ⟨hk, hx⟩, rfl⟩
                · rintro ⟨k, ⟨hk, hx⟩, rfl⟩; exact ⟨hx, k, hk, rfl⟩
              have hFP_set : ({k : Fin r | k ≠ i₀ ∧ F.legX k ∈ P.1} : Set (Fin r)) =
                  (F_P : Set (Fin r)) := by ext k; simp [F_P]
              have hcard : (P.1 ∩ (F.legX '' {k : Fin r | k ≠ i₀})).ncard = F_P.card := by
                rw [heq, Set.ncard_image_of_injective _ F.legX_injective, hFP_set,
                  Set.ncard_coe_finset]
              exact hcard ▸ hP.2.2.2.2.2
            have hev := (even_card_filter_split (p := fun k ↦ F.legX k ∈ P.1) hi₀₁).mp hP_even
            change F.legX i₁ ∈ P.1 ↔ Odd F_Pmid.card at hev
            rw [hmid_eq] at hev
            exact hev.symm
          · simp [redX, hi0, hi1, b]
      have hP2_eq : (Φ b).2 = P.2 := by
        change (F.ground \ {F.legX i₀}) \ (Φ b).1 = P.2
        rw [hP1_eq, ← hP.2.2.2.1, union_sdiff_left, hP.2.2.1.sdiff_eq_right]
      exact Prod.ext hP1_eq hP2_eq
  rw [← hΦ_range, Set.ncard_range_of_injective hΦ_inj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, hJ_card]

/-- Every feasible exchange on a coloring `P` in `IsBinarySpikeEvenColoring F i₀` uses either
`F.legY i₀` or `F.tip`. -/
theorem IsBinarySpikeEvenColoring.mem_pair_of_isFeasibleExchange {F : SpikeFrame α r} {i₀ : Fin r}
    {P : Set α × Set α} {e f : α} (hr : 3 ≤ r) (hP : IsBinarySpikeEvenColoring F i₀ P)
    (hf : IsFeasibleExchange (binarySpikeMatroid F hr ＼ {F.legX i₀}) P e f) :
    e = F.legY i₀ ∨ f = F.legY i₀ ∨ e = F.tip ∨ f = F.tip := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hey0, hfy0, het, hft⟩
  have hM := isSpikeWith_binarySpikeMatroid F hr
  have hBP := isBasisPair_of_isBinarySpikeEvenColoring hr hP
  obtain ⟨_, _, htip1, hx0_1, hx0_2, _, _, htr1, _⟩ := isBinarySpikeEvenColoring_aux hP
  rw [isBinarySpikeEvenColoring_iff] at hP
  have hfM : IsFeasibleExchange (binarySpikeMatroid F hr) P e f := by
    rw [Matroid.delete_eq_restrict, binarySpikeMatroid_ground, ← hP.2.2.2.1] at hf
    exact (hBP.isFeasibleExchange_restrict_iff Subset.rfl).mp hf
  have he1 : e ∈ P.1 := hfM.mem_fst
  have hf2 : f ∈ P.2 := hfM.mem_snd
  obtain ⟨i, hi0, hei⟩ : ∃ i : Fin r, i ≠ i₀ ∧ e ∈ F.leg i := by
    have he_g : e ∈ F.ground := htr1.subset_ground he1
    rw [F.ground_eq_insert_iUnion_leg, mem_insert_iff, mem_iUnion] at he_g
    rcases he_g with rfl | ⟨i, hi⟩
    · exact False.elim (het rfl)
    · refine ⟨i, fun h ↦ ?_, hi⟩
      subst h
      rcases hi with rfl | rfl
      exacts [hx0_1 he1, hey0 rfl]
  obtain ⟨j, hj0, hfj⟩ : ∃ j : Fin r, j ≠ i₀ ∧ f ∈ F.leg j := by
    have hf_g : f ∈ F.ground := hBP.subset_ground_snd hf2
    rw [F.ground_eq_insert_iUnion_leg, mem_insert_iff, mem_iUnion] at hf_g
    rcases hf_g with rfl | ⟨j, hj⟩
    · exact False.elim (hft rfl)
    · refine ⟨j, fun h ↦ ?_, hj⟩
      subst h
      rcases hj with rfl | rfl
      exacts [hx0_2 hf2, hfy0 rfl]
  by_cases hij : i = j
  · subst hij
    let R' := insert f (P.1 \ {e})
    have hR'base : (binarySpikeMatroid F hr).IsBase R' := hfM.isBase_fst
    have hleg_eq : F.leg i = {e, f} := by
      refine (eq_of_subset_of_ncard_le (pair_subset hei hfj) ?_ (F.leg_finite i)).symm
      rw [F.ncard_leg, ncard_pair hfM.ne]
    have htrR' : F.IsTransversalLegSet R' := by
      have hsubR' : R' ⊆ F.ground :=
        insert_subset (F.leg_subset_ground i hfj) (sdiff_subset.trans htr1.subset_ground)
      have htipR' : F.tip ∉ R' := by
        rintro (rfl | ⟨hx1, _⟩)
        exacts [hft rfl, htip1 hx1]
      have hlegR' : ∀ k : Fin r, (R' ∩ F.leg k).ncard = 1 := fun k ↦ by
        by_cases hik : k = i
        · subst hik
          have heq : R' ∩ F.leg k = {f} := by
            ext x
            simp only [R', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            refine ⟨fun ⟨hx, hxk⟩ ↦ hx.elim id fun ⟨_, hxe⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ hfj⟩⟩
            rcases hleg_eq ▸ hxk with rfl | rfl
            exacts [False.elim (hxe rfl), rfl]
          rw [heq, ncard_singleton]
        · have heq : R' ∩ F.leg k = P.1 ∩ F.leg k := by
            ext x
            simp only [R', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            refine and_congr_left fun hxk ↦ ⟨fun h ↦ h.elim
                (fun hxf ↦ False.elim (hik (F.mem_leg_inj hxk (hxf ▸ hfj)))) And.left,
              fun hx1 ↦ Or.inr ⟨hx1, fun hxe ↦ hik (F.mem_leg_inj hxk (hxe ▸ hei))⟩⟩
          rw [heq, htr1.ncard_inter_leg k]
      have hsum := F.ncard_sdiff_tip_eq_sum_leg hsubR'
      rw [sdiff_singleton_eq_self htipR'] at hsum
      simp only [hlegR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hsum
      exact ⟨hsubR', hsum, hlegR'⟩
    have hnotC3 : R' ∉ binarySpikeC3 F := (hM.isBase_iff_of_isTransversalLegSet htrR').mp hR'base
    have hPeven : Even (P.1 ∩ Set.range F.legX).ncard := by
      have heq : P.1 ∩ Set.range F.legX = P.1 ∩ (F.legX '' {k : Fin r | k ≠ i₀}) := by
        ext x; simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
        exact ⟨fun ⟨hx, k, hk⟩ ↦ ⟨hx, k, fun h ↦ hx0_1 (h ▸ hk ▸ hx), hk⟩,
          fun ⟨hx, k, _, hk⟩ ↦ ⟨hx, k, hk⟩⟩
      rw [heq]; exact hP.2.2.2.2.2
    have hfin : (P.1 ∩ Set.range F.legX).Finite := htr1.finite.subset inter_subset_left
    have hR'odd : Odd (R' ∩ Set.range F.legX).ncard := by
      rcases hei with rfl | rfl
      · have hfx : f = F.legY i :=
          ((hleg_eq ▸ F.legY_mem_leg i).resolve_left (F.legX_ne_legY i i).symm).symm
        subst hfx
        have heq : R' ∩ Set.range F.legX = (P.1 ∩ Set.range F.legX) \ {F.legX i} := by
          ext x
          simp only [R', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_range]
          refine ⟨fun ⟨hx, k, hk⟩ ↦ ?_, fun ⟨⟨hx1, k, hk⟩, hne⟩ ↦ ⟨Or.inr ⟨hx1, hne⟩, k, hk⟩⟩
          rcases hx with rfl | ⟨hx1, hne⟩
          · exact False.elim (F.legX_ne_legY k i hk)
          · exact ⟨⟨hx1, k, hk⟩, hne⟩
        have h1 := ncard_sdiff_singleton_mem_bin
          (⟨he1, i, rfl⟩ : F.legX i ∈ P.1 ∩ Set.range F.legX) hfin
        rw [← heq] at h1
        obtain ⟨m, hm⟩ := hPeven
        exact ⟨m - 1, by
          have : 0 < (P.1 ∩ Set.range F.legX).ncard :=
            (ncard_pos hfin).mpr ⟨F.legX i, he1, i, rfl⟩
          omega⟩
      · have hfx : f = F.legX i :=
          ((hleg_eq ▸ F.legX_mem_leg i).resolve_left (F.legX_ne_legY i i)).symm
        subst hfx
        have heq : R' ∩ Set.range F.legX = insert (F.legX i) (P.1 ∩ Set.range F.legX) := by
          ext x
          simp only [R', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_range]
          refine ⟨fun ⟨hx, k, hk⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases hx with rfl | ⟨hx1, _⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx1, k, hk⟩
          · rcases hx with rfl | ⟨hx1, k, hk⟩
            · exact ⟨Or.inl rfl, i, rfl⟩
            · exact ⟨Or.inr ⟨hx1, fun h ↦ F.legX_ne_legY k i (hk.trans h)⟩, k, hk⟩
        have hx_not : F.legX i ∉ P.1 ∩ Set.range F.legX := fun ⟨hx1, _⟩ ↦
          ((legX_mem_iff_legY_notMem_of_transversal htr1 i).mp hx1) he1
        rw [heq, ncard_insert_of_notMem hx_not hfin]
        obtain ⟨m, hm⟩ := hPeven
        exact ⟨m, by omega⟩
    exact hnotC3 (mem_binarySpikeC3_iff.mpr ⟨htrR', hR'odd⟩)
  · let B' := insert e (P.2 \ {f})
    have hB'base : (binarySpikeMatroid F hr).IsBase B' := hfM.isBase_snd
    have he' : ∃ e', e' ∈ F.leg i ∧ e' ≠ e := by
      rcases hei with rfl | rfl
      · exact ⟨F.legY i, F.legY_mem_leg i, (F.legX_ne_legY i i).symm⟩
      · exact ⟨F.legX i, F.legX_mem_leg i, F.legX_ne_legY i i⟩
    obtain ⟨e', he'leg, he'ne⟩ := he'
    have he'_not1 : e' ∉ P.1 := fun h ↦ by
      have hsub : {e, e'} ⊆ P.1 ∩ F.leg i := pair_subset ⟨he1, hei⟩ ⟨h, he'leg⟩
      have hle := ncard_le_ncard hsub (htr1.finite.subset inter_subset_left)
      rw [ncard_pair he'ne.symm, htr1.ncard_inter_leg i] at hle
      omega
    have he'2 : e' ∈ P.2 := by
      have he'U : e' ∈ P.1 ∪ P.2 := by
        rw [hP.2.2.2.1]
        exact ⟨F.leg_subset_ground i he'leg,
          fun h ↦ hi0 (F.mem_leg_inj he'leg (h ▸ F.legX_mem_leg i₀))⟩
      exact he'U.resolve_left he'_not1
    have he'f : e' ≠ f := fun h ↦ hij (F.mem_leg_inj he'leg (h ▸ hfj))
    have hleg_sub : F.leg i ⊆ B' := by
      have hleg_eq : F.leg i = {e, e'} :=
        (eq_of_subset_of_ncard_le (pair_subset hei he'leg)
          (by rw [F.ncard_leg, ncard_pair he'ne.symm]) (F.leg_finite i)).symm
      rw [hleg_eq]
      exact pair_subset (mem_insert _ _) (Or.inr ⟨he'2, he'f⟩)
    have hc1_sub : insert F.tip (F.leg i) ⊆ B' :=
      insert_subset (Or.inr ⟨hP.2.1, hft.symm⟩) hleg_sub
    exact (hM.isBase_iff.mp hB'base).1.2.2 _ (Or.inl (Or.inl ⟨i, rfl⟩)) hc1_sub

/-- There exists no strictly monotone exchange sequence between any two distinct colorings in
`IsBinarySpikeEvenColoring F i₀`. -/
theorem not_exists_isStrictlyMonotoneSeq_binarySpikeEvenColoring {F : SpikeFrame α r}
    {i₀ : Fin r} {P₁ P₂ : Set α × Set α} (hr : 3 ≤ r)
    (hP₁ : IsBinarySpikeEvenColoring F i₀ P₁) (hP₂ : IsBinarySpikeEvenColoring F i₀ P₂)
    (hne : P₁ ≠ P₂) :
    ¬ ∃ seq, IsStrictlyMonotoneSeq (binarySpikeMatroid F hr ＼ {F.legX i₀}) P₂ P₁ seq P₂ := by
  rintro ⟨seq, hseq⟩
  cases hseq with
  | nil => exact hne rfl
  | @cons _ _ e f _ _ hf he_diff hf_inter _ =>
    have he_y0 : e ≠ F.legY i₀ := fun h ↦ he_diff.2 (h ▸ hP₂.1)
    have hf_y0 : f ≠ F.legY i₀ := fun h ↦
      hP₁.2.2.1.notMem_of_mem_left hP₁.1 (h ▸ hf_inter.1)
    have he_tip : e ≠ F.tip := fun h ↦
      hP₁.2.2.1.notMem_of_mem_right hP₁.2.1 (h ▸ he_diff.1)
    have hf_tip : f ≠ F.tip := fun h ↦
      hP₂.2.2.1.notMem_of_mem_right hP₂.2.1 (h ▸ hf_inter.2)
    rcases hP₁.mem_pair_of_isFeasibleExchange hr hf with h | h | h | h
    exacts [he_y0 h, hf_y0 h, he_tip h, hf_tip h]

end BinarySpike

/-! ### 2. `K₄` as both a wheel and a tip-deleted spike (Section 6) -/

section K4Isomorphism

/-- Explicit graph isomorphism `SimpleGraph.wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4))` sending the
hub `none` to `3` and rim vertex `some i` to `i.castSucc`. -/
def wheelGraphThreeIsoCompleteFin4 : SimpleGraph.wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun
    | none => 3
    | some i => i.castSucc
  invFun i := if h : i.val < 3 then some ⟨i.val, h⟩ else none
  left_inv := by
    rintro (_ | i)
    · rfl
    · simp [i.isLt]
  right_inv := by
    intro i
    fin_cases i <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · decide
    · fin_cases j <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> decide

@[simp] theorem wheelGraphThreeIsoCompleteFin4_none :
    wheelGraphThreeIsoCompleteFin4 none = (3 : Fin 4) := by
  rw [wheelGraphThreeIsoCompleteFin4]; rfl

@[simp] theorem wheelGraphThreeIsoCompleteFin4_some (i : Fin 3) :
    wheelGraphThreeIsoCompleteFin4 (some i) = i.castSucc := by
  rw [wheelGraphThreeIsoCompleteFin4]; rfl

/-- Bundled matroid isomorphism between `wheelMatroid 3` and
`graphicMatroid (⊤ : SimpleGraph (Fin 4))`. -/
noncomputable def wheelMatroidThreeIsoK4 :
    (wheelMatroid 3).Iso (graphicMatroid (⊤ : SimpleGraph (Fin 4))) :=
  graphicMatroidIso wheelGraphThreeIsoCompleteFin4

/-- Canonical rank-`3` spike frame on `Option (Sym2 (Fin 4))` with tip `none` and the three pairs
of opposite edges of `K₄` as legs: `{s(2, 3), s(0, 1)}`, `{s(0, 2), s(1, 3)}`, and
`{s(0, 3), s(1, 2)}`. -/
def k4SpikeFrame : SpikeFrame (Option (Sym2 (Fin 4))) 3 where
  emb :=
    { toFun := fun
        | none => none
        | some (i, false) =>
            if i.1 = 0 then some s(2, 3) else if i.1 = 1 then some s(0, 2) else some s(0, 3)
        | some (i, true) =>
            if i.1 = 0 then some s(0, 1) else if i.1 = 1 then some s(1, 3) else some s(1, 2)
      inj' := by intro a b h; revert a b h; decide }

@[simp] theorem k4SpikeFrame_tip : k4SpikeFrame.tip = none := by
  rw [k4SpikeFrame, SpikeFrame.tip_def]; rfl

@[simp] theorem k4SpikeFrame_legX_zero : k4SpikeFrame.legX 0 = some s(2, 3) := by
  rw [k4SpikeFrame, SpikeFrame.legX_def]; rfl
@[simp] theorem k4SpikeFrame_legX_one : k4SpikeFrame.legX 1 = some s(0, 2) := by
  rw [k4SpikeFrame, SpikeFrame.legX_def]; rfl
@[simp] theorem k4SpikeFrame_legX_two : k4SpikeFrame.legX 2 = some s(0, 3) := by
  rw [k4SpikeFrame, SpikeFrame.legX_def]; rfl
@[simp] theorem k4SpikeFrame_legY_zero : k4SpikeFrame.legY 0 = some s(0, 1) := by
  rw [k4SpikeFrame, SpikeFrame.legY_def]; rfl
@[simp] theorem k4SpikeFrame_legY_one : k4SpikeFrame.legY 1 = some s(1, 3) := by
  rw [k4SpikeFrame, SpikeFrame.legY_def]; rfl
@[simp] theorem k4SpikeFrame_legY_two : k4SpikeFrame.legY 2 = some s(1, 2) := by
  rw [k4SpikeFrame, SpikeFrame.legY_def]; rfl

private lemma k4_edgeSet_iff_some_mem_ground (e : Sym2 (Fin 4)) :
    e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet ↔
      some e ∈ k4SpikeFrame.ground \ {k4SpikeFrame.tip} := by
  rw [k4SpikeFrame_tip, mem_sdiff, mem_singleton_iff, SpikeFrame.ground_def, mem_range]
  simp only [reduceCtorEq, not_false_eq_true, and_true]
  induction e with
  | h a b =>
    simp only [k4SpikeFrame]
    fin_cases a <;> fin_cases b <;> decide

private lemma k4_indep_iff {I : Set (Sym2 (Fin 4))}
    (hIE : I ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    (graphicMatroid (⊤ : SimpleGraph (Fin 4))).Indep I ↔
      I.ncard ≤ 3 ∧ ∀ a b c : Fin 4,
        a ≠ b → b ≠ c → a ≠ c → ¬ {s(a, b), s(b, c), s(a, c)} ⊆ I := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    (wheelGraphThreeIsoCompleteFin4.connected_iff).mp (SimpleGraph.connected_wheelGraph 3)
  have hrank : (graphicMatroid (⊤ : SimpleGraph (Fin 4))).rank = 3 := by
    rw [graphicMatroid_rank_of_connected hconn, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [graphicMatroid_indep_iff, and_iff_right hIE]
  constructor
  · intro hF
    refine ⟨?_, fun a b c hab hbc hac hsub ↦ ?_⟩
    · have hle : (I.ncard : ℕ∞) ≤ (3 : ℕ) := by
        rw [(Set.toFinite I).cast_ncard_eq, ← hrank,
          (graphicMatroid (⊤ : SimpleGraph (Fin 4))).cast_rank_eq]
        exact Matroid.Indep.encard_le_eRank (graphicMatroid_indep_iff.mpr ⟨hIE, hF⟩)
      exact_mod_cast hle
    · let H := (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).restrict I
      have hl1 : H.IsLink s(a, b) a b :=
        ⟨hsub (mem_insert _ _), rfl, by simpa [SimpleGraph.mem_edgeSet] using hab⟩
      have hl2 : H.IsLink s(b, c) b c :=
        ⟨hsub (Or.inr (mem_insert _ _)), rfl, by simpa [SimpleGraph.mem_edgeSet] using hbc⟩
      have hl3 : H.IsLink s(c, a) c a :=
        ⟨hsub (Or.inr (Or.inr (mem_singleton_iff.mpr Sym2.eq_swap))), rfl,
          by simpa [SimpleGraph.mem_edgeSet] using hac.symm⟩
      let w0 : H.Walk a a := .nil
      let w3 : H.Walk c a := .cons _ hl3 w0
      let w2 : H.Walk b a := .cons _ hl2 w3
      let w1 : H.Walk a a := .cons _ hl1 w2
      have hcyc : w1.IsCycle := by
        rw [Graph.Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · rw [Graph.Walk.isPath_def]; simp [w2, w3, w0, hbc, hab.symm, hac.symm]
        · simp [w2, w3, w0, hab, hbc, hac]
      exact Graph.isForest_def.mp hF w1 hcyc
  · rintro ⟨hcard, hno⟩
    rw [Graph.isForest_def]
    intro u p hp
    let H := (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).restrict I
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ v₁ _ e₁ h₁ p₁ =>
      cases p₁ with
      | nil =>
        have h1' := h₁.2
        rw [Graph.ofSimpleGraph_isLink] at h1'
        exact (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet (h1'.1 ▸ h1'.2)
          (Sym2.mk_isDiag_iff.mpr rfl)
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        cases p₂ with
        | nil =>
          have h1' := h₁.2
          have h2' := h₂.2
          rw [Graph.ofSimpleGraph_isLink] at h1' h2'
          have hnodup := (Graph.Walk.isTrail_def _).mp hp.isTrail
          simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true] at hnodup
          exact hnodup (h1'.1.trans (h2'.1.trans Sym2.eq_swap).symm)
        | @cons _ v₃ _ e₃ h₃ p₃ =>
          cases p₃ with
          | nil =>
            have h1' := h₁.2
            have h2' := h₂.2
            have h3' := h₃.2
            rw [Graph.ofSimpleGraph_isLink] at h1' h2' h3'
            refine hno u v₁ v₂
              (fun h ↦ (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet
                (h1'.1 ▸ h1'.2) (Sym2.mk_isDiag_iff.mpr h))
              (fun h ↦ (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet
                (h2'.1 ▸ h2'.2) (Sym2.mk_isDiag_iff.mpr h))
              (fun h ↦ (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet
                (h3'.1 ▸ h3'.2) (Sym2.mk_isDiag_iff.mpr h.symm)) ?_
            rintro x (rfl | rfl | rfl)
            · exact h1'.1 ▸ h₁.1
            · exact h2'.1 ▸ h₂.1
            · exact (h3'.1.trans Sym2.eq_swap) ▸ h₃.1
          | @cons _ v₄ _ e₄ h₄ p₄ =>
            let q : H.Walk u u := .cons e₁ h₁ (.cons e₂ h₂ (.cons e₃ h₃ (.cons e₄ h₄ p₄)))
            have hnodup := (Graph.Walk.isTrail_def q).mp hp.isTrail
            have hsub : (q.edges.toFinset : Set (Sym2 (Fin 4))) ⊆ I := fun e he ↦
              (q.edges_subset_edgeSet (List.mem_toFinset.mp he)).2
            have hle := ncard_le_ncard hsub (Set.toFinite I)
            rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup] at hle
            simp only [q, Graph.Walk.edges_cons, List.length_cons] at hle
            omega

private lemma k4_transversalSet_eq (b₀ b₁ b₂ : Bool) :
    let b : Fin 3 → Bool := ![b₀, b₁, b₂]
    k4SpikeFrame.transversalSet b =
      { if b₀ then some s(0, 1) else some s(2, 3),
        if b₁ then some s(1, 3) else some s(0, 2),
        if b₂ then some s(1, 2) else some s(0, 3) } := by
  intro b
  ext x
  simp only [SpikeFrame.transversalSet_def, mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; cases b₀ <;> simp [b]
    · right; left; cases b₁ <;> simp [b]
    · right; right; cases b₂ <;> simp [b]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by cases b₀ <;> simp [b]⟩
    · exact ⟨1, by cases b₁ <;> simp [b]⟩
    · exact ⟨2, by cases b₂ <;> simp [b]⟩

private lemma k4_transversalSet_ncard_legX (b₀ b₁ b₂ : Bool) :
    let b : Fin 3 → Bool := ![b₀, b₁, b₂]
    (k4SpikeFrame.transversalSet b ∩ Set.range k4SpikeFrame.legX).ncard =
      (Finset.univ.filter fun i : Fin 3 ↦ b i = false).card := by
  intro b
  rw [inter_range_legX_eq_image, Set.ncard_image_of_injective _ k4SpikeFrame.legX_injective]
  have hset : ({i : Fin 3 | k4SpikeFrame.legX i ∈ k4SpikeFrame.transversalSet b} : Set (Fin 3)) =
      ((Finset.univ.filter fun i : Fin 3 ↦ b i = false) : Set (Fin 3)) := by
    ext i
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      SpikeFrame.transversalSet_def, mem_range]
    constructor
    · rintro ⟨j, hj⟩
      cases hbj : b j
      · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hj
        rw [← k4SpikeFrame.legX_inj.mp hj]; exact hbj
      · simp only [hbj, ↓reduceIte] at hj
        exact False.elim (k4SpikeFrame.legX_ne_legY i j hj.symm)
    · intro hbi; exact ⟨i, by simp [hbi]⟩
  rw [hset, Set.ncard_coe_finset]

private lemma k4_transversalSet_mem_c3 (b₀ b₁ b₂ : Bool)
    (hodd : Odd (Finset.univ.filter
      fun i : Fin 3 ↦ (![b₀, b₁, b₂] : Fin 3 → Bool) i = false).card) :
    k4SpikeFrame.transversalSet ![b₀, b₁, b₂] ∈ binarySpikeC3 k4SpikeFrame := by
  refine mem_binarySpikeC3_iff.mpr
    ⟨k4SpikeFrame.isTransversalLegSet_transversalSet _, ?_⟩
  rw [k4_transversalSet_ncard_legX]
  exact hodd

private lemma binarySpikeC3_k4SpikeFrame_eq :
    binarySpikeC3 k4SpikeFrame =
      { some '' ({s(2, 3), s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))),
        some '' ({s(2, 3), s(1, 3), s(1, 2)} : Set (Sym2 (Fin 4))),
        some '' ({s(0, 1), s(0, 2), s(1, 2)} : Set (Sym2 (Fin 4))),
        some '' ({s(0, 1), s(1, 3), s(0, 3)} : Set (Sym2 (Fin 4))) } := by
  classical
  ext Z
  simp only [mem_binarySpikeC3_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨htr, hodd⟩
    let b : Fin 3 → Bool := fun i ↦ decide (k4SpikeFrame.legY i ∈ Z)
    have hZeq : Z = k4SpikeFrame.transversalSet b := by
      refine eq_of_transversal_legX_iff htr (k4SpikeFrame.isTransversalLegSet_transversalSet b)
        fun i ↦ ?_
      rw [legX_mem_iff_legY_notMem_of_transversal htr i,
        legX_mem_iff_legY_notMem_of_transversal
          (k4SpikeFrame.isTransversalLegSet_transversalSet b) i, not_iff_not]
      simp only [b, SpikeFrame.transversalSet_def, mem_range, decide_eq_true_eq]
      constructor
      · intro hy; exact ⟨i, by simp [hy]⟩
      · rintro ⟨j, hj⟩
        by_cases hbj : k4SpikeFrame.legY j ∈ Z
        · simp only [hbj, ↓reduceIte] at hj
          rwa [← k4SpikeFrame.legY_inj.mp hj]
        · simp only [hbj, ↓reduceIte] at hj
          exact False.elim (k4SpikeFrame.legX_ne_legY j i hj)
    have hb_eq : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
    rw [hb_eq] at hZeq
    rw [hZeq, k4_transversalSet_ncard_legX] at hodd
    rw [hZeq]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
    · left; rw [k4_transversalSet_eq]; simp [image_insert_eq]
    · exfalso; rw [hb0, hb1, hb2] at hodd; exact absurd hodd (by decide)
    · exfalso; rw [hb0, hb1, hb2] at hodd; exact absurd hodd (by decide)
    · right; left; rw [k4_transversalSet_eq]; simp [image_insert_eq]
    · exfalso; rw [hb0, hb1, hb2] at hodd; exact absurd hodd (by decide)
    · right; right; left; rw [k4_transversalSet_eq]; simp [image_insert_eq]
    · right; right; right; rw [k4_transversalSet_eq]; simp [image_insert_eq]
    · exfalso; rw [hb0, hb1, hb2] at hodd; exact absurd hodd (by decide)
  · rintro (rfl | rfl | rfl | rfl)
    · have h := k4_transversalSet_mem_c3 false false false (by decide)
      rw [k4_transversalSet_eq] at h; simpa [image_insert_eq] using mem_binarySpikeC3_iff.mp h
    · have h := k4_transversalSet_mem_c3 false true true (by decide)
      rw [k4_transversalSet_eq] at h; simpa [image_insert_eq] using mem_binarySpikeC3_iff.mp h
    · have h := k4_transversalSet_mem_c3 true false true (by decide)
      rw [k4_transversalSet_eq] at h; simpa [image_insert_eq] using mem_binarySpikeC3_iff.mp h
    · have h := k4_transversalSet_mem_c3 true true false (by decide)
      rw [k4_transversalSet_eq] at h; simpa [image_insert_eq] using mem_binarySpikeC3_iff.mp h

private lemma sym2_fin4_triangle_eq {a b c d : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 (Fin 4))) = {e | ¬ e.IsDiag ∧ d ∉ e} := by
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
      Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
      Finset.card_insert_of_notMem (by simp [hdc.symm]),
      Finset.card_singleton, Fintype.card_fin]
  have mem3 : ∀ z : Fin 4, d ≠ z → z = a ∨ z = b ∨ z = c := fun z hdz ↦ by
    have hz : z ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ z
    simpa [hdz.symm] using hz
  ext e
  induction e with
  | h x y =>
    simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Sym2.mk_isDiag_iff,
      Sym2.mem_iff, not_or]
    constructor
    · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hab, hda, hdb⟩, ⟨hab.symm, hdb, hda⟩]
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hbc, hdb, hdc⟩, ⟨hbc.symm, hdc, hdb⟩]
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hac, hda, hdc⟩, ⟨hac.symm, hdc, hda⟩]
    · rintro ⟨hxy, hxd, hyd⟩
      rcases mem3 x hxd with rfl | rfl | rfl <;> rcases mem3 y hyd with rfl | rfl | rfl
      exacts [absurd rfl hxy, Or.inl rfl, Or.inr (Or.inr rfl),
        Or.inl Sym2.eq_swap, absurd rfl hxy, Or.inr (Or.inl rfl),
        Or.inr (Or.inr Sym2.eq_swap), Or.inr (Or.inl Sym2.eq_swap), absurd rfl hxy]

private lemma k4_triangle_mem_binarySpikeC3 {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    some '' ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 (Fin 4))) ∈ binarySpikeC3 k4SpikeFrame := by
  have hne : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub : Finset.univ ⊆ ({a, b, c} : Finset (Fin 4)) :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_le_three)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨d, hd⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at hd
  rw [sym2_fin4_triangle_eq hab hbc hac hd.1 hd.2.1 hd.2.2, binarySpikeC3_k4SpikeFrame_eq]
  simp only [mem_insert_iff, mem_singleton_iff]
  fin_cases d <;> dsimp only
  · refine Or.inr (Or.inl (congrArg (some '' ·) ?_))
    change {e : Sym2 (Fin 4) | ¬ e.IsDiag ∧ (0 : Fin 4) ∉ e} = _
    rw [(sym2_fin4_triangle_eq (a := 1) (b := 2) (c := 3) (d := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm]
    ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  · refine Or.inl (congrArg (some '' ·) ?_)
    change {e : Sym2 (Fin 4) | ¬ e.IsDiag ∧ (1 : Fin 4) ∉ e} = _
    rw [(sym2_fin4_triangle_eq (a := 0) (b := 2) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm]
    ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  · refine Or.inr (Or.inr (Or.inr (congrArg (some '' ·) ?_)))
    change {e : Sym2 (Fin 4) | ¬ e.IsDiag ∧ (2 : Fin 4) ∉ e} = _
    rw [(sym2_fin4_triangle_eq (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm]
  · refine Or.inr (Or.inr (Or.inl (congrArg (some '' ·) ?_)))
    change {e : Sym2 (Fin 4) | ¬ e.IsDiag ∧ (3 : Fin 4) ∉ e} = _
    rw [(sym2_fin4_triangle_eq (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm]
    ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- Bundled matroid isomorphism between the graphic matroid of `K₄` and the tip-deleted rank-`3`
binary spike `binarySpikeMatroid k4SpikeFrame (by decide : 3 ≤ 3) ＼ {k4SpikeFrame.tip}`. -/
noncomputable def k4IsoDeleteTipBinarySpike :
    (graphicMatroid (⊤ : SimpleGraph (Fin 4))).Iso
      ((binarySpikeMatroid k4SpikeFrame (by decide : 3 ≤ 3)) ＼ {k4SpikeFrame.tip}) :=
  let g : (graphicMatroid (⊤ : SimpleGraph (Fin 4))).E ≃
      ((binarySpikeMatroid k4SpikeFrame (by decide : 3 ≤ 3)) ＼ {k4SpikeFrame.tip}).E :=
    { toFun := fun p ↦ ⟨some p.1, by
        rw [Matroid.delete_ground, binarySpikeMatroid_ground]
        exact (k4_edgeSet_iff_some_mem_ground p.1).mp (by simpa using p.2)⟩
      invFun := fun q ↦ ⟨match q.1 with
        | none => s(0, 0)
        | some e => e, by
        have hq : q.1 ∈ k4SpikeFrame.ground \ {k4SpikeFrame.tip} := by
          simpa using q.2
        rcases hq1 : q.1 with _ | e
        · exact False.elim (hq.2 (hq1.trans k4SpikeFrame_tip.symm))
        · simpa using (k4_edgeSet_iff_some_mem_ground e).mpr
            ⟨hq1 ▸ hq.1, by simp [k4SpikeFrame_tip]⟩⟩
      left_inv := fun p ↦ by ext; rfl
      right_inv := fun q ↦ by
        ext
        have hq : q.1 ∈ k4SpikeFrame.ground \ {k4SpikeFrame.tip} := by
          simpa using q.2
        rcases hq1 : q.1 with _ | e
        · exact False.elim (hq.2 (hq1.trans k4SpikeFrame_tip.symm))
        · simp [hq1] }
  Matroid.Iso.ofForallIndep g fun I ↦ by
    let I₀ : Set (Sym2 (Fin 4)) := (↑) '' I
    have hI₀E : I₀ ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
      rintro _ ⟨p, _, rfl⟩; simpa using p.2
    have hgI : ((↑) '' (g '' I) : Set (Option (Sym2 (Fin 4)))) = some '' I₀ := by
      ext x
      simp only [mem_image, Subtype.exists, I₀]
      constructor
      · rintro ⟨_, _, ⟨p, hpE, hpI, hgp⟩, rfl⟩
        exact ⟨p, ⟨p, hpE, hpI, rfl⟩, congrArg Subtype.val hgp⟩
      · rintro ⟨e, ⟨p, hpE, hpI, rfl⟩, rfl⟩
        exact ⟨some p, (g ⟨p, hpE⟩).2, ⟨p, hpE, hpI, Subtype.ext rfl⟩, rfl⟩
    rw [hgI, k4_indep_iff hI₀E, Matroid.delete_indep_iff, binarySpikeMatroid_indep_iff]
    have hdisj : Disjoint (some '' I₀) {k4SpikeFrame.tip} := by
      rw [k4SpikeFrame_tip, disjoint_singleton_right]
      rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h
    have hsub_g : some '' I₀ ⊆ k4SpikeFrame.ground := by
      rintro _ ⟨e, he, rfl⟩
      exact ((k4_edgeSet_iff_some_mem_ground e).mp (hI₀E he)).1
    have hcard_eq : (some '' I₀).ncard = I₀.ncard :=
      Set.ncard_image_of_injective _ (fun _ _ ↦ Option.some.inj)
    simp only [spikeIndep_def, hsub_g, hcard_eq, hdisj, true_and, and_true]
    constructor
    · rintro ⟨hcard, hno⟩
      refine ⟨hcard, ?_⟩
      rintro C ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | hC3) hsub
      · rcases hsub (mem_insert _ _) with ⟨e, _, he⟩
        rw [k4SpikeFrame_tip] at he; exact Option.some_ne_none _ he
      · have hCcard : (k4SpikeFrame.leg i ∪ k4SpikeFrame.leg j).ncard = 4 := by
          rw [ncard_union_eq (k4SpikeFrame.disjoint_leg hij) (k4SpikeFrame.leg_finite i)
            (k4SpikeFrame.leg_finite j), k4SpikeFrame.ncard_leg, k4SpikeFrame.ncard_leg]
        have hle := ncard_le_ncard hsub ((Set.toFinite I₀).image some)
        rw [hCcard, hcard_eq] at hle; omega
      · rw [binarySpikeC3_k4SpikeFrame_eq] at hC3
        have hpull : ∀ T : Set (Sym2 (Fin 4)), some '' T ⊆ some '' I₀ → T ⊆ I₀ := by
          intro T hT e he
          rcases hT ⟨e, he, rfl⟩ with ⟨e', he', heq⟩
          exact (Option.some.inj heq) ▸ he'
        rcases hC3 with rfl | rfl | rfl | rfl
        · exact hno 2 3 0 (by decide) (by decide) (by decide)
            (fun e he ↦ hpull _ hsub (by
              rcases he with rfl | rfl | rfl
              exacts [Or.inl rfl, Or.inr (Or.inr Sym2.eq_swap), Or.inr (Or.inl Sym2.eq_swap)]))
        · exact hno 2 3 1 (by decide) (by decide) (by decide)
            (fun e he ↦ hpull _ hsub (by
              rcases he with rfl | rfl | rfl
              exacts [Or.inl rfl, Or.inr (Or.inl Sym2.eq_swap), Or.inr (Or.inr Sym2.eq_swap)]))
        · exact hno 0 1 2 (by decide) (by decide) (by decide)
            (fun e he ↦ hpull _ hsub (by
              rcases he with rfl | rfl | rfl
              exacts [Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]))
        · exact hno 0 1 3 (by decide) (by decide) (by decide) (hpull _ hsub)
    · rintro ⟨hcard, hno⟩
      exact ⟨hcard, fun a b c hab hbc hac hsub ↦
        hno _ (Or.inr (k4_triangle_mem_binarySpikeC3 hab hbc hac)) (image_mono hsub)⟩

/-- Bundled matroid isomorphism between `wheelMatroid 3` and the tip-deleted rank-`3` binary
spike `binarySpikeMatroid k4SpikeFrame (by decide : 3 ≤ 3) ＼ {k4SpikeFrame.tip}`. -/
noncomputable def wheelMatroidThreeIsoDeleteTipBinarySpike :
    (wheelMatroid 3).Iso
      ((binarySpikeMatroid k4SpikeFrame (by decide : 3 ≤ 3)) ＼ {k4SpikeFrame.tip}) :=
  wheelMatroidThreeIsoK4.trans k4IsoDeleteTipBinarySpike

end K4Isomorphism

end Papers.arxiv_2211_12750

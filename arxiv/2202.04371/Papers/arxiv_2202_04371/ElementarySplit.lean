module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Truncation

/-!
# Hypergraph Representation of Elementary Split Matroids

This module formalizes the hypergraph characterization of elementary split matroids, their
non-redundant representations, inclusion of paving matroids, cyclic-flat classification in the
non-degenerate regime, closure under truncation, deletion, duality, contraction, minors, and
isomorphisms, and the uniformity of restrictions to and contractions of hyperedges.

## Main declarations

- Hypergraph conditions:
  `HypergraphSplitH1`, `HypergraphSplitH2`, `HypergraphSplitH3`, `HypergraphSplitH4`,
  `IsNonRedundantSplitRep`, together with `_def` and `_iff` lemmas and
  `IsNonRedundantSplitRep.not_subset_of_ne`, `IsNonRedundantSplitRep.injective`.
- Hypergraph matroid construction and rank formulas:
  `elementarySplitOfHypergraph`, `elementarySplitOfHypergraph_ground`,
  `instFiniteElementarySplitOfHypergraph`, `elementarySplitOfHypergraph_indep_iff`,
  `elementarySplitOfHypergraph_eRk_eq`, `elementarySplitOfHypergraph_rk_le_and_eq`,
  `elementarySplitOfHypergraph_rank_eq_of_h2`.
- Elementary split matroids, non-redundant representations, paving inclusion, and cyclic flats:
  `IsElementarySplit`, `isElementarySplit_def`, `IsElementarySplit.finite`,
  `isElementarySplit_elementarySplitOfHypergraph`, `isElementarySplit_unifOn`,
  `isElementarySplit_unif`, `IsElementarySplit.exists_nonRedundantSplitRep`,
  `isPaving_isElementarySplit`, `elementarySplitOfHypergraph_isCyclicFlat_iff`.
- Closure properties and dual non-redundancy:
  `IsElementarySplit.truncation`, `IsElementarySplit.delete`, `HypergraphSplitH1.dual`,
  `HypergraphSplitH2.dual`, `elementarySplitOfHypergraph_dual`, `IsNonRedundantSplitRep.dual`,
  `IsElementarySplit.dual`, `IsElementarySplit.contract`, `IsElementarySplit.isMinor`,
  `IsElementarySplit.iso`, `iso_isElementarySplit_iff`, `isIso_isElementarySplit_iff`.
- Uniformity on hyperedges:
  `elementarySplitOfHypergraph_restrict_eq_unifOn`,
  `elementarySplitOfHypergraph_restrict_isIso_unif`,
  `elementarySplitOfHypergraph_contract_eq_unifOn`,
  `elementarySplitOfHypergraph_contract_isIso_unif`.

## Source correspondence

In `split.tex`:

- , , , :
  `HypergraphSplitH1`, `HypergraphSplitH2`, `HypergraphSplitH3`,
  `HypergraphSplitH4`, `IsNonRedundantSplitRep`.
- : `elementarySplitOfHypergraph`,
  `elementarySplitOfHypergraph_ground`, `elementarySplitOfHypergraph_indep_iff`,
  `elementarySplitOfHypergraph_eRk_eq`, `elementarySplitOfHypergraph_rk_le_and_eq`,
  `elementarySplitOfHypergraph_rank_eq_of_h2`.
- Non-redundant representations, paving inclusion, and cyclic-flat remark (Section 3):
  `IsElementarySplit`, `IsElementarySplit.exists_nonRedundantSplitRep`,
  `isPaving_isElementarySplit`, `elementarySplitOfHypergraph_isCyclicFlat_iff`.
-  and dual non-redundancy remark:
  `IsElementarySplit.truncation`, `IsElementarySplit.delete`,
  `HypergraphSplitH1.dual`, `HypergraphSplitH2.dual`,
  `elementarySplitOfHypergraph_dual`, `IsNonRedundantSplitRep.dual`,
  `IsElementarySplit.dual`, `IsElementarySplit.contract`,
  `IsElementarySplit.isMinor`, `IsElementarySplit.iso`,
  `iso_isElementarySplit_iff`, `isIso_isElementarySplit_iff`.
- : `elementarySplitOfHypergraph_restrict_eq_unifOn`,
  `elementarySplitOfHypergraph_restrict_isIso_unif`,
  `elementarySplitOfHypergraph_contract_eq_unifOn`,
  `elementarySplitOfHypergraph_contract_isIso_unif`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Matroid Set

/-! ### 1. Hypergraph Conditions (H1)–(H4) -/

section HypergraphConditions

variable {α : Type*} {S : Set α} {q : ℕ} {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}

/-- Condition (H1) for a hypergraph split representation on ground set `S`: each hyperedge
`H i` is contained in `S`, `r ≤ S.ncard`, and any two distinct hyperedges satisfy
`(H i ∩ H j).ncard + r ≤ rH i + rH j`. -/
def HypergraphSplitH1 (S : Set α) {q : ℕ} (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) : Prop :=
  (∀ i, H i ⊆ S) ∧ r ≤ S.ncard ∧ ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rH i + rH j

/-- Unfolded definition of `HypergraphSplitH1`. -/
lemma hypergraphSplitH1_def :
    HypergraphSplitH1 S H r rH ↔
      (∀ i, H i ⊆ S) ∧ r ≤ S.ncard ∧ ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rH i + rH j :=
  Iff.rfl

@[simp, grind =]
lemma hypergraphSplitH1_iff :
    HypergraphSplitH1 S H r rH ↔
      (∀ i, H i ⊆ S) ∧ r ≤ S.ncard ∧ ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rH i + rH j :=
  Iff.rfl

/-- Condition (H2) for a hypergraph split representation: `r ≤ (S \ H i).ncard + rH i` for every
hyperedge `H i`, ensuring that the resulting matroid has rank `r`. -/
def HypergraphSplitH2 (S : Set α) {q : ℕ} (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) : Prop :=
  ∀ i, r ≤ (S \ H i).ncard + rH i

/-- Unfolded definition of `HypergraphSplitH2`. -/
lemma hypergraphSplitH2_def :
    HypergraphSplitH2 S H r rH ↔ ∀ i, r ≤ (S \ H i).ncard + rH i := Iff.rfl

@[simp, grind =]
lemma hypergraphSplitH2_iff :
    HypergraphSplitH2 S H r rH ↔ ∀ i, r ≤ (S \ H i).ncard + rH i := Iff.rfl

/-- Condition (H3) for a hypergraph split representation: `rH i + 1 ≤ r` for every hyperedge. -/
def HypergraphSplitH3 {q : ℕ} (r : ℕ) (rH : Fin q → ℕ) : Prop :=
  ∀ i, rH i + 1 ≤ r

/-- Unfolded definition of `HypergraphSplitH3`. -/
lemma hypergraphSplitH3_def :
    HypergraphSplitH3 r rH ↔ ∀ i, rH i + 1 ≤ r := Iff.rfl

@[simp, grind =]
lemma hypergraphSplitH3_iff :
    HypergraphSplitH3 r rH ↔ ∀ i, rH i + 1 ≤ r := Iff.rfl

/-- Condition (H4) for a hypergraph split representation: `rH i + 1 ≤ (H i).ncard` for every
hyperedge. -/
def HypergraphSplitH4 {q : ℕ} (H : Fin q → Set α) (rH : Fin q → ℕ) : Prop :=
  ∀ i, rH i + 1 ≤ (H i).ncard

/-- Unfolded definition of `HypergraphSplitH4`. -/
lemma hypergraphSplitH4_def :
    HypergraphSplitH4 H rH ↔ ∀ i, rH i + 1 ≤ (H i).ncard := Iff.rfl

@[simp, grind =]
lemma hypergraphSplitH4_iff :
    HypergraphSplitH4 H rH ↔ ∀ i, rH i + 1 ≤ (H i).ncard := Iff.rfl

/-- A hypergraph split representation `(S, H, r, rH)` is *non-redundant* if it satisfies all four
conditions (H1)–(H4). -/
def IsNonRedundantSplitRep (S : Set α) {q : ℕ} (H : Fin q → Set α) (r : ℕ)
    (rH : Fin q → ℕ) : Prop :=
  HypergraphSplitH1 S H r rH ∧ HypergraphSplitH2 S H r rH ∧
    HypergraphSplitH3 r rH ∧ HypergraphSplitH4 H rH

/-- Unfolded definition of `IsNonRedundantSplitRep`. -/
lemma isNonRedundantSplitRep_def :
    IsNonRedundantSplitRep S H r rH ↔
      HypergraphSplitH1 S H r rH ∧ HypergraphSplitH2 S H r rH ∧
        HypergraphSplitH3 r rH ∧ HypergraphSplitH4 H rH :=
  Iff.rfl

@[simp, grind =]
lemma isNonRedundantSplitRep_iff :
    IsNonRedundantSplitRep S H r rH ↔
      HypergraphSplitH1 S H r rH ∧ HypergraphSplitH2 S H r rH ∧
        HypergraphSplitH3 r rH ∧ HypergraphSplitH4 H rH :=
  Iff.rfl

/-- In a non-redundant split representation, distinct hyperedges are incomparable under
inclusion. -/
lemma IsNonRedundantSplitRep.not_subset_of_ne (hnr : IsNonRedundantSplitRep S H r rH)
    {i j : Fin q} (hij : i ≠ j) : ¬ H i ⊆ H j := by
  intro hsub
  have h1 := hnr.1.2.2 i j hij
  have h3 := hnr.2.2.1 j
  have h4 := hnr.2.2.2 i
  rw [inter_eq_self_of_subset_left hsub] at h1
  omega

/-- In a non-redundant split representation, the hyperedge indexing `H` is injective. -/
lemma IsNonRedundantSplitRep.injective (hnr : IsNonRedundantSplitRep S H r rH) :
    Function.Injective H := by
  intro i j hEq
  by_contra hij
  exact hnr.not_subset_of_ne hij hEq.subset

end HypergraphConditions

/-! ### 2. Hypergraph Construction and Rank Formula -/

section HypergraphConstruction

variable {α : Type*} {S X Z : Set α} {q : ℕ} {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}

private lemma hypergraphIndep_ncard_le_sdiff_add_of_subset (hS : S.Finite) (hZS : Z ⊆ S)
    {I : Set α} (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i)
    (hIZ : I ⊆ Z) (i : Fin q) :
    I.ncard ≤ (Z \ H i).ncard + rH i := by
  have hIfin : I.Finite := hS.subset hI.1
  have hpart : (I ∩ H i).ncard + (I \ H i).ncard = I.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard I (H i) hIfin
  have hle : (I \ H i).ncard ≤ (Z \ H i).ncard :=
    ncard_le_ncard (sdiff_subset_sdiff_left hIZ) ((hS.subset hZS).sdiff)
  have hi := hI.2.2 i
  omega

private lemma hypergraphIndep_maximal_card (hS : S.Finite)
    (h1 : HypergraphSplitH1 S H r rH) (hZS : Z ⊆ S) {I : Set α}
    (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i) (hIZ : I ⊆ Z)
    (hmax : ∀ z ∈ Z, z ∉ I →
      ¬ (insert z I ⊆ S ∧ (insert z I).ncard ≤ r ∧ ∀ i, (insert z I ∩ H i).ncard ≤ rH i)) :
    I.ncard = min r Z.ncard ∨ ∃ i : Fin q, I.ncard = (Z \ H i).ncard + rH i := by
  have hIfin : I.Finite := hS.subset hI.1
  have hZfin : Z.Finite := hS.subset hZS
  have hI_le_Z : I.ncard ≤ Z.ncard := ncard_le_ncard hIZ hZfin
  by_cases hEq : I.ncard = min r Z.ncard
  · exact Or.inl hEq
  · right
    have hlt_r : I.ncard < r := lt_of_le_of_ne hI.2.1 fun h ↦ hEq (by omega)
    have hlt_Z : I.ncard < Z.ncard := lt_of_le_of_ne hI_le_Z fun h ↦ hEq (by omega)
    have hex_z : ∀ z ∈ Z \ I, ∃ i : Fin q, z ∈ H i ∧ (I ∩ H i).ncard = rH i := by
      intro z hz
      have hnot := hmax z hz.1 hz.2
      have hsub : insert z I ⊆ S := insert_subset (hZS hz.1) hI.1
      have hcard : (insert z I).ncard ≤ r := by
        rw [ncard_insert_of_notMem hz.2 hIfin]; omega
      have hfail : ¬ ∀ i, (insert z I ∩ H i).ncard ≤ rH i := fun hall ↦
        hnot ⟨hsub, hcard, hall⟩
      push Not at hfail
      obtain ⟨i, hi⟩ := hfail
      have hzH : z ∈ H i := by
        by_contra hznot
        have hEq_inter : insert z I ∩ H i = I ∩ H i := by
          ext x; simp only [mem_inter_iff, mem_insert_iff]
          exact ⟨fun ⟨hx, hxH⟩ ↦ ⟨hx.resolve_left (fun h ↦ hznot (h ▸ hxH)), hxH⟩,
            fun ⟨hxI, hxH⟩ ↦ ⟨Or.inr hxI, hxH⟩⟩
        rw [hEq_inter] at hi
        exact hi.not_ge (hI.2.2 i)
      have hEq_inter : insert z I ∩ H i = insert z (I ∩ H i) := by
        ext x; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hx, hxH⟩ ↦ hx.elim Or.inl fun hxI ↦ Or.inr ⟨hxI, hxH⟩,
          fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hzH⟩) fun ⟨hxI, hxH⟩ ↦ ⟨Or.inr hxI, hxH⟩⟩
      have hz_not_inter : z ∉ I ∩ H i := fun h ↦ hz.2 h.1
      rw [hEq_inter, ncard_insert_of_notMem hz_not_inter (hIfin.inter_of_left _)] at hi
      have hle := hI.2.2 i
      exact ⟨i, hzH, by omega⟩
    have hne_sdiff : (Z \ I).Nonempty :=
      sdiff_nonempty.mpr fun hsub ↦ hlt_Z.not_ge (ncard_le_ncard hsub hIfin)
    obtain ⟨z₀, hz₀⟩ := hne_sdiff
    obtain ⟨i₀, _, hi₀_card⟩ := hex_z z₀ hz₀
    refine ⟨i₀, ?_⟩
    have hsub_Hi₀ : Z \ I ⊆ H i₀ := by
      intro z hz
      obtain ⟨i, hzH, hi_card⟩ := hex_z z hz
      by_cases hii₀ : i = i₀
      · rwa [← hii₀]
      · exfalso
        have h1_ij := h1.2.2 i i₀ hii₀
        have hle1 : (I ∩ (H i ∩ H i₀)).ncard ≤ (H i ∩ H i₀).ncard :=
          ncard_le_ncard inter_subset_right ((hS.subset (h1.1 i)).inter_of_left _)
        have hEq_inter : (I ∩ H i) ∩ (I ∩ H i₀) = I ∩ (H i ∩ H i₀) := by
          ext x; simp only [mem_inter_iff]; tauto
        have hEq_union : (I ∩ H i) ∪ (I ∩ H i₀) = I ∩ (H i ∪ H i₀) :=
          (inter_union_distrib_left I (H i) (H i₀)).symm
        have hmod := ncard_union_add_ncard_inter (I ∩ H i) (I ∩ H i₀)
          (hIfin.inter_of_left _) (hIfin.inter_of_left _)
        rw [hEq_union, hEq_inter, hi_card, hi₀_card] at hmod
        have hle_u : (I ∩ (H i ∪ H i₀)).ncard ≤ I.ncard :=
          ncard_le_ncard inter_subset_left hIfin
        omega
    have hEq_sdiff : I \ H i₀ = Z \ H i₀ := by
      refine Subset.antisymm (sdiff_subset_sdiff_left hIZ) fun x hx ↦ ⟨?_, hx.2⟩
      by_contra hxI
      exact hx.2 (hsub_Hi₀ ⟨hx.1, hxI⟩)
    have hpart := ncard_inter_add_ncard_sdiff_eq_ncard I (H i₀) hIfin
    rw [hi₀_card, hEq_sdiff] at hpart
    omega

private lemma hypergraphIndep_aug (hS : S.Finite) (h1 : HypergraphSplitH1 S H r rH)
    {I J : Set α}
    (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i)
    (hJ : J ⊆ S ∧ J.ncard ≤ r ∧ ∀ i, (J ∩ H i).ncard ≤ rH i)
    (hIJ : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧
      (insert e I ⊆ S ∧ (insert e I).ncard ≤ r ∧ ∀ i, (insert e I ∩ H i).ncard ≤ rH i) := by
  by_contra hno
  have hmax : ∀ z ∈ I ∪ J, z ∉ I →
      ¬ (insert z I ⊆ S ∧ (insert z I).ncard ≤ r ∧ ∀ i, (insert z I ∩ H i).ncard ≤ rH i) := by
    intro z hz hzI h
    exact hno ⟨z, hz.resolve_left hzI, hzI, h⟩
  have hZS : I ∪ J ⊆ S := union_subset hI.1 hJ.1
  rcases hypergraphIndep_maximal_card hS h1 hZS hI subset_union_left hmax with hEq | ⟨i, hEq⟩
  · have hJ_le_r : J.ncard ≤ r := hJ.2.1
    have hJ_le_u : J.ncard ≤ (I ∪ J).ncard :=
      ncard_le_ncard subset_union_right (hS.subset hZS)
    omega
  · have hJ_le : J.ncard ≤ ((I ∪ J) \ H i).ncard + rH i :=
      hypergraphIndep_ncard_le_sdiff_add_of_subset hS hZS hJ subset_union_right i
    omega

/-- The elementary split matroid constructed from a finite ground set `S`, a hypergraph
`H : Fin q → Set α`, and integer thresholds `r` and `rH : Fin q → ℕ` satisfying (H1). -/
noncomputable def elementarySplitOfHypergraph {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ)
    (h1 : HypergraphSplitH1 S H r rH) : Matroid α :=
  (IndepMatroid.ofFinite hS (fun X ↦ X ⊆ S ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rH i)
    ⟨empty_subset S, by simp, fun _ ↦ by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, (ncard_le_ncard hIJ (hS.subset hJ.1)).trans hJ.2.1,
      fun i ↦ (ncard_le_ncard (inter_subset_inter_left (H i) hIJ)
        ((hS.subset hJ.1).inter_of_left _)).trans (hJ.2.2 i)⟩)
    (fun _ _ hI hJ hIJ ↦ by exact hypergraphIndep_aug hS h1 hI hJ hIJ)
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `elementarySplitOfHypergraph hS H r rH h1` is `S`. -/
@[simp, grind =]
lemma elementarySplitOfHypergraph_ground {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH) :
    (elementarySplitOfHypergraph hS H r rH h1).E = S := rfl

/-- Every matroid constructed by `elementarySplitOfHypergraph` is finite. -/
instance instFiniteElementarySplitOfHypergraph {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH) :
    (elementarySplitOfHypergraph hS H r rH h1).Finite := ⟨hS⟩

/-- Independence characterization of `elementarySplitOfHypergraph`: a set `X` is independent iff
`X ⊆ S`, `X.ncard ≤ r`, and `(X ∩ H i).ncard ≤ rH i` for every `i`. -/
@[simp, grind =]
lemma elementarySplitOfHypergraph_indep_iff {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH)
    {X : Set α} :
    (elementarySplitOfHypergraph hS H r rH h1).Indep X ↔
      X ⊆ S ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rH i := Iff.rfl

/-- Exact natural-number rank bounds and attainment for `elementarySplitOfHypergraph`: for every
`Z ⊆ S`, the rank `M.rk Z` is bounded by `r`, `Z.ncard`, and `(Z \ H i).ncard + rH i` for all `i`,
and attains at least one of `min r Z.ncard` or `(Z \ H i).ncard + rH i`. -/
theorem elementarySplitOfHypergraph_rk_le_and_eq {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH)
    {Z : Set α} (hZS : Z ⊆ S) :
    (elementarySplitOfHypergraph hS H r rH h1).rk Z ≤ r ∧
      (elementarySplitOfHypergraph hS H r rH h1).rk Z ≤ Z.ncard ∧
      (∀ i, (elementarySplitOfHypergraph hS H r rH h1).rk Z ≤ (Z \ H i).ncard + rH i) ∧
      ((elementarySplitOfHypergraph hS H r rH h1).rk Z = min r Z.ncard ∨
        ∃ i, (elementarySplitOfHypergraph hS H r rH h1).rk Z = (Z \ H i).ncard + rH i) := by
  let M := elementarySplitOfHypergraph hS H r rH h1
  obtain ⟨I, hI⟩ := M.exists_isBasis Z
  have hIind : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i :=
    (elementarySplitOfHypergraph_indep_iff hS H r rH h1).mp hI.indep
  have hIZ : I ⊆ Z := hI.subset
  have hrk : M.rk Z = I.ncard := hI.rk_eq_ncard
  have hmax : ∀ z ∈ Z, z ∉ I →
      ¬ (insert z I ⊆ S ∧ (insert z I).ncard ≤ r ∧ ∀ i, (insert z I ∩ H i).ncard ≤ rH i) := by
    intro z hzZ hzI hins
    have hins' : M.Indep (insert z I) :=
      (elementarySplitOfHypergraph_indep_iff hS H r rH h1).mpr hins
    have hIeq := hI.eq_of_subset_indep hins' (subset_insert z I) (insert_subset hzZ hIZ)
    exact hzI (hIeq ▸ mem_insert z I)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change M.rk Z ≤ r; rw [hrk]; exact hIind.2.1
  · change M.rk Z ≤ Z.ncard; rw [hrk]; exact ncard_le_ncard hIZ (hS.subset hZS)
  · intro i; change M.rk Z ≤ _; rw [hrk]
    exact hypergraphIndep_ncard_le_sdiff_add_of_subset hS hZS hIind hIZ i
  · change M.rk Z = _ ∨ _; rw [hrk]
    exact hypergraphIndep_maximal_card hS h1 hZS hIind hIZ hmax

/-- Extended rank formula for `elementarySplitOfHypergraph`: for `Z ⊆ S`, the rank equals
`min (min r Z.ncard) (⨅ i, (Z \ H i).ncard + rH i)` in `ℕ∞`. -/
theorem elementarySplitOfHypergraph_eRk_eq {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH)
    {Z : Set α} (hZS : Z ⊆ S) :
    ((elementarySplitOfHypergraph hS H r rH h1).rk Z : ℕ∞) =
      min (min (r : ℕ∞) (Z.ncard : ℕ∞))
        (⨅ i : Fin q, (((Z \ H i).ncard + rH i : ℕ) : ℕ∞)) := by
  obtain ⟨hr, hZ, hle, hEq⟩ := elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1 hZS
  refine le_antisymm ?_ ?_
  · refine le_min (le_min (Nat.cast_le.mpr hr) (Nat.cast_le.mpr hZ)) ?_
    exact le_iInf fun i ↦ Nat.cast_le.mpr (hle i)
  · rcases hEq with hEq | ⟨i, hEq⟩
    · refine (min_le_left _ _).trans ?_
      rw [hEq]
      rcases le_total r Z.ncard with h | h
      · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
      · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
    · refine (min_le_right _ _).trans ((iInf_le _ i).trans ?_)
      rw [hEq]

/-- Under condition (H2), the ambient rank of `elementarySplitOfHypergraph hS H r rH h1` equals
`r`. -/
theorem elementarySplitOfHypergraph_rank_eq_of_h2 {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH)
    (h2 : HypergraphSplitH2 S H r rH) :
    (elementarySplitOfHypergraph hS H r rH h1).rank = r := by
  obtain ⟨hr, _, _, hEq⟩ := elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1 Subset.rfl
  have hrk_eq : (elementarySplitOfHypergraph hS H r rH h1).rk S =
      (elementarySplitOfHypergraph hS H r rH h1).rank := rk_ground _
  rw [hrk_eq] at hr hEq
  have h1S : r ≤ S.ncard := h1.2.1
  rcases hEq with hEq | ⟨i, hEq⟩
  · omega
  · have hi := h2 i; omega

end HypergraphConstruction

/-! ### 3. Elementary Split Matroids, Non-Redundancy, Paving Inclusion, and Cyclic Flats -/

section ElementarySplit

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- A matroid `M` is an *elementary split matroid* if it is finite and admits a hypergraph
representation `elementarySplitOfHypergraph hfin.ground_finite H r rH h1` satisfying (H1). -/
def IsElementarySplit (M : Matroid α) : Prop :=
  ∃ (hfin : M.Finite) (q : ℕ) (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ)
    (h1 : HypergraphSplitH1 M.E H r rH),
    M = elementarySplitOfHypergraph hfin.ground_finite H r rH h1

/-- Unfolded definition of `IsElementarySplit`. -/
lemma isElementarySplit_def (M : Matroid α) :
    IsElementarySplit M ↔
      ∃ (hfin : M.Finite) (q : ℕ) (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ)
        (h1 : HypergraphSplitH1 M.E H r rH),
        M = elementarySplitOfHypergraph hfin.ground_finite H r rH h1 := Iff.rfl

/-- Every elementary split matroid is finite. -/
lemma IsElementarySplit.finite (hM : IsElementarySplit M) : M.Finite := hM.1

/-- Every matroid constructed by `elementarySplitOfHypergraph` is elementary split. -/
theorem isElementarySplit_elementarySplitOfHypergraph {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ) (h1 : HypergraphSplitH1 S H r rH) :
    IsElementarySplit (elementarySplitOfHypergraph hS H r rH h1) :=
  ⟨⟨hS⟩, q, H, r, rH, h1, rfl⟩

/-- Every uniform matroid `unifOn E k` on a finite ground set `E` is elementary split. -/
theorem isElementarySplit_unifOn {E : Set α} (hE : E.Finite) (k : ℕ) :
    IsElementarySplit (unifOn E k) := by
  have hfin : (unifOn E k).Finite := ⟨hE⟩
  have h1 : HypergraphSplitH1 (unifOn E k).E (Fin.elim0 : Fin 0 → Set α)
      (min k E.ncard) Fin.elim0 :=
    ⟨fun i ↦ i.elim0, min_le_right _ _, fun i ↦ i.elim0⟩
  refine ⟨hfin, 0, Fin.elim0, min k E.ncard, Fin.elim0, h1, ?_⟩
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [unifOn_ground] at hIE
  rw [unifOn_indep_iff, elementarySplitOfHypergraph_indep_iff, unifOn_ground,
    and_iff_right hIE, and_iff_right hIE]
  have hIfin : I.Finite := hE.subset hIE
  have hI_le_E : I.ncard ≤ E.ncard := ncard_le_ncard hIE hE
  rw [← hIfin.cast_ncard_eq, Nat.cast_le]
  exact ⟨fun h ↦ ⟨le_min h hI_le_E, fun i ↦ i.elim0⟩, fun ⟨h, _⟩ ↦ h.trans (min_le_left _ _)⟩

/-- Every canonical uniform matroid `unif k n` is elementary split. -/
theorem isElementarySplit_unif (k n : ℕ) : IsElementarySplit (unif k n) := by
  rw [unif_def]
  exact isElementarySplit_unifOn finite_univ k

/-- Every elementary split matroid admits a non-redundant hypergraph representation with rank
parameter `M.rank` satisfying (H1)–(H4). -/
theorem IsElementarySplit.exists_nonRedundantSplitRep (hM : IsElementarySplit M) :
    ∃ (q : ℕ) (H : Fin q → Set α) (rH : Fin q → ℕ)
      (hnr : IsNonRedundantSplitRep M.E H M.rank rH),
      M = elementarySplitOfHypergraph hM.finite.ground_finite H M.rank rH hnr.1 := by
  classical
  obtain ⟨hfin, q, H, r, rH, h1, hEq⟩ := hM
  have hS : M.E.Finite := hfin.ground_finite
  have hM_indep : ∀ X, M.Indep X ↔ X ⊆ M.E ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rH i := by
    intro X
    have h := congr_arg (fun K : Matroid α ↦ K.Indep X) hEq
    rw [h, elementarySplitOfHypergraph_indep_iff]
  have hM_rank_eq : M.rank = (elementarySplitOfHypergraph hS H r rH h1).rk M.E := by
    have h := congr_arg Matroid.rank hEq
    rw [h, ← rk_ground, elementarySplitOfHypergraph_ground]
  obtain ⟨hr_le, hS_le, h2', _⟩ :=
    elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1 Subset.rfl
  rw [← hM_rank_eq] at hr_le hS_le h2'
  let keep : Set (Fin q) := {i | rH i + 1 ≤ M.rank ∧ rH i + 1 ≤ (H i).ncard}
  have hkeep_fin : keep.Finite := Set.toFinite keep
  have : Finite keep := hkeep_fin.to_subtype
  let e : Fin keep.ncard ≃ keep := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq])).symm
  let H' : Fin keep.ncard → Set α := fun k ↦ H (e k).1
  let rH' : Fin keep.ncard → ℕ := fun k ↦ rH (e k).1
  have h1' : HypergraphSplitH1 M.E H' M.rank rH' := by
    refine ⟨fun k ↦ h1.1 (e k).1, hS_le, fun i j hij ↦ ?_⟩
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    have h1_ij := h1.2.2 (e i).1 (e j).1 hne
    change (H (e i).1 ∩ H (e j).1).ncard + M.rank ≤ rH (e i).1 + rH (e j).1
    omega
  have h2'' : HypergraphSplitH2 M.E H' M.rank rH' := fun k ↦ h2' (e k).1
  have h3' : HypergraphSplitH3 M.rank rH' := fun k ↦ (e k).2.1
  have h4' : HypergraphSplitH4 H' rH' := fun k ↦ (e k).2.2
  have hnr : IsNonRedundantSplitRep M.E H' M.rank rH' := ⟨h1', h2'', h3', h4'⟩
  refine ⟨keep.ncard, H', rH', hnr, ?_⟩
  refine ext_indep rfl fun X hXE ↦ ?_
  rw [hM_indep, elementarySplitOfHypergraph_indep_iff, and_iff_right hXE, and_iff_right hXE]
  have hXfin : X.Finite := hS.subset hXE
  constructor
  · rintro ⟨hXr, hXH⟩
    have hXind : M.Indep X := (hM_indep X).mpr ⟨hXE, hXr, hXH⟩
    have hXrank : X.ncard ≤ M.rank := by
      rw [← hXind.rk_eq_ncard]; exact M.rk_le_rank X
    exact ⟨hXrank, fun k ↦ hXH (e k).1⟩
  · rintro ⟨hXrank, hXH'⟩
    refine ⟨hXrank.trans hr_le, fun i ↦ ?_⟩
    by_cases hi : i ∈ keep
    · have hk := hXH' (e.symm ⟨i, hi⟩)
      simpa [H', rH'] using hk
    · have hnot : ¬ (rH i + 1 ≤ M.rank ∧ rH i + 1 ≤ (H i).ncard) := hi
      by_cases hA : M.rank ≤ rH i
      · exact (ncard_le_ncard inter_subset_left hXfin).trans (hXrank.trans hA)
      · have hB : (H i).ncard ≤ rH i := by omega
        exact (ncard_le_ncard inter_subset_right (hS.subset (h1.1 i))).trans hB

/-- Every finite paving matroid is an elementary split matroid. -/
theorem isPaving_isElementarySplit [M.Finite] (hP : M.IsPaving) : IsElementarySplit M := by
  classical
  have hS : M.E.Finite := M.ground_finite
  by_cases hr0 : M.rank = 0
  · have hEq : M = unifOn M.E 0 := by
      refine ext_indep rfl fun I hIE ↦ ?_
      rw [unifOn_indep_iff, and_iff_right hIE, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero]
      exact ⟨fun hI ↦ (ncard_eq_zero (hS.subset hIE)).mp
        (by rw [← hI.rk_eq_ncard]; exact Nat.eq_zero_of_le_zero (hr0 ▸ M.rk_le_rank I)),
        fun h ↦ h ▸ M.empty_indep⟩
    rw [hEq]
    exact isElementarySplit_unifOn hS 0
  · let deps : Set (Set α) := {F | M.IsHyperplane F ∧ M.Dep F}
    have hdeps_sub : deps ⊆ powerset M.E := fun F hF ↦ hF.1.subset_ground
    have hdeps_fin : deps.Finite := hS.powerset.subset hdeps_sub
    have : Finite deps := hdeps_fin.to_subtype
    let e : Fin deps.ncard ≃ deps := (Finite.equivFinOfCardEq (by simp)).symm
    let H : Fin deps.ncard → Set α := fun i ↦ (e i).1
    let rH : Fin deps.ncard → ℕ := fun _ ↦ M.rank - 1
    have h1 : HypergraphSplitH1 M.E H M.rank rH := by
      refine ⟨fun i ↦ (e i).2.1.subset_ground, ?_, fun i j hij ↦ ?_⟩
      · rw [← rk_ground]; exact rk_le_ncard hS
      · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
        have hle := hP.ncard_inter_le_rank_sub_two (e i).2.1 (e j).2.1 hne
        change ((e i).1 ∩ (e j).1).ncard + M.rank ≤ (M.rank - 1) + (M.rank - 1)
        omega
    refine ⟨inferInstance, deps.ncard, H, M.rank, rH, h1, ?_⟩
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [elementarySplitOfHypergraph_indep_iff, and_iff_right hIE]
    have hIfin : I.Finite := hS.subset hIE
    constructor
    · intro hI
      have hIcard : I.ncard ≤ M.rank := by rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I
      refine ⟨hIcard, fun i ↦ ?_⟩
      have hrkH : M.rk (H i) + 1 = M.rank :=
        (isHyperplane_iff_rk_add_one_eq_rank.mp (e i).2.1).2
      have hle : (I ∩ H i).ncard ≤ M.rk (H i) := by
        rw [← (hI.subset inter_subset_left).rk_eq_ncard]
        exact M.rk_mono inter_subset_right
      simp only [rH]; omega
    · rintro ⟨hIcard, hIH⟩
      by_cases hlt : I.ncard < M.rank
      · exact hP.indep_of_ncard_lt_rank hIE hIfin hlt
      · have hIeq : I.ncard = M.rank := by omega
        by_contra hnot
        have hD : M.Dep I := (not_indep_iff hIE).mp hnot
        obtain ⟨F, hFhyp, hFdep, hIF⟩ := (hP.dep_iff_exists_isHyperplane hIE hIfin hIeq).mp hD
        have hmem : F ∈ deps := ⟨hFhyp, hFdep⟩
        let i : Fin deps.ncard := e.symm ⟨F, hmem⟩
        have hHi : H i = F := by simp [H, i]
        have hle := hIH i
        rw [hHi, inter_eq_self_of_subset_left hIF, hIeq] at hle
        simp only [rH] at hle
        omega

private lemma elementarySplitOfHypergraph_rk_hyperedge {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    (elementarySplitOfHypergraph hS H r rH hnr.1).rk (H i) = rH i := by
  let M := elementarySplitOfHypergraph hS H r rH hnr.1
  obtain ⟨_, _, hle_all, hEq⟩ :=
    elementarySplitOfHypergraph_rk_le_and_eq hS H r rH hnr.1 (hnr.1.1 i)
  have hupper : M.rk (H i) ≤ rH i := by
    have hi : M.rk (H i) ≤ (H i \ H i).ncard + rH i := hle_all i
    rw [Set.sdiff_self, ncard_empty, zero_add] at hi; exact hi
  have hlower : rH i ≤ M.rk (H i) := by
    rcases hEq with hEq | ⟨j, hEq⟩
    · have hEq' : M.rk (H i) = min r (H i).ncard := hEq
      have := hnr.2.2.1 i; have := hnr.2.2.2 i; omega
    · by_cases hji : j = i
      · subst hji
        have hEq' : M.rk (H j) = (H j \ H j).ncard + rH j := hEq
        rw [Set.sdiff_self, ncard_empty, zero_add] at hEq'; omega
      · have hEq' : M.rk (H i) = (H i \ H j).ncard + rH j := hEq
        have := hnr.1.2.2 i j (Ne.symm hji)
        have := ncard_inter_add_ncard_sdiff_eq_ncard (H i) (H j) (hS.subset (hnr.1.1 i))
        have := hnr.2.2.1 j; have := hnr.2.2.2 i; omega
  exact le_antisymm hupper hlower

private lemma elementarySplitOfHypergraph_indep_of_subset_hyperedge {S : Set α} (hS : S.Finite)
    {q : ℕ} {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) {I : Set α}
    (hIH : I ⊆ H i) (hIcard : I.ncard ≤ rH i) :
    (elementarySplitOfHypergraph hS H r rH hnr.1).Indep I := by
  rw [elementarySplitOfHypergraph_indep_iff]
  refine ⟨hIH.trans (hnr.1.1 i), hIcard.trans (by have := hnr.2.2.1 i; omega), fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji
    exact (ncard_le_ncard inter_subset_left (hS.subset (hIH.trans (hnr.1.1 j)))).trans hIcard
  · have := hnr.1.2.2 i j (Ne.symm hji); have := hnr.2.2.1 i
    have hle : (I ∩ H j).ncard ≤ (H i ∩ H j).ncard :=
      ncard_le_ncard (inter_subset_inter_left (H j) hIH)
        ((hS.subset (hnr.1.1 i)).inter_of_left _)
    omega

private lemma elementarySplitOfHypergraph_isFlat_hyperedge {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    (elementarySplitOfHypergraph hS H r rH hnr.1).IsFlat (H i) := by
  let M := elementarySplitOfHypergraph hS H r rH hnr.1
  have hrk_Hi : M.rk (H i) = rH i := elementarySplitOfHypergraph_rk_hyperedge hS hnr i
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e hecl ↦ by_contra fun heHi ↦ ?_) (M.subset_closure _ (hnr.1.1 i))
  have heS : e ∈ S := M.closure_subset_ground _ hecl
  have hrk_ins : M.rk (insert e (H i)) = rH i := by
    rw [← hrk_Hi]; exact (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heS).mp hecl
  have hsub_le : (rH i : ℕ∞) ≤ (H i).encard := by
    rw [← (hS.subset (hnr.1.1 i)).cast_ncard_eq]
    exact Nat.cast_le.mpr (by have := hnr.2.2.2 i; omega)
  obtain ⟨I, hIHi, hIenc⟩ := exists_subset_encard_eq hsub_le
  have hIfin : I.Finite := (hS.subset (hnr.1.1 i)).subset hIHi
  have hIncard : I.ncard = rH i := by
    rw [← hIfin.cast_ncard_eq, Nat.cast_inj] at hIenc; exact hIenc
  have heI : e ∉ I := fun h ↦ heHi (hIHi h)
  have hins_ind : M.Indep (insert e I) := by
    rw [elementarySplitOfHypergraph_indep_iff]
    refine ⟨insert_subset heS (hIHi.trans (hnr.1.1 i)),
      by rw [ncard_insert_of_notMem heI hIfin, hIncard]; exact hnr.2.2.1 i, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hEq : insert e I ∩ H j = I := by
        ext x; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hx, hxH⟩ ↦ hx.resolve_left (fun h ↦ heHi (h ▸ hxH)),
          fun hxI ↦ ⟨Or.inr hxI, hIHi hxI⟩⟩
      rw [hEq, hIncard]
    · have := hnr.1.2.2 i j (Ne.symm hji); have := hnr.2.2.1 i
      have hsub : insert e I ∩ H j ⊆ insert e (H i ∩ H j) := fun x ⟨hx, hxHj⟩ ↦
        hx.elim (fun h ↦ h ▸ mem_insert _ _) fun hxI ↦ mem_insert_of_mem _ ⟨hIHi hxI, hxHj⟩
      have hle1 := ncard_le_ncard hsub (((hS.subset (hnr.1.1 i)).inter_of_left _).insert e)
      have hle2 := ncard_insert_le e (H i ∩ H j)
      omega
  have hle_rk : (insert e I).ncard ≤ M.rk (insert e (H i)) := by
    rw [← hins_ind.rk_eq_ncard]; exact M.rk_mono (insert_subset_insert hIHi)
  rw [ncard_insert_of_notMem heI hIfin, hIncard, hrk_ins] at hle_rk
  omega

private lemma elementarySplitOfHypergraph_isCyclic_hyperedge {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    (elementarySplitOfHypergraph hS H r rH hnr.1).IsCyclic (H i) := by
  let M := elementarySplitOfHypergraph hS H r rH hnr.1
  rw [isCyclic_iff_subset_cyclicCore]
  refine ⟨hnr.1.1 i, fun e heHi ↦ ?_⟩
  have hsub_le : (rH i : ℕ∞) ≤ (H i \ {e}).encard := by
    rw [← ((hS.subset (hnr.1.1 i)).sdiff).cast_ncard_eq]
    have := ncard_sdiff_singleton_add_one heHi (hS.subset (hnr.1.1 i))
    have := hnr.2.2.2 i
    exact Nat.cast_le.mpr (by omega)
  obtain ⟨I, hIsub, hIenc⟩ := exists_subset_encard_eq hsub_le
  have hIfin : I.Finite := ((hS.subset (hnr.1.1 i)).sdiff).subset hIsub
  have hIncard : I.ncard = rH i := by
    rw [← hIfin.cast_ncard_eq, Nat.cast_inj] at hIenc; exact hIenc
  have heI : e ∉ I := fun h ↦ (hIsub h).2 rfl
  have hCsub : insert e I ⊆ H i := insert_subset heHi (hIsub.trans sdiff_subset)
  have hCcard : (insert e I).ncard = rH i + 1 := by
    rw [ncard_insert_of_notMem heI hIfin, hIncard]
  have hCcirc : M.IsCircuit (insert e I) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff]
    refine ⟨⟨fun hind ↦ ?_, hCsub.trans (hnr.1.1 i)⟩, fun x hx ↦ ?_⟩
    · have hle := (elementarySplitOfHypergraph_indep_iff hS H r rH hnr.1).mp hind |>.2.2 i
      rw [inter_eq_self_of_subset_left hCsub, hCcard] at hle; omega
    · refine elementarySplitOfHypergraph_indep_of_subset_hyperedge hS hnr i
        (sdiff_subset.trans hCsub) ?_
      have := ncard_sdiff_singleton_add_one hx (hIfin.insert e); omega
  exact mem_cyclicCore_iff.mpr ⟨insert e I, hCcirc, hCsub, mem_insert e I⟩

/-- In a non-degenerate non-redundant hypergraph representation (with `1 ≤ q`, `0 < rH i`, and
strict (H2) inequalities `r < (S \ H i).ncard + rH i`), the cyclic flats of
`elementarySplitOfHypergraph hS H r rH hnr.1` are precisely `∅`, `S`, and the hyperedges `H i`,
with ranks `M.rk (H i) = rH i` and `M.rk S = r`. -/
theorem elementarySplitOfHypergraph_isCyclicFlat_iff {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ)
    (hnr : IsNonRedundantSplitRep S H r rH) (hq : 1 ≤ q) (hpos : ∀ i, 0 < rH i)
    (hstrict : ∀ i, r < (S \ H i).ncard + rH i) :
    let M := elementarySplitOfHypergraph hS H r rH hnr.1
    (∀ i, M.rk (H i) = rH i) ∧ M.rk S = r ∧
      ∀ Z, M.IsCyclicFlat Z ↔ Z = ∅ ∨ Z = S ∨ ∃ i, Z = H i := by
  intro M
  have h1 := hnr.1
  have hM_rank : M.rank = r := elementarySplitOfHypergraph_rank_eq_of_h2 hS H r rH h1 hnr.2.1
  have hM_rk_S : M.rk S = r := by rw [show M.rk S = M.rank from rk_ground M, hM_rank]
  have hM_rk_Hi : ∀ i, M.rk (H i) = rH i := elementarySplitOfHypergraph_rk_hyperedge hS hnr
  have hi₀ : Fin q := ⟨0, hq⟩
  have hr_pos : 0 < r := by have := hpos hi₀; have := hnr.2.2.1 hi₀; omega
  have hloopless : M.loops = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he ↦ (singleton_dep.mpr he).not_indep ?_
    rw [elementarySplitOfHypergraph_indep_iff]
    refine ⟨singleton_subset_iff.mpr (M.loops_subset_ground he), by rw [ncard_singleton]; omega,
      fun i ↦ (ncard_le_ncard inter_subset_left (finite_singleton e)).trans
        (by rw [ncard_singleton]; exact hpos i)⟩
  have hcoloopless : M.coloops = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    have heS : e ∈ S := M.coloops_subset_ground he
    have hdel_rk : (M ＼ {e}).rank + 1 = M.rank := IsColoop.deleteElem_rank_add_one_eq he
    have hrk_sdiff : M.rk (S \ {e}) = (M ＼ {e}).rank := by
      rw [← rk_ground, delete_ground, elementarySplitOfHypergraph_ground, delete_rk_eq,
        show (S \ {e}) \ {e} = S \ {e} by tauto_set]
    obtain ⟨_, _, _, hEq⟩ :=
      elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1 (sdiff_subset : S \ {e} ⊆ S)
    have := ncard_sdiff_singleton_add_one heS hS
    have := hstrict hi₀
    have := ncard_sdiff_add_ncard_of_subset (h1.1 hi₀) hS
    have := hnr.2.2.2 hi₀
    rcases hEq with hEq | ⟨i, hEq⟩
    · have hEq' : M.rk (S \ {e}) = min r (S \ {e}).ncard := hEq; omega
    · have hEq' : M.rk (S \ {e}) = ((S \ {e}) \ H i).ncard + rH i := hEq
      have hcard_ge : (S \ H i).ncard ≤ ((S \ {e}) \ H i).ncard + 1 := by
        rw [show (S \ {e}) \ H i = (S \ H i) \ {e} by tauto_set]
        by_cases heHi : e ∈ S \ H i
        · rw [ncard_sdiff_singleton_add_one heHi hS.sdiff]
        · rw [sdiff_singleton_eq_self heHi]; omega
      have := hstrict i; omega
  refine ⟨hM_rk_Hi, hM_rk_S, fun Z ↦ ⟨fun hZ ↦ ?_, ?_⟩⟩
  · have hZS : Z ⊆ S := hZ.subset_ground
    by_cases hZ0 : Z = ∅
    · exact Or.inl hZ0
    · by_cases hZS_eq : Z = S
      · exact Or.inr (Or.inl hZS_eq)
      · right; right
        have hZfin : Z.Finite := hS.subset hZS
        have hdepZ : ¬ M.Indep Z := fun hZind ↦ by
          obtain ⟨e, heZ⟩ := nonempty_iff_ne_empty.mpr hZ0
          rw [← hZ.isCyclic.cyclicCore_eq, mem_cyclicCore_iff] at heZ
          obtain ⟨C, hC, hCZ, _⟩ := heZ
          exact hC.not_indep (hZind.subset hCZ)
        have hrk_lt_r : M.rk Z < r := by
          refine lt_of_le_of_ne (by rw [← hM_rank]; exact M.rk_le_rank Z) fun hEq ↦ hZS_eq ?_
          obtain ⟨e, heS, heZ⟩ := exists_of_ssubset (hZS.ssubset_of_ne hZS_eq)
          have hrk_ins : M.rk (insert e Z) = M.rk Z := by
            have := M.rk_mono (subset_insert e Z)
            have : M.rk (insert e Z) ≤ r := hM_rank ▸ M.rk_le_rank (insert e Z)
            omega
          have hecl := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heS).mpr hrk_ins
          exact False.elim (heZ (hZ.isFlat.closure ▸ hecl))
        have hrk_lt_Z : M.rk Z < Z.ncard := by
          refine lt_of_le_of_ne (rk_le_ncard hZfin) fun hEq ↦ hdepZ ?_
          rw [← nullity_eq_zero_iff_indep hZS hZfin, nullity_def,
            elementarySplitOfHypergraph_ground, inter_eq_self_of_subset_left hZS, hEq, Nat.sub_self]
        obtain ⟨_, _, _, hEq⟩ := elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1 hZS
        rcases hEq with hEq | ⟨i, hEq⟩
        · have hEq' : M.rk Z = min r Z.ncard := hEq; omega
        · have hEq' : M.rk Z = (Z \ H i).ncard + rH i := hEq
          have hZ_sub_Hi : Z ⊆ H i := fun e heZ ↦ by_contra fun heHi ↦ by
            have hcard_sdiff : ((Z \ {e}) \ H i).ncard + 1 = (Z \ H i).ncard := by
              rw [show (Z \ {e}) \ H i = (Z \ H i) \ {e} by tauto_set]
              exact ncard_sdiff_singleton_add_one ⟨heZ, heHi⟩ hZfin.sdiff
            have hrk_del : M.rk (Z \ {e}) < M.rk Z := by
              obtain ⟨_, _, hle_all, _⟩ :=
                elementarySplitOfHypergraph_rk_le_and_eq hS H r rH h1
                  (sdiff_subset.trans hZS : Z \ {e} ⊆ S)
              have : M.rk (Z \ {e}) ≤ ((Z \ {e}) \ H i).ncard + rH i := hle_all i
              omega
            have he_notcl : e ∉ M.closure (Z \ {e}) := fun hcl ↦ by
              have hEq_rk := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hZS heZ)).mp hcl
              rw [insert_sdiff_singleton, insert_eq_of_mem heZ] at hEq_rk; omega
            rw [← hZ.isCyclic.cyclicCore_eq, mem_cyclicCore_iff] at heZ
            obtain ⟨C, hC, hCZ, heC⟩ := heZ
            exact he_notcl (M.closure_subset_closure (sdiff_subset_sdiff_left hCZ)
              ((hC : M.IsCircuit C).mem_closure_sdiff_singleton_of_mem heC))
          refine ⟨i, Subset.antisymm hZ_sub_Hi fun e heHi ↦ ?_⟩
          have hZ_rk : M.rk Z = rH i := by
            rw [hEq', sdiff_eq_empty.mpr hZ_sub_Hi, ncard_empty, zero_add]
          have hecl : e ∈ M.closure Z := by
            rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (h1.1 i heHi)]
            have := M.rk_mono (subset_insert e Z)
            have : M.rk (insert e Z) ≤ rH i :=
              hM_rk_Hi i ▸ M.rk_mono (insert_subset heHi hZ_sub_Hi)
            omega
          rwa [hZ.isFlat.closure] at hecl
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · rw [← hloopless]; exact M.isCyclicFlat_loops
    · have hEq : M.E \ M.coloops = Z := by
        rw [hcoloopless, sdiff_empty, elementarySplitOfHypergraph_ground]
      rw [← hEq]; exact M.isCyclicFlat_sdiff_coloops
    · exact ⟨elementarySplitOfHypergraph_isFlat_hyperedge hS hnr i,
        elementarySplitOfHypergraph_isCyclic_hyperedge hS hnr i⟩

end ElementarySplit

/-! ### 4. Closure under Truncation, Deletion, Duality, Contraction, Minors, and Isomorphisms -/

section ClosureProperties

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The class of elementary split matroids is closed under rank-`k` truncation. -/
theorem IsElementarySplit.truncation (hM : IsElementarySplit M) (k : ℕ) :
    IsElementarySplit (M.truncation k) := by
  obtain ⟨hfin, q, H, r, rH, h1, hEq⟩ := hM
  have hS : M.E.Finite := hfin.ground_finite
  have hM_indep : ∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i := by
    intro I
    have h := congr_arg (fun K : Matroid α ↦ K.Indep I) hEq
    rw [h, elementarySplitOfHypergraph_indep_iff]
  by_cases hkr : k < r
  · have hfin_t : (M.truncation k).Finite := ⟨hS⟩
    have h1' : HypergraphSplitH1 (M.truncation k).E H k rH :=
      ⟨h1.1, (le_of_lt hkr).trans h1.2.1, fun i j hij ↦ by
        have := h1.2.2 i j hij; omega⟩
    refine ⟨hfin_t, q, H, k, rH, h1', ?_⟩
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [truncation_ground] at hIE
    rw [truncation_indep_iff, hM_indep, elementarySplitOfHypergraph_indep_iff, truncation_ground]
    have hIfin : I.Finite := hS.subset hIE
    rw [← hIfin.cast_ncard_eq, Nat.cast_le]
    exact ⟨fun ⟨⟨h1I, _, h3I⟩, hIk⟩ ↦ ⟨h1I, hIk, h3I⟩,
      fun ⟨h1I, hIk, h3I⟩ ↦ ⟨⟨h1I, hIk.trans (le_of_lt hkr), h3I⟩, hIk⟩⟩
  · have hEq_trunc : M.truncation k = M := by
      refine ext_indep rfl fun I hIE ↦ ?_
      rw [truncation_ground] at hIE
      rw [truncation_indep_iff, and_iff_left_iff_imp]
      intro hI
      have hI' := (hM_indep I).mp hI
      rw [← (hS.subset hIE).cast_ncard_eq, Nat.cast_le]
      omega
    rw [hEq_trunc]
    exact ⟨hfin, q, H, r, rH, h1, hEq⟩

/-- The class of elementary split matroids is closed under deletion. -/
theorem IsElementarySplit.delete (hM : IsElementarySplit M) (Z : Set α) :
    IsElementarySplit (M ＼ Z) := by
  obtain ⟨hfin, q, H, r, rH, h1, hEq⟩ := hM
  have hS : M.E.Finite := hfin.ground_finite
  have hSZ : (M.E \ Z).Finite := hS.sdiff
  have hM_indep : ∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rH i := by
    intro I
    have h := congr_arg (fun K : Matroid α ↦ K.Indep I) hEq
    rw [h, elementarySplitOfHypergraph_indep_iff]
  let r' : ℕ := min r (M.E \ Z).ncard
  let H' : Fin q → Set α := fun i ↦ H i \ Z
  have hfin_d : (M ＼ Z).Finite := ⟨hSZ⟩
  have h1' : HypergraphSplitH1 (M ＼ Z).E H' r' rH := by
    refine ⟨fun i ↦ sdiff_subset_sdiff_left (h1.1 i), min_le_right _ _, fun i j hij ↦ ?_⟩
    have h1_ij := h1.2.2 i j hij
    have hsub : H' i ∩ H' j ⊆ H i ∩ H j :=
      inter_subset_inter sdiff_subset sdiff_subset
    have hle : (H' i ∩ H' j).ncard ≤ (H i ∩ H j).ncard :=
      ncard_le_ncard hsub ((hS.subset (h1.1 i)).inter_of_left _)
    have hr'_le : r' ≤ r := min_le_left _ _
    omega
  refine ⟨hfin_d, q, H', r', rH, h1', ?_⟩
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [delete_ground] at hIE
  rw [delete_indep_iff, hM_indep, elementarySplitOfHypergraph_indep_iff, delete_ground]
  have hdisj : Disjoint I Z := disjoint_sdiff_left.mono_left hIE
  have hIS : I ⊆ M.E := hIE.trans sdiff_subset
  have hI_le_SZ : I.ncard ≤ (M.E \ Z).ncard := ncard_le_ncard hIE hSZ
  have hinter : ∀ i, I ∩ H' i = I ∩ H i := fun i ↦ by
    ext x; simp only [H', mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hxI, hxH, _⟩ ↦ ⟨hxI, hxH⟩,
      fun ⟨hxI, hxH⟩ ↦ ⟨hxI, hxH, fun hxZ ↦ hdisj.ne_of_mem hxI hxZ rfl⟩⟩
  simp_rw [hinter]
  refine ⟨fun ⟨⟨_, hIr, hIH⟩, _⟩ ↦ ⟨hIE, le_min hIr hI_le_SZ, hIH⟩,
    fun ⟨_, hIr', hIH⟩ ↦ ⟨⟨hIS, hIr'.trans (min_le_left _ _), hIH⟩, hdisj⟩⟩

/-- Dual condition (H1): if `(S, H, r, rH)` satisfies (H1) and (H2) on a finite ground set `S`,
then `(S, fun i ↦ S \ H i, S.ncard - r, fun i ↦ (S \ H i).ncard + rH i - r)` satisfies (H1). -/
lemma HypergraphSplitH1.dual {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (h1 : HypergraphSplitH1 S H r rH) (h2 : HypergraphSplitH2 S H r rH) :
    HypergraphSplitH1 S (fun i ↦ S \ H i) (S.ncard - r) (fun i ↦ (S \ H i).ncard + rH i - r) := by
  refine ⟨fun _ ↦ sdiff_subset, Nat.sub_le _ _, fun i j hij ↦ ?_⟩
  dsimp only
  have h1_ij := h1.2.2 i j hij
  have h1_r := h1.2.1
  have h2_i := h2 i
  have h2_j := h2 j
  have hHi_fin : (H i).Finite := hS.subset (h1.1 i)
  have hHj_fin : (H j).Finite := hS.subset (h1.1 j)
  have hpart_i := ncard_sdiff_add_ncard_of_subset (h1.1 i) hS
  have hpart_j := ncard_sdiff_add_ncard_of_subset (h1.1 j) hS
  have hEq_inter : (S \ H i) ∩ (S \ H j) = S \ (H i ∪ H j) := by tauto_set
  have hpart_u := ncard_sdiff_add_ncard_of_subset (union_subset (h1.1 i) (h1.1 j)) hS
  have hmod := ncard_union_add_ncard_inter (H i) (H j) hHi_fin hHj_fin
  rw [hEq_inter]
  omega

/-- Dual condition (H2): if `(S, H, r, rH)` satisfies (H1) and (H2) on a finite ground set `S`,
then `(S, fun i ↦ S \ H i, S.ncard - r, fun i ↦ (S \ H i).ncard + rH i - r)` satisfies (H2). -/
lemma HypergraphSplitH2.dual {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (h1 : HypergraphSplitH1 S H r rH) (h2 : HypergraphSplitH2 S H r rH) :
    HypergraphSplitH2 S (fun i ↦ S \ H i) (S.ncard - r) (fun i ↦ (S \ H i).ncard + rH i - r) := by
  intro i
  dsimp only
  rw [sdiff_sdiff_cancel_left (h1.1 i)]
  have hpart := ncard_sdiff_add_ncard_of_subset (h1.1 i) hS
  have h2_i := h2 i
  have h1_r := h1.2.1
  omega

private lemma dual_inter_sdiff_iff {S B Hi : Set α} (hS : S.Finite) (hBS : B ⊆ S) (hHiS : Hi ⊆ S)
    {r rHi : ℕ} (h2_i : r ≤ (S \ Hi).ncard + rHi) (hSBc : (S \ B).ncard = r) :
    ((S \ B) ∩ Hi).ncard ≤ rHi ↔ (B ∩ (S \ Hi)).ncard ≤ (S \ Hi).ncard + rHi - r := by
  have hBfin : B.Finite := hS.subset hBS
  have hSBfin : (S \ B).Finite := hS.sdiff
  have hpart_B := ncard_sdiff_add_ncard_of_subset hBS hS
  have hpart_BH : (B ∩ (S \ Hi)).ncard + (B ∩ Hi).ncard = B.ncard := by
    rw [← ncard_union_eq (disjoint_of_subset_right inter_subset_right
      (disjoint_of_subset_left inter_subset_right disjoint_sdiff_left))
      (hBfin.inter_of_left _) (hBfin.inter_of_left _)]
    congr 1; ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hxB, _⟩ ↦ hxB) (fun ⟨hxB, _⟩ ↦ hxB),
      fun hxB ↦ by by_cases hxH : x ∈ Hi <;> [exact Or.inr ⟨hxB, hxH⟩;
        exact Or.inl ⟨hxB, hBS hxB, hxH⟩]⟩
  have hpart_Hi : (B ∩ Hi).ncard + ((S \ B) ∩ Hi).ncard = Hi.ncard := by
    rw [← ncard_union_eq (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left disjoint_sdiff_right))
      (hBfin.inter_of_left _) (hSBfin.inter_of_left _)]
    congr 1; ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hxH⟩ ↦ hxH) (fun ⟨_, hxH⟩ ↦ hxH),
      fun hxH ↦ by by_cases hxB : x ∈ B <;> [exact Or.inl ⟨hxB, hxH⟩;
        exact Or.inr ⟨⟨hHiS hxH, hxB⟩, hxH⟩]⟩
  have hpart_S := ncard_sdiff_add_ncard_of_subset hHiS hS
  omega

/-- Dual hypergraph representation of an elementary split matroid satisfying (H1) and (H2):
`(elementarySplitOfHypergraph hS H r rH h1)✶` is the elementary split matroid defined by
`H_i ↦ S \ H_i`, `r ↦ S.ncard - r`, and `rH_i ↦ (S \ H_i).ncard + rH_i - r`. -/
theorem elementarySplitOfHypergraph_dual {S : Set α} (hS : S.Finite) {q : ℕ}
    (H : Fin q → Set α) (r : ℕ) (rH : Fin q → ℕ)
    (h1 : HypergraphSplitH1 S H r rH) (h2 : HypergraphSplitH2 S H r rH) :
    (elementarySplitOfHypergraph hS H r rH h1)✶ =
      elementarySplitOfHypergraph hS (fun i ↦ S \ H i) (S.ncard - r)
        (fun i ↦ (S \ H i).ncard + rH i - r) (h1.dual hS h2) := by
  let M := elementarySplitOfHypergraph hS H r rH h1
  let h1d := h1.dual hS h2
  let h2d := h2.dual hS h1
  let Md := elementarySplitOfHypergraph hS (fun i ↦ S \ H i) (S.ncard - r)
    (fun i ↦ (S \ H i).ncard + rH i - r) h1d
  have hM_rank : M.rank = r := elementarySplitOfHypergraph_rank_eq_of_h2 hS H r rH h1 h2
  have hMd_rank : Md.rank = S.ncard - r :=
    elementarySplitOfHypergraph_rank_eq_of_h2 hS _ _ _ h1d h2d
  refine ext_isBase rfl fun B hBS ↦ ?_
  rw [dual_ground, elementarySplitOfHypergraph_ground] at hBS
  rw [dual_isBase_iff hBS, elementarySplitOfHypergraph_ground]
  have hBfin : B.Finite := hS.subset hBS
  have hSBfin : (S \ B).Finite := hS.sdiff
  have hpart_B := ncard_sdiff_add_ncard_of_subset hBS hS
  have h1_r := h1.2.1
  have hbase_M : M.IsBase (S \ B) ↔ (S \ B).ncard = r ∧ ∀ i, ((S \ B) ∩ H i).ncard ≤ rH i := by
    refine ⟨fun hB ↦ ⟨hM_rank ▸ hB.ncard_eq_rank,
      ((elementarySplitOfHypergraph_indep_iff hS H r rH h1).mp hB.indep).2.2⟩,
      fun ⟨hcard, hHi⟩ ↦ ?_⟩
    have hind : M.Indep (S \ B) :=
      (elementarySplitOfHypergraph_indep_iff hS H r rH h1).mpr ⟨sdiff_subset, hcard.le, hHi⟩
    refine hind.isBase_of_eRk_ge hSBfin ?_
    rw [hind.eRk_eq_encard, ← hSBfin.cast_ncard_eq, hcard, ← M.cast_rank_eq, hM_rank]
  have hbase_Md : Md.IsBase B ↔ B.ncard = S.ncard - r ∧
      ∀ i, (B ∩ (S \ H i)).ncard ≤ (S \ H i).ncard + rH i - r := by
    refine ⟨fun hB ↦ ⟨hMd_rank ▸ hB.ncard_eq_rank,
      ((elementarySplitOfHypergraph_indep_iff hS _ _ _ h1d).mp hB.indep).2.2⟩,
      fun ⟨hcard, hHi⟩ ↦ ?_⟩
    have hind : Md.Indep B :=
      (elementarySplitOfHypergraph_indep_iff hS _ _ _ h1d).mpr ⟨hBS, hcard.le, hHi⟩
    refine hind.isBase_of_eRk_ge hBfin ?_
    rw [hind.eRk_eq_encard, ← hBfin.cast_ncard_eq, hcard, ← Md.cast_rank_eq, hMd_rank]
  rw [hbase_M, hbase_Md]
  have hcard_iff : (S \ B).ncard = r ↔ B.ncard = S.ncard - r := by omega
  refine ⟨fun ⟨hSBc, hSBh⟩ ↦ ⟨hcard_iff.mp hSBc,
      fun i ↦ (dual_inter_sdiff_iff hS hBS (h1.1 i) (h2 i) hSBc).mp (hSBh i)⟩,
    fun ⟨hBc, hBh⟩ ↦ ⟨hcard_iff.mpr hBc,
      fun i ↦ (dual_inter_sdiff_iff hS hBS (h1.1 i) (h2 i) (hcard_iff.mpr hBc)).mpr (hBh i)⟩⟩

/-- The dual hypergraph representation of a non-redundant split representation is again
non-redundant. -/
theorem IsNonRedundantSplitRep.dual {S : Set α} (hS : S.Finite) {q : ℕ}
    {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}
    (hnr : IsNonRedundantSplitRep S H r rH) :
    IsNonRedundantSplitRep S (fun i ↦ S \ H i) (S.ncard - r)
      (fun i ↦ (S \ H i).ncard + rH i - r) := by
  refine ⟨hnr.1.dual hS hnr.2.1, hnr.2.1.dual hS hnr.1, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    have hpart := ncard_sdiff_add_ncard_of_subset (hnr.1.1 i) hS
    have h1_r := hnr.1.2.1
    have h2_i := hnr.2.1 i
    have h4_i := hnr.2.2.2 i
    omega
  · dsimp only
    have h2_i := hnr.2.1 i
    have h3_i := hnr.2.2.1 i
    omega

/-- The class of elementary split matroids is closed under duality. -/
theorem IsElementarySplit.dual (hM : IsElementarySplit M) : IsElementarySplit M✶ := by
  obtain ⟨q, H, rH, hnr, hEq⟩ := hM.exists_nonRedundantSplitRep
  have hS : M.E.Finite := hM.finite.ground_finite
  rw [hEq, elementarySplitOfHypergraph_dual hS H M.rank rH hnr.1 hnr.2.1]
  exact isElementarySplit_elementarySplitOfHypergraph hS _ _ _ _

/-- The class of elementary split matroids is closed under contraction. -/
theorem IsElementarySplit.contract (hM : IsElementarySplit M) (Z : Set α) :
    IsElementarySplit (M ／ Z) := by
  rw [← dual_delete_dual]
  exact (hM.dual.delete Z).dual

/-- The class of elementary split matroids is minor-closed. -/
theorem IsElementarySplit.isMinor (hM : IsElementarySplit M) {N : Matroid α}
    (hNM : N ≤m M) : IsElementarySplit N := by
  obtain ⟨C, D, _, _, _, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  exact (hM.contract C).delete D

/-- Elementary split matroids are preserved under bundled matroid isomorphisms. -/
theorem IsElementarySplit.iso (hM : IsElementarySplit M) (e : M.Iso N) :
    IsElementarySplit N := by
  obtain ⟨hfin, q, H, r, rH, h1, hEq⟩ := hM
  have hS : M.E.Finite := hfin.ground_finite
  have hM_indep : ∀ X, M.Indep X ↔ X ⊆ M.E ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rH i := by
    intro X
    have h := congr_arg (fun K : Matroid α ↦ K.Indep X) hEq
    rw [h, elementarySplitOfHypergraph_indep_iff]
  have hNE : N.E.Finite := by
    have hEq_im : e.image M.E = N.E := e.image_ground
    rw [← hEq_im]
    exact ((hS.preimage (Subtype.val_injective.injOn)).image _).image _
  let H' : Fin q → Set β := fun i ↦ e.image (H i)
  have h1' : HypergraphSplitH1 N.E H' r rH := by
    refine ⟨fun i ↦ e.image_subset_ground (H i), ?_, fun i j hij ↦ ?_⟩
    · rw [← e.image_ground, e.ncard_image Subset.rfl]; exact h1.2.1
    · rw [← e.image_inter, e.ncard_image (inter_subset_left.trans (h1.1 i))]
      exact h1.2.2 i j hij
  refine ⟨⟨hNE⟩, q, H', r, rH, h1', ?_⟩
  refine ext_indep rfl fun Y hYE ↦ ?_
  rw [elementarySplitOfHypergraph_indep_iff, and_iff_right hYE]
  have hX_sub : e.symm.image Y ⊆ M.E := e.symm.image_subset_ground Y
  have hY_eq : e.image (e.symm.image Y) = Y := e.image_symm_image hYE
  rw [← hY_eq, e.indep_image_iff hX_sub, hM_indep, and_iff_right hX_sub, e.ncard_image hX_sub]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← e.image_inter, e.ncard_image (inter_subset_left.trans hX_sub)]

/-- Bundled matroid isomorphisms preserve and reflect `IsElementarySplit`. -/
theorem iso_isElementarySplit_iff (e : M.Iso N) :
    IsElementarySplit M ↔ IsElementarySplit N :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Propositional matroid isomorphism `IsIso` preserves and reflects `IsElementarySplit`. -/
theorem isIso_isElementarySplit_iff (h : M.IsIso N) :
    IsElementarySplit M ↔ IsElementarySplit N :=
  let ⟨e⟩ := h; iso_isElementarySplit_iff e

end ClosureProperties

/-! ### 5. Uniformity of Restrictions and Contractions on Hyperedges -/

section UniformHyperedges

variable {α : Type*} {S : Set α} {q : ℕ} {H : Fin q → Set α} {r : ℕ} {rH : Fin q → ℕ}

private lemma unifOn_isIso_unif {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  classical
  have : Finite (unifOn E k).E := hE.to_subtype
  let f : (unifOn E k).E ≃ (unif k E.ncard).E :=
    (Finite.equivFinOfCardEq (by rw [unifOn_ground, Nat.card_coe_set_eq])).trans
      (Equiv.Set.univ (Fin E.ncard)).symm
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  have hcard : (((↑) '' (f '' I) : Set (Fin E.ncard))).encard =
      (((↑) '' I : Set α)).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  rw [unifOn_indep_iff, unif_indep_iff, hcard, and_iff_right hsub]

/-- In a non-redundant hypergraph representation, restricting the elementary split matroid to any
hyperedge `H i` produces the uniform matroid `unifOn (H i) (rH i)`. -/
theorem elementarySplitOfHypergraph_restrict_eq_unifOn (hS : S.Finite)
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    (elementarySplitOfHypergraph hS H r rH hnr.1) ↾ H i = unifOn (H i) (rH i) := by
  have h1 := hnr.1
  have h3 := hnr.2.2.1
  refine ext_indep rfl fun X hXHi ↦ ?_
  rw [restrict_ground_eq] at hXHi
  rw [restrict_indep_iff, elementarySplitOfHypergraph_indep_iff, unifOn_indep_iff,
    and_iff_left hXHi, and_iff_right hXHi]
  have hXfin : X.Finite := (hS.subset (h1.1 i)).subset hXHi
  rw [← hXfin.cast_ncard_eq, Nat.cast_le]
  constructor
  · rintro ⟨_, _, hXH⟩
    have hi := hXH i
    rwa [inter_eq_self_of_subset_left hXHi] at hi
  · intro hXcard
    refine ⟨hXHi.trans (h1.1 i), hXcard.trans (by have := h3 i; omega), fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; rwa [inter_eq_self_of_subset_left hXHi]
    · have h1_ij := h1.2.2 i j (Ne.symm hji)
      have h3i := h3 i
      have hle : (X ∩ H j).ncard ≤ (H i ∩ H j).ncard :=
        ncard_le_ncard (inter_subset_inter_left (H j) hXHi)
          ((hS.subset (h1.1 i)).inter_of_left _)
      omega

/-- In a non-redundant hypergraph representation, the restriction to `H i` is isomorphic to the
uniform matroid `unif (rH i) (H i).ncard`. -/
theorem elementarySplitOfHypergraph_restrict_isIso_unif (hS : S.Finite)
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    ((elementarySplitOfHypergraph hS H r rH hnr.1) ↾ H i).IsIso (unif (rH i) (H i).ncard) := by
  rw [elementarySplitOfHypergraph_restrict_eq_unifOn hS hnr i]
  exact unifOn_isIso_unif (hS.subset (hnr.1.1 i)) (rH i)

/-- In a non-redundant hypergraph representation, contracting any hyperedge `H i` produces the
uniform matroid `unifOn (S \ H i) (r - rH i)`. -/
theorem elementarySplitOfHypergraph_contract_eq_unifOn (hS : S.Finite)
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    (elementarySplitOfHypergraph hS H r rH hnr.1) ／ H i = unifOn (S \ H i) (r - rH i) := by
  let M := elementarySplitOfHypergraph hS H r rH hnr.1
  have hdual_nr := hnr.dual hS
  have hdual_eq : M✶ = elementarySplitOfHypergraph hS (fun j ↦ S \ H j) (S.ncard - r)
      (fun j ↦ (S \ H j).ncard + rH j - r) hdual_nr.1 :=
    elementarySplitOfHypergraph_dual hS H r rH hnr.1 hnr.2.1
  have hrest : M✶ ↾ (S \ H i) = unifOn (S \ H i) ((S \ H i).ncard + rH i - r) := by
    rw [hdual_eq]
    exact elementarySplitOfHypergraph_restrict_eq_unifOn hS hdual_nr i
  have hdel_eq : M✶ ＼ H i = M✶ ↾ (S \ H i) := by
    rw [delete_eq_restrict, dual_ground, elementarySplitOfHypergraph_ground]
  have hsub_le : (S \ H i).ncard + rH i - r ≤ (S \ H i).ncard := by
    have h2i := hnr.2.1 i; have h3i := hnr.2.2.1 i; omega
  have harith : (S \ H i).ncard - ((S \ H i).ncard + rH i - r) = r - rH i := by
    have h2i := hnr.2.1 i; have h3i := hnr.2.2.1 i; omega
  calc
    M ／ H i = (M✶ ＼ H i)✶ := (dual_delete_dual M (H i)).symm
    _ = (M✶ ↾ (S \ H i))✶ := by rw [hdel_eq]
    _ = (unifOn (S \ H i) ((S \ H i).ncard + rH i - r))✶ := by rw [hrest]
    _ = unifOn (S \ H i) ((S \ H i).ncard - ((S \ H i).ncard + rH i - r)) :=
      unifOn_dual_eq hS.sdiff hsub_le
    _ = unifOn (S \ H i) (r - rH i) := by rw [harith]

/-- In a non-redundant hypergraph representation, contracting `H i` produces a matroid isomorphic
to `unif (r - rH i) (S \ H i).ncard`. -/
theorem elementarySplitOfHypergraph_contract_isIso_unif (hS : S.Finite)
    (hnr : IsNonRedundantSplitRep S H r rH) (i : Fin q) :
    ((elementarySplitOfHypergraph hS H r rH hnr.1) ／ H i).IsIso
      (unif (r - rH i) (S \ H i).ncard) := by
  rw [elementarySplitOfHypergraph_contract_eq_unifOn hS hnr i]
  exact unifOn_isIso_unif hS.sdiff (r - rH i)

end UniformHyperedges

end Papers.arxiv_2202_04371

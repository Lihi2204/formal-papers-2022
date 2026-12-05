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

public import PaperLib.Combinatorics.Matroid.Paving
public import Papers.arxiv_2211_12750.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TautoSet

/-!
# Split Matroids, Paving Embedding, and Four-Hyperedge Stuck-Pair Obstruction

This module formalizes elementary split matroids, hyperedge tightness, split matroids (as direct
sums of a single elementary split matroid with finitely many uniform matroids), the embedding of
finite paving matroids into split matroids, direct-sum lifting of exchange sequences, and the
Bérczi–Schwarcz four-hyperedge stuck-pair obstruction (`Obstruction4`, `stuck_pair_four_hyperedges`)
from Section 2 and Section 3.2 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.IsHyperedgeTight`,
  `Papers.arxiv_2211_12750.elementarySplitMatroid`,
  `Papers.arxiv_2211_12750.IsElementarySplitMatroid`,
  `Papers.arxiv_2211_12750.IsUniformDirectSum`,
  `Papers.arxiv_2211_12750.IsSplitMatroid`:
  elementary split matroids, hyperedge tightness, split matroids, and rank/base characterizations.
- `Papers.arxiv_2211_12750.IsElementarySplitMatroid.of_isPaving`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.of_isPaving`,
  `Papers.arxiv_2211_12750.isSplitMatroid_unifOn`:
  every finite paving matroid and every finite uniform matroid is a split matroid.
- `Papers.arxiv_2211_12750.IsUniformDirectSum.exists_isStrictlyMonotoneSeq`,
  `Papers.arxiv_2211_12750.Obstruction4`,
  `Papers.arxiv_2211_12750.stuck_pair_four_hyperedges`,
  `Papers.arxiv_2211_12750.exists_max_isStrictlyMonotoneSeq`:
  strictly monotone sequences on uniform direct sums and the four-hyperedge obstruction on stuck
  elementary split basis pairs.

## Source correspondence

In `weighted.tex`:
- Section 2 (, line 169): `IsHyperedgeTight`, `elementarySplitMatroid`,
  `IsElementarySplitMatroid`, `IsUniformDirectSum`, `IsSplitMatroid`.
- Section 3.2 (, lines 247–262):
  `IsElementarySplitMatroid.of_isPaving`, `IsSplitMatroid.of_isPaving`,
  `IsUniformDirectSum.exists_isStrictlyMonotoneSeq`, `Obstruction4`,
  `stuck_pair_four_hyperedges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped ENNReal

/-! ### 1. Elementary split matroids, hyperedge tightness, and split matroids -/

section SplitDefinitions

variable {α : Type*}

/-- A subset `F` is `H`-tight with respect to capacity bound `b` if `(F ∩ H).ncard = b`. -/
def IsHyperedgeTight (F H : Set α) (b : ℕ) : Prop :=
  (F ∩ H).ncard = b

lemma isHyperedgeTight_def (F H : Set α) (b : ℕ) :
    IsHyperedgeTight F H b = ((F ∩ H).ncard = b) := rfl

@[simp, grind =] lemma isHyperedgeTight_iff {F H : Set α} {b : ℕ} :
    IsHyperedgeTight F H b ↔ (F ∩ H).ncard = b := Iff.rfl

/-- Double-tightness lemma (Bérczi–Schwarcz): if a finite subset `X` with `X.ncard ≤ r` is tight
for two hyperedges `H₁, H₂` satisfying `(H₁ ∩ H₂).ncard + r ≤ b₁ + b₂` (with `H₁ ∩ H₂` finite),
then `X.ncard = r`, `H₁ ∩ H₂ ⊆ X`, and `X ⊆ H₁ ∪ H₂`. -/
lemma isHyperedgeTight_double {X H₁ H₂ : Set α} {r b₁ b₂ : ℕ}
    (hXfin : X.Finite) (hHfin : (H₁ ∩ H₂).Finite) (hXr : X.ncard ≤ r)
    (hinter : (H₁ ∩ H₂).ncard + r ≤ b₁ + b₂)
    (ht₁ : IsHyperedgeTight X H₁ b₁) (ht₂ : IsHyperedgeTight X H₂ b₂) :
    X.ncard = r ∧ H₁ ∩ H₂ ⊆ X ∧ X ⊆ H₁ ∪ H₂ := by
  have h1 : (X ∩ H₁).Finite := hXfin.subset inter_subset_left
  have h2 : (X ∩ H₂).Finite := hXfin.subset inter_subset_left
  have mod := ncard_union_add_ncard_inter (X ∩ H₁) (X ∩ H₂) h1 h2
  have hunion_eq : (X ∩ H₁) ∪ (X ∩ H₂) = X ∩ (H₁ ∪ H₂) := (inter_union_distrib_left X H₁ H₂).symm
  have hinter_eq : (X ∩ H₁) ∩ (X ∩ H₂) = X ∩ (H₁ ∩ H₂) := by tauto_set
  rw [hunion_eq, hinter_eq, ht₁, ht₂] at mod
  have hle_u : (X ∩ (H₁ ∪ H₂)).ncard ≤ X.ncard := ncard_le_ncard inter_subset_left hXfin
  have hle_i : (X ∩ (H₁ ∩ H₂)).ncard ≤ (H₁ ∩ H₂).ncard := ncard_le_ncard inter_subset_right hHfin
  have heq_u : (X ∩ (H₁ ∪ H₂)).ncard = X.ncard := by omega
  have heq_X : X.ncard = r := by omega
  have heq_i : (X ∩ (H₁ ∩ H₂)).ncard = (H₁ ∩ H₂).ncard := by omega
  have hsub_i : H₁ ∩ H₂ ⊆ X := by
    have hEq := eq_of_subset_of_ncard_le (inter_subset_right (s := X) (t := H₁ ∩ H₂))
      (le_of_eq heq_i.symm) hHfin
    exact fun x hx ↦ (hEq.symm ▸ hx).1
  have hsub_u : X ⊆ H₁ ∪ H₂ := by
    have hEq := eq_of_subset_of_ncard_le (inter_subset_left (s := X) (t := H₁ ∪ H₂))
      (le_of_eq heq_u.symm) hXfin
    exact fun x hx ↦ (hEq.symm ▸ hx).2
  exact ⟨heq_X, hsub_i, hsub_u⟩

private lemma ncard_inter_split {A B H : Set α} (hA : A.Finite) :
    (A ∩ H).ncard = ((A ∩ B) ∩ H).ncard + ((A \ B) ∩ H).ncard := by
  have h1 : (A ∩ B) ∩ H = (A ∩ H) ∩ B := by tauto_set
  have h2 : (A \ B) ∩ H = (A ∩ H) \ B := by tauto_set
  rw [h1, h2, ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ H) B (hA.subset inter_subset_left)]

private lemma elementarySplit_insert_indep {S : Set α} (hS : S.Finite) {r q : ℕ}
    {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {I : Set α} (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rkBound i)
    (hlt : I.ncard < r) {e : α} (heS : e ∈ S) (heI : e ∉ I)
    (havoid : ∀ i, (I ∩ H i).ncard = rkBound i → e ∉ H i) :
    insert e I ⊆ S ∧ (insert e I).ncard ≤ r ∧ ∀ i, (insert e I ∩ H i).ncard ≤ rkBound i := by
  have hIfin : I.Finite := hS.subset hI.1
  refine ⟨insert_subset heS hI.1, by rw [ncard_insert_of_notMem heI hIfin]; omega, fun j ↦ ?_⟩
  by_cases hEqj : (I ∩ H j).ncard = rkBound j
  · have heHj : e ∉ H j := havoid j hEqj
    have hEq : insert e I ∩ H j = I ∩ H j := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]; grind
    rw [hEq, hEqj]
  · have hlt_j : (I ∩ H j).ncard < rkBound j := lt_of_le_of_ne (hI.2.2 j) hEqj
    have hsub : insert e I ∩ H j ⊆ insert e (I ∩ H j) :=
      fun x ⟨hx1, hx2⟩ ↦ hx1.elim Or.inl (fun hxI ↦ Or.inr ⟨hxI, hx2⟩)
    have hle_ins := (ncard_le_ncard hsub ((hIfin.subset inter_subset_left).insert e)).trans
      (ncard_insert_le e (I ∩ H j))
    omega

private lemma elementarySplit_aug {S : Set α} (hS : S.Finite) {r q : ℕ}
    {H : Fin q → Set α} {rkBound : Fin q → ℕ} (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j) {I J : Set α}
    (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rkBound i)
    (hJ : J ⊆ S ∧ J.ncard ≤ r ∧ ∀ i, (J ∩ H i).ncard ≤ rkBound i) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ insert e I ⊆ S ∧ (insert e I).ncard ≤ r ∧
      ∀ i, (insert e I ∩ H i).ncard ≤ rkBound i := by
  have hIfin : I.Finite := hS.subset hI.1
  have hJfin : J.Finite := hS.subset hJ.1
  have hIlt : I.ncard < r := lt_of_lt_of_le hlt hJ.2.1
  have hJI_card : (I \ J).ncard < (J \ I).ncard := by
    have c1 := ncard_inter_add_ncard_sdiff_eq_ncard I J hIfin
    have c2 := ncard_inter_add_ncard_sdiff_eq_ncard J I hJfin
    rw [inter_comm J I] at c2; omega
  by_cases htight : ∃ i, (I ∩ H i).ncard = rkBound i
  · obtain ⟨i₀, hi₀⟩ := htight
    have huniq : ∀ j, (I ∩ H j).ncard = rkBound j → j = i₀ := fun j hEq ↦ by
      by_contra hj
      have hd := isHyperedgeTight_double hIfin
        ((hS.subset (hHS j)).subset inter_subset_left) hI.2.1 (hinter j i₀ hj) hEq hi₀
      omega
    have hI_part := ncard_inter_split (B := J) (H := H i₀) hIfin
    have hJ_part := ncard_inter_split (B := I) (H := H i₀) hJfin
    rw [inter_comm J I] at hJ_part
    have hJI_H : ((J \ I) ∩ H i₀).ncard < (J \ I).ncard := by
      have := ncard_le_ncard (inter_subset_left (s := I \ J) (t := H i₀))
        (hIfin.subset sdiff_subset)
      have := hJ.2.2 i₀; omega
    obtain ⟨e, ⟨heJ, heI⟩, heHi₀⟩ : ((J \ I) \ H i₀).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      rw [inter_eq_self_of_subset_left hemp] at hJI_H; exact lt_irrefl _ hJI_H
    exact ⟨e, heJ, heI, elementarySplit_insert_indep hS hI hIlt (hJ.1 heJ) heI
      fun j hEq ↦ huniq j hEq ▸ heHi₀⟩
  · push Not at htight
    have hne : (J \ I).Nonempty := (ncard_pos (hJfin.subset (sdiff_subset (t := I)))).mp (by omega)
    obtain ⟨e, heJ, heI⟩ := hne
    exact ⟨e, heJ, heI, elementarySplit_insert_indep hS hI hIlt (hJ.1 heJ) heI
      fun j hEq ↦ absurd hEq (htight j)⟩

private lemma elementarySplit_extend_to_rank {S : Set α} (hS : S.Finite) {r q : ℕ}
    {H : Fin q → Set α} {rkBound : Fin q → ℕ} (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i) {I : Set α}
    (hI : I ⊆ S ∧ I.ncard ≤ r ∧ ∀ i, (I ∩ H i).ncard ≤ rkBound i) (hlt : I.ncard < r) :
    ∃ e ∈ S \ I, insert e I ⊆ S ∧ (insert e I).ncard ≤ r ∧
      ∀ i, (insert e I ∩ H i).ncard ≤ rkBound i := by
  have hIfin : I.Finite := hS.subset hI.1
  by_cases htight : ∃ i, (I ∩ H i).ncard = rkBound i
  · obtain ⟨i₀, hi₀⟩ := htight
    have huniq : ∀ j, (I ∩ H j).ncard = rkBound j → j = i₀ := fun j hEq ↦ by
      by_contra hj
      have hd := isHyperedgeTight_double hIfin
        ((hS.subset (hHS j)).subset inter_subset_left) hI.2.1 (hinter j i₀ hj) hEq hi₀
      omega
    have hI_split := ncard_inter_add_ncard_sdiff_eq_ncard I (H i₀) hIfin
    have hlt_compl : (I \ H i₀).ncard < (S \ H i₀).ncard := by have := hcompl i₀; omega
    obtain ⟨e, ⟨heS, heHi₀⟩, henot⟩ : ((S \ H i₀) \ (I \ H i₀)).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      have := ncard_le_ncard hemp (hIfin.subset sdiff_subset); omega
    have heI : e ∉ I := fun h ↦ henot ⟨h, heHi₀⟩
    exact ⟨e, ⟨heS, heI⟩, elementarySplit_insert_indep hS hI hlt heS heI
      fun j hEq ↦ huniq j hEq ▸ heHi₀⟩
  · push Not at htight
    obtain ⟨e, heS, heI⟩ : (S \ I).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      have := ncard_le_ncard hemp hIfin; omega
    exact ⟨e, ⟨heS, heI⟩, elementarySplit_insert_indep hS hI hlt heS heI
      fun j hEq ↦ absurd hEq (htight j)⟩

/-- The elementary split matroid of rank `r` on a finite ground set `S` defined by hyperedges
`H : Fin q → Set α` and capacity bounds `rkBound : Fin q → ℕ` satisfying
`r ≤ S.ncard`, `H i ⊆ S`, `(H i ∩ H j).ncard + r ≤ rkBound i + rkBound j` for `i ≠ j`, and
`r ≤ (S \ H i).ncard + rkBound i`. -/
def elementarySplitMatroid (S : Set α) (hS : S.Finite) (r : ℕ) {q : ℕ}
    (H : Fin q → Set α) (rkBound : Fin q → ℕ)
    (_hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (_hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i) : Matroid α :=
  (IndepMatroid.ofFinite hS
    (fun X ↦ X ⊆ S ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rkBound i)
    (by exact ⟨empty_subset S, by simp, fun i ↦ by simp⟩)
    (by exact fun I J hJ hIJ ↦ ⟨hIJ.trans hJ.1,
      (ncard_le_ncard hIJ (hS.subset hJ.1)).trans hJ.2.1,
      fun i ↦ (ncard_le_ncard (inter_subset_inter_left _ hIJ)
        ((hS.subset hJ.1).subset inter_subset_left)).trans (hJ.2.2 i)⟩)
    (by exact fun {_I _J} hI hJ hlt ↦ elementarySplit_aug hS hHS hinter hI hJ hlt)
    (by exact fun {_I} hI ↦ hI.1)).matroid

@[simp] lemma elementarySplitMatroid_ground (S : Set α) (hS : S.Finite) (r : ℕ) {q : ℕ}
    (H : Fin q → Set α) (rkBound : Fin q → ℕ) (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i) :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).E = S := rfl

@[simp] lemma elementarySplitMatroid_indep_iff {S : Set α} {hS : S.Finite} {r q : ℕ}
    {H : Fin q → Set α} {rkBound : Fin q → ℕ} {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i} {X : Set α} :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).Indep X ↔
      X ⊆ S ∧ X.ncard ≤ r ∧ ∀ i, (X ∩ H i).ncard ≤ rkBound i := Iff.rfl

instance instFiniteElementarySplitMatroid (S : Set α) (hS : S.Finite) (r : ℕ) {q : ℕ}
    (H : Fin q → Set α) (rkBound : Fin q → ℕ) (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i) :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).Finite := ⟨hS⟩

/-- Characterization of bases in `elementarySplitMatroid`: a subset `B` is a base if and only if
`B ⊆ S`, `B.ncard = r`, and `(B ∩ H i).ncard ≤ rkBound i` for every `i`. -/
theorem elementarySplitMatroid_isBase_iff {S : Set α} {hS : S.Finite} {r q : ℕ}
    {H : Fin q → Set α} {rkBound : Fin q → ℕ} {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i} {B : Set α} :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).IsBase B ↔
      B ⊆ S ∧ B.ncard = r ∧ ∀ i, (B ∩ H i).ncard ≤ rkBound i := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]; simp only [elementarySplitMatroid_indep_iff]
  refine ⟨fun ⟨⟨hBS, hBr, hBH⟩, hmax⟩ ↦ ⟨hBS, le_antisymm hBr (le_of_not_gt fun hlt ↦ ?_), hBH⟩,
    fun ⟨hBS, hBr, hBH⟩ ↦ ⟨⟨hBS, hBr.le, hBH⟩, fun J ⟨hJS, hJr, _⟩ hBJ ↦
      eq_of_subset_of_ncard_le hBJ (hJr.trans_eq hBr.symm) (hS.subset hJS)⟩⟩
  obtain ⟨e, ⟨_, heB⟩, hins⟩ :=
    elementarySplit_extend_to_rank hS hrS hHS hinter hcompl ⟨hBS, hBr, hBH⟩ hlt
  exact heB (hmax hins (subset_insert e B) ▸ mem_insert e B)

@[simp] theorem elementarySplitMatroid_rank (S : Set α) (hS : S.Finite) (r : ℕ) {q : ℕ}
    (H : Fin q → Set α) (rkBound : Fin q → ℕ) (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i) :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).rank = r := by
  obtain ⟨B, hB⟩ := (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).exists_isBase
  exact hB.ncard_eq_rank.symm.trans (elementarySplitMatroid_isBase_iff.mp hB).2.1

/-- Predicate stating that `M : Matroid α` is an elementary split matroid on its finite ground set.
-/
def IsElementarySplitMatroid (M : Matroid α) : Prop :=
  ∃ (S : Set α) (hS : S.Finite) (r q : ℕ) (H : Fin q → Set α) (rkBound : Fin q → ℕ)
    (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
    (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
    (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i),
    M = elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl

lemma isElementarySplitMatroid_def (M : Matroid α) : IsElementarySplitMatroid M =
    ∃ (S : Set α) (hS : S.Finite) (r q : ℕ) (H : Fin q → Set α) (rkBound : Fin q → ℕ)
      (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i),
      M = elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl := rfl

lemma isElementarySplitMatroid_iff {M : Matroid α} : IsElementarySplitMatroid M ↔
    ∃ (S : Set α) (hS : S.Finite) (r q : ℕ) (H : Fin q → Set α) (rkBound : Fin q → ℕ)
      (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i),
      M = elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl := Iff.rfl

lemma IsElementarySplitMatroid.finite {M : Matroid α} (hM : IsElementarySplitMatroid M) :
    M.Finite := by obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hM; infer_instance

lemma IsElementarySplitMatroid.rankFinite {M : Matroid α} (hM : IsElementarySplitMatroid M) :
    M.RankFinite := by have := hM.finite; infer_instance

lemma isElementarySplitMatroid_emptyOn (α : Type*) : IsElementarySplitMatroid (emptyOn α) := by
  refine ⟨∅, finite_empty, 0, 0, Fin.elim0, Fin.elim0, by simp, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, ext_indep (by simp) fun I hI ↦ ?_⟩
  rw [emptyOn_ground] at hI; rw [subset_empty_iff.mp hI]; simp

/-- Inductive predicate characterizing direct sums of finitely many (possibly zero) finite uniform
matroids. -/
inductive IsUniformDirectSum : Matroid α → Prop
  | empty : IsUniformDirectSum (emptyOn α)
  | cons {E : Set α} (hE : E.Finite) (k : ℕ) {N : Matroid α}
      (hN : IsUniformDirectSum N) (hd : Disjoint (unifOn E k).E N.E) :
      IsUniformDirectSum ((unifOn E k).disjointSum N hd)

lemma IsUniformDirectSum.finite {N : Matroid α} (hN : IsUniformDirectSum N) : N.Finite := by
  induction hN with
  | empty => infer_instance
  | cons hE _ _ _ ih => exact ⟨by rw [disjointSum_ground_eq, unifOn_ground]; exact hE.union ih.1⟩

lemma IsUniformDirectSum.rankFinite {N : Matroid α} (hN : IsUniformDirectSum N) :
    N.RankFinite := by have := hN.finite; infer_instance

/-- A split matroid is the direct sum of a single elementary split matroid and finitely many
(possibly zero) finite uniform matroids. -/
def IsSplitMatroid (M : Matroid α) : Prop :=
  ∃ (M₀ N : Matroid α) (hd : Disjoint M₀.E N.E),
    IsElementarySplitMatroid M₀ ∧ IsUniformDirectSum N ∧ M = M₀.disjointSum N hd

lemma isSplitMatroid_def (M : Matroid α) : IsSplitMatroid M =
    ∃ (M₀ N : Matroid α) (hd : Disjoint M₀.E N.E),
      IsElementarySplitMatroid M₀ ∧ IsUniformDirectSum N ∧ M = M₀.disjointSum N hd := rfl

lemma isSplitMatroid_iff {M : Matroid α} : IsSplitMatroid M ↔
    ∃ (M₀ N : Matroid α) (hd : Disjoint M₀.E N.E),
      IsElementarySplitMatroid M₀ ∧ IsUniformDirectSum N ∧ M = M₀.disjointSum N hd := Iff.rfl

lemma IsSplitMatroid.finite {M : Matroid α} (hM : IsSplitMatroid M) : M.Finite := by
  obtain ⟨M₀, N, _, hM₀, hN, rfl⟩ := hM
  exact ⟨by rw [disjointSum_ground_eq]; exact hM₀.finite.1.union hN.finite.1⟩

lemma IsSplitMatroid.rankFinite {M : Matroid α} (hM : IsSplitMatroid M) : M.RankFinite := by
  have := hM.finite; infer_instance

private lemma disjointSum_emptyOn_right (M : Matroid α) (hd : Disjoint M.E (emptyOn α).E) :
    M.disjointSum (emptyOn α) hd = M := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [disjointSum_ground_eq, emptyOn_ground, union_empty] at hI; simp [hI]

private lemma disjointSum_emptyOn_left (M : Matroid α) (hd : Disjoint (emptyOn α).E M.E) :
    (emptyOn α).disjointSum M hd = M := by
  rw [disjointSum_comm]; exact disjointSum_emptyOn_right M hd.symm

/-- Every elementary split matroid is a split matroid (with zero uniform direct summands). -/
theorem IsElementarySplitMatroid.isSplitMatroid {M : Matroid α}
    (hM : IsElementarySplitMatroid M) : IsSplitMatroid M :=
  ⟨M, emptyOn α, by simp, hM, .empty, (disjointSum_emptyOn_right M (by simp)).symm⟩

/-- Every finite uniform matroid `unifOn E k` is a split matroid. -/
theorem isSplitMatroid_unifOn {E : Set α} (hE : E.Finite) (k : ℕ) :
    IsSplitMatroid (unifOn E k) := by
  have hd_u : Disjoint (unifOn E k).E (emptyOn α).E := by simp
  have hd₀ : Disjoint (emptyOn α).E ((unifOn E k).disjointSum (emptyOn α) hd_u).E := by simp
  refine ⟨emptyOn α, (unifOn E k).disjointSum (emptyOn α) hd_u, hd₀,
    isElementarySplitMatroid_emptyOn α, .cons hE k .empty hd_u, ?_⟩
  rw [disjointSum_emptyOn_left ((unifOn E k).disjointSum (emptyOn α) hd_u) hd₀,
    disjointSum_emptyOn_right]

/-- Every finite paving matroid is an elementary split matroid (taking its dependent hyperplanes
with capacity bound `M.rank - 1`). -/
theorem IsElementarySplitMatroid.of_isPaving {M : Matroid α} [M.Finite] (hP : M.IsPaving) :
    IsElementarySplitMatroid M := by
  classical
  have hS : M.E.Finite := M.ground_finite
  by_cases hr0 : M.rank = 0
  · refine ⟨M.E, hS, 0, 0, Fin.elim0, Fin.elim0, by simp, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, ext_indep rfl fun I hIE ↦ ?_⟩
    have hIfin : I.Finite := hS.subset hIE
    simp only [elementarySplitMatroid_indep_iff, nonpos_iff_eq_zero, ncard_eq_zero hIfin,
      IsEmpty.forall_iff, and_true, and_iff_right hIE]
    refine ⟨fun hI ↦ ?_, fun rfl_I ↦ rfl_I ▸ M.empty_indep⟩
    have hle : I.ncard ≤ 0 := by rw [← hI.rk_eq_ncard, ← hr0]; exact M.rk_le_rank I
    exact (ncard_eq_zero hIfin).mp (Nat.eq_zero_of_le_zero hle)
  · let HypSet : Set (Set α) := {H | M.IsHyperplane H ∧ M.Dep H}
    have hHypFin : HypSet.Finite := hS.powerset.subset fun H hH ↦ hH.1.subset_ground
    let ev := (Finset.equivFin hHypFin.toFinset).symm
    let Hfun : Fin hHypFin.toFinset.card → Set α := fun i ↦ (ev i).1
    let rkb : Fin hHypFin.toFinset.card → ℕ := fun _ ↦ M.rank - 1
    have hHprop : ∀ i, M.IsHyperplane (Hfun i) ∧ M.Dep (Hfun i) :=
      fun i ↦ hHypFin.mem_toFinset.mp (ev i).2
    have hrS : M.rank ≤ M.E.ncard := by
      obtain ⟨B, hB⟩ := M.exists_isBase
      exact hB.ncard_eq_rank ▸ ncard_le_ncard hB.subset_ground hS
    have hinter : ∀ i j, i ≠ j → (Hfun i ∩ Hfun j).ncard + M.rank ≤ rkb i + rkb j :=
        fun i j hij ↦ by
      have hle2 := hP.ncard_inter_le_rank_sub_two (hHprop i).1 (hHprop j).1
        fun hEq ↦ hij (ev.injective (Subtype.ext hEq))
      dsimp only [rkb]; omega
    have hcompl : ∀ i, M.rank ≤ (M.E \ Hfun i).ncard + rkb i := fun i ↦ by
      obtain ⟨e, heE, heH⟩ := exists_of_ssubset (hHprop i).1.ssubset_ground
      have := (ncard_pos (hS.subset sdiff_subset)).mpr ⟨e, heE, heH⟩; dsimp only [rkb]; omega
    refine ⟨M.E, hS, M.rank, hHypFin.toFinset.card, Hfun, rkb, hrS,
      fun i ↦ (hHprop i).1.subset_ground, hinter, hcompl, ext_indep rfl fun X hXE ↦ ?_⟩
    have hXfin : X.Finite := hS.subset hXE
    simp only [elementarySplitMatroid_indep_iff, and_iff_right hXE, rkb]
    refine ⟨fun hXI ↦ ?_, fun ⟨hXr, hXH⟩ ↦ ?_⟩
    · have hXr : X.ncard ≤ M.rank := hXI.rk_eq_ncard ▸ M.rk_le_rank X
      refine ⟨hXr, fun i ↦ ?_⟩
      by_cases hlt : X.ncard < M.rank
      · have := ncard_le_ncard (inter_subset_left (t := Hfun i)) hXfin; omega
      · have hXeq : X.ncard = M.rank := by omega
        have hnotSub : ¬ X ⊆ Hfun i := fun hsub ↦ ((hP.dep_iff_exists_isHyperplane hXE hXfin
          hXeq).mpr ⟨Hfun i, (hHprop i).1, (hHprop i).2, hsub⟩).not_indep hXI
        obtain ⟨x, hxX, hxH⟩ := not_subset.mp hnotSub
        have hss : X ∩ Hfun i ⊆ X \ {x} := fun y ⟨hyX, hyH⟩ ↦ ⟨hyX, fun hyx ↦ hxH (hyx ▸ hyH)⟩
        have := ncard_le_ncard hss (hXfin.subset sdiff_subset)
        have := ncard_sdiff_singleton_add_one hxX hXfin; omega
    · by_cases hlt : X.ncard < M.rank
      · exact hP.indep_of_ncard_lt_rank hXE hXfin hlt
      · have hXeq : X.ncard = M.rank := by omega
        rw [← not_dep_iff hXE, hP.dep_iff_exists_isHyperplane hXE hXfin hXeq]
        rintro ⟨H, hH, hHD, hsub⟩
        let idx := ev.symm ⟨H, hHypFin.mem_toFinset.mpr ⟨hH, hHD⟩⟩
        have hle := hXH idx
        rw [show Hfun idx = H by simp [Hfun, idx], inter_eq_self_of_subset_left hsub, hXeq] at hle
        omega

/-- Every finite paving matroid is a split matroid. -/
theorem IsSplitMatroid.of_isPaving {M : Matroid α} [M.Finite] (hP : M.IsPaving) :
    IsSplitMatroid M := (IsElementarySplitMatroid.of_isPaving hP).isSplitMatroid

end SplitDefinitions

/-! ### 2. Uniform matroids and direct-sum lifting of exchange sequences -/

section UniformAndDirectSum

variable {α : Type*}

/-- Every finite uniform matroid `unifOn E k` admits a strictly monotone exchange sequence between
any two compatible basis pairs. -/
theorem exists_isStrictlyMonotoneSeq_unifOn {E : Set α} (hE : E.Finite) (k : ℕ)
    {P₁ P₂ : Set α × Set α} (h₁ : IsBasisPair (unifOn E k) P₁)
    (h₂ : IsBasisPair (unifOn E k) P₂) (hc : AreCompatible P₁ P₂) :
    ∃ seq, IsStrictlyMonotoneSeq (unifOn E k) P₂ P₁ seq P₂ := by
  suffices ∀ n (Q : Set α × Set α), IsBasisPair (unifOn E k) Q → AreCompatible Q P₂ →
      (Q.1 \ P₂.1).ncard = n → ∃ seq, IsStrictlyMonotoneSeq (unifOn E k) P₂ Q seq P₂ from
    this _ P₁ h₁ hc rfl
  intro n; induction n with
  | zero =>
    intro Q hQ hcQ hcard0
    have hfin : (Q.1 \ P₂.1).Finite := (hE.subset hQ.subset_ground_fst).subset sdiff_subset
    have hEq1 : Q.1 = P₂.1 := eq_of_subset_of_ncard_le
      (sdiff_eq_empty.mp ((ncard_eq_zero hfin).mp hcard0))
      (by rw [hQ.ncard_fst, h₂.ncard_fst]) (hE.subset h₂.subset_ground_fst)
    have hEq2 : Q.2 = P₂.2 := by
      rw [← hQ.disjoint.sdiff_eq_right, ← union_sdiff_left, hcQ, hEq1,
        union_sdiff_left, h₂.disjoint.sdiff_eq_right]
    exact ⟨[], Prod.ext hEq1 hEq2 ▸ .nil hQ⟩
  | succ n ih =>
    intro Q hQ hcQ hcard
    have hfin1 : (Q.1 \ P₂.1).Finite := (hE.subset hQ.subset_ground_fst).subset sdiff_subset
    obtain ⟨e, he⟩ := (ncard_pos hfin1).mp (by omega)
    have hcard' : (P₂.1 \ Q.1).ncard = n + 1 := by
      rw [hcQ.fst_sdiff_fst' hQ h₂, inter_comm P₂.1 Q.2,
        ← hcQ.ncard_fst_inter_snd_eq hQ h₂, ← hcQ.fst_sdiff_fst hQ h₂, hcard]
    have hfin2 : (P₂.1 \ Q.1).Finite := (hE.subset h₂.subset_ground_fst).subset sdiff_subset
    obtain ⟨f, hf⟩ := (ncard_pos hfin2).mp (by omega)
    have hfQ2 : f ∈ Q.2 := (hcQ.fst_sdiff_fst' hQ h₂ ▸ hf).2
    have henotQ2 : e ∉ Q.2 := hQ.disjoint.notMem_of_mem_left he.1
    have hle_k : (k : ℕ∞) ≤ E.encard := le_of_not_gt fun hlt ↦ henotQ2 <| by
      have hfree := unifOn_eq_freeOn hlt.le
      have hQ1E : Q.1 = E := freeOn_isBase_iff.mp (hfree ▸ hQ.isBase_fst)
      have hQ2E : Q.2 = E := freeOn_isBase_iff.mp (hfree ▸ hQ.isBase_snd)
      rw [hQ2E, ← hQ1E]; exact he.1
    have hQ1_base := (unifOn_isBase_iff_of_le hle_k).mp hQ.isBase_fst
    have hQ2_base := (unifOn_isBase_iff_of_le hle_k).mp hQ.isBase_snd
    have hfeas : IsFeasibleExchange (unifOn E k) Q e f := by
      refine ⟨⟨he.1, henotQ2⟩, ⟨hfQ2, hf.2⟩, (unifOn_isBase_iff_of_le hle_k).mpr ?_,
        (unifOn_isBase_iff_of_le hle_k).mpr ?_⟩
      · refine ⟨insert_subset (hQ2_base.1 hfQ2) (sdiff_subset.trans hQ1_base.1), ?_⟩
        rw [encard_insert_of_notMem (fun (h : f ∈ Q.1 \ {e}) ↦ hf.2 h.1),
          encard_sdiff_singleton_add_one he.1, hQ1_base.2]
      · refine ⟨insert_subset (hQ1_base.1 he.1) (sdiff_subset.trans hQ2_base.1), ?_⟩
        rw [encard_insert_of_notMem (fun (h : e ∈ Q.2 \ {f}) ↦ henotQ2 h.1),
          encard_sdiff_singleton_add_one hfQ2, hQ2_base.2]
    let Q' := symmExchange Q e f
    have hset : Q'.1 \ P₂.1 = (Q.1 \ P₂.1) \ {e} := by
      ext x; simp only [Q', symmExchange_fst, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      have := hf.1; grind
    have hs := ncard_sdiff_singleton_add_one he hfin1
    obtain ⟨rest, hrest⟩ := ih Q' (hfeas.isBasisPair_symmExchange hQ)
      (hfeas.areCompatible_symmExchange.symm.trans hcQ) (by rw [hset]; omega)
    exact ⟨(e, f) :: rest, .cons hQ hfeas he ⟨hfQ2, hf.1⟩ hrest⟩

lemma isBasisPair_inter_left {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P : Set α × Set α} (hP : IsBasisPair (M.disjointSum N hd) P) :
    IsBasisPair M (P.1 ∩ M.E, P.2 ∩ M.E) :=
  ⟨(disjointSum_isBase_iff.mp hP.isBase_fst).1, (disjointSum_isBase_iff.mp hP.isBase_snd).1,
    hP.disjoint.mono inter_subset_left inter_subset_left⟩

lemma isBasisPair_inter_right {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P : Set α × Set α} (hP : IsBasisPair (M.disjointSum N hd) P) :
    IsBasisPair N (P.1 ∩ N.E, P.2 ∩ N.E) :=
  ⟨(disjointSum_isBase_iff.mp hP.isBase_fst).2.1, (disjointSum_isBase_iff.mp hP.isBase_snd).2.1,
    hP.disjoint.mono inter_subset_left inter_subset_left⟩

lemma areCompatible_inter {P₁ P₂ : Set α × Set α} (hc : AreCompatible P₁ P₂) (S : Set α) :
    AreCompatible (P₁.1 ∩ S, P₁.2 ∩ S) (P₂.1 ∩ S, P₂.2 ∩ S) := by
  change (P₁.1 ∩ S) ∪ (P₁.2 ∩ S) = (P₂.1 ∩ S) ∪ (P₂.2 ∩ S)
  rw [← union_inter_distrib_right, ← union_inter_distrib_right, hc]

private lemma isBase_union_disjointSum {M N : Matroid α} {hd : Disjoint M.E N.E}
    {B_M B_N : Set α} (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) :
    (M.disjointSum N hd).IsBase (B_M ∪ B_N) := by
  have h1 : (B_M ∪ B_N) ∩ M.E = B_M := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hBM.subset_ground,
      (hd.symm.mono_left hBN.subset_ground).inter_eq, union_empty]
  have h2 : (B_M ∪ B_N) ∩ N.E = B_N := by
    rw [union_inter_distrib_right, (hd.mono_left hBM.subset_ground).inter_eq,
      inter_eq_self_of_subset_left hBN.subset_ground, empty_union]
  rw [disjointSum_isBase_iff, h1, h2]
  exact ⟨hBM, hBN, union_subset_union hBM.subset_ground hBN.subset_ground⟩

private lemma isFeasibleExchange_disjointSum_left {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P_M P_N : Set α × Set α} {e f : α}
    (hPM : IsBasisPair M P_M) (hPN : IsBasisPair N P_N) (hf : IsFeasibleExchange M P_M e f) :
    IsFeasibleExchange (M.disjointSum N hd) (P_M.1 ∪ P_N.1, P_M.2 ∪ P_N.2) e f ∧
      symmExchange (P_M.1 ∪ P_N.1, P_M.2 ∪ P_N.2) e f =
        ((symmExchange P_M e f).1 ∪ P_N.1, (symmExchange P_M e f).2 ∪ P_N.2) := by
  have henotN : e ∉ N.E := hd.notMem_of_mem_left (hPM.subset_ground_fst hf.mem_fst)
  have hfnotN : f ∉ N.E := hd.notMem_of_mem_left (hPM.subset_ground_snd hf.mem_snd)
  have henotPN1 : e ∉ P_N.1 := fun h ↦ henotN (hPN.subset_ground_fst h)
  have henotPN2 : e ∉ P_N.2 := fun h ↦ henotN (hPN.subset_ground_snd h)
  have hfnotPN1 : f ∉ P_N.1 := fun h ↦ hfnotN (hPN.subset_ground_fst h)
  have hfnotPN2 : f ∉ P_N.2 := fun h ↦ hfnotN (hPN.subset_ground_snd h)
  have h1 : insert f ((P_M.1 ∪ P_N.1) \ {e}) = insert f (P_M.1 \ {e}) ∪ P_N.1 := by
    ext x; simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]; grind
  have h2 : insert e ((P_M.2 ∪ P_N.2) \ {f}) = insert e (P_M.2 \ {f}) ∪ P_N.2 := by
    ext x; simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]; grind
  exact ⟨⟨⟨Or.inl hf.mem_fst, fun h ↦ h.elim hf.notMem_snd henotPN2⟩,
    ⟨Or.inl hf.mem_snd, fun h ↦ h.elim hf.notMem_fst hfnotPN1⟩,
    h1 ▸ isBase_union_disjointSum hf.isBase_fst hPN.isBase_fst,
    h2 ▸ isBase_union_disjointSum hf.isBase_snd hPN.isBase_snd⟩, Prod.ext h1 h2⟩

lemma isBasisPair_union_disjointSum {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P_M P_N : Set α × Set α} (hPM : IsBasisPair M P_M) (hPN : IsBasisPair N P_N) :
    IsBasisPair (M.disjointSum N hd) (P_M.1 ∪ P_N.1, P_M.2 ∪ P_N.2) := by
  refine ⟨isBase_union_disjointSum hPM.isBase_fst hPN.isBase_fst,
    isBase_union_disjointSum hPM.isBase_snd hPN.isBase_snd, disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  rcases hx1 with hxM1 | hxN1 <;> rcases hx2 with hxM2 | hxN2
  · exact hPM.disjoint.notMem_of_mem_left hxM1 hxM2
  · exact hd.notMem_of_mem_left (hPM.subset_ground_fst hxM1) (hPN.subset_ground_snd hxN2)
  · exact hd.notMem_of_mem_left (hPM.subset_ground_snd hxM2) (hPN.subset_ground_fst hxN1)
  · exact hPN.disjoint.notMem_of_mem_left hxN1 hxN2

lemma isExchangeSeq_disjointSum_left {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P₁ P₂ P_N : Set α × Set α} {seq : List (α × α)}
    (hseq : IsExchangeSeq M P₁ seq P₂) (hPN : IsBasisPair N P_N) :
    IsExchangeSeq (M.disjointSum N hd) (P₁.1 ∪ P_N.1, P₁.2 ∪ P_N.2) seq
      (P₂.1 ∪ P_N.1, P₂.2 ∪ P_N.2) := by
  induction hseq with
  | nil hP => exact .nil (isBasisPair_union_disjointSum hP hPN)
  | cons hP hf _ ih =>
    obtain ⟨hf', hsymm⟩ := isFeasibleExchange_disjointSum_left (hd := hd) hP hPN hf
    exact .cons (isBasisPair_union_disjointSum hP hPN) hf' (hsymm.symm ▸ ih)

lemma isExchangeSeq_disjointSum_right {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P_M Q₁ Q₂ : Set α × Set α} {seq : List (α × α)}
    (hPM : IsBasisPair M P_M) (hseq : IsExchangeSeq N Q₁ seq Q₂) :
    IsExchangeSeq (M.disjointSum N hd) (P_M.1 ∪ Q₁.1, P_M.2 ∪ Q₁.2) seq
      (P_M.1 ∪ Q₂.1, P_M.2 ∪ Q₂.2) := by
  have h := isExchangeSeq_disjointSum_left (hd := hd.symm) hseq hPM
  rw [← disjointSum_comm] at h; simpa [union_comm] using h

lemma disjointSum_pair_eq {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P : Set α × Set α} (hP : IsBasisPair (M.disjointSum N hd) P) :
    P = ((P.1 ∩ M.E) ∪ (P.1 ∩ N.E), (P.2 ∩ M.E) ∪ (P.2 ∩ N.E)) :=
  Prod.ext
    (by dsimp only; rw [← inter_union_distrib_left,
      inter_eq_self_of_subset_left (disjointSum_isBase_iff.mp hP.isBase_fst).2.2])
    (by dsimp only; rw [← inter_union_distrib_left,
      inter_eq_self_of_subset_left (disjointSum_isBase_iff.mp hP.isBase_snd).2.2])

lemma disjointSum_ncard_inter_fst {M N : Matroid α} {hd : Disjoint M.E N.E}
    [M.RankFinite] [N.RankFinite] {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair (M.disjointSum N hd) P₁) :
    (P₁.1 ∩ P₂.1).ncard =
      ((P₁.1 ∩ M.E) ∩ (P₂.1 ∩ M.E)).ncard + ((P₁.1 ∩ N.E) ∩ (P₂.1 ∩ N.E)).ncard := by
  have hsub : P₁.1 ∩ P₂.1 ⊆ M.E ∪ N.E :=
    inter_subset_left.trans (disjointSum_isBase_iff.mp h₁.isBase_fst).2.2
  have hIntEq : P₁.1 ∩ P₂.1 =
      ((P₁.1 ∩ M.E) ∩ (P₂.1 ∩ M.E)) ∪ ((P₁.1 ∩ N.E) ∩ (P₂.1 ∩ N.E)) := by
    ext x; refine ⟨fun hx ↦ (hsub hx).elim (fun h ↦ Or.inl ⟨⟨hx.1, h⟩, ⟨hx.2, h⟩⟩)
      (fun h ↦ Or.inr ⟨⟨hx.1, h⟩, ⟨hx.2, h⟩⟩), ?_⟩
    rintro (⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩) <;> exact ⟨h1, h2⟩
  rw [hIntEq]
  exact ncard_union_eq
    (hd.mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right))
    ((isBasisPair_inter_left h₁).finite_fst.subset inter_subset_left)
    ((isBasisPair_inter_right h₁).finite_fst.subset inter_subset_left)

private lemma isStrictlyMonotoneSeq_disjointSum_combine {M N : Matroid α} {hd : Disjoint M.E N.E}
    {P₁ P₂ : Set α × Set α} {s₁ s₂ : List (α × α)}
    (h₁ : IsBasisPair (M.disjointSum N hd) P₁) (h₂ : IsBasisPair (M.disjointSum N hd) P₂)
    (hs₁ : IsStrictlyMonotoneSeq M (P₂.1 ∩ M.E, P₂.2 ∩ M.E)
      (P₁.1 ∩ M.E, P₁.2 ∩ M.E) s₁ (P₂.1 ∩ M.E, P₂.2 ∩ M.E))
    (hs₂ : IsStrictlyMonotoneSeq N (P₂.1 ∩ N.E, P₂.2 ∩ N.E)
      (P₁.1 ∩ N.E, P₁.2 ∩ N.E) s₂ (P₂.1 ∩ N.E, P₂.2 ∩ N.E))
    [M.RankFinite] [N.RankFinite] :
    IsStrictlyMonotoneSeq (M.disjointSum N hd) P₂ P₁ (s₁ ++ s₂) P₂ := by
  have hl1 := isExchangeSeq_disjointSum_left (hd := hd) hs₁.isExchangeSeq
    (isBasisPair_inter_right h₁)
  have hl2 := isExchangeSeq_disjointSum_right (hd := hd) (isBasisPair_inter_left h₂)
    hs₂.isExchangeSeq
  have happ : IsExchangeSeq (M.disjointSum N hd) P₁ (s₁ ++ s₂) P₂ := by
    have := hl1.append hl2
    rwa [← disjointSum_pair_eq h₁, ← disjointSum_pair_eq h₂] at this
  have hRF : (M.disjointSum N hd).RankFinite := h₁.isBase_fst.rankFinite_of_finite <| by
    rw [disjointSum_pair_eq h₁]
    exact (isBasisPair_inter_left h₁).finite_fst.union (isBasisPair_inter_right h₁).finite_fst
  rw [isStrictlyMonotoneSeq_iff_length_eq]
  refine ⟨happ, ?_⟩
  rw [List.length_append, hs₁.length_eq, hs₂.length_eq, disjointSum_rank M N hd]
  dsimp only
  have := disjointSum_ncard_inter_fst (P₂ := P₂) h₁
  have : ((P₁.1 ∩ M.E) ∩ (P₂.1 ∩ M.E)).ncard ≤ M.rank :=
    (isBasisPair_inter_left h₁).ncard_fst ▸
      ncard_le_ncard inter_subset_left (isBasisPair_inter_left h₁).finite_fst
  have : ((P₁.1 ∩ N.E) ∩ (P₂.1 ∩ N.E)).ncard ≤ N.rank :=
    (isBasisPair_inter_right h₁).ncard_fst ▸
      ncard_le_ncard inter_subset_left (isBasisPair_inter_right h₁).finite_fst
  omega

/-- Every direct sum of finite uniform matroids admits a strictly monotone exchange sequence between
any two compatible basis pairs. -/
theorem IsUniformDirectSum.exists_isStrictlyMonotoneSeq {N : Matroid α}
    (hN : IsUniformDirectSum N) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair N P₁) (h₂ : IsBasisPair N P₂) (hc : AreCompatible P₁ P₂) :
    ∃ seq, IsStrictlyMonotoneSeq N P₂ P₁ seq P₂ := by
  induction hN generalizing P₁ P₂ with
  | empty =>
    have hP1 : P₁ = (∅, ∅) := Prod.ext (emptyOn_isBase_iff.mp h₁.isBase_fst)
      (emptyOn_isBase_iff.mp h₁.isBase_snd)
    have hP2 : P₂ = (∅, ∅) := Prod.ext (emptyOn_isBase_iff.mp h₂.isBase_fst)
      (emptyOn_isBase_iff.mp h₂.isBase_snd)
    subst hP1; subst hP2; exact ⟨[], .nil h₁⟩
  | @cons E hE k N' hN' hd ih =>
    have := hN'.rankFinite
    obtain ⟨s₁, hs₁⟩ := exists_isStrictlyMonotoneSeq_unifOn hE k
      (isBasisPair_inter_left h₁) (isBasisPair_inter_left h₂) (areCompatible_inter hc E)
    obtain ⟨s₂, hs₂⟩ := ih (isBasisPair_inter_right h₁) (isBasisPair_inter_right h₂)
      (areCompatible_inter hc N'.E)
    exact ⟨s₁ ++ s₂, isStrictlyMonotoneSeq_disjointSum_combine h₁ h₂ hs₁ hs₂⟩

end UniformAndDirectSum

/-! ### 3. Bérczi–Schwarcz 4-hyperedge obstruction and detour on elementary split matroids -/

section ElementarySplitExchange

variable {α : Type*}

/-- Every elementary split matroid admits an injective hyperedge presentation (eliminating duplicate
hyperedges by retaining the minimum capacity bound). -/
private lemma IsElementarySplitMatroid.exists_injective {M : Matroid α}
    (hM : IsElementarySplitMatroid M) :
    ∃ (S : Set α) (hS : S.Finite) (r q : ℕ) (H : Fin q → Set α) (rkBound : Fin q → ℕ)
      (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i),
      Function.Injective H ∧ M = elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl := by
  obtain ⟨S, hS, r, q₀, H₀, rkb₀, hrS, hHS₀, hinter₀, hcompl₀, rfl⟩ := hM
  suffices ∀ (q : ℕ) (H : Fin q → Set α) (rkb : Fin q → ℕ) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkb i + rkb j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkb i),
      ∃ (q' : ℕ) (H' : Fin q' → Set α) (rkb' : Fin q' → ℕ) (hHS' : ∀ i, H' i ⊆ S)
        (hinter' : ∀ i j, i ≠ j → (H' i ∩ H' j).ncard + r ≤ rkb' i + rkb' j)
        (hcompl' : ∀ i, r ≤ (S \ H' i).ncard + rkb' i),
        Function.Injective H' ∧
          elementarySplitMatroid S hS r H rkb hrS hHS hinter hcompl =
            elementarySplitMatroid S hS r H' rkb' hrS hHS' hinter' hcompl' by
    obtain ⟨q', H', rkb', hHS', hinter', hcompl', hinj, hEq⟩ :=
      this q₀ H₀ rkb₀ hHS₀ hinter₀ hcompl₀
    exact ⟨S, hS, r, q', H', rkb', hrS, hHS', hinter', hcompl', hinj, hEq⟩
  intro q
  induction q with
  | zero =>
    intro H rkb hHS hinter hcompl
    exact ⟨0, H, rkb, hHS, hinter, hcompl, fun i ↦ i.elim0, rfl⟩
  | succ q ih =>
    intro H rkb hHS hinter hcompl
    by_cases hinj : Function.Injective H
    · exact ⟨q + 1, H, rkb, hHS, hinter, hcompl, hinj, rfl⟩
    · simp only [Function.Injective, not_forall, exists_prop] at hinj
      obtain ⟨a, b, hHab, hab⟩ := hinj
      have hex : ∃ i₀ j₀ : Fin (q + 1), i₀ ≠ j₀ ∧ H i₀ = H j₀ ∧ rkb i₀ ≤ rkb j₀ := by
        rcases le_total (rkb a) (rkb b) with hle | hle
        · exact ⟨a, b, hab, hHab, hle⟩
        · exact ⟨b, a, Ne.symm hab, hHab.symm, hle⟩
      obtain ⟨i₀, j₀, hij, hEqH, hlerk⟩ := hex
      let f : Fin q → Fin (q + 1) := j₀.succAbove
      have hf_inj : Function.Injective f := Fin.succAbove_right_injective
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, f k₀ = i₀ := Fin.exists_succAbove_eq hij
      have hStep : elementarySplitMatroid S hS r H rkb hrS hHS hinter hcompl =
          elementarySplitMatroid S hS r (H ∘ f) (rkb ∘ f) hrS (fun k ↦ hHS (f k))
            (fun k₁ k₂ hne ↦ hinter (f k₁) (f k₂) (hf_inj.ne hne))
            (fun k ↦ hcompl (f k)) := by
        refine ext_indep rfl fun X _ ↦ ?_
        simp only [elementarySplitMatroid_indep_iff, Function.comp_apply]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ h3 (f k)⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
        intro idx
        rcases eq_or_ne idx j₀ with rfl | hidx
        · rw [← hEqH, ← hk₀]
          exact (h3 k₀).trans (congr_arg rkb hk₀ ▸ hlerk)
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hidx; exact h3 k
      obtain ⟨q', H', rkb', hHS', hinter', hcompl', hinj', hEq'⟩ :=
        ih (H ∘ f) (rkb ∘ f) (fun k ↦ hHS (f k))
          (fun k₁ k₂ hne ↦ hinter (f k₁) (f k₂) (hf_inj.ne hne)) (fun k ↦ hcompl (f k))
      exact ⟨q', H', rkb', hHS', hinter', hcompl', hinj', hStep.trans hEq'⟩

/-- Elementary blockage-counting inequality: if `1 ≤ b i`, `u i + b i ≤ k`, `∑ b i ≤ k`, and
(`2 ≤ T.card → ∑ u i ≤ k`), then `2 * ∑ u i * b i ≤ k ^ 2`, with equality (for `1 ≤ k`) only when
`T.card = 2` and `2 * u i = k ∧ 2 * b i = k` for all `i ∈ T`. -/
private lemma two_mul_sum_mul_le_sq {ι : Type*} (T : Finset ι)
    (u b : ι → ℕ) (k : ℕ)
    (hb_pos : ∀ i ∈ T, 1 ≤ b i) (hub : ∀ i ∈ T, u i + b i ≤ k)
    (hsum_b : (∑ i ∈ T, b i) ≤ k) (hsum_u : 2 ≤ T.card → (∑ i ∈ T, u i) ≤ k) :
    2 * (∑ i ∈ T, u i * b i) ≤ k ^ 2 ∧
      (1 ≤ k → 2 * (∑ i ∈ T, u i * b i) = k ^ 2 →
        T.card = 2 ∧ ∀ i ∈ T, 2 * u i = k ∧ 2 * b i = k) := by
  classical
  by_cases hc0 : T.card = 0
  · rw [Finset.card_eq_zero.mp hc0]
    exact ⟨by simp, fun hk heq ↦ by simp at heq; nlinarith⟩
  by_cases hc1 : T.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hc1
    simp only [Finset.sum_singleton, Finset.mem_singleton] at hb_pos hub ⊢
    have hb₀ := hb_pos i₀ rfl; have hub₀ := hub i₀ rfl
    exact ⟨by nlinarith, fun hk heq ↦ by exfalso; nlinarith⟩
  have hc2 : 2 ≤ T.card := by omega
  have hsu := hsum_u hc2
  by_cases hbig : ∃ i₀ ∈ T, k < 2 * u i₀
  · obtain ⟨i₀, hi₀, hgt⟩ := hbig
    have hsu' : (∑ j ∈ T.erase i₀, u j) ≤ k - u i₀ := by
      have := Finset.add_sum_erase T u hi₀; omega
    have hsb' : (∑ j ∈ T.erase i₀, b j) ≤ k - b i₀ := by
      have := Finset.add_sum_erase T b hi₀; omega
    have hprod : (∑ j ∈ T.erase i₀, u j * b j) ≤
        (∑ j ∈ T.erase i₀, u j) * (∑ j ∈ T.erase i₀, b j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_left (u j)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
    have hprod' : (∑ j ∈ T.erase i₀, u j * b j) ≤ (k - u i₀) * (k - b i₀) :=
      hprod.trans (Nat.mul_le_mul hsu' hsb')
    have hsplit : (∑ i ∈ T, u i * b i) = u i₀ * b i₀ + ∑ j ∈ T.erase i₀, u j * b j :=
      (Finset.add_sum_erase T (fun i ↦ u i * b i) hi₀).symm
    have hub₀ := hub i₀ hi₀; have hb₀ := hb_pos i₀ hi₀
    have hlt_sq : 2 * (u i₀ * b i₀ + (k - u i₀) * (k - b i₀)) < k ^ 2 := by
      have hu_le : u i₀ ≤ k := by omega
      have hb_le : b i₀ ≤ k := by omega
      zify [hu_le, hb_le] at hgt hub₀ hb₀ ⊢
      nlinarith [sq_nonneg (2 * (u i₀ : ℤ) - k)]
    exact ⟨by omega, fun _ heq ↦ by omega⟩
  · push Not at hbig
    have hterm : ∀ i ∈ T, (2 * u i) * b i ≤ k * b i :=
      fun i hi ↦ Nat.mul_le_mul_right (b i) (hbig i hi)
    have hsum1 : 2 * (∑ i ∈ T, u i * b i) = ∑ i ∈ T, (2 * u i) * b i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ i ∈ T, k * b i) = k * ∑ i ∈ T, b i := (Finset.mul_sum T b k).symm
    have hle1 : (∑ i ∈ T, (2 * u i) * b i) ≤ ∑ i ∈ T, k * b i := Finset.sum_le_sum hterm
    have hle2 : k * (∑ i ∈ T, b i) ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left k hsum_b
    refine ⟨by omega, fun hk heq ↦ ?_⟩
    have heq1 : (∑ i ∈ T, (2 * u i) * b i) = ∑ i ∈ T, k * b i := by omega
    have heq_b : ∑ i ∈ T, b i = k := by nlinarith
    have hall_u : ∀ i ∈ T, 2 * u i = k := fun i hi ↦ by
      have hm := (Finset.sum_eq_sum_iff_of_le hterm).mp heq1 i hi
      have hb_i := hb_pos i hi
      exact Nat.eq_of_mul_eq_mul_right (by omega) hm
    have h2su : (∑ i ∈ T, 2 * u i) ≤ 2 * k := by rw [← Finset.mul_sum]; omega
    have hcard_mul : (∑ i ∈ T, 2 * u i) = T.card * k := by
      rw [Finset.sum_congr rfl hall_u, Finset.sum_const, smul_eq_mul]
    have hcard_eq : T.card = 2 := by nlinarith
    have hle_2b : ∀ i ∈ T, 2 * b i ≤ k :=
      fun i hi ↦ by have := hub i hi; have := hall_u i hi; omega
    have hsum_2b : (∑ i ∈ T, 2 * b i) = ∑ _i ∈ T, k := by
      rw [← Finset.mul_sum, heq_b, Finset.sum_const, smul_eq_mul, hcard_eq]
    have hall_b : ∀ i ∈ T, 2 * b i = k :=
      fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hle_2b).mp hsum_2b i hi
    exact ⟨hcard_eq, fun i hi ↦ ⟨hall_u i hi, hall_b i hi⟩⟩

/-- Characterization of infeasible cross-exchanges on a basis pair `P = (R, B)` in an elementary
split matroid: for `e ∈ R \ B` and `f ∈ B \ R`, `(e, f)` fails to be feasible iff either some
`R`-tight hyperedge omits `e` and contains `f`, or some `B`-tight hyperedge contains `e` and omits
`f`. -/
private lemma not_isFeasibleExchange_elementarySplit_iff
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P : Set α × Set α} {e f : α}
    (hP : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P)
    (he : e ∈ P.1 \ P.2) (hf : f ∈ P.2 \ P.1) :
    ¬ IsFeasibleExchange (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P e f ↔
      (∃ i, IsHyperedgeTight P.1 (H i) (rkBound i) ∧ e ∉ H i ∧ f ∈ H i) ∨
        (∃ j, IsHyperedgeTight P.2 (H j) (rkBound j) ∧ e ∈ H j ∧ f ∉ H j) := by
  have hB1 := elementarySplitMatroid_isBase_iff.mp hP.isBase_fst
  have hB2 := elementarySplitMatroid_isBase_iff.mp hP.isBase_snd
  have hP1fin : P.1.Finite := hS.subset hB1.1
  have hP2fin : P.2.Finite := hS.subset hB2.1
  have hfnot1 : f ∉ P.1 \ {e} := fun h ↦ hf.2 h.1
  have henot2 : e ∉ P.2 \ {f} := fun h ↦ he.2 h.1
  have hcard1 : (insert f (P.1 \ {e})).ncard = r := by
    rw [ncard_insert_of_notMem hfnot1 (hP1fin.subset sdiff_subset)]
    have := ncard_sdiff_singleton_add_one he.1 hP1fin; omega
  have hcard2 : (insert e (P.2 \ {f})).ncard = r := by
    rw [ncard_insert_of_notMem henot2 (hP2fin.subset sdiff_subset)]
    have := ncard_sdiff_singleton_add_one hf.1 hP2fin; omega
  have hsub1 : insert f (P.1 \ {e}) ⊆ S := insert_subset (hB2.1 hf.1) (sdiff_subset.trans hB1.1)
  have hsub2 : insert e (P.2 \ {f}) ⊆ S := insert_subset (hB1.1 he.1) (sdiff_subset.trans hB2.1)
  have hstep : ∀ {X : Set α} (hXfin : X.Finite) (x y : α) (_hx : x ∈ X) (hy : y ∉ X \ {x})
      (i : Fin q), (X ∩ H i).ncard ≤ rkBound i →
      (rkBound i < (insert y (X \ {x}) ∩ H i).ncard ↔
        (X ∩ H i).ncard = rkBound i ∧ x ∉ H i ∧ y ∈ H i) := by
    intro X hXfin x y hx hy i hle
    by_cases hxH : x ∈ H i
    · have hs : ((X \ {x}) ∩ H i).ncard + 1 = (X ∩ H i).ncard := by
        have hEq : (X \ {x}) ∩ H i = (X ∩ H i) \ {x} := by tauto_set
        rw [hEq]; exact ncard_sdiff_singleton_add_one ⟨hx, hxH⟩ (hXfin.subset inter_subset_left)
      by_cases hyH : y ∈ H i
      · have hEq : insert y (X \ {x}) ∩ H i = insert y ((X \ {x}) ∩ H i) := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
        rw [hEq, ncard_insert_of_notMem (fun (h : y ∈ (X \ {x}) ∩ H i) ↦ hy h.1)
          ((hXfin.subset sdiff_subset).subset inter_subset_left)]
        simp only [hxH, not_true_eq_false, false_and, and_false, iff_false]; omega
      · have hEq : insert y (X \ {x}) ∩ H i = (X \ {x}) ∩ H i := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
        rw [hEq]; simp only [hxH, not_true_eq_false, false_and, and_false, iff_false]; omega
    · have hEq0 : (X \ {x}) ∩ H i = X ∩ H i := by
        ext z; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; grind
      by_cases hyH : y ∈ H i
      · have hEq : insert y (X \ {x}) ∩ H i = insert y (X ∩ H i) := by
          rw [← hEq0]
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
        have hynot : y ∉ X ∩ H i := fun h ↦ hy ((hEq0.symm ▸ h : y ∈ (X \ {x}) ∩ H i).1)
        rw [hEq, ncard_insert_of_notMem hynot (hXfin.subset inter_subset_left)]
        simp only [hxH, not_false_eq_true, hyH, and_self, and_true]; omega
      · have hEq : insert y (X \ {x}) ∩ H i = X ∩ H i := by
          rw [← hEq0]
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
        rw [hEq]; simp only [hyH, and_false, iff_false]; omega
  rw [isFeasibleExchange_iff, and_iff_right he, and_iff_right hf,
    elementarySplitMatroid_isBase_iff, elementarySplitMatroid_isBase_iff,
    and_iff_right hsub1, and_iff_right hcard1, and_iff_right hsub2, and_iff_right hcard2,
    not_and_or]
  simp only [not_forall, not_le, isHyperedgeTight_iff]
  exact or_congr (exists_congr fun i ↦ hstep hP1fin e f he.1 hfnot1 i (hB1.2.2 i))
    (exists_congr fun j ↦ (hstep hP2fin f e hf.1 henot2 j (hB2.2.2 j)).trans
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩)

/-- Four-hyperedge obstruction data on an elementary split matroid for compatible basis pairs
`P, P', P₂`. -/
structure Obstruction4 {q : ℕ} (H : Fin q → Set α) (rkBound : Fin q → ℕ)
    (P P' P₂ : Set α × Set α) (i₁ i₂ i₃ i₄ : Fin q) : Prop where
  ne12 : i₁ ≠ i₂
  ne13 : i₁ ≠ i₃
  ne14 : i₁ ≠ i₄
  ne23 : i₂ ≠ i₃
  ne24 : i₂ ≠ i₄
  ne34 : i₃ ≠ i₄
  tightP_1 : IsHyperedgeTight P.1 (H i₁) (rkBound i₁)
  tightP_3 : IsHyperedgeTight P.1 (H i₃) (rkBound i₃)
  tightP'_1 : IsHyperedgeTight P'.1 (H i₁) (rkBound i₁)
  tightP'_3 : IsHyperedgeTight P'.1 (H i₃) (rkBound i₃)
  tightP₂_1 : IsHyperedgeTight P₂.1 (H i₁) (rkBound i₁)
  tightP₂_3 : IsHyperedgeTight P₂.1 (H i₃) (rkBound i₃)
  tightP_2 : IsHyperedgeTight P.2 (H i₂) (rkBound i₂)
  tightP_4 : IsHyperedgeTight P.2 (H i₄) (rkBound i₄)
  tightP'_2 : IsHyperedgeTight P'.2 (H i₂) (rkBound i₂)
  tightP'_4 : IsHyperedgeTight P'.2 (H i₄) (rkBound i₄)
  tightP₂_2 : IsHyperedgeTight P₂.2 (H i₂) (rkBound i₂)
  tightP₂_4 : IsHyperedgeTight P₂.2 (H i₄) (rkBound i₄)
  sub_symmDiff : (P.1 ∩ P₂.2) ∪ (P.2 ∩ P₂.1) ⊆
    symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)
  quad12 : (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂).Nonempty
  quad34 : (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄).Nonempty
  quad14 : (P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄).Nonempty
  quad23 : (P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃).Nonempty

lemma Obstruction4.swap {q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {P P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P P' P₂ i₁ i₂ i₃ i₄) :
    Obstruction4 H rkBound P.swap P'.swap P₂.swap i₄ i₁ i₂ i₃ where
  ne12 := obs.ne14.symm
  ne13 := obs.ne24.symm
  ne14 := obs.ne34.symm
  ne23 := obs.ne12
  ne24 := obs.ne13
  ne34 := obs.ne23
  tightP_1 := obs.tightP_4
  tightP_3 := obs.tightP_2
  tightP'_1 := obs.tightP'_4
  tightP'_3 := obs.tightP'_2
  tightP₂_1 := obs.tightP₂_4
  tightP₂_3 := obs.tightP₂_2
  tightP_2 := obs.tightP_1
  tightP_4 := obs.tightP_3
  tightP'_2 := obs.tightP'_1
  tightP'_4 := obs.tightP'_3
  tightP₂_2 := obs.tightP₂_1
  tightP₂_4 := obs.tightP₂_3
  sub_symmDiff := fun _ hx ↦ by
    have hsd := obs.sub_symmDiff (hx.elim Or.inr Or.inl)
    rw [symmDiff_comm (H i₄) (H i₂)]
    exact ⟨hsd.2, hsd.1⟩
  quad12 := by obtain ⟨x, hx⟩ := obs.quad14; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  quad34 := obs.quad23
  quad14 := by obtain ⟨x, hx⟩ := obs.quad34; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  quad23 := obs.quad12

/-- Stuck-pair four-hyperedge obstruction for a non-target endpoint `P'` of a maximal strictly
monotone exchange sequence in an elementary split matroid. -/
lemma stuck_pair_four_hyperedges
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    (_hHinj : Function.Injective H)
    {P' P₂ : Set α × Set α}
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc : AreCompatible P' P₂) (hneP : P' ≠ P₂)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f) :
    ∃ i₁ i₂ i₃ i₄ : Fin q, Obstruction4 H rkBound P' P' P₂ i₁ i₂ i₃ i₄ := by
  classical
  have hB'1 := elementarySplitMatroid_isBase_iff.mp hP'.isBase_fst
  have hB'2 := elementarySplitMatroid_isBase_iff.mp hP'.isBase_snd
  have hB₂1 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_fst
  have hB₂2 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_snd
  set DR := P'.1 ∩ P₂.2
  set DB := P'.2 ∩ P₂.1
  have hDRfin : DR.Finite := hS.subset (inter_subset_left.trans hB'1.1)
  have hDBfin : DB.Finite := hS.subset (inter_subset_left.trans hB'2.1)
  set k := DR.ncard
  have hkDB : DB.ncard = k := (hc.ncard_fst_inter_snd_eq hP' hP₂).symm
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have h0 : DR.ncard = 0 := by omega
    have hsub1 : P'.1 ⊆ P₂.1 :=
      sdiff_eq_empty.mp (hc.fst_sdiff_fst hP' hP₂ ▸ (ncard_eq_zero hDRfin).mp h0)
    have hEq1 : P'.1 = P₂.1 :=
      eq_of_subset_of_ncard_le hsub1 (by rw [hB'1.2.1, hB₂1.2.1]) (hS.subset hB₂1.1)
    have hEq2 : P'.2 = P₂.2 := by
      have c1 : P'.2 = (P'.1 ∪ P'.2) \ P'.1 := by
        rw [union_sdiff_left, hP'.disjoint.sdiff_eq_right]
      have c2 : P₂.2 = (P₂.1 ∪ P₂.2) \ P₂.1 := by
        rw [union_sdiff_left, hP₂.disjoint.sdiff_eq_right]
      rw [c1, c2, hc, hEq1]
    exact hneP (Prod.ext hEq1 hEq2)
  have side_props : ∀ (A C A₂ C₂ : Set α)
      (_hA : A ⊆ S ∧ A.ncard = r ∧ ∀ i, (A ∩ H i).ncard ≤ rkBound i)
      (_hA₂ : A₂ ⊆ S ∧ A₂.ncard = r ∧ ∀ i, (A₂ ∩ H i).ncard ≤ rkBound i)
      (_hdjAC : Disjoint A C) (_hDA_eq : A \ A₂ = A ∩ C₂) (_hDC_eq : A₂ \ A = C ∩ A₂)
      (_hDA_card : (A ∩ C₂).ncard = k) (_hDC_card : (C ∩ A₂).ncard = k),
      let T := Finset.univ.filter fun i : Fin q ↦
        (A ∩ H i).ncard = rkBound i ∧ ((C ∩ A₂) ∩ H i).Nonempty
      (∀ i ∈ T, 1 ≤ ((C ∩ A₂) ∩ H i).ncard) ∧
      (∀ i ∈ T, ((A ∩ C₂) \ H i).ncard + ((C ∩ A₂) ∩ H i).ncard ≤ k) ∧
      (∑ i ∈ T, ((C ∩ A₂) ∩ H i).ncard) ≤ k ∧
      (2 ≤ T.card → (∑ i ∈ T, ((A ∩ C₂) \ H i).ncard) ≤ k) := by
    intro A C A₂ C₂ hA hA₂ hdjAC hDA_eq hDC_eq hDA_card hDC_card T
    have hAfin : A.Finite := hS.subset hA.1
    have hA₂fin : A₂.Finite := hS.subset hA₂.1
    have hDAfin : (A ∩ C₂).Finite := hAfin.subset inter_subset_left
    have hDCfin : (C ∩ A₂).Finite := hA₂fin.subset inter_subset_right
    refine ⟨fun i hi ↦ (ncard_pos (hDCfin.subset inter_subset_left)).mpr
      (Finset.mem_filter.mp hi).2.2, fun i hi ↦ ?_, ?_, fun _ ↦ ?_⟩
    · obtain ⟨_, ht, _⟩ := Finset.mem_filter.mp hi
      have h1 := ncard_inter_split (B := A₂) (H := H i) hAfin
      have h2 := ncard_inter_split (B := A) (H := H i) hA₂fin
      rw [hDA_eq] at h1
      rw [inter_comm A₂ A, hDC_eq] at h2
      have h3 := ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ C₂) (H i) hDAfin
      have hle_rk := hA₂.2.2 i; omega
    · have hpw : (T : Set (Fin q)).PairwiseDisjoint (fun i ↦ (hDCfin.subset inter_subset_left :
          ((C ∩ A₂) ∩ H i).Finite).toFinset) := by
        intro i hi j hj hij
        simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
        intro x hx1 hx2
        have hd := isHyperedgeTight_double hAfin
          ((hS.subset (hHS i)).subset inter_subset_left) hA.2.1.le (hinter i j hij)
          (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1
        exact hdjAC.notMem_of_mem_left (hd.2.1 ⟨hx1.2, hx2.2⟩) hx1.1.1
      have hsub_u : T.biUnion (fun i ↦ (hDCfin.subset inter_subset_left :
          ((C ∩ A₂) ∩ H i).Finite).toFinset) ⊆ hDCfin.toFinset := fun x hx ↦ by
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hDCfin.mem_toFinset.mpr ((Set.Finite.mem_toFinset _).mp hxi).1
      have hle := (Finset.card_le_card hsub_u).trans_eq
        ((ncard_eq_toFinset_card _ hDCfin).symm.trans hDC_card)
      rw [Finset.card_biUnion hpw] at hle
      exact (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ncard_eq_toFinset_card _ _)).trans hle
    · have hpw : (T : Set (Fin q)).PairwiseDisjoint (fun i ↦ (hDAfin.subset sdiff_subset :
          ((A ∩ C₂) \ H i).Finite).toFinset) := by
        intro i hi j hj hij
        simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
        intro x hx1 hx2
        have hd := isHyperedgeTight_double hAfin
          ((hS.subset (hHS i)).subset inter_subset_left) hA.2.1.le (hinter i j hij)
          (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1
        exact (hd.2.2 hx1.1.1).elim hx1.2 hx2.2
      have hsub_u : T.biUnion (fun i ↦ (hDAfin.subset sdiff_subset :
          ((A ∩ C₂) \ H i).Finite).toFinset) ⊆ hDAfin.toFinset := fun x hx ↦ by
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hDAfin.mem_toFinset.mpr ((Set.Finite.mem_toFinset _).mp hxi).1
      have hle := (Finset.card_le_card hsub_u).trans_eq
        ((ncard_eq_toFinset_card _ hDAfin).symm.trans hDA_card)
      rw [Finset.card_biUnion hpw] at hle
      exact (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ncard_eq_toFinset_card _ _)).trans hle
  let TR := Finset.univ.filter fun i : Fin q ↦
    (P'.1 ∩ H i).ncard = rkBound i ∧ (DB ∩ H i).Nonempty
  let TB := Finset.univ.filter fun j : Fin q ↦
    (P'.2 ∩ H j).ncard = rkBound j ∧ (DR ∩ H j).Nonempty
  have hpR := side_props P'.1 P'.2 P₂.1 P₂.2 hB'1 hB₂1 hP'.disjoint
    (hc.fst_sdiff_fst hP' hP₂) (by rw [hc.fst_sdiff_fst' hP' hP₂, inter_comm]) rfl hkDB
  have hpB := side_props P'.2 P'.1 P₂.2 P₂.1 hB'2 hB₂2 hP'.disjoint.symm
    (hc.snd_sdiff_snd hP' hP₂) (by rw [hc.snd_sdiff_snd' hP' hP₂, inter_comm]) hkDB rfl
  let rectR (i : Fin q) : Finset (α × α) :=
    (hDRfin.subset sdiff_subset : (DR \ H i).Finite).toFinset ×ˢ
      (hDBfin.subset inter_subset_left : (DB ∩ H i).Finite).toFinset
  let rectB (j : Fin q) : Finset (α × α) :=
    (hDRfin.subset inter_subset_left : (DR ∩ H j).Finite).toFinset ×ˢ
      (hDBfin.subset sdiff_subset : (DB \ H j).Finite).toFinset
  have hcover : hDRfin.toFinset ×ˢ hDBfin.toFinset ⊆
      TR.biUnion rectR ∪ TB.biUnion rectB := by
    rintro ⟨e, f⟩ hef
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hef
    have he' : e ∈ P'.1 \ P'.2 := ⟨hef.1.1, hP'.disjoint.notMem_of_mem_left hef.1.1⟩
    have hf' : f ∈ P'.2 \ P'.1 := ⟨hef.2.1, hP'.disjoint.notMem_of_mem_right hef.2.1⟩
    have hnot := (not_isFeasibleExchange_elementarySplit_iff hP' he' hf').mp
      (hstuck e hef.1 f hef.2)
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    rcases hnot with ⟨i, ht, heH, hfH⟩ | ⟨j, ht, heH, hfH⟩
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht, ⟨f, hef.2, hfH⟩⟩,
        by simp [rectR, hef.1, heH, hef.2, hfH]⟩
    · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht, ⟨e, hef.1, heH⟩⟩,
        by simp [rectB, hef.1, heH, hef.2, hfH]⟩
  have hk_sq : k ^ 2 ≤ (∑ i ∈ TR, (DR \ H i).ncard * (DB ∩ H i).ncard) +
      (∑ j ∈ TB, (DB \ H j).ncard * (DR ∩ H j).ncard) := by
    have hc1 := Finset.card_le_card hcover
    rw [Finset.card_product, ← ncard_eq_toFinset_card DR hDRfin,
      ← ncard_eq_toFinset_card DB hDBfin, hkDB] at hc1
    change k * k ≤ _ at hc1
    rw [← sq] at hc1
    have hc2 := Finset.card_union_le (TR.biUnion rectR) (TB.biUnion rectB)
    have hcR : (TR.biUnion rectR).card ≤ ∑ i ∈ TR, (DR \ H i).ncard * (DB ∩ H i).ncard := by
      refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [Finset.card_product, ← ncard_eq_toFinset_card _ (hDRfin.subset sdiff_subset),
        ← ncard_eq_toFinset_card _ (hDBfin.subset inter_subset_left)]
    have hcB : (TB.biUnion rectB).card ≤ ∑ j ∈ TB, (DB \ H j).ncard * (DR ∩ H j).ncard := by
      refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [Finset.card_product, ← ncard_eq_toFinset_card _ (hDRfin.subset inter_subset_left),
        ← ncard_eq_toFinset_card _ (hDBfin.subset sdiff_subset), mul_comm]
    omega
  have halgR := two_mul_sum_mul_le_sq TR (fun i ↦ (DR \ H i).ncard)
    (fun i ↦ (DB ∩ H i).ncard) k hpR.1 hpR.2.1 hpR.2.2.1 hpR.2.2.2
  have halgB := two_mul_sum_mul_le_sq TB (fun j ↦ (DB \ H j).ncard)
    (fun j ↦ (DR ∩ H j).ncard) k hpB.1 hpB.2.1 hpB.2.2.1 hpB.2.2.2
  obtain ⟨hcTR, heqTR⟩ := halgR.2 hk_pos (by omega)
  obtain ⟨hcTB, heqTB⟩ := halgB.2 hk_pos (by omega)
  obtain ⟨i₁, i₃, hi₁₃, hTR_eq⟩ := Finset.card_eq_two.mp hcTR
  obtain ⟨j₀, j₁, hj₀₁, hTB_eq⟩ := Finset.card_eq_two.mp hcTB
  have hi₁_mem : i₁ ∈ TR := hTR_eq ▸ Finset.mem_insert_self _ _
  have hi₃_mem : i₃ ∈ TR := hTR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hj₀_mem : j₀ ∈ TB := hTB_eq ▸ Finset.mem_insert_self _ _
  have hj₁_mem : j₁ ∈ TB := hTB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have htightR'1 : IsHyperedgeTight P'.1 (H i₁) (rkBound i₁) := (Finset.mem_filter.mp hi₁_mem).2.1
  have htightR'3 : IsHyperedgeTight P'.1 (H i₃) (rkBound i₃) := (Finset.mem_filter.mp hi₃_mem).2.1
  have htightB'0 : IsHyperedgeTight P'.2 (H j₀) (rkBound j₀) := (Finset.mem_filter.mp hj₀_mem).2.1
  have htightB'1 : IsHyperedgeTight P'.2 (H j₁) (rkBound j₁) := (Finset.mem_filter.mp hj₁_mem).2.1
  have tight_and_symm : ∀ (A C A₂ C₂ : Set α) (a b : Fin q) (hab : a ≠ b)
      (hA : A ⊆ S ∧ A.ncard = r ∧ ∀ i, (A ∩ H i).ncard ≤ rkBound i)
      (hA₂ : A₂ ⊆ S ∧ A₂.ncard = r ∧ ∀ i, (A₂ ∩ H i).ncard ≤ rkBound i)
      (_hdjAC : Disjoint A C) (hDA_eq : A \ A₂ = A ∩ C₂) (hDC_eq : A₂ \ A = C ∩ A₂)
      (hDA_card : (A ∩ C₂).ncard = k)
      (hta : IsHyperedgeTight A (H a) (rkBound a)) (htb : IsHyperedgeTight A (H b) (rkBound b))
      (hua : 2 * ((A ∩ C₂) \ H a).ncard = k ∧ 2 * ((C ∩ A₂) ∩ H a).ncard = k)
      (hub : 2 * ((A ∩ C₂) \ H b).ncard = k ∧ 2 * ((C ∩ A₂) ∩ H b).ncard = k),
      IsHyperedgeTight A₂ (H a) (rkBound a) ∧ IsHyperedgeTight A₂ (H b) (rkBound b) ∧
        (A ∩ C₂) ∪ (C ∩ A₂) ⊆ symmDiff (H a) (H b) ∧
        2 * ((A ∩ C₂) ∩ H a).ncard = k ∧ 2 * ((A ∩ C₂) ∩ H b).ncard = k := by
    intro A C A₂ C₂ a b hab hA hA₂ hdjAC hDA_eq hDC_eq hDA_card hta htb hua hub
    have hAfin : A.Finite := hS.subset hA.1
    have hA₂fin : A₂.Finite := hS.subset hA₂.1
    have hDAfin : (A ∩ C₂).Finite := hAfin.subset inter_subset_left
    have hd := isHyperedgeTight_double hAfin ((hS.subset (hHS a)).subset inter_subset_left)
      hA.2.1.le (hinter a b hab) hta htb
    have h_tight_one : ∀ c : Fin q, IsHyperedgeTight A (H c) (rkBound c) →
        2 * ((A ∩ C₂) \ H c).ncard = k ∧ 2 * ((C ∩ A₂) ∩ H c).ncard = k →
        IsHyperedgeTight A₂ (H c) (rkBound c) ∧ 2 * ((A ∩ C₂) ∩ H c).ncard = k := by
      intro c htc ⟨huc, hbc⟩
      have hsp := ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ C₂) (H c) hDAfin
      have hac : 2 * ((A ∩ C₂) ∩ H c).ncard = k := by omega
      have h1 := ncard_inter_split (B := A₂) (H := H c) hAfin
      have h2 := ncard_inter_split (B := A) (H := H c) hA₂fin
      rw [hDA_eq] at h1
      rw [inter_comm A₂ A, hDC_eq] at h2
      rw [isHyperedgeTight_iff] at htc ⊢
      exact ⟨by omega, hac⟩
    obtain ⟨htA₂a, hDAa⟩ := h_tight_one a hta hua
    obtain ⟨htA₂b, hDAb⟩ := h_tight_one b htb hub
    have hd₂ := isHyperedgeTight_double hA₂fin ((hS.subset (hHS a)).subset inter_subset_left)
      hA₂.2.1.le (hinter a b hab) htA₂a htA₂b
    refine ⟨htA₂a, htA₂b, union_subset (fun x hx ↦ ?_) (fun x hx ↦ ?_), hDAa, hDAb⟩
    · have hxu : x ∈ H a ∪ H b := hd.2.2 hx.1
      have hxi : x ∉ H a ∩ H b := fun hi ↦ (hDA_eq ▸ hx).2 (hd₂.2.1 hi)
      rw [symmDiff_def]; exact hxu.elim (fun ha ↦ Or.inl ⟨ha, fun hb' ↦ hxi ⟨ha, hb'⟩⟩)
        (fun hb ↦ Or.inr ⟨hb, fun ha' ↦ hxi ⟨ha', hb⟩⟩)
    · have hxu : x ∈ H a ∪ H b := hd₂.2.2 hx.2
      have hxi : x ∉ H a ∩ H b := fun hi ↦ hdjAC.notMem_of_mem_left (hd.2.1 hi) hx.1
      rw [symmDiff_def]; exact hxu.elim (fun ha ↦ Or.inl ⟨ha, fun hb' ↦ hxi ⟨ha, hb'⟩⟩)
        (fun hb ↦ Or.inr ⟨hb, fun ha' ↦ hxi ⟨ha', hb⟩⟩)
  obtain ⟨htR₂1, htR₂3, hsymm13, hDR1, hDR3⟩ := tight_and_symm P'.1 P'.2 P₂.1 P₂.2 i₁ i₃ hi₁₃
    hB'1 hB₂1 hP'.disjoint (hc.fst_sdiff_fst hP' hP₂)
    (by rw [hc.fst_sdiff_fst' hP' hP₂, inter_comm]) rfl htightR'1 htightR'3
    (heqTR i₁ hi₁_mem) (heqTR i₃ hi₃_mem)
  obtain ⟨htB₂0, htB₂1, hsymm01_sw, hDB0, hDB1⟩ := tight_and_symm P'.2 P'.1 P₂.2 P₂.1 j₀ j₁ hj₀₁
    hB'2 hB₂2 hP'.disjoint.symm (hc.snd_sdiff_snd hP' hP₂)
    (by rw [hc.snd_sdiff_snd' hP' hP₂, inter_comm]) hkDB htightB'0 htightB'1
    (heqTB j₀ hj₀_mem) (heqTB j₁ hj₁_mem)
  have hsymm01 : DR ∪ DB ⊆ symmDiff (H j₀) (H j₁) := union_comm DR DB ▸ hsymm01_sw
  set m := (DR ∩ H i₁).ncard
  have hm_eq : 2 * m = k := hDR1
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨e₀, he₀⟩ : (DR ∩ H i₁).Nonempty :=
    (ncard_pos (hDRfin.subset inter_subset_left)).mp hm_pos
  change 2 * (DB ∩ H j₀).ncard = k at hDB0
  change 2 * (DB ∩ H j₁).ncard = k at hDB1
  have hex24 : ∃ i₂ i₄ : Fin q, i₂ ≠ i₄ ∧ TB = {i₂, i₄} ∧
      IsHyperedgeTight P'.2 (H i₂) (rkBound i₂) ∧ IsHyperedgeTight P'.2 (H i₄) (rkBound i₄) ∧
      IsHyperedgeTight P₂.2 (H i₂) (rkBound i₂) ∧ IsHyperedgeTight P₂.2 (H i₄) (rkBound i₄) ∧
      DR ∪ DB ⊆ symmDiff (H i₂) (H i₄) ∧
      (DB ∩ H i₂).ncard = m ∧ (DB ∩ H i₄).ncard = m ∧ e₀ ∈ H i₂ \ H i₄ := by
    rcases hsymm01 (Or.inl he₀.1) with he₀_0 | he₀_1
    · exact ⟨j₀, j₁, hj₀₁, hTB_eq, htightB'0, htightB'1, htB₂0, htB₂1, hsymm01,
        by omega, by omega, he₀_0⟩
    · exact ⟨j₁, j₀, hj₀₁.symm, by rw [hTB_eq, Finset.pair_comm], htightB'1, htightB'0,
        htB₂1, htB₂0, symmDiff_comm (H j₀) (H j₁) ▸ hsymm01, by omega, by omega, he₀_1⟩
  obtain ⟨i₂, i₄, hi₂₄, hTB24, htB'2, htB'4, htB₂2, htB₂4, hsymm24, hDB2_m, hDB4_m, he₀_24⟩ :=
    hex24
  have hDB1_sub : DB ∩ H i₁ ⊆ DB ∩ H i₄ := by
    intro f ⟨hfDB, hfH1⟩
    have hf13 : f ∈ H i₁ \ H i₃ :=
      (hsymm13 (Or.inr hfDB)).resolve_right fun h ↦ h.2 hfH1
    have he₀_not2 : e₀ ∈ P'.1 \ P'.2 := ⟨he₀.1.1, hP'.disjoint.notMem_of_mem_left he₀.1.1⟩
    have hf_not1 : f ∈ P'.2 \ P'.1 := ⟨hfDB.1, hP'.disjoint.notMem_of_mem_right hfDB.1⟩
    rcases (not_isFeasibleExchange_elementarySplit_iff hP' he₀_not2 hf_not1).mp
      (hstuck e₀ he₀.1 f hfDB) with ⟨i, hti, heHi, hfHi⟩ | ⟨j, htj, heHj, hfHj⟩
    · have hiTR : i ∈ TR := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti, ⟨f, hfDB, hfHi⟩⟩
      rw [hTR_eq, Finset.mem_insert, Finset.mem_singleton] at hiTR
      rcases hiTR with rfl | hi_eq
      · exact absurd he₀.2 heHi
      · exact absurd (hi_eq ▸ hfHi) hf13.2
    · have hjTB : j ∈ TB := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htj, ⟨e₀, he₀.1, heHj⟩⟩
      rw [hTB24, Finset.mem_insert, Finset.mem_singleton] at hjTB
      rcases hjTB with rfl | hj_eq
      · exact ⟨hfDB, ((hsymm24 (Or.inr hfDB)).resolve_left fun h2 ↦ hfHj h2.1).1⟩
      · exact absurd (hj_eq ▸ heHj) he₀_24.2
  have hDB1_card : (DB ∩ H i₁).ncard = m := by
    have h := (heqTR i₁ hi₁_mem).2; change 2 * (DB ∩ H i₁).ncard = k at h; omega
  have hDB1_eq_4 : DB ∩ H i₁ = DB ∩ H i₄ :=
    eq_of_subset_of_ncard_le hDB1_sub (by rw [hDB4_m, hDB1_card]) (hDBfin.subset inter_subset_left)
  have hDB3_eq_2 : DB ∩ H i₃ = DB ∩ H i₂ := by
    ext f; constructor
    · intro ⟨hfDB, hf3⟩
      have hfnot1 : f ∉ H i₁ := ((hsymm13 (Or.inr hfDB)).resolve_left fun h ↦ h.2 hf3).2
      have hfnot4 : f ∉ H i₄ := fun hf4 ↦
        hfnot1 (show f ∈ DB ∩ H i₁ from hDB1_eq_4.symm ▸ ⟨hfDB, hf4⟩).2
      exact ⟨hfDB, ((hsymm24 (Or.inr hfDB)).resolve_right fun h ↦ hfnot4 h.1).1⟩
    · intro ⟨hfDB, hf2⟩
      have hfnot4 : f ∉ H i₄ := ((hsymm24 (Or.inr hfDB)).resolve_right fun h ↦ h.2 hf2).2
      have hfnot1 : f ∉ H i₁ := fun hf1 ↦
        hfnot4 (show f ∈ DB ∩ H i₄ from hDB1_eq_4 ▸ ⟨hfDB, hf1⟩).2
      exact ⟨hfDB, ((hsymm13 (Or.inr hfDB)).resolve_left fun h ↦ hfnot1 h.1).1⟩
  obtain ⟨f₀, hf₀⟩ : (DB ∩ H i₁).Nonempty :=
    (ncard_pos (hDBfin.subset inter_subset_left)).mp (by omega)
  have hf₀_42 : f₀ ∈ H i₄ \ H i₂ :=
    (hsymm24 (Or.inr hf₀.1)).resolve_left fun h2 ↦ h2.2 (hDB1_eq_4 ▸ hf₀ : f₀ ∈ DB ∩ H i₄).2
  have hDR1_sub : DR ∩ H i₁ ⊆ DR ∩ H i₂ := by
    intro e ⟨heDR, heH1⟩
    have hf₀13 : f₀ ∈ H i₁ \ H i₃ :=
      (hsymm13 (Or.inr hf₀.1)).resolve_right fun h ↦ h.2 hf₀.2
    have he_not2 : e ∈ P'.1 \ P'.2 := ⟨heDR.1, hP'.disjoint.notMem_of_mem_left heDR.1⟩
    have hf₀_not1 : f₀ ∈ P'.2 \ P'.1 := ⟨hf₀.1.1, hP'.disjoint.notMem_of_mem_right hf₀.1.1⟩
    rcases (not_isFeasibleExchange_elementarySplit_iff hP' he_not2 hf₀_not1).mp
      (hstuck e heDR f₀ hf₀.1) with ⟨i, hti, heHi, hfHi⟩ | ⟨j, htj, heHj, hfHj⟩
    · have hiTR : i ∈ TR := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti, ⟨f₀, hf₀.1, hfHi⟩⟩
      rw [hTR_eq, Finset.mem_insert, Finset.mem_singleton] at hiTR
      rcases hiTR with rfl | hi_eq
      · exact absurd heH1 heHi
      · exact absurd (hi_eq ▸ hfHi) hf₀13.2
    · have hjTB : j ∈ TB := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htj, ⟨e, heDR, heHj⟩⟩
      rw [hTB24, Finset.mem_insert, Finset.mem_singleton] at hjTB
      rcases hjTB with rfl | hj_eq
      · exact ⟨heDR, heHj⟩
      · exact absurd hf₀_42.1 (hj_eq ▸ hfHj)
  have hDR2_card : (DR ∩ H i₂).ncard = m := by
    have hj2 : i₂ ∈ TB := hTB24 ▸ Finset.mem_insert_self _ _
    have h := (heqTB i₂ hj2).2; change 2 * (DR ∩ H i₂).ncard = k at h; omega
  have hDR1_eq_2 : DR ∩ H i₁ = DR ∩ H i₂ :=
    eq_of_subset_of_ncard_le hDR1_sub (by rw [hDR2_card]) (hDRfin.subset inter_subset_left)
  have hDR3_eq_4 : DR ∩ H i₃ = DR ∩ H i₄ := by
    ext e; constructor
    · intro ⟨heDR, he3⟩
      have henot1 : e ∉ H i₁ := ((hsymm13 (Or.inl heDR)).resolve_left fun h ↦ h.2 he3).2
      have henot2 : e ∉ H i₂ := fun he2 ↦
        henot1 (show e ∈ DR ∩ H i₁ from hDR1_eq_2.symm ▸ ⟨heDR, he2⟩).2
      exact ⟨heDR, ((hsymm24 (Or.inl heDR)).resolve_left fun h ↦ henot2 h.1).1⟩
    · intro ⟨heDR, he4⟩
      have henot2 : e ∉ H i₂ := ((hsymm24 (Or.inl heDR)).resolve_left fun h ↦ h.2 he4).2
      have henot1 : e ∉ H i₁ := fun he1 ↦
        henot2 (show e ∈ DR ∩ H i₂ from hDR1_eq_2 ▸ ⟨heDR, he1⟩).2
      exact ⟨heDR, ((hsymm13 (Or.inl heDR)).resolve_left fun h ↦ henot1 h.1).1⟩
  have hi₁₂ : i₁ ≠ i₂ := fun h_eq ↦ by
    obtain ⟨b, hb⟩ : (DB ∩ H i₂).Nonempty :=
      (ncard_pos (hDBfin.subset inter_subset_left)).mp (by omega)
    have hb3 : b ∈ DB ∩ H i₃ := hDB3_eq_2.symm ▸ hb
    have hb1 : b ∈ H i₁ := h_eq ▸ hb.2
    exact (hsymm13 (Or.inr hb.1)).elim (fun h1 ↦ h1.2 hb3.2) (fun h3 ↦ h3.2 hb1)
  have hi₁₄ : i₁ ≠ i₄ := fun h_eq ↦ he₀_24.2 (h_eq ▸ he₀.2)
  have hi₂₃ : i₂ ≠ i₃ := fun h_eq ↦ by
    have he3 : e₀ ∈ H i₃ := h_eq ▸ he₀_24.1
    exact (hsymm13 (Or.inl he₀.1)).elim (fun h1 ↦ h1.2 he3) (fun h3 ↦ h3.2 he₀.2)
  have hi₃₄ : i₃ ≠ i₄ := fun h_eq ↦ by
    have hf3 : f₀ ∈ H i₃ := h_eq.symm ▸ hf₀_42.1
    exact (hsymm13 (Or.inr hf₀.1)).elim (fun h1 ↦ h1.2 hf3) (fun h3 ↦ h3.2 hf₀.2)
  have hq1 : DR ∩ H i₁ ∩ H i₂ = DR ∩ H i₁ :=
    inter_eq_self_of_subset_left fun x hx ↦ (hDR1_eq_2 ▸ hx : x ∈ DR ∩ H i₂).2
  have hq2 : DR ∩ H i₃ ∩ H i₄ = DR ∩ H i₃ :=
    inter_eq_self_of_subset_left fun x hx ↦ (hDR3_eq_4 ▸ hx : x ∈ DR ∩ H i₄).2
  have hq3 : DB ∩ H i₁ ∩ H i₄ = DB ∩ H i₁ :=
    inter_eq_self_of_subset_left fun x hx ↦ (hDB1_eq_4 ▸ hx : x ∈ DB ∩ H i₄).2
  have hq4 : DB ∩ H i₂ ∩ H i₃ = DB ∩ H i₂ :=
    inter_eq_self_of_subset_left fun x hx ↦ (hDB3_eq_2.symm ▸ hx : x ∈ DB ∩ H i₃).2
  have hDR3_card : (DR ∩ H i₃).ncard = m := by
    change 2 * (DR ∩ H i₃).ncard = k at hDR3; omega
  have hne12 : (DR ∩ H i₁ ∩ H i₂).Nonempty := by
    rw [hq1]; exact (ncard_pos (hDRfin.subset inter_subset_left)).mp (by omega)
  have hne34 : (DR ∩ H i₃ ∩ H i₄).Nonempty := by
    rw [hq2]; exact (ncard_pos (hDRfin.subset inter_subset_left)).mp (by omega)
  have hne14 : (DB ∩ H i₁ ∩ H i₄).Nonempty := by
    rw [hq3]; exact (ncard_pos (hDBfin.subset inter_subset_left)).mp (by omega)
  have hne23 : (DB ∩ H i₂ ∩ H i₃).Nonempty := by
    rw [hq4]; exact (ncard_pos (hDBfin.subset inter_subset_left)).mp (by omega)
  exact ⟨i₁, i₂, i₃, i₄, ⟨hi₁₂, hi₁₃, hi₁₄, hi₂₃, hi₂₄, hi₃₄,
    htightR'1, htightR'3, htightR'1, htightR'3, htR₂1, htR₂3,
    htB'2, htB'4, htB'2, htB'4, htB₂2, htB₂4, subset_inter hsymm13 hsymm24,
    hne12, hne34, hne14, hne23⟩⟩

/-- Tracking sets, length, and element multiplicity along a strictly monotone exchange sequence. -/
lemma isStrictlyMonotoneSeq_track {M : Matroid α} [M.Finite]
    {P₂ P P' : Set α × Set α} {seq : List (α × α)}
    (hP₂ : IsBasisPair M P₂) (hc : AreCompatible P P₂)
    (hseq : IsStrictlyMonotoneSeq M P₂ P seq P') :
    P'.1 ∩ P₂.2 ⊆ P.1 ∩ P₂.2 ∧ P'.2 ∩ P₂.1 ⊆ P.2 ∩ P₂.1 ∧
      P.1 ∩ P₂.1 ⊆ P'.1 ∩ P₂.1 ∧ P.2 ∩ P₂.2 ⊆ P'.2 ∩ P₂.2 ∧
      (P.1 ∩ P₂.2).ncard = seq.length + (P'.1 ∩ P₂.2).ncard ∧
      (∀ x ∈ ((P.1 ∩ P₂.2) \ (P'.1 ∩ P₂.2)) ∪ ((P.2 ∩ P₂.1) \ (P'.2 ∩ P₂.1)),
        elemUseCount seq x = 1) ∧
      (∀ x ∉ ((P.1 ∩ P₂.2) \ (P'.1 ∩ P₂.2)) ∪ ((P.2 ∩ P₂.1) \ (P'.2 ∩ P₂.1)),
        elemUseCount seq x = 0) := by
  classical
  induction hseq with
  | nil hP =>
    refine ⟨Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, by simp, fun x hx ↦ ?_,
      fun x _ ↦ elemUseCount_nil x⟩
    simp at hx
  | @cons P Q' e f rest hP hf he hf_mem hrest ih =>
    have hcQ : AreCompatible (symmExchange P e f) P₂ :=
      hf.areCompatible_symmExchange.symm.trans hc
    obtain ⟨hs1, hs2, hs3, hs4, hlen, hcnt1, hcnt0⟩ := ih hcQ
    have he_int : e ∈ P.1 ∩ P₂.2 := hc.fst_sdiff_fst hP hP₂ ▸ he
    have hfnotP22 : f ∉ P₂.2 := hP₂.disjoint.notMem_of_mem_left hf_mem.2
    have henotP21 : e ∉ P₂.1 := he.2
    have hQ1 : (symmExchange P e f).1 ∩ P₂.2 = (P.1 ∩ P₂.2) \ {e} := by
      ext x; simp only [symmExchange_fst, mem_inter_iff, mem_insert_iff, mem_sdiff,
        mem_singleton_iff]; grind
    have hQ2 : (symmExchange P e f).2 ∩ P₂.1 = (P.2 ∩ P₂.1) \ {f} := by
      ext x; simp only [symmExchange_snd, mem_inter_iff, mem_insert_iff, mem_sdiff,
        mem_singleton_iff]; grind
    have hQ3 : P.1 ∩ P₂.1 ⊆ (symmExchange P e f).1 ∩ P₂.1 := fun x ⟨hx1, hx2⟩ ↦
      ⟨Or.inr ⟨hx1, fun rfl_x ↦ henotP21 (rfl_x ▸ hx2)⟩, hx2⟩
    have hQ4 : P.2 ∩ P₂.2 ⊆ (symmExchange P e f).2 ∩ P₂.2 := fun x ⟨hx1, hx2⟩ ↦
      ⟨Or.inr ⟨hx1, fun rfl_x ↦ hfnotP22 (rfl_x ▸ hx2)⟩, hx2⟩
    have hcard_e := ncard_sdiff_singleton_add_one he_int (hP.finite_fst.subset inter_subset_left)
    have he_not_P' : e ∉ Q'.1 ∩ P₂.2 := fun h ↦ (hQ1 ▸ hs1 h).2 rfl
    have hf_not_P' : f ∉ Q'.2 ∩ P₂.1 := fun h ↦ (hQ2 ▸ hs2 h).2 rfl
    have hdisj : Disjoint (P.1 ∩ P₂.2) (P.2 ∩ P₂.1) :=
      hP.disjoint.mono inter_subset_left inter_subset_left
    refine ⟨hs1.trans (hQ1 ▸ sdiff_subset), hs2.trans (hQ2 ▸ sdiff_subset),
      hQ3.trans hs3, hQ4.trans hs4, by rw [hQ1] at hlen; simp; omega, fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · by_cases hxe : x = e
      · subst hxe
        have hn1 : x ∉ (symmExchange P x f).1 ∩ P₂.2 := fun h ↦ (hQ1 ▸ h).2 rfl
        have hn2 : x ∉ (symmExchange P x f).2 ∩ P₂.1 := fun h ↦
          hdisj.notMem_of_mem_left he_int (hQ2 ▸ h).1
        rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
          hcnt0 x fun h ↦ h.elim (fun h1 ↦ hn1 h1.1) (fun h2 ↦ hn2 h2.1)]
      · by_cases hxf : x = f
        · subst hxf
          have hn1 : x ∉ (symmExchange P e x).1 ∩ P₂.2 := fun h ↦
            hdisj.notMem_of_mem_right hf_mem (hQ1 ▸ h).1
          have hn2 : x ∉ (symmExchange P e x).2 ∩ P₂.1 := fun h ↦ (hQ2 ▸ h).2 rfl
          rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
            hcnt0 x fun h ↦ h.elim (fun h1 ↦ hn1 h1.1) (fun h2 ↦ hn2 h2.1)]
        · rw [elemUseCount_cons_of_ne (p := (e, f)) (Ne.symm hxe) (Ne.symm hxf)]
          exact hcnt1 x (by rw [hQ1, hQ2]; grind)
    · have hne1 : e ≠ x := fun h ↦ hx (h ▸ Or.inl ⟨he_int, he_not_P'⟩)
      have hne2 : f ≠ x := fun h ↦ hx (h ▸ Or.inr ⟨hf_mem, hf_not_P'⟩)
      rw [elemUseCount_cons_of_ne (p := (e, f)) hne1 hne2]
      exact hcnt0 x (by rw [hQ1, hQ2]; grind)

/-- Maximum-length strictly monotone sequence starting at `P` toward `P₂`. -/
lemma exists_max_isStrictlyMonotoneSeq {M : Matroid α} [M.Finite]
    {P P₂ : Set α × Set α} (hP : IsBasisPair M P) (hP₂ : IsBasisPair M P₂)
    (hc : AreCompatible P P₂) :
    ∃ seq₀ P', IsStrictlyMonotoneSeq M P₂ P seq₀ P' ∧
      ∀ s Q, IsStrictlyMonotoneSeq M P₂ P s Q → s.length ≤ seq₀.length := by
  classical
  let S_len := (Finset.range ((P.1 ∩ P₂.2).ncard + 1)).filter fun l ↦
    ∃ seq P', IsStrictlyMonotoneSeq M P₂ P seq P' ∧ seq.length = l
  have h0 : 0 ∈ S_len := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), [], P, .nil hP, rfl⟩
  obtain ⟨_, seq₀, P', hseq₀, hlen₀⟩ := Finset.mem_filter.mp (Finset.max'_mem S_len ⟨0, h0⟩)
  refine ⟨seq₀, P', hseq₀, fun s Q hs ↦ hlen₀ ▸ Finset.le_max' S_len s.length ?_⟩
  have htr := (isStrictlyMonotoneSeq_track hP₂ hc hs).2.2.2.2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), s, Q, hs, rfl⟩

/-- In an elementary split matroid, any `r`-element subset `X ⊆ S` that is tight on at least one
hyperedge `H i₀` automatically satisfies all hyperedge capacity bounds and is therefore a base. -/
theorem elementarySplitMatroid_isBase_of_tight
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {X : Set α} (hXS : X ⊆ S) (hXr : X.ncard = r)
    {i₀ : Fin q} (ht : IsHyperedgeTight X (H i₀) (rkBound i₀)) :
    (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl).IsBase X := by
  rw [elementarySplitMatroid_isBase_iff]
  refine ⟨hXS, hXr, fun k ↦ ?_⟩
  by_cases hk : k = i₀
  · subst hk; exact ht.le
  · have hXfin : X.Finite := hS.subset hXS
    have mod := ncard_union_add_ncard_inter (X ∩ H i₀) (X ∩ H k)
      (hXfin.subset inter_subset_left) (hXfin.subset inter_subset_left)
    have hu : ((X ∩ H i₀) ∪ (X ∩ H k)).ncard ≤ r := by
      rw [← inter_union_distrib_left]; exact hXr ▸ ncard_le_ncard inter_subset_left hXfin
    have hi : ((X ∩ H i₀) ∩ (X ∩ H k)).ncard ≤ (H i₀ ∩ H k).ncard := by
      have hEq : (X ∩ H i₀) ∩ (X ∩ H k) = X ∩ (H i₀ ∩ H k) := by tauto_set
      rw [hEq]
      exact ncard_le_ncard inter_subset_right ((hS.subset (hHS i₀)).subset inter_subset_left)
    have hsum := hinter i₀ k (Ne.symm hk)
    rw [isHyperedgeTight_iff] at ht
    omega

end ElementarySplitExchange

end Papers.arxiv_2211_12750

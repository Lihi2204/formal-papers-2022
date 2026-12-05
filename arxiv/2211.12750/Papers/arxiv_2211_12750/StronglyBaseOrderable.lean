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

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import Papers.arxiv_2211_12750.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted Exchange Distance in Strongly Base-Orderable Matroids

This module formalizes Section 3.1 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

Given two compatible disjoint basis pairs `P₁ = (R₁, B₁)` and `P₂ = (R₂, B₂)` of a finite-rank
strongly base-orderable matroid `M`, strong exchange bijections `φ₁ : R₁ → B₁` and
`φ₂ : R₂ → B₂` induce two fixed-point-free involutions on `R₁ ∪ B₁ = R₂ ∪ B₂`. Bipartitioning the
resulting 2-factor union into complementary bases `(S, T)` yields two candidate exchange paths
`P₁ → (S, T) → P₂` and `P₁ → (T, S) → P₂`, each formed by concatenating two strictly monotone
exchange sequences and hence using every element at most twice. Because the symmetric differences
`Rᵢ ∆ S` and `Rᵢ ∆ T` partition `R₁ ∪ B₁`, the weights of the two paths sum to
`2 * setWeight w (R₁ ∪ B₁)`, so at least one has total weight at most `setWeight w (R₁ ∪ B₁)`.

## Main declarations

- `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_bijOn_strong`: sequential symmetric
  exchange along a strong-base-orderable bijection `φ : R → B` on any subset `X ⊆ R`, producing a
  strictly monotone sequence of length `X.ncard` and weight `setWeight w (X ∪ φ '' X)`.
- `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.exists_isStrictlyMonotoneSeq_swap`: strictly
  monotone swap sequence transforming `(R, B)` into `(B, R)` in `M.rank` steps.
- `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.exists_bipartition_exchangeSeqs`: existence of
  a complementary basis pair `(S, T)` partitioning `P₁.1 ∪ P₁.2` and exchange sequences through
  `(S, T)` and `(T, S)` with element usage at most `2` and weights `w(R₁ ∆ S) + w(R₂ ∆ S)` and
  `w(R₁ ∆ T) + w(R₂ ∆ T)`.
- `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le`,
  `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le_right`,
  `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.weightedExchangeDist_le`: main weighted
  exchange theorem and weighted exchange distance bound for finite-rank strongly base-orderable
  matroids.
- `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.weightedHamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.hamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.whiteConjecture`,
  `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.gabowConjecture`: resolution of the weighted
  Hamidoune, Hamidoune, White, and Gabow conjectures for finite-rank strongly base-orderable
  matroids (and uniform/partition matroid corollaries).

## Source correspondence

In `weighted.tex`:
- Section 3.1 (, , lines 213–241):
  `exists_isStrictlyMonotoneSeq_of_bijOn_strong`,
  `IsStronglyBaseOrderable.exists_bipartition_exchangeSeqs`,
  `IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le`,
  `IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le_right`,
  `IsStronglyBaseOrderable.weightedExchangeDist_le`,
  `IsStronglyBaseOrderable.weightedHamidouneConjecture`,
  `IsStronglyBaseOrderable.hamidouneConjecture`,
  `IsStronglyBaseOrderable.whiteConjecture`,
  `IsStronglyBaseOrderable.gabowConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid
open scoped ENNReal

/-! ### 1. Sequential symmetric exchange along a strong-base-orderable bijection -/

section SequentialBijExchange

variable {α : Type*} {M : Matroid α}

/-- Intermediate basis pair `((R \ Y) ∪ φ '' Y, (B \ φ '' Y) ∪ Y)` obtained by simultaneously
exchanging `Y ⊆ R` with `φ '' Y ⊆ B`. -/
private def sboStepPair (R B : Set α) (φ : α → α) (Y : Set α) : Set α × Set α :=
  ((R \ Y) ∪ φ '' Y, (B \ φ '' Y) ∪ Y)

private lemma sboStepPair_fst (R B : Set α) (φ : α → α) (Y : Set α) :
    (sboStepPair R B φ Y).1 = (R \ Y) ∪ φ '' Y := rfl

private lemma sboStepPair_snd (R B : Set α) (φ : α → α) (Y : Set α) :
    (sboStepPair R B φ Y).2 = (B \ φ '' Y) ∪ Y := rfl

private lemma sboStepPair_empty (R B : Set α) (φ : α → α) :
    sboStepPair R B φ ∅ = (R, B) := by
  ext x <;> simp [sboStepPair]

private lemma disjoint_sboStepPair {R B Y : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) (hY : Y ⊆ R) :
    Disjoint (sboStepPair R B φ Y).1 (sboStepPair R B φ Y).2 := by
  have hφY : φ '' Y ⊆ B := (Set.image_mono hY).trans hbij.image_eq.subset
  rw [sboStepPair_fst, sboStepPair_snd, disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_union, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
  rintro (⟨hxR, hxY⟩ | hxφ) (⟨hxB, hxφ'⟩ | hxY')
  · exact hdj.notMem_of_mem_left hxR hxB
  · exact hxY hxY'
  · exact hxφ' hxφ
  · exact hdj.notMem_of_mem_left (hY hxY') (hφY hxφ)

private lemma isBasisPair_sboStepPair {R B Y : Set α} {φ : α → α}
    (hP : IsBasisPair M (R, B)) (hbij : Set.BijOn φ R B)
    (hstrong : ∀ Z ⊆ R, M.IsBase ((R \ Z) ∪ φ '' Z) ∧ M.IsBase ((B \ φ '' Z) ∪ Z))
    (hY : Y ⊆ R) : IsBasisPair M (sboStepPair R B φ Y) :=
  isBasisPair_iff.mpr ⟨(hstrong Y hY).1, (hstrong Y hY).2,
    disjoint_sboStepPair hP.disjoint hbij hY⟩

private lemma symmExchange_sboStepPair {R B Y : Set α} {φ : α → α} {x : α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) (hY : Y ⊆ R) (hx : x ∈ R \ Y) :
    symmExchange (sboStepPair R B φ Y) x (φ x) = sboStepPair R B φ (insert x Y) := by
  have hφY : φ '' Y ⊆ B := (Set.image_mono hY).trans hbij.image_eq.subset
  have hxnotφ : x ∉ φ '' Y := fun hmem ↦ hdj.notMem_of_mem_left hx.1 (hφY hmem)
  have hφnotY : φ x ∉ Y := fun hmem ↦ hdj.notMem_of_mem_left (hY hmem) (hbij.mapsTo hx.1)
  refine Prod.ext ?_ ?_
  · rw [symmExchange_fst, sboStepPair_fst, sboStepPair_fst, image_insert_eq]
    ext z
    simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨⟨hzR, hzY⟩ | hzφ, hzx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hzR, fun h ↦ h.elim hzx hzY⟩
      · exact Or.inr (Or.inr hzφ)
    · rintro (⟨hzR, hzxY⟩ | (rfl | hzφ))
      · exact Or.inr ⟨Or.inl ⟨hzR, fun hzY ↦ hzxY (Or.inr hzY)⟩, fun hzx ↦ hzxY (Or.inl hzx)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hzφ, fun hzx ↦ hxnotφ (hzx ▸ hzφ)⟩
  · rw [symmExchange_snd, sboStepPair_snd, sboStepPair_snd, image_insert_eq]
    ext z
    simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨⟨hzB, hzφ⟩ | hzY, hzφx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hzB, fun h ↦ h.elim hzφx hzφ⟩
      · exact Or.inr (Or.inr hzY)
    · rintro (⟨hzB, hzφxY⟩ | (rfl | hzY))
      · exact Or.inr ⟨Or.inl ⟨hzB, fun hzφ ↦ hzφxY (Or.inr hzφ)⟩, fun hzφx ↦ hzφxY (Or.inl hzφx)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hzY, fun hzφx ↦ hφnotY (hzφx ▸ hzY)⟩

private lemma isFeasibleExchange_sboStepPair {R B Y : Set α} {φ : α → α} {x : α}
    (hP : IsBasisPair M (R, B)) (hbij : Set.BijOn φ R B)
    (hstrong : ∀ Z ⊆ R, M.IsBase ((R \ Z) ∪ φ '' Z) ∧ M.IsBase ((B \ φ '' Z) ∪ Z))
    (hY : Y ⊆ R) (hx : x ∈ R \ Y) :
    IsFeasibleExchange M (sboStepPair R B φ Y) x (φ x) := by
  have hPY := isBasisPair_sboStepPair hP hbij hstrong hY
  have hPins := isBasisPair_sboStepPair hP hbij hstrong (insert_subset hx.1 hY)
  have heq := symmExchange_sboStepPair hP.disjoint hbij hY hx
  have hx1 : x ∈ (sboStepPair R B φ Y).1 := Or.inl hx
  have hφnot : φ x ∉ φ '' Y := by
    rintro ⟨y, hyY, hφeq⟩
    exact hx.2 (hbij.injOn (hY hyY) hx.1 hφeq ▸ hyY)
  have hφ2 : φ x ∈ (sboStepPair R B φ Y).2 := Or.inl ⟨hbij.mapsTo hx.1, hφnot⟩
  refine isFeasibleExchange_iff.mpr ⟨⟨hx1, hPY.disjoint.notMem_of_mem_left hx1⟩,
    ⟨hφ2, hPY.disjoint.notMem_of_mem_right hφ2⟩, ?_, ?_⟩
  · have h1 := congr_arg Prod.fst heq
    rw [symmExchange_fst] at h1
    exact h1.symm ▸ hPins.isBase_fst
  · have h2 := congr_arg Prod.snd heq
    rw [symmExchange_snd] at h2
    exact h2.symm ▸ hPins.isBase_snd

private lemma sboStepPair_symmDiff_fst {R B X : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) (hX : X ⊆ R) :
    symmDiff R (sboStepPair R B φ X).1 = X ∪ φ '' X := by
  have hφX : φ '' X ⊆ B := (Set.image_mono hX).trans hbij.image_eq.subset
  rw [symmDiff_def]
  ext z
  simp only [sboStepPair_fst, mem_union, mem_sdiff]
  constructor
  · rintro (⟨hzR, hznot⟩ | ⟨⟨hzR, _⟩ | hzφ, hznotR⟩)
    · exact Or.inl (by_contra fun hzX ↦ hznot (Or.inl ⟨hzR, hzX⟩))
    · exact absurd hzR hznotR
    · exact Or.inr hzφ
  · rintro (hzX | hzφ)
    · refine Or.inl ⟨hX hzX, ?_⟩
      rintro (⟨_, hznotX⟩ | hzφ')
      · exact hznotX hzX
      · exact hdj.notMem_of_mem_left (hX hzX) (hφX hzφ')
    · exact Or.inr ⟨Or.inr hzφ, fun hzR ↦ hdj.notMem_of_mem_left hzR (hφX hzφ)⟩

private lemma sboStepPair_cross_inter_eq {R B X : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) (hX : X ⊆ R) :
    (R ∩ (sboStepPair R B φ X).2) ∪ ((sboStepPair R B φ X).1 ∩ B) = X ∪ φ '' X := by
  have hφX : φ '' X ⊆ B := (Set.image_mono hX).trans hbij.image_eq.subset
  ext z
  simp only [sboStepPair_fst, sboStepPair_snd, mem_union, mem_inter_iff, mem_sdiff]
  constructor
  · rintro (⟨hzR, ⟨hzB, _⟩ | hzX⟩ | ⟨⟨hzR, _⟩ | hzφ, hzB⟩)
    · exact absurd hzB (hdj.notMem_of_mem_left hzR)
    · exact Or.inl hzX
    · exact absurd hzB (hdj.notMem_of_mem_left hzR)
    · exact Or.inr hzφ
  · rintro (hzX | hzφ)
    · exact Or.inl ⟨hX hzX, Or.inr hzX⟩
    · exact Or.inr ⟨Or.inr hzφ, hφX hzφ⟩

private lemma sboStepPair_inter_fst_eq {R B X : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) (hX : X ⊆ R) :
    R ∩ (sboStepPair R B φ X).1 = R \ X := by
  have hφX : φ '' X ⊆ B := (Set.image_mono hX).trans hbij.image_eq.subset
  ext z
  simp only [sboStepPair_fst, mem_inter_iff, mem_union, mem_sdiff]
  exact ⟨fun ⟨hzR, h⟩ ↦ h.elim id fun hzφ ↦
      False.elim (hdj.notMem_of_mem_left hzR (hφX hzφ)),
    fun ⟨hzR, hzX⟩ ↦ ⟨hzR, Or.inl ⟨hzR, hzX⟩⟩⟩

/-- Sequential symmetric exchange along a strong-base-orderable bijection `φ : R → B`: for any
subset `X ⊆ R` of a basis pair `(R, B)` in a finite-rank matroid `M`, exchanging `(x, φ x)` one
element at a time yields a strictly monotone exchange sequence from `(R, B)` to
`((R \ X) ∪ φ '' X, (B \ φ '' X) ∪ X)` of length `X.ncard` and weight `setWeight w (X ∪ φ '' X)`.
-/
theorem exists_isStrictlyMonotoneSeq_of_bijOn_strong [M.RankFinite] {R B X : Set α} {φ : α → α}
    (hP : IsBasisPair M (R, B)) (hbij : Set.BijOn φ R B)
    (hstrong : ∀ Z ⊆ R, M.IsBase ((R \ Z) ∪ φ '' Z) ∧ M.IsBase ((B \ φ '' Z) ∪ Z))
    (hX : X ⊆ R) :
    ∃ seq, IsStrictlyMonotoneSeq M ((R \ X) ∪ φ '' X, (B \ φ '' X) ∪ X) (R, B) seq
        ((R \ X) ∪ φ '' X, (B \ φ '' X) ∪ X) ∧
      seq.length = X.ncard ∧
      (∀ z, elemUseCount seq z ≤ 1) ∧
      (∀ z ∉ X ∪ φ '' X, elemUseCount seq z = 0) ∧
      ∀ w : α → ℝ, seqWeight w seq = setWeight w (X ∪ φ '' X) := by
  have hXfin : X.Finite := hP.finite_fst.subset hX
  have hφX : φ '' X ⊆ B := (Set.image_mono hX).trans hbij.image_eq.subset
  have hmain : ∀ K : Set α, K.Finite → K ⊆ X →
      ∃ seq, IsStrictlyMonotoneSeq M (sboStepPair R B φ X)
        (sboStepPair R B φ (X \ K)) seq (sboStepPair R B φ X) := by
    intro K hKfin
    refine Set.Finite.induction_on K hKfin ?_ ?_
    · intro _
      rw [Set.sdiff_empty]
      exact ⟨[], .nil (isBasisPair_sboStepPair hP hbij hstrong hX)⟩
    · intro x K' hxK' _ ih hsub
      have hxX : x ∈ X := hsub (mem_insert x K')
      have hK'X : K' ⊆ X := (subset_insert x K').trans hsub
      obtain ⟨rest, hrest⟩ := ih hK'X
      let Y : Set α := X \ insert x K'
      have hYR : Y ⊆ R := sdiff_subset.trans hX
      have hxRY : x ∈ R \ Y := ⟨hX hxX, fun hy ↦ hy.2 (mem_insert x K')⟩
      have hinsY : insert x Y = X \ K' := by
        ext z
        simp only [Y, mem_insert_iff, mem_sdiff]
        constructor
        · rintro (rfl | ⟨hzX, hnot⟩)
          · exact ⟨hxX, hxK'⟩
          · exact ⟨hzX, fun hzK' ↦ hnot (Or.inr hzK')⟩
        · rintro ⟨hzX, hznotK'⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzX, fun h ↦ h.elim hzx hznotK'⟩
      have hPY := isBasisPair_sboStepPair hP hbij hstrong hYR
      have hfeas := isFeasibleExchange_sboStepPair hP hbij hstrong hYR hxRY
      have hx_mono : x ∈ (sboStepPair R B φ Y).1 \ (sboStepPair R B φ X).1 := by
        refine ⟨Or.inl hxRY, ?_⟩
        rintro (⟨_, hxnotX⟩ | hxφ)
        · exact hxnotX hxX
        · exact hP.disjoint.notMem_of_mem_left (hX hxX) (hφX hxφ)
      have hφ_mono : φ x ∈ (sboStepPair R B φ Y).2 ∩ (sboStepPair R B φ X).1 := by
        have hφnot : φ x ∉ φ '' Y := by
          rintro ⟨y, hyY, hφeq⟩
          exact hxRY.2 (hbij.injOn (hYR hyY) hxRY.1 hφeq ▸ hyY)
        exact ⟨Or.inl ⟨hbij.mapsTo hxRY.1, hφnot⟩, Or.inr (mem_image_of_mem φ hxX)⟩
      refine ⟨(x, φ x) :: rest, .cons hPY hfeas hx_mono hφ_mono ?_⟩
      rwa [symmExchange_sboStepPair hP.disjoint hbij hYR hxRY, hinsY]
  obtain ⟨seq, hmono⟩ := hmain X hXfin Subset.rfl
  rw [Set.sdiff_self, sboStepPair_empty] at hmono
  refine ⟨seq, hmono, ?_, hmono.elemUseCount_le_one, ?_, fun w ↦ ?_⟩
  · have hlen := hmono.length_eq
    dsimp only at hlen
    have hcard := ncard_inter_add_ncard_sdiff_eq_ncard R X hP.finite_fst
    have hRX := hP.ncard_fst
    dsimp only at hRX
    rw [inter_eq_self_of_subset_right hX, hRX] at hcard
    rw [hlen, sboStepPair_inter_fst_eq (R := R) (B := B) hP.disjoint hbij hX]
    omega
  · intro z hz
    rw [← sboStepPair_cross_inter_eq hP.disjoint hbij hX] at hz
    exact hmono.elemUseCount_eq_zero_of_notMem hz
  · rw [hmono.seqWeight_eq_setWeight_symmDiff w, sboStepPair_symmDiff_fst hP.disjoint hbij hX]

/-- In any finite-rank strongly base-orderable matroid `M`, every disjoint basis pair `(R, B)`
admits a strictly monotone exchange sequence of length `M.rank` transforming `(R, B)` into
`(B, R)`. -/
theorem IsStronglyBaseOrderable.exists_isStrictlyMonotoneSeq_swap [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) {R B : Set α} (hP : IsBasisPair M (R, B)) :
    ∃ seq, IsStrictlyMonotoneSeq M (B, R) (R, B) seq (B, R) ∧
      seq.length = M.rank ∧
      ∀ w : α → ℝ, seqWeight w seq = setWeight w (R ∪ B) := by
  obtain ⟨φ, hbij, hstrong⟩ := hM.exists_bijOn_compl hP.isBase_fst hP.isBase_snd
  obtain ⟨seq, hmono, hlen, _, _, hw⟩ :=
    exists_isStrictlyMonotoneSeq_of_bijOn_strong hP hbij hstrong Subset.rfl
  rw [Set.sdiff_self, empty_union, hbij.image_eq, Set.sdiff_self, empty_union] at hmono
  refine ⟨seq, hmono, hlen.trans hP.ncard_fst, fun w ↦ ?_⟩
  rw [hw w, hbij.image_eq]

end SequentialBijExchange

/-! ### 2. Bipartition of two disjoint basis-pair bijections -/

section InvolutionBipartition

variable {α : Type*}

private lemma mem_sdiff_pair_iff {U : Set α} {z x₀ y₀ : α} :
    z ∈ U \ {x₀, y₀} ↔ z ∈ U ∧ z ≠ x₀ ∧ z ≠ y₀ := by
  simp

private lemma exists_bipartition_of_two_involutions_aux (n : ℕ) :
    ∀ (U : Set α), U.Finite → U.ncard = n →
      ∀ (σ₁ σ₂ : α → α),
        (∀ x ∈ U, σ₁ x ∈ U ∧ σ₁ (σ₁ x) = x ∧ σ₁ x ≠ x) →
        (∀ x ∈ U, σ₂ x ∈ U ∧ σ₂ (σ₂ x) = x ∧ σ₂ x ≠ x) →
        ∃ S ⊆ U, ∀ x ∈ U, (σ₁ x ∈ S ↔ x ∉ S) ∧ (σ₂ x ∈ S ↔ x ∉ S) := by
  refine Nat.strong_induction_on n fun n ih U hU hn σ₁ σ₂ hσ₁ hσ₂ ↦ ?_
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, Subset.rfl, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨hy₀, hσ₁y₀, hne_yx⟩ := hσ₁ x₀ hx₀
    set y₀ : α := σ₁ x₀ with hy₀_def
    have hxy : x₀ ≠ y₀ := hne_yx.symm
    let U' : Set α := U \ {x₀, y₀}
    have hU'fin : U'.Finite := hU.subset sdiff_subset
    have hU'lt : U'.ncard < n := by
      rw [← hn]
      have hsub : U' ⊆ U \ {x₀} := fun z hz ↦
        ⟨(mem_sdiff_pair_iff.mp hz).1, (mem_sdiff_pair_iff.mp hz).2.1⟩
      exact (ncard_le_ncard hsub (hU.subset sdiff_subset)).trans_lt
        (ncard_sdiff_singleton_lt_of_mem hx₀ hU)
    have hσ₁' : ∀ z ∈ U', σ₁ z ∈ U' ∧ σ₁ (σ₁ z) = z ∧ σ₁ z ≠ z := by
      intro z hzU'
      obtain ⟨hzU, hzx, hzy⟩ := mem_sdiff_pair_iff.mp hzU'
      obtain ⟨h1, h2, h3⟩ := hσ₁ z hzU
      refine ⟨mem_sdiff_pair_iff.mpr ⟨h1, ?_, ?_⟩, h2, h3⟩
      · intro h_eq_x
        exact hzy (by rw [← h2, h_eq_x, ← hy₀_def])
      · intro h_eq_y
        exact hzx (by rw [← h2, h_eq_y, hσ₁y₀])
    by_cases h₂xy : σ₂ x₀ = y₀
    · have hσ₂y₀ : σ₂ y₀ = x₀ := by rw [← h₂xy]; exact (hσ₂ x₀ hx₀).2.1
      have hσ₂' : ∀ z ∈ U', σ₂ z ∈ U' ∧ σ₂ (σ₂ z) = z ∧ σ₂ z ≠ z := by
        intro z hzU'
        obtain ⟨hzU, hzx, hzy⟩ := mem_sdiff_pair_iff.mp hzU'
        obtain ⟨h1, h2, h3⟩ := hσ₂ z hzU
        refine ⟨mem_sdiff_pair_iff.mpr ⟨h1, ?_, ?_⟩, h2, h3⟩
        · intro h_eq_x
          exact hzy (by rw [← h2, h_eq_x, h₂xy])
        · intro h_eq_y
          exact hzx (by rw [← h2, h_eq_y, hσ₂y₀])
      obtain ⟨S', hS'U', hS'⟩ := ih U'.ncard hU'lt U' hU'fin rfl σ₁ σ₂ hσ₁' hσ₂'
      have hx₀S' : x₀ ∉ S' := fun h ↦ (mem_sdiff_pair_iff.mp (hS'U' h)).2.1 rfl
      have hy₀S' : y₀ ∉ S' := fun h ↦ (mem_sdiff_pair_iff.mp (hS'U' h)).2.2 rfl
      refine ⟨insert x₀ S', insert_subset hx₀ (hS'U'.trans sdiff_subset), fun z hzU ↦ ?_⟩
      rcases eq_or_ne z x₀ with rfl | hzx
      · rw [← hy₀_def, h₂xy]
        simp [hne_yx, hy₀S']
      · rcases eq_or_ne z y₀ with rfl | hzy
        · rw [hσ₁y₀, hσ₂y₀]
          simp [hne_yx, hy₀S']
        · have hzU' : z ∈ U' := mem_sdiff_pair_iff.mpr ⟨hzU, hzx, hzy⟩
          have hzx' : σ₁ z ≠ x₀ := (mem_sdiff_pair_iff.mp (hσ₁' z hzU').1).2.1
          have hzy' : σ₂ z ≠ x₀ := (mem_sdiff_pair_iff.mp (hσ₂' z hzU').1).2.1
          simp only [mem_insert_iff, hzx, hzx', hzy', false_or]
          exact hS' z hzU'
    · obtain ⟨haU, hσ₂a, ha_ne_x⟩ := hσ₂ x₀ hx₀
      obtain ⟨hbU, hσ₂b, hb_ne_y⟩ := hσ₂ y₀ hy₀
      set a : α := σ₂ x₀ with ha_def
      set b : α := σ₂ y₀ with hb_def
      have ha_ne_y : a ≠ y₀ := h₂xy
      have hb_ne_x : b ≠ x₀ := fun hbx ↦ ha_ne_y (by rw [← hσ₂b, hbx, ← ha_def])
      have hab : a ≠ b := fun heq ↦ hxy (by rw [← hσ₂a, heq, hσ₂b])
      have haU' : a ∈ U' := mem_sdiff_pair_iff.mpr ⟨haU, ha_ne_x, ha_ne_y⟩
      have hbU' : b ∈ U' := mem_sdiff_pair_iff.mpr ⟨hbU, hb_ne_x, hb_ne_y⟩
      let σ₂' : α → α := fun z ↦ if z = a then b else if z = b then a else σ₂ z
      have hσ₂' : ∀ z ∈ U', σ₂' z ∈ U' ∧ σ₂' (σ₂' z) = z ∧ σ₂' z ≠ z := by
        intro z hzU'
        obtain ⟨hzU, hzx, hzy⟩ := mem_sdiff_pair_iff.mp hzU'
        rcases eq_or_ne z a with rfl | hza
        · simp [σ₂', hbU', hab.symm]
        · rcases eq_or_ne z b with rfl | hzb
          · simp [σ₂', haU', hab, hab.symm]
          · obtain ⟨hz2U, hz2inv, hz2ne⟩ := hσ₂ z hzU
            have hz2_ne_x : σ₂ z ≠ x₀ := fun h ↦ hza (by rw [← hz2inv, h, ← ha_def])
            have hz2_ne_y : σ₂ z ≠ y₀ := fun h ↦ hzb (by rw [← hz2inv, h, ← hb_def])
            have hz2_ne_a : σ₂ z ≠ a := fun h ↦ hzx (by rw [← hz2inv, h, hσ₂a])
            have hz2_ne_b : σ₂ z ≠ b := fun h ↦ hzy (by rw [← hz2inv, h, hσ₂b])
            have hz2U' : σ₂ z ∈ U' := mem_sdiff_pair_iff.mpr ⟨hz2U, hz2_ne_x, hz2_ne_y⟩
            simp [σ₂', hza, hzb, hz2_ne_a, hz2_ne_b, hz2U', hz2inv, hz2ne]
      obtain ⟨S', hS'U', hS'⟩ := ih U'.ncard hU'lt U' hU'fin rfl σ₁ σ₂' hσ₁' hσ₂'
      have hx₀S' : x₀ ∉ S' := fun h ↦ (mem_sdiff_pair_iff.mp (hS'U' h)).2.1 rfl
      have hy₀S' : y₀ ∉ S' := fun h ↦ (mem_sdiff_pair_iff.mp (hS'U' h)).2.2 rfl
      have hab_opp : b ∈ S' ↔ a ∉ S' := by
        have h := (hS' a haU').2
        simpa [σ₂'] using h
      let S : Set α := if a ∈ S' then insert y₀ S' else insert x₀ S'
      have hSU : S ⊆ U := by
        dsimp only [S]
        split_ifs <;> exact insert_subset (by assumption) (hS'U'.trans sdiff_subset)
      have hmemU' : ∀ z ∈ U', z ∈ S ↔ z ∈ S' := by
        intro z hzU'
        obtain ⟨_, hzx, hzy⟩ := mem_sdiff_pair_iff.mp hzU'
        dsimp only [S]
        split_ifs <;> simp [hzx, hzy]
      have hx₀S : x₀ ∈ S ↔ a ∉ S' := by
        dsimp only [S]
        split_ifs with haS'
        · simp [hxy, hx₀S', haS']
        · simp [haS']
      have hy₀S : y₀ ∈ S ↔ b ∉ S' := by
        dsimp only [S]
        split_ifs with haS'
        · have hbS' : b ∉ S' := fun hb ↦ hab_opp.mp hb haS'
          simp [hbS']
        · have hbS' : b ∈ S' := hab_opp.mpr haS'
          simp [hne_yx, hy₀S', hbS']
      have hxy_opp : y₀ ∈ S ↔ x₀ ∉ S := by
        rw [hy₀S, hx₀S, hab_opp, Classical.not_not]
      refine ⟨S, hSU, fun z hzU ↦ ?_⟩
      rcases eq_or_ne z x₀ with rfl | hzx
      · rw [← hy₀_def, ← ha_def]
        refine ⟨hxy_opp, ?_⟩
        rw [hmemU' a haU', hx₀S, Classical.not_not]
      · rcases eq_or_ne z y₀ with rfl | hzy
        · rw [hσ₁y₀, ← hb_def]
          refine ⟨?_, ?_⟩
          · rw [hxy_opp]
            tauto
          · rw [hmemU' b hbU', hy₀S, Classical.not_not]
        · have hzU' : z ∈ U' := mem_sdiff_pair_iff.mpr ⟨hzU, hzx, hzy⟩
          refine ⟨?_, ?_⟩
          · rw [hmemU' (σ₁ z) (hσ₁' z hzU').1, not_iff_not.mpr (hmemU' z hzU')]
            exact (hS' z hzU').1
          · rcases eq_or_ne z a with rfl | hza
            · rw [hσ₂a, hx₀S, not_iff_not.mpr (hmemU' a haU')]
            · rcases eq_or_ne z b with rfl | hzb
              · rw [hσ₂b, hy₀S, not_iff_not.mpr (hmemU' b hbU')]
              · have h2eq : σ₂' z = σ₂ z := by simp [σ₂', hza, hzb]
                have h2U' : σ₂ z ∈ U' := h2eq ▸ (hσ₂' z hzU').1
                rw [hmemU' (σ₂ z) h2U', ← h2eq, not_iff_not.mpr (hmemU' z hzU')]
                exact (hS' z hzU').2

/-- Every pair of fixed-point-free involutions `σ₁, σ₂` on a finite set `U` admits a subset
`S ⊆ U` reversing membership along both `σ₁` and `σ₂` (equivalently, 2-coloring the 2-factor
multigraph union on `U`). -/
private theorem exists_bipartition_of_two_involutions {U : Set α} (hU : U.Finite)
    {σ₁ σ₂ : α → α}
    (hσ₁ : ∀ x ∈ U, σ₁ x ∈ U ∧ σ₁ (σ₁ x) = x ∧ σ₁ x ≠ x)
    (hσ₂ : ∀ x ∈ U, σ₂ x ∈ U ∧ σ₂ (σ₂ x) = x ∧ σ₂ x ≠ x) :
    ∃ S ⊆ U, ∀ x ∈ U, (σ₁ x ∈ S ↔ x ∉ S) ∧ (σ₂ x ∈ S ↔ x ∉ S) :=
  exists_bipartition_of_two_involutions_aux U.ncard U hU rfl σ₁ σ₂ hσ₁ hσ₂

private noncomputable def bijInvolution {R B : Set α} {φ : α → α}
    (hbij : Set.BijOn φ R B) (x : α) : α := by
  classical
  exact if _ : x ∈ R then φ x
    else if hxB : x ∈ B then ((hbij.equiv φ).symm ⟨x, hxB⟩).1
    else x

private lemma bijInvolution_apply_left {R B : Set α} {φ : α → α}
    (hbij : Set.BijOn φ R B) {x : α} (hx : x ∈ R) :
    bijInvolution hbij x = φ x := by
  classical simp [bijInvolution, hx]

private lemma bijInvolution_apply_right {R B : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) {x : α} (hx : x ∈ B) :
    bijInvolution hbij x = ((hbij.equiv φ).symm ⟨x, hx⟩).1 := by
  classical
  have hxnotR : x ∉ R := hdj.notMem_of_mem_right hx
  simp [bijInvolution, hxnotR, hx]

private lemma bijInvolution_props {R B : Set α} {φ : α → α}
    (hdj : Disjoint R B) (hbij : Set.BijOn φ R B) :
    ∀ x ∈ R ∪ B, bijInvolution hbij x ∈ R ∪ B ∧
      bijInvolution hbij (bijInvolution hbij x) = x ∧
      bijInvolution hbij x ≠ x := by
  rintro x (hxR | hxB)
  · have hφB : φ x ∈ B := hbij.mapsTo hxR
    rw [bijInvolution_apply_left hbij hxR]
    refine ⟨Or.inr hφB, ?_, fun heq ↦ hdj.notMem_of_mem_left hxR (heq ▸ hφB)⟩
    rw [bijInvolution_apply_right hdj hbij hφB]
    exact congrArg Subtype.val ((hbij.equiv φ).symm_apply_apply ⟨x, hxR⟩)
  · let r := (hbij.equiv φ).symm ⟨x, hxB⟩
    rw [bijInvolution_apply_right hdj hbij hxB]
    refine ⟨Or.inl r.2, ?_, fun heq ↦ hdj.notMem_of_mem_left r.2 (heq.symm ▸ hxB)⟩
    rw [bijInvolution_apply_left hbij r.2]
    exact congrArg Subtype.val ((hbij.equiv φ).apply_symm_apply ⟨x, hxB⟩)

private lemma sboStepPair_eq_of_bipartition {R B S T U : Set α} {φ : α → α}
    (hRB : R ∪ B = U) (hbij : Set.BijOn φ R B)
    (hST : S ∪ T = U) (hdjST : Disjoint S T)
    (hφ : ∀ e ∈ R, e ∈ S ↔ φ e ∈ T) :
    sboStepPair R B φ (R \ S) = (S, T) := by
  have hSU : S ⊆ U := hST ▸ subset_union_left
  have hTU : T ⊆ U := hST ▸ subset_union_right
  have himg : φ '' (R \ S) = B ∩ S := by
    ext y
    constructor
    · rintro ⟨e, ⟨heR, henotS⟩, rfl⟩
      have hφB : φ e ∈ B := hbij.mapsTo heR
      have hφU : φ e ∈ S ∪ T := hST.symm ▸ hRB ▸ Or.inr hφB
      exact ⟨hφB, hφU.resolve_right fun hφT ↦ henotS ((hφ e heR).mpr hφT)⟩
    · rintro ⟨hyB, hyS⟩
      obtain ⟨e, heR, rfl⟩ := hbij.surjOn hyB
      exact ⟨e, ⟨heR, fun heS ↦ hdjST.notMem_of_mem_left hyS ((hφ e heR).mp heS)⟩, rfl⟩
  refine Prod.ext ?_ ?_
  · rw [sboStepPair_fst, himg]
    ext z
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    constructor
    · rintro (⟨hzR, hznot⟩ | ⟨_, hzS⟩)
      · exact by_contra fun hzS ↦ hznot ⟨hzR, hzS⟩
      · exact hzS
    · intro hzS
      rcases (hRB.symm ▸ hSU hzS : z ∈ R ∪ B) with hzR | hzB
      · exact Or.inl ⟨hzR, fun h ↦ h.2 hzS⟩
      · exact Or.inr ⟨hzB, hzS⟩
  · rw [sboStepPair_snd, himg]
    ext z
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    constructor
    · rintro (⟨hzB, hznot⟩ | ⟨hzR, hznotS⟩)
      · have hzU : z ∈ S ∪ T := hST.symm ▸ hRB ▸ Or.inr hzB
        exact hzU.resolve_left fun hzS ↦ hznot ⟨hzB, hzS⟩
      · have hzU : z ∈ S ∪ T := hST.symm ▸ hRB ▸ Or.inl hzR
        exact hzU.resolve_left hznotS
    · intro hzT
      have hznotS : z ∉ S := hdjST.notMem_of_mem_right hzT
      rcases (hRB.symm ▸ hTU hzT : z ∈ R ∪ B) with hzR | hzB
      · exact Or.inr ⟨hzR, hznotS⟩
      · exact Or.inl ⟨hzB, fun h ↦ hznotS h.2⟩

end InvolutionBipartition

/-! ### 3. Main weighted exchange theorem and conjecture corollaries -/

section MainTheorem

variable {α : Type*} {M : Matroid α}

/-- Compatible basis pairs have equal union weight under any weight function `w : α → ℝ`. -/
lemma AreCompatible.setWeight_union_eq {P₁ P₂ : Set α × Set α}
    (hc : AreCompatible P₁ P₂) (w : α → ℝ) :
    setWeight w (P₁.1 ∪ P₁.2) = setWeight w (P₂.1 ∪ P₂.2) :=
  congr_arg (setWeight w) (areCompatible_iff.mp hc)

private lemma symmDiff_bipartition_setWeight {U R S T : Set α} (hU : U.Finite)
    (hR : R ⊆ U) (hST : S ∪ T = U) (hdjST : Disjoint S T) (w : α → ℝ) :
    setWeight w (symmDiff R S) + setWeight w (symmDiff R T) = setWeight w U := by
  have hSU : S ⊆ U := hST ▸ subset_union_left
  have hTU : T ⊆ U := hST ▸ subset_union_right
  have hsubS : symmDiff R S ⊆ U := by
    rw [symmDiff_def]
    exact union_subset (sdiff_subset.trans hR) (sdiff_subset.trans hSU)
  have hsubT : symmDiff R T ⊆ U := by
    rw [symmDiff_def]
    exact union_subset (sdiff_subset.trans hR) (sdiff_subset.trans hTU)
  have hdj : Disjoint (symmDiff R S) (symmDiff R T) := by
    rw [disjoint_iff_inter_eq_empty, symmDiff_def, symmDiff_def]
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    rintro (⟨hxR, hxnotS⟩ | ⟨hxS, hxnotR⟩) (⟨hxR', hxnotT⟩ | ⟨hxT, hxnotR'⟩)
    · exact (hST.symm ▸ hR hxR : x ∈ S ∪ T).elim hxnotS hxnotT
    · exact hxnotR' hxR
    · exact hxnotR hxR'
    · exact hdjST.notMem_of_mem_left hxS hxT
  have hunion : symmDiff R S ∪ symmDiff R T = U := by
    refine Subset.antisymm (union_subset hsubS hsubT) fun x hxU ↦ ?_
    rw [symmDiff_def, symmDiff_def]
    simp only [mem_union, mem_sdiff]
    rcases (hST.symm ▸ hxU : x ∈ S ∪ T) with hxS | hxT
    · by_cases hxR : x ∈ R
      · exact Or.inr (Or.inl ⟨hxR, hdjST.notMem_of_mem_left hxS⟩)
      · exact Or.inl (Or.inr ⟨hxS, hxR⟩)
    · by_cases hxR : x ∈ R
      · exact Or.inl (Or.inl ⟨hxR, hdjST.notMem_of_mem_right hxT⟩)
      · exact Or.inr (Or.inr ⟨hxT, hxR⟩)
  rw [← setWeight_union hdj (hU.subset hsubS) (hU.subset hsubT), hunion]

private lemma exists_exchangeSeq_via_bipartition [M.RankFinite]
    {P₁ P₂ : Set α × Set α} {φ₁ φ₂ : α → α} {S T : Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    (hbij₁ : Set.BijOn φ₁ P₁.1 P₁.2)
    (hstrong₁ : ∀ Z ⊆ P₁.1, M.IsBase ((P₁.1 \ Z) ∪ φ₁ '' Z) ∧ M.IsBase ((P₁.2 \ φ₁ '' Z) ∪ Z))
    (hbij₂ : Set.BijOn φ₂ P₂.1 P₂.2)
    (hstrong₂ : ∀ Z ⊆ P₂.1, M.IsBase ((P₂.1 \ Z) ∪ φ₂ '' Z) ∧ M.IsBase ((P₂.2 \ φ₂ '' Z) ∪ Z))
    (hST : S ∪ T = P₁.1 ∪ P₁.2) (hdjST : Disjoint S T)
    (hφ₁ : ∀ e ∈ P₁.1, e ∈ S ↔ φ₁ e ∈ T)
    (hφ₂ : ∀ f ∈ P₂.1, f ∈ S ↔ φ₂ f ∈ T) :
    IsBasisPair M (S, T) ∧
      ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
        (∀ x, elemUseCount seq x ≤ 2) ∧
        ∀ w : α → ℝ,
          seqWeight w seq = setWeight w (symmDiff P₁.1 S) + setWeight w (symmDiff P₂.1 S) := by
  have heq₁ : sboStepPair P₁.1 P₁.2 φ₁ (P₁.1 \ S) = (S, T) :=
    sboStepPair_eq_of_bipartition rfl hbij₁ hST hdjST hφ₁
  have heq₂ : sboStepPair P₂.1 P₂.2 φ₂ (P₂.1 \ S) = (S, T) :=
    sboStepPair_eq_of_bipartition (areCompatible_iff.mp hc).symm hbij₂ hST hdjST hφ₂
  have hPST : IsBasisPair M (S, T) :=
    heq₁ ▸ isBasisPair_sboStepPair (R := P₁.1) (B := P₁.2) h₁ hbij₁ hstrong₁ sdiff_subset
  obtain ⟨seq₁, hmono₁, _, huse₁, _, _⟩ :=
    exists_isStrictlyMonotoneSeq_of_bijOn_strong (R := P₁.1) (B := P₁.2)
      h₁ hbij₁ hstrong₁ (X := P₁.1 \ S) sdiff_subset
  change IsStrictlyMonotoneSeq M (sboStepPair P₁.1 P₁.2 φ₁ (P₁.1 \ S)) (P₁.1, P₁.2) seq₁
    (sboStepPair P₁.1 P₁.2 φ₁ (P₁.1 \ S)) at hmono₁
  rw [heq₁, Prod.mk.eta] at hmono₁
  obtain ⟨s₂, hmono₂, _, _, _, _⟩ :=
    exists_isStrictlyMonotoneSeq_of_bijOn_strong (R := P₂.1) (B := P₂.2)
      h₂ hbij₂ hstrong₂ (X := P₂.1 \ S) sdiff_subset
  change IsStrictlyMonotoneSeq M (sboStepPair P₂.1 P₂.2 φ₂ (P₂.1 \ S)) (P₂.1, P₂.2) s₂
    (sboStepPair P₂.1 P₂.2 φ₂ (P₂.1 \ S)) at hmono₂
  rw [heq₂, Prod.mk.eta] at hmono₂
  have hmono₂_rev := hmono₂.reverse
  refine ⟨hPST, seq₁ ++ s₂.reverse.map Prod.swap,
    hmono₁.isExchangeSeq.append hmono₂_rev.isExchangeSeq, fun x ↦ ?_, fun w ↦ ?_⟩
  · rw [elemUseCount_append]
    exact Nat.add_le_add (huse₁ x) (hmono₂_rev.elemUseCount_le_one x)
  · rw [seqWeight_append, hmono₁.seqWeight_eq_setWeight_symmDiff w,
      hmono₂_rev.seqWeight_eq_setWeight_symmDiff w, symmDiff_comm S P₂.1]

/-- Given compatible basis pairs `P₁ = (R₁, B₁)` and `P₂ = (R₂, B₂)` of a finite-rank strongly
base-orderable matroid `M`, there exist a complementary basis pair `(S, T)` partitioning
`P₁.1 ∪ P₁.2` and two exchange sequences `seq₁, seq₂` from `P₁` to `P₂` (factoring through
`(S, T)` and `(T, S)` respectively) each using every element at most twice and having weights
`setWeight w (symmDiff P₁.1 S) + setWeight w (symmDiff P₂.1 S)` and
`setWeight w (symmDiff P₁.1 T) + setWeight w (symmDiff P₂.1 T)`. -/
theorem IsStronglyBaseOrderable.exists_bipartition_exchangeSeqs [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) :
    ∃ S T : Set α, IsBasisPair M (S, T) ∧ S ∪ T = P₁.1 ∪ P₁.2 ∧
      ∃ seq₁ seq₂,
        IsExchangeSeq M P₁ seq₁ P₂ ∧ IsExchangeSeq M P₁ seq₂ P₂ ∧
        (∀ x, elemUseCount seq₁ x ≤ 2) ∧ (∀ x, elemUseCount seq₂ x ≤ 2) ∧
        (∀ w : α → ℝ,
          seqWeight w seq₁ = setWeight w (symmDiff P₁.1 S) + setWeight w (symmDiff P₂.1 S)) ∧
        (∀ w : α → ℝ,
          seqWeight w seq₂ = setWeight w (symmDiff P₁.1 T) + setWeight w (symmDiff P₂.1 T)) := by
  obtain ⟨φ₁, hbij₁, hstrong₁⟩ := hM.exists_bijOn_compl h₁.isBase_fst h₁.isBase_snd
  obtain ⟨φ₂, hbij₂, hstrong₂⟩ := hM.exists_bijOn_compl h₂.isBase_fst h₂.isBase_snd
  let U : Set α := P₁.1 ∪ P₁.2
  have hU2 : P₂.1 ∪ P₂.2 = U := (areCompatible_iff.mp hc).symm
  have hσ₁ := bijInvolution_props h₁.disjoint hbij₁
  have hσ₂ : ∀ x ∈ U, bijInvolution hbij₂ x ∈ U ∧
      bijInvolution hbij₂ (bijInvolution hbij₂ x) = x ∧ bijInvolution hbij₂ x ≠ x := by
    rw [← hU2]
    exact bijInvolution_props h₂.disjoint hbij₂
  obtain ⟨S, hSU, hS⟩ := exists_bipartition_of_two_involutions h₁.finite_union hσ₁ hσ₂
  let T : Set α := U \ S
  have hST : S ∪ T = U := Subset.antisymm (union_subset hSU sdiff_subset) fun x hxU ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hxU, hxS⟩
  have hdjST : Disjoint S T := disjoint_sdiff_right
  have hφ₁S : ∀ e ∈ P₁.1, e ∈ S ↔ φ₁ e ∈ T := by
    intro e he
    have heU : e ∈ U := Or.inl he
    have hφU : φ₁ e ∈ U := Or.inr (hbij₁.mapsTo he)
    have h1 := (hS e heU).1
    rw [bijInvolution_apply_left hbij₁ he] at h1
    change e ∈ S ↔ φ₁ e ∈ U ∧ φ₁ e ∉ S
    simp only [hφU, true_and]
    tauto
  have hφ₂S : ∀ f ∈ P₂.1, f ∈ S ↔ φ₂ f ∈ T := by
    intro f hf
    have hfU : f ∈ U := hU2 ▸ Or.inl hf
    have hφU : φ₂ f ∈ U := hU2 ▸ Or.inr (hbij₂.mapsTo hf)
    have h2 := (hS f hfU).2
    rw [bijInvolution_apply_left hbij₂ hf] at h2
    change f ∈ S ↔ φ₂ f ∈ U ∧ φ₂ f ∉ S
    simp only [hφU, true_and]
    tauto
  have hφ₁T : ∀ e ∈ P₁.1, e ∈ T ↔ φ₁ e ∈ S := by
    intro e he
    have heU : e ∈ U := Or.inl he
    have hφU : φ₁ e ∈ U := Or.inr (hbij₁.mapsTo he)
    have h := hφ₁S e he
    change e ∈ U ∧ e ∉ S ↔ φ₁ e ∈ S
    change e ∈ S ↔ φ₁ e ∈ U ∧ φ₁ e ∉ S at h
    simp only [heU, hφU, true_and] at h ⊢
    tauto
  have hφ₂T : ∀ f ∈ P₂.1, f ∈ T ↔ φ₂ f ∈ S := by
    intro f hf
    have hfU : f ∈ U := hU2 ▸ Or.inl hf
    have hφU : φ₂ f ∈ U := hU2 ▸ Or.inr (hbij₂.mapsTo hf)
    have h := hφ₂S f hf
    change f ∈ U ∧ f ∉ S ↔ φ₂ f ∈ S
    change f ∈ S ↔ φ₂ f ∈ U ∧ φ₂ f ∉ S at h
    simp only [hfU, hφU, true_and] at h ⊢
    tauto
  obtain ⟨hPST, seq₁, hseq₁, huse₁, hw₁⟩ :=
    exists_exchangeSeq_via_bipartition h₁ h₂ hc hbij₁ hstrong₁ hbij₂ hstrong₂ hST hdjST hφ₁S hφ₂S
  obtain ⟨_, seq₂, hseq₂, huse₂, hw₂⟩ :=
    exists_exchangeSeq_via_bipartition h₁ h₂ hc hbij₁ hstrong₁ hbij₂ hstrong₂
      (union_comm T S ▸ hST) hdjST.symm hφ₁T hφ₂T
  exact ⟨S, T, hPST, hST, seq₁, seq₂, hseq₁, hseq₂, huse₁, huse₂, hw₁, hw₂⟩

/-- For any two compatible disjoint basis pairs `P₁ = (R₁, B₁)` and `P₂ = (R₂, B₂)` of a
finite-rank strongly base-orderable matroid `M` and any weight function `w : α → ℝ`, there exists
an exchange sequence transforming `P₁` into `P₂` of total weight at most
`setWeight w (P₁.1 ∪ P₁.2)` that uses each element at most twice. -/
theorem IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) (w : α → ℝ) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧
      ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨S, T, hPST, hST, seq₁, seq₂, hseq₁, hseq₂, huse₁, huse₂, hw₁, hw₂⟩ :=
    IsStronglyBaseOrderable.exists_bipartition_exchangeSeqs hM h₁ h₂ hc
  have hsum₁ := symmDiff_bipartition_setWeight h₁.finite_union
    (subset_union_left : P₁.1 ⊆ P₁.1 ∪ P₁.2) hST hPST.disjoint w
  have hR₂U : P₂.1 ⊆ P₁.1 ∪ P₁.2 := (areCompatible_iff.mp hc).symm ▸ subset_union_left
  have hsum₂ := symmDiff_bipartition_setWeight h₁.finite_union hR₂U hST hPST.disjoint w
  have htotal : seqWeight w seq₁ + seqWeight w seq₂ = 2 * setWeight w (P₁.1 ∪ P₁.2) := by
    rw [hw₁ w, hw₂ w]
    linarith
  by_cases hle : seqWeight w seq₁ ≤ setWeight w (P₁.1 ∪ P₁.2)
  · exact ⟨seq₁, hseq₁, hle, huse₁⟩
  · exact ⟨seq₂, hseq₂, by linarith, huse₂⟩

/-- Right-hand union formulation of `IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le`,
bounding the total weight by `setWeight w (P₂.1 ∪ P₂.2)`. -/
theorem IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le_right [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) (w : α → ℝ) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      seqWeight w seq ≤ setWeight w (P₂.1 ∪ P₂.2) ∧
      ∀ x, elemUseCount seq x ≤ 2 := by
  rw [← hc.setWeight_union_eq w]
  exact IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le hM h₁ h₂ hc w

/-- In a finite-rank strongly base-orderable matroid `M`, the weighted exchange distance between
any two compatible basis pairs `P₁` and `P₂` is at most
`ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2))`. -/
theorem IsStronglyBaseOrderable.weightedExchangeDist_le [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) (w : α → ℝ) :
    weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2)) := by
  obtain ⟨seq, hseq, hw, _⟩ :=
    IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le hM h₁ h₂ hc w
  exact (weightedExchangeDist_le_of_isExchangeSeq w hseq).trans (ENNReal.ofReal_le_ofReal hw)

/-- The weighted Hamidoune conjecture holds for every finite-rank strongly base-orderable
matroid. -/
theorem IsStronglyBaseOrderable.weightedHamidouneConjecture [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) : WeightedHamidouneConjecture M :=
  weightedHamidouneConjecture_iff.mpr fun _ _ w h₁ h₂ hc _ ↦
    IsStronglyBaseOrderable.weightedExchangeDist_le hM h₁ h₂ hc w

/-- Hamidoune's conjecture holds for every finite-rank strongly base-orderable matroid. -/
theorem IsStronglyBaseOrderable.hamidouneConjecture [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) : HamidouneConjecture M :=
  (IsStronglyBaseOrderable.weightedHamidouneConjecture hM).hamidouneConjecture

/-- White's conjecture holds for every finite-rank strongly base-orderable matroid. -/
theorem IsStronglyBaseOrderable.whiteConjecture [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) : WhiteConjecture M :=
  (IsStronglyBaseOrderable.hamidouneConjecture hM).whiteConjecture

/-- Gabow's conjecture holds for every finite-rank strongly base-orderable matroid. -/
theorem IsStronglyBaseOrderable.gabowConjecture [M.RankFinite]
    (hM : M.IsStronglyBaseOrderable) : GabowConjecture M :=
  (IsStronglyBaseOrderable.hamidouneConjecture hM).gabowConjecture

/-- The weighted Hamidoune conjecture holds for every uniform matroid `Matroid.unifOn E k`. -/
theorem unifOn_weightedHamidouneConjecture (E : Set α) (k : ℕ) :
    WeightedHamidouneConjecture (Matroid.unifOn E k) :=
  IsStronglyBaseOrderable.weightedHamidouneConjecture (Matroid.unifOn_isStronglyBaseOrderable E k)

/-- The weighted Hamidoune conjecture holds for every finite-rank partition matroid
`Matroid.partitionMatroid E P d hP`. -/
theorem partitionMatroid_weightedHamidouneConjecture {ι : Type*} (E : Set α) (P : ι → Set α)
    (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) [(Matroid.partitionMatroid E P d hP).RankFinite] :
    WeightedHamidouneConjecture (Matroid.partitionMatroid E P d hP) :=
  IsStronglyBaseOrderable.weightedHamidouneConjecture
    (Matroid.partitionMatroid_isStronglyBaseOrderable E P d hP)

end MainTheorem

/-! ### 4. Concrete non-vacuity and sharpness witness on `U_{2, 4}` -/

section NonVacuity

private lemma unifOn_fin4_isBase_pair {a b : Fin 4} (hab : a ≠ b) :
    (Matroid.unifOn (Set.univ : Set (Fin 4)) 2).IsBase {a, b} := by
  have hk : ((2 : ℕ) : ℕ∞) ≤ (Set.univ : Set (Fin 4)).encard := by
    simp only [Nat.cast_ofNat, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  rw [Matroid.unifOn_isBase_iff_of_le hk]
  exact ⟨subset_univ _, encard_pair hab⟩

/-- Non-vacuity and sharpness witness on the rank-2 uniform matroid `U_{2, 4}` over `Fin 4` with
distinct positive weights `![1, 2, 3, 5]`: all hypotheses of
`IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le` hold simultaneously for the compatible
basis pairs `({0, 1}, {2, 3})` and `({0, 2}, {1, 3})` as well as the complementary swap pair
`({2, 3}, {0, 1})`, where the weighted exchange distance equals `setWeight w univ = 11` exactly. -/
theorem exists_isExchangeSeq_unifOn_fin4_witness :
    let M := Matroid.unifOn (Set.univ : Set (Fin 4)) 2
    let w : Fin 4 → ℝ := ![1, 2, 3, 5]
    let P₁ : Set (Fin 4) × Set (Fin 4) := ({0, 1}, {2, 3})
    let P₂ : Set (Fin 4) × Set (Fin 4) := ({0, 2}, {1, 3})
    M.rank = 2 ∧
      IsBasisPair M P₁ ∧ IsBasisPair M P₂ ∧ AreCompatible P₁ P₂ ∧ P₁ ≠ P₂ ∧
      (∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seqWeight w seq ≤ 11 ∧
        ∀ x, elemUseCount seq x ≤ 2) ∧
      weightedExchangeDist M w P₁ (P₁.2, P₁.1) = 11 := by
  intro M w P₁ P₂
  have hB01 : M.IsBase {0, 1} := unifOn_fin4_isBase_pair (by decide)
  have hB23 : M.IsBase {2, 3} := unifOn_fin4_isBase_pair (by decide)
  have hB02 : M.IsBase {0, 2} := unifOn_fin4_isBase_pair (by decide)
  have hB13 : M.IsBase {1, 3} := unifOn_fin4_isBase_pair (by decide)
  have hdj₁ : Disjoint P₁.1 P₁.2 :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp [P₁] at hx₁ hx₂
  have hdj₂ : Disjoint P₂.1 P₂.2 :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp [P₂] at hx₁ hx₂
  have hP₁ : IsBasisPair M P₁ := isBasisPair_iff.mpr ⟨hB01, hB23, hdj₁⟩
  have hP₂ : IsBasisPair M P₂ := isBasisPair_iff.mpr ⟨hB02, hB13, hdj₂⟩
  have huniv : P₁.1 ∪ P₁.2 = ({0, 1, 2, 3} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [P₁]
  have hc : AreCompatible P₁ P₂ := by
    rw [areCompatible_iff]
    ext x; fin_cases x <;> simp [P₁, P₂]
  have hne : P₁ ≠ P₂ := by
    intro h
    have hmem : (1 : Fin 4) ∈ P₂.1 := (congr_arg Prod.fst h) ▸ Or.inr rfl
    simp [P₂] at hmem
  have hrk : M.rank = 2 := by
    rw [← hP₁.ncard_fst, ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hwU : setWeight w (P₁.1 ∪ P₁.2) = 11 := by
    rw [huniv, setWeight_insert (by simp) (by simp),
      setWeight_insert (by simp) (by simp),
      setWeight_insert (by simp) (by simp), setWeight_singleton]
    norm_num [w]
  have hM : M.IsStronglyBaseOrderable := Matroid.unifOn_isStronglyBaseOrderable _ 2
  obtain ⟨seq, hseq, hle, huse⟩ :=
    IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le hM hP₁ hP₂ hc w
  rw [hwU] at hle
  obtain ⟨seq_swap, hmono_swap, _, hw_swap⟩ :=
    IsStronglyBaseOrderable.exists_isStrictlyMonotoneSeq_swap hM hP₁
  have hwnonneg : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x := by
    intro x _; fin_cases x <;> norm_num [w]
  have hdist := hmono_swap.weightedExchangeDist_eq hwnonneg
  rw [hw_swap w, hwU] at hdist
  have h11 : ENNReal.ofReal (11 : ℝ) = (11 : ℝ≥0∞) := by norm_num
  rw [h11] at hdist
  exact ⟨hrk, hP₁, hP₂, hc, hne, ⟨seq, hseq, hle, huse⟩, hdist.symm⟩

end NonVacuity

end Papers.arxiv_2211_12750

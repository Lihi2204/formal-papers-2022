module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.Loop

import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Simplicial Complexes, Matroid Complexes, and Matroid Operations

This module develops the combinatorial preliminaries of Section 2.1 of `arXiv:2204.05777v1` on the
canonical carrier `Δ : LowerSet (Finset ι)` of abstract simplicial complexes (allowing both the
empty complex `⊥` and complexes with loops), together with minimal nonfaces `𝒞_Δ`, facets `ℬ_Δ`,
rank functions, loops and coloops, restriction, deletion, join, link, star, simplex boundary,
uniform complexes `U_n^k`, the strong circuit elimination characterization `(C3')`, and a bundled
equivalence with Mathlib's `Matroid ι` on `Set.univ`.

## Main declarations

- `complexMinNonfaces`, `complexFacets`, `complexRankOn`, `complexRank`: minimal nonfaces
  `𝒞_Δ`, facets `ℬ_Δ`, subset rank function `rk_Δ(A)`, and total rank `rk(Δ)`.
- `IsComplexLoop`, `IsComplexColoop`: loop and coloop predicates on `Δ : LowerSet (Finset ι)`
  and their circuit/facet characterizations.
- `complexRestrict`, `complexDelete`, `complexSumJoin`, `complexJoin`, `complexLink`,
  `complexStar`, `simplexBoundary`, `uniformComplex`: standard operations on simplicial complexes.
- `IsMatroidComplex`, `isMatroidComplex_iff_strong_circuit_elim`,
  `matroidToComplex`, `IsMatroidComplex.toMatroid`,
  `matroidComplexEquivMatroid`: matroid complexes via independent-set exchange `(I2)`,
  strong circuit elimination `(C3')`, and canonical equivalence with `Matroid ι`.
- `IsMatroidComplex.forall_isComplexLoop_or_isComplexColoop_iff_sumJoin`: characterization of
  discrete matroids `U_ℓ^0 * U_c^c` as matroids consisting solely of loops and coloops.

## Source correspondence

Formalizes Section 2.1 (, lines 212--262)
and the matroid decompositions used in Section 5 of
`arXiv:2204.05777v1` (`BC_T1forMatroids.tex`).

## Formalization Notes

None.
-/

public section

open Finset Set

namespace Papers.arxiv_2204_05777

/-! ### 1. Minimal nonfaces, facets, rank, loops, and coloops -/

section MinimalNonfacesAndFacets
variable {ι : Type*}

/-- The set `𝒞_Δ` of inclusion-minimal nonfaces of `Δ : LowerSet (Finset ι)`. -/
@[nolint defsWithUnderscore]
def complexMinNonfaces (Δ : LowerSet (Finset ι)) : Set (Finset ι) :=
  {C : Finset ι | Δ.toSetLowerSet.IsMinimalNonFace C}

/-- Definitional unfolding of `complexMinNonfaces`. -/
lemma complexMinNonfaces_def (Δ : LowerSet (Finset ι)) :
    complexMinNonfaces Δ = {C : Finset ι | Δ.toSetLowerSet.IsMinimalNonFace C} := (rfl)

/-- `C ∈ complexMinNonfaces Δ` iff `C ∉ Δ` and every proper subset `D ⊂ C` lies in `Δ`. -/
@[simp, grind =] lemma mem_complexMinNonfaces_iff {Δ : LowerSet (Finset ι)} {C : Finset ι} :
    C ∈ complexMinNonfaces Δ ↔ C ∉ Δ ∧ ∀ ⦃D : Finset ι⦄, D ⊂ C → D ∈ Δ := by
  simp only [complexMinNonfaces, Set.mem_ofPred_eq, LowerSet.isMinimalNonFace_iff,
    LowerSet.mem_toSetLowerSet_coe]

/-- Minimal nonfaces of `⊥` consist solely of `∅`. -/
@[simp, grind =] lemma complexMinNonfaces_bot :
    complexMinNonfaces (⊥ : LowerSet (Finset ι)) = {∅} := by
  ext C
  simp only [mem_complexMinNonfaces_iff, LowerSet.notMem_bot, not_false_eq_true, true_and,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ by_contra fun hne ↦
    h (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)),
    fun h D hD ↦ by subst h; exact (Finset.not_ssubset_empty D hD).elim⟩

/-- Minimal nonfaces of `⊤` are empty. -/
@[simp, grind =] lemma complexMinNonfaces_top :
    complexMinNonfaces (⊤ : LowerSet (Finset ι)) = ∅ := by
  ext C; simp

/-- Every nonface `S ∉ Δ` contains a minimal nonface `C ∈ complexMinNonfaces Δ`. -/
theorem exists_subset_mem_complexMinNonfaces {Δ : LowerSet (Finset ι)} {S : Finset ι}
    (hS : S ∉ Δ) : ∃ C ⊆ S, C ∈ complexMinNonfaces Δ := by
  obtain ⟨C, hCS, hCmin⟩ := LowerSet.exists_subset_isMinimalNonFace
    (fun h ↦ hS (LowerSet.mem_toSetLowerSet_coe.mp h))
  exact ⟨C, hCS, hCmin⟩

/-- `F ∈ Δ` iff `F` contains no minimal nonface of `Δ`. -/
theorem mem_iff_forall_complexMinNonfaces_not_subset {Δ : LowerSet (Finset ι)} {F : Finset ι} :
    F ∈ Δ ↔ ∀ C ∈ complexMinNonfaces Δ, ¬ C ⊆ F := by
  refine ⟨fun hF C hC hCF ↦ (mem_complexMinNonfaces_iff.mp hC).1 (Δ.lower hCF hF), fun h ↦ ?_⟩
  by_contra hF
  obtain ⟨C, hCF, hC⟩ := exists_subset_mem_complexMinNonfaces hF
  exact h C hC hCF

/-- Two simplicial complexes `Δ₁, Δ₂ : LowerSet (Finset ι)` with the same minimal nonfaces are
equal. -/
theorem ext_of_complexMinNonfaces_eq {Δ₁ Δ₂ : LowerSet (Finset ι)}
    (h : complexMinNonfaces Δ₁ = complexMinNonfaces Δ₂) : Δ₁ = Δ₂ := by
  ext F
  change F ∈ Δ₁ ↔ F ∈ Δ₂
  rw [mem_iff_forall_complexMinNonfaces_not_subset,
    mem_iff_forall_complexMinNonfaces_not_subset, h]

/-- The set `ℬ_Δ` of facets (maximal faces under inclusion) of `Δ : LowerSet (Finset ι)`. -/
@[nolint defsWithUnderscore]
def complexFacets (Δ : LowerSet (Finset ι)) : Set (Finset ι) :=
  {B : Finset ι | B ∈ Δ ∧ ∀ ⦃F : Finset ι⦄, F ∈ Δ → B ⊆ F → B = F}

/-- Characterization of facet membership `B ∈ complexFacets Δ`. -/
@[simp, grind =] lemma mem_complexFacets_iff {Δ : LowerSet (Finset ι)} {B : Finset ι} :
    B ∈ complexFacets Δ ↔ B ∈ Δ ∧ ∀ ⦃F : Finset ι⦄, F ∈ Δ → B ⊆ F → B = F := Iff.rfl

/-- Every face `F ∈ Δ` is contained in a facet `B ∈ complexFacets Δ` when `[Finite ι]`. -/
theorem exists_subset_mem_complexFacets [Finite ι] {Δ : LowerSet (Finset ι)} {F : Finset ι}
    (hF : F ∈ Δ) : ∃ B ∈ complexFacets Δ, F ⊆ B := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : {G : Finset ι | G ∈ Δ ∧ F ⊆ G}.Finite := Set.toFinite _
  obtain ⟨B, hBmem, hBmax⟩ := hfin.exists_maximal ⟨F, hF, Finset.Subset.rfl⟩
  refine ⟨B, ⟨hBmem.1, fun G hG hBG ↦ ?_⟩, hBmem.2⟩
  exact le_antisymm hBG (hBmax ⟨hG, hBmem.2.trans hBG⟩ hBG)

/-- A finset `F` belongs to `Δ` iff it is contained in some facet of `Δ` when `[Finite ι]`. -/
theorem mem_iff_exists_subset_complexFacet [Finite ι] {Δ : LowerSet (Finset ι)} {F : Finset ι} :
    F ∈ Δ ↔ ∃ B ∈ complexFacets Δ, F ⊆ B :=
  ⟨exists_subset_mem_complexFacets, fun ⟨_, hB, hFB⟩ ↦ Δ.lower hFB hB.1⟩

/-- If `Δ` is nonempty, then `∅ ∈ Δ`. -/
lemma empty_mem_of_nonempty {Δ : LowerSet (Finset ι)} (hΔ : (Δ : Set (Finset ι)).Nonempty) :
    (∅ : Finset ι) ∈ Δ := by
  obtain ⟨F, hF⟩ := hΔ
  exact Δ.lower (Finset.empty_subset F) hF

/-- `(Δ : Set (Finset ι)).Nonempty` is equivalent to `∅ ∈ Δ`. -/
@[grind =] lemma coe_nonempty_iff_empty_mem {Δ : LowerSet (Finset ι)} :
    (Δ : Set (Finset ι)).Nonempty ↔ (∅ : Finset ι) ∈ Δ :=
  ⟨empty_mem_of_nonempty, fun h ↦ ⟨∅, h⟩⟩

end MinimalNonfacesAndFacets

/-! ### 2. Rank, loops, and coloops -/

section RankLoopsColoops
variable {ι : Type*}

/-- The rank function `rk_Δ(A) = max { #F : F ⊆ A, F ∈ Δ }` on subsets `A : Finset ι`. -/
@[nolint defsWithUnderscore]
noncomputable def complexRankOn (Δ : LowerSet (Finset ι)) (A : Finset ι) : ℕ :=
  sSup {n : ℕ | ∃ F ∈ Δ, F ⊆ A ∧ F.card = n}

/-- Definitional unfolding of `complexRankOn`. -/
lemma complexRankOn_def (Δ : LowerSet (Finset ι)) (A : Finset ι) :
    complexRankOn Δ A = sSup {n : ℕ | ∃ F ∈ Δ, F ⊆ A ∧ F.card = n} := (rfl)

/-- `rk_Δ(A) ≤ #A` for every `A : Finset ι`. -/
theorem complexRankOn_le_card (Δ : LowerSet (Finset ι)) (A : Finset ι) :
    complexRankOn Δ A ≤ A.card := by
  refine csSup_le' ?_
  rintro n ⟨F, _, hFA, rfl⟩
  exact Finset.card_le_card hFA

/-- If `F ∈ Δ` and `F ⊆ A`, then `#F ≤ rk_Δ(A)`. -/
theorem le_complexRankOn_of_mem {Δ : LowerSet (Finset ι)} {F A : Finset ι} (hF : F ∈ Δ)
    (hFA : F ⊆ A) : F.card ≤ complexRankOn Δ A :=
  le_csSup ⟨A.card, by rintro n ⟨G, _, hGA, rfl⟩; exact Finset.card_le_card hGA⟩
    ⟨F, hF, hFA, rfl⟩

/-- When `∅ ∈ Δ`, `rk_Δ(A)` is attained by some face `F ∈ Δ` with `F ⊆ A`. -/
theorem exists_mem_card_eq_complexRankOn {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ)
    (A : Finset ι) : ∃ F ∈ Δ, F ⊆ A ∧ F.card = complexRankOn Δ A := by
  have hne : {n : ℕ | ∃ F ∈ Δ, F ⊆ A ∧ F.card = n}.Nonempty :=
    ⟨0, ∅, h0, Finset.empty_subset A, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ F ∈ Δ, F ⊆ A ∧ F.card = n} :=
    ⟨A.card, by rintro n ⟨F, _, hFA, rfl⟩; exact Finset.card_le_card hFA⟩
  exact Nat.sSup_mem hne hbdd

/-- For `∅ ∈ Δ`, `rk_Δ(A) = #A` iff `A ∈ Δ`. -/
theorem complexRankOn_eq_card_iff {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ)
    (A : Finset ι) : complexRankOn Δ A = A.card ↔ A ∈ Δ := by
  refine ⟨fun h ↦ ?_, fun hA ↦
    le_antisymm (complexRankOn_le_card Δ A) (le_complexRankOn_of_mem hA Finset.Subset.rfl)⟩
  obtain ⟨F, hF, hFA, hcard⟩ := exists_mem_card_eq_complexRankOn h0 A
  rw [Finset.eq_of_subset_of_card_le hFA (hcard.trans h).ge] at hF
  exact hF

/-- Total rank `rk(Δ) = max { #F : F ∈ Δ }` for `[Fintype ι]`. -/
@[nolint defsWithUnderscore]
noncomputable def complexRank [Fintype ι] (Δ : LowerSet (Finset ι)) : ℕ :=
  complexRankOn Δ Finset.univ

/-- Definitional unfolding of `complexRank`. -/
lemma complexRank_def [Fintype ι] (Δ : LowerSet (Finset ι)) :
    complexRank Δ = complexRankOn Δ Finset.univ := (rfl)

/-- Every face `F ∈ Δ` satisfies `#F ≤ rk(Δ)`. -/
theorem le_complexRank_of_mem [Fintype ι] {Δ : LowerSet (Finset ι)} {F : Finset ι} (hF : F ∈ Δ) :
    F.card ≤ complexRank Δ :=
  le_complexRankOn_of_mem hF (Finset.subset_univ F)

/-- When `∅ ∈ Δ`, `rk(Δ)` is attained by some face `F ∈ Δ`. -/
theorem exists_mem_card_eq_complexRank [Fintype ι] {Δ : LowerSet (Finset ι)}
    (h0 : (∅ : Finset ι) ∈ Δ) : ∃ F ∈ Δ, F.card = complexRank Δ := by
  obtain ⟨F, hF, _, hcard⟩ := exists_mem_card_eq_complexRankOn h0 Finset.univ
  exact ⟨F, hF, hcard⟩

/-- A vertex `v : ι` is a **loop** of `Δ` if `{v} ∉ Δ`. -/
@[nolint defsWithUnderscore]
def IsComplexLoop (Δ : LowerSet (Finset ι)) (v : ι) : Prop :=
  ({v} : Finset ι) ∉ Δ

/-- Definitional unfolding of `IsComplexLoop`. -/
lemma isComplexLoop_def (Δ : LowerSet (Finset ι)) (v : ι) :
    IsComplexLoop Δ v = (({v} : Finset ι) ∉ Δ) := (rfl)

/-- `v` is a loop of `Δ` iff no face of `Δ` contains `v`. -/
@[grind =] theorem isComplexLoop_iff_forall_notMem {Δ : LowerSet (Finset ι)} {v : ι} :
    IsComplexLoop Δ v ↔ ∀ F ∈ Δ, v ∉ F :=
  ⟨fun hloop _ hF hv ↦ hloop (Δ.lower (Finset.singleton_subset_iff.mpr hv) hF),
    fun h hmem ↦ h {v} hmem (Finset.mem_singleton_self v)⟩

/-- For `∅ ∈ Δ`, `v` is a loop iff `{v} ∈ complexMinNonfaces Δ`. -/
theorem isComplexLoop_iff_singleton_mem_complexMinNonfaces {Δ : LowerSet (Finset ι)}
    (h0 : (∅ : Finset ι) ∈ Δ) (v : ι) :
    IsComplexLoop Δ v ↔ ({v} : Finset ι) ∈ complexMinNonfaces Δ := by
  rw [mem_complexMinNonfaces_iff]
  refine ⟨fun hloop ↦ ⟨hloop, fun D hD ↦ ?_⟩, fun h ↦ h.1⟩
  rw [Finset.ssubset_singleton_iff] at hD
  subst hD; exact h0

/-- A vertex `v : ι` is a **coloop** of `Δ` if `v` belongs to every facet of `Δ`. -/
@[nolint defsWithUnderscore]
def IsComplexColoop (Δ : LowerSet (Finset ι)) (v : ι) : Prop :=
  ∀ ⦃B : Finset ι⦄, B ∈ complexFacets Δ → v ∈ B

/-- Definitional unfolding of `IsComplexColoop`. -/
lemma isComplexColoop_def (Δ : LowerSet (Finset ι)) (v : ι) :
    IsComplexColoop Δ v = (∀ ⦃B : Finset ι⦄, B ∈ complexFacets Δ → v ∈ B) := (rfl)

/-- A vertex `v` is a coloop of `Δ` iff `v` is not contained in any minimal nonface of `Δ`
(for `[Finite ι]`). -/
theorem isComplexColoop_iff_forall_complexMinNonfaces_notMem [Finite ι] {Δ : LowerSet (Finset ι)}
    (v : ι) :
    IsComplexColoop Δ v ↔ ∀ C ∈ complexMinNonfaces Δ, v ∉ C := by
  classical
  refine ⟨fun hcol C hC hvC ↦ ?_, fun hnot B hB ↦ ?_⟩
  · have hsub_mem : C.erase v ∈ Δ :=
      (mem_complexMinNonfaces_iff.mp hC).2 (Finset.erase_ssubset hvC)
    obtain ⟨B, hB, hCB⟩ := exists_subset_mem_complexFacets hsub_mem
    have hvB : v ∈ B := hcol hB
    have hCsub : C ⊆ B := by
      intro x hx
      rcases eq_or_ne x v with rfl | hne
      · exact hvB
      · exact hCB (Finset.mem_erase.mpr ⟨hne, hx⟩)
    exact (mem_complexMinNonfaces_iff.mp hC).1 (Δ.lower hCsub hB.1)
  · by_contra hvB
    have hins_not : insert v B ∉ Δ := fun hins ↦
      hvB (hB.2 hins (Finset.subset_insert v B) ▸ Finset.mem_insert_self v B)
    obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hins_not
    have hvC : v ∈ C := by
      by_contra hvC
      have hCB : C ⊆ B := fun x hx ↦
        (Finset.mem_insert.mp (hCsub hx)).resolve_left fun hxv ↦ hvC (hxv ▸ hx)
      exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCB hB.1)
    exact hnot C hCmin hvC

/-- `v` is a coloop of `Δ` iff `Δ` is closed under inserting `v` into every face
(for `[Finite ι]`). -/
theorem isComplexColoop_iff_forall_insert_mem [Finite ι] [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (v : ι) :
    IsComplexColoop Δ v ↔ ∀ ⦃F : Finset ι⦄, F ∈ Δ → insert v F ∈ Δ := by
  refine ⟨fun hcol F hF ↦ ?_, fun hins B hB ↦ ?_⟩
  · obtain ⟨B, hB, hFB⟩ := exists_subset_mem_complexFacets hF
    exact Δ.lower (Finset.insert_subset (hcol hB) hFB) hB.1
  · have heq : B = insert v B := hB.2 (hins hB.1) (Finset.subset_insert v B)
    rw [heq]
    exact Finset.mem_insert_self v B

end RankLoopsColoops

/-! ### 3. Restriction, deletion, join, link, star, boundary, and uniform complexes -/

section Operations
variable {ι : Type*}

/-- Restriction `Δ|_W = {F ∈ Δ : F ⊆ W}`. -/
@[nolint defsWithUnderscore]
def complexRestrict (Δ : LowerSet (Finset ι)) (W : Finset ι) : LowerSet (Finset ι) where
  carrier := {F : Finset ι | F ∈ Δ ∧ F ⊆ W}
  lower' _ _ h hF := ⟨Δ.lower h hF.1, h.trans hF.2⟩

@[simp, grind =] lemma mem_complexRestrict_iff {Δ : LowerSet (Finset ι)} {W F : Finset ι} :
    F ∈ complexRestrict Δ W ↔ F ∈ Δ ∧ F ⊆ W := Iff.rfl

/-- Deletion `Δ \ W = {F ∈ Δ : Disjoint F W}`. -/
@[nolint defsWithUnderscore]
def complexDelete (Δ : LowerSet (Finset ι)) (W : Finset ι) : LowerSet (Finset ι) where
  carrier := {F : Finset ι | F ∈ Δ ∧ Disjoint F W}
  lower' _ _ h hF := ⟨Δ.lower h hF.1, hF.2.mono_left h⟩

@[simp, grind =] lemma mem_complexDelete_iff {Δ : LowerSet (Finset ι)} {W F : Finset ι} :
    F ∈ complexDelete Δ W ↔ F ∈ Δ ∧ Disjoint F W := Iff.rfl

@[simp, grind =] lemma complexDelete_empty (Δ : LowerSet (Finset ι)) :
    complexDelete Δ ∅ = Δ := by
  ext F; simp

lemma complexDelete_complexDelete (Δ : LowerSet (Finset ι)) (W₁ W₂ : Finset ι) [DecidableEq ι] :
    complexDelete (complexDelete Δ W₁) W₂ = complexDelete Δ (W₁ ∪ W₂) := by
  ext F; simp [and_assoc]

/-- External join `Δ₁ * Δ₂` on `ι₁ ⊕ ι₂`. -/
@[nolint defsWithUnderscore]
def complexSumJoin {ι₁ ι₂ : Type*} (Δ₁ : LowerSet (Finset ι₁)) (Δ₂ : LowerSet (Finset ι₂)) :
    LowerSet (Finset (ι₁ ⊕ ι₂)) where
  carrier := {F : Finset (ι₁ ⊕ ι₂) |
    F.preimage Sum.inl Sum.inl_injective.injOn ∈ Δ₁ ∧
    F.preimage Sum.inr Sum.inr_injective.injOn ∈ Δ₂}
  lower' _ _ h hF :=
    ⟨Δ₁.lower (fun _ hx ↦ Finset.mem_preimage.mpr (h (Finset.mem_preimage.mp hx))) hF.1,
      Δ₂.lower (fun _ hx ↦ Finset.mem_preimage.mpr (h (Finset.mem_preimage.mp hx))) hF.2⟩

@[simp, grind =] lemma mem_complexSumJoin_iff {ι₁ ι₂ : Type*} {Δ₁ : LowerSet (Finset ι₁)}
    {Δ₂ : LowerSet (Finset ι₂)} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ complexSumJoin Δ₁ Δ₂ ↔
      F.preimage Sum.inl Sum.inl_injective.injOn ∈ Δ₁ ∧
      F.preimage Sum.inr Sum.inr_injective.injOn ∈ Δ₂ := Iff.rfl

/-- Internal join `Δ₁ * Δ₂ = {F₁ ∪ F₂ : F₁ ∈ Δ₁, F₂ ∈ Δ₂, Disjoint F₁ F₂}` on `Finset ι`. -/
@[nolint defsWithUnderscore]
def complexJoin [DecidableEq ι] (Δ₁ Δ₂ : LowerSet (Finset ι)) : LowerSet (Finset ι) where
  carrier := {F : Finset ι | ∃ F₁ ∈ Δ₁, ∃ F₂ ∈ Δ₂, Disjoint F₁ F₂ ∧ F = F₁ ∪ F₂}
  lower' {G F} hGF hF := by
    obtain ⟨F₁, hF₁, F₂, hF₂, hdisj, hFeq⟩ := hF
    rw [hFeq] at hGF
    refine ⟨F ∩ F₁, Δ₁.lower Finset.inter_subset_right hF₁,
      F ∩ F₂, Δ₂.lower Finset.inter_subset_right hF₂,
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hGF]

@[simp, grind =] lemma mem_complexJoin_iff [DecidableEq ι] {Δ₁ Δ₂ : LowerSet (Finset ι)}
    {F : Finset ι} :
    F ∈ complexJoin Δ₁ Δ₂ ↔ ∃ F₁ ∈ Δ₁, ∃ F₂ ∈ Δ₂, Disjoint F₁ F₂ ∧ F = F₁ ∪ F₂ := Iff.rfl

/-- The link `link_Δ F = {A : Finset ι | Disjoint A F ∧ A ∪ F ∈ Δ}` of a face `F` in `Δ`. -/
@[nolint defsWithUnderscore]
def complexLink [DecidableEq ι] (Δ : LowerSet (Finset ι)) (F : Finset ι) :
    LowerSet (Finset ι) where
  carrier := {A : Finset ι | Disjoint A F ∧ A ∪ F ∈ Δ}
  lower' _ _ h hA := ⟨hA.1.mono_left h, Δ.lower (Finset.union_subset_union_left h) hA.2⟩

@[simp, grind =] lemma mem_complexLink_iff [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    {F A : Finset ι} :
    A ∈ complexLink Δ F ↔ Disjoint A F ∧ A ∪ F ∈ Δ := Iff.rfl

@[simp, grind =] lemma complexLink_empty [DecidableEq ι] (Δ : LowerSet (Finset ι)) :
    complexLink Δ ∅ = Δ := by
  ext A
  simp [mem_complexLink_iff]

lemma complexLink_subset_complexDelete [DecidableEq ι] (Δ : LowerSet (Finset ι)) (F : Finset ι) :
    complexLink Δ F ≤ complexDelete Δ F := fun _ hA ↦
  ⟨Δ.lower Finset.subset_union_left hA.2, hA.1⟩

lemma complexLink_complexLink [DecidableEq ι] (Δ : LowerSet (Finset ι)) {F G : Finset ι}
    (hdisj : Disjoint F G) :
    complexLink (complexLink Δ F) G = complexLink Δ (F ∪ G) := by
  ext A
  change A ∈ complexLink (complexLink Δ F) G ↔ A ∈ complexLink Δ (F ∪ G)
  rw [mem_complexLink_iff, mem_complexLink_iff, mem_complexLink_iff,
    Finset.disjoint_union_left, Finset.disjoint_union_right]
  refine ⟨fun ⟨hAG, ⟨hAF, _⟩, h⟩ ↦ ⟨⟨hAF, hAG⟩, ?_⟩,
    fun ⟨⟨hAF, hAG⟩, h⟩ ↦ ⟨hAG, ⟨hAF, hdisj.symm⟩, ?_⟩⟩
  · rwa [Finset.union_comm F G, ← Finset.union_assoc]
  · rwa [Finset.union_assoc, Finset.union_comm G F]

/-- The star `star_Δ F = {G ∈ Δ | F ∪ G ∈ Δ}` of `F` in `Δ`. -/
@[nolint defsWithUnderscore]
def complexStar [DecidableEq ι] (Δ : LowerSet (Finset ι)) (F : Finset ι) :
    LowerSet (Finset ι) where
  carrier := {G : Finset ι | G ∈ Δ ∧ F ∪ G ∈ Δ}
  lower' _ _ h hG := ⟨Δ.lower h hG.1, Δ.lower (Finset.union_subset_union_right h) hG.2⟩

@[simp, grind =] lemma mem_complexStar_iff [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    {F G : Finset ι} :
    G ∈ complexStar Δ F ↔ G ∈ Δ ∧ F ∪ G ∈ Δ := Iff.rfl

/-- `star_Δ F = 2^F * link_Δ F` for any `F : Finset ι`. -/
theorem complexStar_eq_complexJoin_complexLink [DecidableEq ι] (Δ : LowerSet (Finset ι))
    (F : Finset ι) :
    complexStar Δ F = complexJoin (LowerSet.Iic F) (complexLink Δ F) := by
  ext G
  change G ∈ complexStar Δ F ↔ G ∈ complexJoin (LowerSet.Iic F) (complexLink Δ F)
  rw [mem_complexStar_iff, mem_complexJoin_iff]
  refine ⟨fun ⟨hG, hFG⟩ ↦ ?_, ?_⟩
  · refine ⟨G ∩ F, Finset.inter_subset_right, G \ F,
      ⟨Finset.sdiff_disjoint, ?_⟩, ?_, ?_⟩
    · have heq : (G \ F) ∪ F = F ∪ G := by
        rw [Finset.sdiff_union_self_eq_union, Finset.union_comm]
      rwa [heq]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    · ext x
      by_cases hx : x ∈ F <;> simp
  · rintro ⟨F₁, hF₁, F₂, ⟨_, hF₂F⟩, _, rfl⟩
    change F₁ ⊆ F at hF₁
    refine ⟨Δ.lower (Finset.union_subset (hF₁.trans Finset.subset_union_right)
      Finset.subset_union_left) hF₂F, ?_⟩
    have hsub : F ∪ (F₁ ∪ F₂) ⊆ F₂ ∪ F := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxF | hx12
      · exact Finset.mem_union_right _ hxF
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact Finset.mem_union_right _ (hF₁ hx1)
        · exact Finset.mem_union_left _ hx2
    exact Δ.lower hsub hF₂F

/-- Uniform complex `U_ι^k = {F : Finset ι | F.card ≤ k}` of rank `≤ k`. -/
@[nolint defsWithUnderscore]
def uniformComplex (ι : Type*) (k : ℕ) : LowerSet (Finset ι) where
  carrier := {F : Finset ι | F.card ≤ k}
  lower' _ _ h hF := (Finset.card_le_card h).trans hF

@[simp, grind =] lemma mem_uniformComplex_iff {k : ℕ} {F : Finset ι} :
    F ∈ uniformComplex ι k ↔ F.card ≤ k := Iff.rfl

lemma empty_mem_uniformComplex (k : ℕ) :
    (∅ : Finset ι) ∈ uniformComplex ι k := by simp

theorem complexMinNonfaces_uniformComplex (k : ℕ) :
    complexMinNonfaces (uniformComplex ι k) = {C : Finset ι | C.card = k + 1} := by
  classical
  ext C
  simp only [mem_complexMinNonfaces_iff, mem_uniformComplex_iff, not_le, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hgt, hsub⟩ ↦ ?_, fun hcard ↦ ⟨by omega, fun D hD ↦ by
    have := Finset.card_lt_card hD; omega⟩⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hlt := hsub (Finset.erase_ssubset hx)
  rw [Finset.card_erase_of_mem hx] at hlt
  omega

/-- Minimal nonfaces of `complexDelete Δ W` are minimal nonfaces of `Δ` disjoint from `W`,
together with singletons `{w}` (`w ∈ W`) when `∅ ∈ Δ`. -/
theorem complexMinNonfaces_complexDelete (Δ : LowerSet (Finset ι)) (W : Finset ι) :
    complexMinNonfaces (complexDelete Δ W) =
      {C ∈ complexMinNonfaces Δ | Disjoint C W} ∪
        {C : Finset ι | ∃ w ∈ W, C = {w} ∧ (∅ : Finset ι) ∈ Δ} := by
  ext C
  simp only [mem_complexMinNonfaces_iff, mem_complexDelete_iff, Set.mem_union,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · by_cases hdisj : Disjoint C W
    · exact Or.inl ⟨⟨fun hC ↦ h1 ⟨hC, hdisj⟩, fun D hD ↦ (h2 hD).1⟩, hdisj⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨w, hwC, hwW⟩ := hdisj
      by_cases hsub : ({w} : Finset ι) = C
      · subst hsub
        have h0 : (∅ : Finset ι) ∈ Δ :=
          (h2 (Finset.empty_ssubset.mpr ⟨w, Finset.mem_singleton_self w⟩)).1
        exact Or.inr ⟨w, hwW, rfl, h0⟩
      · have hwmem := h2 (ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hwC) hsub)
        exact absurd (Finset.disjoint_singleton_left.mp hwmem.2) (not_not.mpr hwW)
  · rintro (⟨⟨hC, h2⟩, hdisj⟩ | ⟨w, hwW, rfl, h0⟩)
    · exact ⟨fun ⟨hC', _⟩ ↦ hC hC', fun D hD ↦ ⟨h2 hD, hdisj.mono_left hD.subset⟩⟩
    · refine ⟨fun ⟨_, hdisj⟩ ↦ Finset.disjoint_singleton_left.mp hdisj hwW, fun D hD ↦ ?_⟩
      rw [Finset.ssubset_singleton_iff] at hD; subst hD
      exact ⟨h0, Finset.disjoint_empty_left W⟩

/-- The boundary `∂F = {A : Finset ι | A ⊂ F}` of a finset `F` as an abstract simplicial
complex. -/
@[nolint defsWithUnderscore]
def simplexBoundary (F : Finset ι) : LowerSet (Finset ι) where
  carrier := {A : Finset ι | A ⊂ F}
  lower' _ _ h hA := lt_of_le_of_lt h hA

@[simp, grind =] lemma mem_simplexBoundary_iff {F A : Finset ι} :
    A ∈ simplexBoundary F ↔ A ⊂ F := Iff.rfl

/-- Within `2^F`, the unique minimal nonface of `simplexBoundary F` is `F` itself. -/
theorem complexMinNonfaces_simplexBoundary_subset (F : Finset ι) :
    {C ∈ complexMinNonfaces (simplexBoundary F) | C ⊆ F} = {F} := by
  ext C
  simp only [mem_complexMinNonfaces_iff, mem_simplexBoundary_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hnlt, _⟩, hCF⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact hnlt (ssubset_of_subset_of_ne hCF hne)
  · subst h
    exact ⟨⟨lt_irrefl C, fun D hD ↦ hD⟩, Finset.Subset.rfl⟩

end Operations

/-! ### 4. Matroid complexes, strong circuit elimination, and Mathlib `Matroid` bridge -/

section MatroidComplex
variable {ι : Type*}

/-- A simplicial complex `Δ : LowerSet (Finset ι)` is a **matroid complex** if it is nonempty
(`∅ ∈ Δ`) and satisfies the independent-set augmentation axiom `(I2)`. -/
@[nolint defsWithUnderscore]
def IsMatroidComplex [DecidableEq ι] (Δ : LowerSet (Finset ι)) : Prop :=
  (∅ : Finset ι) ∈ Δ ∧
    ∀ ⦃I J : Finset ι⦄, I ∈ Δ → J ∈ Δ → J.card < I.card → ∃ v ∈ I \ J, insert v J ∈ Δ

/-- Definitional unfolding of `IsMatroidComplex`. -/
lemma isMatroidComplex_def [DecidableEq ι] (Δ : LowerSet (Finset ι)) :
    IsMatroidComplex Δ = ((∅ : Finset ι) ∈ Δ ∧
      ∀ ⦃I J : Finset ι⦄, I ∈ Δ → J ∈ Δ → J.card < I.card → ∃ v ∈ I \ J, insert v J ∈ Δ) := (rfl)

/-- Every uniform complex `U_ι^k` is a matroid complex. -/
theorem isMatroidComplex_uniformComplex (ι : Type*) [DecidableEq ι] (k : ℕ) :
    IsMatroidComplex (uniformComplex ι k) := by
  refine ⟨by simp, fun I J hI hJ hlt ↦ ?_⟩
  have hsub : ¬ I ⊆ J := fun h ↦ not_lt.mpr (Finset.card_le_card h) hlt
  obtain ⟨v, hvI, hvJ⟩ := Finset.not_subset.mp hsub
  refine ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvJ⟩, ?_⟩
  rw [mem_uniformComplex_iff, Finset.card_insert_of_notMem hvJ]
  rw [mem_uniformComplex_iff] at hI
  omega

/-- Restriction of a matroid complex is a matroid complex. -/
theorem IsMatroidComplex.restrict [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) (W : Finset ι) : IsMatroidComplex (complexRestrict Δ W) := by
  refine ⟨⟨hΔ.1, Finset.empty_subset W⟩, fun I J hI hJ hlt ↦ ?_⟩
  obtain ⟨v, hv, hins⟩ := hΔ.2 hI.1 hJ.1 hlt
  rw [Finset.mem_sdiff] at hv
  exact ⟨v, Finset.mem_sdiff.mpr hv, hins, Finset.insert_subset_iff.mpr ⟨hI.2 hv.1, hJ.2⟩⟩

/-- Deletion of a matroid complex is a matroid complex. -/
theorem IsMatroidComplex.delete [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) (W : Finset ι) : IsMatroidComplex (complexDelete Δ W) := by
  refine ⟨⟨hΔ.1, Finset.disjoint_empty_left W⟩, fun I J hI hJ hlt ↦ ?_⟩
  obtain ⟨v, hv, hins⟩ := hΔ.2 hI.1 hJ.1 hlt
  rw [Finset.mem_sdiff] at hv
  refine ⟨v, Finset.mem_sdiff.mpr hv, hins, Finset.disjoint_insert_left.mpr ⟨?_, hJ.2⟩⟩
  exact Finset.disjoint_left.mp hI.2 hv.1

/-- Link of a face `F ∈ Δ` in a matroid complex `Δ` is a matroid complex. -/
theorem IsMatroidComplex.link [DecidableEq ι] {Δ : LowerSet (Finset ι)} (hΔ : IsMatroidComplex Δ)
    {F : Finset ι} (hF : F ∈ Δ) : IsMatroidComplex (complexLink Δ F) := by
  refine ⟨⟨Finset.disjoint_empty_left F, by simpa using hF⟩, fun I J hI hJ hlt ↦ ?_⟩
  have hcardI : (I ∪ F).card = I.card + F.card := Finset.card_union_of_disjoint hI.1
  have hcardJ : (J ∪ F).card = J.card + F.card := Finset.card_union_of_disjoint hJ.1
  obtain ⟨v, hv, hins⟩ := hΔ.2 hI.2 hJ.2 (by omega)
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or] at hv
  have hvI : v ∈ I := hv.1.resolve_right hv.2.2
  have hvJ : v ∉ J := hv.2.1
  have hvF : v ∉ F := hv.2.2
  refine ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvJ⟩,
    Finset.disjoint_insert_left.mpr ⟨hvF, hJ.1⟩, ?_⟩
  rwa [Finset.insert_union]

/-- All facets of a matroid complex have the same cardinality. -/
theorem IsMatroidComplex.card_eq_of_mem_complexFacets [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) {B₁ B₂ : Finset ι} (hB₁ : B₁ ∈ complexFacets Δ)
    (hB₂ : B₂ ∈ complexFacets Δ) :
    B₁.card = B₂.card := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨v, hv, hins⟩ := hΔ.2 hB₂.1 hB₁.1 hlt
    rw [Finset.mem_sdiff] at hv
    have heq := hB₁.2 hins (Finset.subset_insert v B₁)
    exact hv.2 (heq ▸ Finset.mem_insert_self v B₁)
  · obtain ⟨v, hv, hins⟩ := hΔ.2 hB₁.1 hB₂.1 hgt
    rw [Finset.mem_sdiff] at hv
    have heq := hB₂.2 hins (Finset.subset_insert v B₂)
    exact hv.2 (heq ▸ Finset.mem_insert_self v B₂)

/-- The Mathlib `Matroid ι` on `Set.univ` associated to a matroid complex `Δ`. -/
@[nolint defsWithUnderscore]
noncomputable def IsMatroidComplex.toMatroid [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) : Matroid ι :=
  (IndepMatroid.ofFinset Set.univ (· ∈ Δ) hΔ.1
    (fun _ _ hJ hIJ ↦ Δ.lower hIJ hJ)
    (fun I J hI hJ hlt ↦ by
      obtain ⟨v, hv, hins⟩ := hΔ.2 hJ hI hlt
      rw [Finset.mem_sdiff] at hv
      exact ⟨v, hv.1, hv.2, hins⟩)
    (fun _ _ ↦ Set.subset_univ _)).matroid

@[simp, grind =] lemma IsMatroidComplex.toMatroid_ground [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) : hΔ.toMatroid.E = Set.univ := by
  simp [IsMatroidComplex.toMatroid]

@[simp, grind =] lemma IsMatroidComplex.toMatroid_indep_coe [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} (hΔ : IsMatroidComplex Δ) (F : Finset ι) :
    hΔ.toMatroid.Indep (F : Set ι) ↔ F ∈ Δ := by
  simp [IsMatroidComplex.toMatroid]

/-- Circuits of `hΔ.toMatroid` coincide with `complexMinNonfaces Δ`. -/
theorem IsMatroidComplex.toMatroid_isCircuit_coe [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (hΔ : IsMatroidComplex Δ) (C : Finset ι) :
    hΔ.toMatroid.IsCircuit (C : Set ι) ↔ C ∈ complexMinNonfaces Δ := by
  rw [Matroid.isCircuit_def, minimal_iff_forall_ssubset, mem_complexMinNonfaces_iff]
  simp only [Matroid.dep_iff, hΔ.toMatroid_ground, Set.subset_univ, and_true,
    hΔ.toMatroid_indep_coe]
  refine ⟨fun ⟨hC, hsub⟩ ↦ ⟨hC, fun D hD ↦ by_contra fun hD' ↦ ?_⟩,
    fun ⟨hC, hsub⟩ ↦ ⟨hC, fun S hSC hS ↦ ?_⟩⟩
  · exact hsub (Finset.coe_ssubset.mpr hD) (mt (hΔ.toMatroid_indep_coe D).mp hD')
  · obtain ⟨D, rfl⟩ := (C.finite_toSet.subset hSC.subset).exists_finset_coe
    exact hS ((hΔ.toMatroid_indep_coe D).mpr (hsub (Finset.coe_ssubset.mp hSC)))

/-- **Strong circuit elimination `(C3')`**: a nonempty simplicial complex
`Δ` is a matroid complex iff for any distinct `C₁, C₂ ∈ complexMinNonfaces Δ`, `i ∈ C₁ ∩ C₂`, and
`v ∈ C₁ \ C₂`, there exists `C₃ ∈ complexMinNonfaces Δ` with `v ∈ C₃ ⊆ (C₁ ∪ C₂) \ {i}`. -/
theorem isMatroidComplex_iff_strong_circuit_elim [DecidableEq ι] {Δ : LowerSet (Finset ι)}
    (h0 : (∅ : Finset ι) ∈ Δ) :
    IsMatroidComplex Δ ↔
      ∀ ⦃C₁ C₂ : Finset ι⦄, C₁ ∈ complexMinNonfaces Δ → C₂ ∈ complexMinNonfaces Δ → C₁ ≠ C₂ →
        ∀ ⦃i v : ι⦄, i ∈ C₁ ∩ C₂ → v ∈ C₁ \ C₂ →
          ∃ C₃ ∈ complexMinNonfaces Δ, v ∈ C₃ ∧ C₃ ⊆ (C₁ ∪ C₂) \ {i} := by
  refine ⟨fun hΔ C₁ C₂ hC₁ hC₂ hne i v hi hv ↦ ?_, fun hC3 ↦ ⟨h0, ?_⟩⟩
  · have hM₁ : hΔ.toMatroid.IsCircuit (C₁ : Set ι) :=
      (hΔ.toMatroid_isCircuit_coe C₁).mpr hC₁
    have hM₂ : hΔ.toMatroid.IsCircuit (C₂ : Set ι) :=
      (hΔ.toMatroid_isCircuit_coe C₂).mpr hC₂
    rw [Finset.mem_inter] at hi
    rw [Finset.mem_sdiff] at hv
    obtain ⟨C, hCsub, hCcirc, hvC⟩ := hM₁.strong_elimination hM₂ hi.1 hi.2 hv.1 hv.2
    have hCsub' : C ⊆ (((C₁ ∪ C₂) \ {i} : Finset ι) : Set ι) := by
      simpa [Finset.coe_sdiff, Finset.coe_union, Finset.coe_singleton] using hCsub
    obtain ⟨C₃, rfl⟩ := (((C₁ ∪ C₂) \ {i}).finite_toSet.subset hCsub').exists_finset_coe
    refine ⟨C₃, (hΔ.toMatroid_isCircuit_coe C₃).mp hCcirc, hvC, ?_⟩
    exact Finset.coe_subset.mp hCsub'
  · suffices h : ∀ k : ℕ, ∀ ⦃I J : Finset ι⦄, I ∈ Δ → J ∈ Δ → J.card < I.card →
        (J \ I).card = k → ∃ v ∈ I \ J, insert v J ∈ Δ by
      intro I J hI hJ hlt
      exact h (J \ I).card hI hJ hlt rfl
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro I J hI hJ hlt hcard
      by_contra! hno
      rcases eq_or_ne k 0 with rfl | hk_pos
      · have hJI : J \ I = ∅ := Finset.card_eq_zero.mp hcard
        have hsub : J ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp hJI
        have hne : ¬ I ⊆ J := fun h ↦ not_lt.mpr (Finset.card_le_card h) hlt
        obtain ⟨v, hvI, hvJ⟩ := Finset.not_subset.mp hne
        have hv : v ∈ I \ J := Finset.mem_sdiff.mpr ⟨hvI, hvJ⟩
        exact hno v hv (Δ.lower (Finset.insert_subset hvI hsub) hI)
      · have hk0 : 0 < k := Nat.pos_of_ne_zero hk_pos
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcard ▸ hk0)
        rw [Finset.mem_sdiff] at hi
        let J' := J.erase i
        have hJ' : J' ∈ Δ := Δ.lower (Finset.erase_subset i J) hJ
        have hJ'_card : J'.card < I.card :=
          (Finset.card_erase_lt_of_mem hi.1).trans hlt
        have hJ'_sdiff : J' \ I = (J \ I).erase i := by
          ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hJ'_sdiff_card : (J' \ I).card < k := by
          rw [hJ'_sdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi), hcard]
          exact Nat.sub_lt hk0 Nat.zero_lt_one
        obtain ⟨w, hw, hwJ'⟩ := ih (J' \ I).card hJ'_sdiff_card hI hJ' hJ'_card rfl
        rw [Finset.mem_sdiff, Finset.mem_erase, not_and_or] at hw
        have hwI : w ∈ I := hw.1
        have hwJ : w ∉ J := by
          rcases hw.2 with hwi | hwJ
          · rw [not_ne_iff] at hwi; subst hwi; exact absurd hwI hi.2
          · exact hwJ
        have hwIJ : w ∈ I \ J := Finset.mem_sdiff.mpr ⟨hwI, hwJ⟩
        have hJw_not : insert w J ∉ Δ := hno w hwIJ
        have hins_wJ' : insert w J' ∈ Δ := hwJ'
        have hins_card : (insert w J').card = J.card := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hwJ (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hi.1, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi.1⟩)]
        have hins_sdiff : (insert w J') \ I = (J \ I).erase i := by
          rw [Finset.insert_sdiff_of_mem _ hwI, hJ'_sdiff]
        have hins_sdiff_card : ((insert w J') \ I).card < k := by
          rw [hins_sdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi), hcard]
          exact Nat.sub_lt hk0 Nat.zero_lt_one
        obtain ⟨v, hv, hv_ins⟩ :=
          ih ((insert w J') \ I).card hins_sdiff_card hI hins_wJ' (hins_card ▸ hlt) rfl
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase, not_and_or] at hv
        have hvI : v ∈ I := hv.1
        have hvw : v ≠ w := hv.2.1
        have hvJ : v ∉ J := by
          rcases hv.2.2 with hvi | hvJ
          · rw [not_ne_iff] at hvi; subst hvi; exact absurd hvI hi.2
          · exact hvJ
        have hvIJ : v ∈ I \ J := Finset.mem_sdiff.mpr ⟨hvI, hvJ⟩
        have hJv_not : insert v J ∉ Δ := hno v hvIJ
        obtain ⟨Cv, hCv_sub, hCv_min⟩ := exists_subset_mem_complexMinNonfaces hJv_not
        obtain ⟨Cw, hCw_sub, hCw_min⟩ := exists_subset_mem_complexMinNonfaces hJw_not
        have hiCv : i ∈ Cv := by
          by_contra hiCv
          have hsub' : Cv ⊆ insert v J' := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hCv_sub hx) with hxv | hxJ
            · rw [hxv]; exact Finset.mem_insert_self v J'
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun hxi ↦ hiCv (hxi ▸ hx), hxJ⟩)
          exact (mem_complexMinNonfaces_iff.mp hCv_min).1 (Δ.lower hsub' (Δ.lower
            (Finset.insert_subset_insert v (Finset.subset_insert w J')) hv_ins))
        have hiCw : i ∈ Cw := by
          by_contra hiCw
          have hsub' : Cw ⊆ insert w J' := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hCw_sub hx) with hxw | hxJ
            · rw [hxw]; exact Finset.mem_insert_self w J'
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun hxi ↦ hiCw (hxi ▸ hx), hxJ⟩)
          exact (mem_complexMinNonfaces_iff.mp hCw_min).1 (Δ.lower hsub' hins_wJ')
        have hvCv : v ∈ Cv := by
          by_contra hvCv
          have hsub' : Cv ⊆ J := fun x hx ↦
            (Finset.mem_insert.mp (hCv_sub hx)).resolve_left fun hxv ↦ hvCv (hxv ▸ hx)
          exact (mem_complexMinNonfaces_iff.mp hCv_min).1 (Δ.lower hsub' hJ)
        have hvCw : v ∉ Cw := fun hvCw ↦ by
          rcases Finset.mem_insert.mp (hCw_sub hvCw) with hvw' | hvJ'
          · exact hvw hvw'
          · exact hvJ hvJ'
        have hCv_ne_Cw : Cv ≠ Cw := fun heq ↦ hvCw (heq ▸ hvCv)
        obtain ⟨C₃, hC₃_min, hvC₃, hC₃_sub⟩ := hC3 hCv_min hCw_min hCv_ne_Cw
          (Finset.mem_inter.mpr ⟨hiCv, hiCw⟩) (Finset.mem_sdiff.mpr ⟨hvCv, hvCw⟩)
        have hC₃_in : C₃ ⊆ insert v (insert w J') := by
          intro x hx
          have hx' := hC₃_sub hx
          rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at hx'
          rcases hx'.1 with hxCv | hxCw
          · rcases Finset.mem_insert.mp (hCv_sub hxCv) with hxv | hxJ
            · rw [hxv]; exact Finset.mem_insert_self v _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hx'.2, hxJ⟩))
          · rcases Finset.mem_insert.mp (hCw_sub hxCw) with hxw | hxJ
            · rw [hxw]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self w J')
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hx'.2, hxJ⟩))
        exact (mem_complexMinNonfaces_iff.mp hC₃_min).1 (Δ.lower hC₃_in hv_ins)

/-- The lower set of finite independent sets of a Mathlib `Matroid ι`. -/
@[nolint defsWithUnderscore]
def matroidToComplex {ι : Type*} (M : Matroid ι) : LowerSet (Finset ι) where
  carrier := {F : Finset ι | M.Indep (F : Set ι)}
  lower' _ _ h hF := hF.subset (Finset.coe_subset.mpr h)

@[simp, grind =] lemma mem_matroidToComplex_iff {ι : Type*} {M : Matroid ι} {F : Finset ι} :
    F ∈ matroidToComplex M ↔ M.Indep (F : Set ι) := Iff.rfl

/-- `matroidToComplex M` is always a matroid complex. -/
theorem isMatroidComplex_matroidToComplex {ι : Type*} [DecidableEq ι] (M : Matroid ι) :
    IsMatroidComplex (matroidToComplex M) := by
  refine ⟨by simp, fun I J hI hJ hlt ↦ ?_⟩
  rw [mem_matroidToComplex_iff] at hI hJ
  obtain ⟨e, heI, heJ, hins⟩ := hJ.augment_finset hI hlt
  refine ⟨e, Finset.mem_sdiff.mpr ⟨heI, heJ⟩, ?_⟩
  rw [mem_matroidToComplex_iff, Finset.coe_insert]
  exact hins

/-- Canonical bijection between matroid complexes on `ι` and Mathlib matroids on `ι` with
ground set `Set.univ` when `[Finite ι]`. -/
@[nolint defsWithUnderscore]
noncomputable def matroidComplexEquivMatroid (ι : Type*) [Finite ι] [DecidableEq ι] :
    {Δ : LowerSet (Finset ι) // IsMatroidComplex Δ} ≃ {M : Matroid ι // M.E = Set.univ} where
  toFun Δ := ⟨Δ.2.toMatroid, Δ.2.toMatroid_ground⟩
  invFun M := ⟨matroidToComplex M.1, isMatroidComplex_matroidToComplex M.1⟩
  left_inv Δ := Subtype.ext (by ext F; exact Δ.2.toMatroid_indep_coe F)
  right_inv M := Subtype.ext (Matroid.ext_indep M.2.symm fun I _ ↦ by
    obtain ⟨F, rfl⟩ := I.toFinite.exists_finset_coe
    exact (isMatroidComplex_matroidToComplex M.1).toMatroid_indep_coe F)

/-- Order isomorphism `Finset α ≃o Finset β` induced by an equivalence `e : α ≃ β`. -/
@[expose, nolint defsWithUnderscore]
def finsetMapOrderIso {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toFun F := F.map e.toEmbedding
  invFun G := G.map e.symm.toEmbedding
  left_inv F := by ext a; simp
  right_inv G := by ext b; simp
  map_rel_iff' := Finset.map_subset_map

@[simp] lemma finsetMapOrderIso_apply {α β : Type*} (e : α ≃ β) (F : Finset α) :
    finsetMapOrderIso e F = F.map e.toEmbedding := rfl

/-- A matroid complex `Δ` is discrete (`Δ ≃ U_ℓ^0 * U_c^c`) iff every vertex of `ι` is either a
loop or a coloop of `Δ`. -/
theorem IsMatroidComplex.forall_isComplexLoop_or_isComplexColoop_iff_sumJoin {ι : Type*}
    [Finite ι] [DecidableEq ι] {Δ : LowerSet (Finset ι)} (hΔ : IsMatroidComplex Δ) :
    (∀ v : ι, IsComplexLoop Δ v ∨ IsComplexColoop Δ v) ↔
      ∃ (ℓ c : ℕ) (e : Fin ℓ ⊕ Fin c ≃ ι),
        Δ.map (finsetMapOrderIso e.symm) =
          complexSumJoin (uniformComplex (Fin ℓ) 0) (uniformComplex (Fin c) c) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hlc ↦ ?_, ?_⟩
  · let L := {v : ι | IsComplexLoop Δ v}
    let C := {v : ι | ¬ IsComplexLoop Δ v}
    let eL : Fin L.ncard ≃ L := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq L).symm).symm
    let eC : Fin C.ncard ≃ C := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq C).symm).symm
    let eLC : L ⊕ C ≃ ι := Equiv.Set.sumCompl L
    let e : Fin L.ncard ⊕ Fin C.ncard ≃ ι := (Equiv.sumCongr eL eC).trans eLC
    refine ⟨L.ncard, C.ncard, e, ?_⟩
    ext F
    change F ∈ Δ.map (finsetMapOrderIso e.symm) ↔
      F ∈ complexSumJoin (uniformComplex (Fin L.ncard) 0) (uniformComplex (Fin C.ncard) C.ncard)
    rw [LowerSet.mem_map, mem_complexSumJoin_iff, mem_uniformComplex_iff, mem_uniformComplex_iff]
    refine ⟨?_, ?_⟩
    · intro hG
      refine ⟨?_, (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_preimage] at hi
      have hmem : e (Sum.inl i) ∈ (finsetMapOrderIso e.symm).symm F := by
        change e (Sum.inl i) ∈ F.map e.toEmbedding
        exact Finset.mem_map.mpr ⟨Sum.inl i, hi, rfl⟩
      have hvL : IsComplexLoop Δ (e (Sum.inl i)) := (eL i).2
      exact (isComplexLoop_iff_forall_notMem.mp hvL)
        ((finsetMapOrderIso e.symm).symm F) hG hmem
    · rintro ⟨hL0, _⟩
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hL0
      change F.map e.toEmbedding ∈ Δ
      have hsub : F.map e.toEmbedding ⊆ {v : ι | IsComplexColoop Δ v}.toFinset := by
        intro v hv
        rw [Set.mem_toFinset, Set.mem_ofPred_eq]
        rw [Finset.mem_map] at hv
        obtain ⟨x, hxF, rfl⟩ := hv
        cases x with
        | inl i => exact absurd (by simpa using hxF) (hL0 i)
        | inr j =>
          have hnotL : ¬ IsComplexLoop Δ (e (Sum.inr j)) := (eC j).2
          exact (hlc _).resolve_left hnotL
      have hcol_mem : ∀ S : Finset ι, S ⊆ {v : ι | IsComplexColoop Δ v}.toFinset → S ∈ Δ := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; exact hΔ.1
        | insert a s ha ih =>
          intro hs
          rw [Finset.insert_subset_iff, Set.mem_toFinset] at hs
          exact (isComplexColoop_iff_forall_insert_mem a).mp hs.1 (ih hs.2)
      exact hcol_mem _ hsub
  · rintro ⟨ℓ, c, e, heq⟩ v
    have hiff : ∀ G : Finset ι, G ∈ Δ ↔
        ((G.map e.symm.toEmbedding).preimage Sum.inl Sum.inl_injective.injOn).card ≤ 0 ∧
        ((G.map e.symm.toEmbedding).preimage Sum.inr Sum.inr_injective.injOn).card ≤ c := by
      intro G
      have hmap : G ∈ Δ ↔ G.map e.symm.toEmbedding ∈
          Δ.map (finsetMapOrderIso e.symm) := by
        rw [LowerSet.mem_map]
        change G ∈ Δ ↔ ((G.map e.symm.toEmbedding).map e.toEmbedding) ∈ Δ
        have hback : (G.map e.symm.toEmbedding).map e.toEmbedding = G := by ext a; simp
        rw [hback]
      rw [hmap, heq, mem_complexSumJoin_iff, mem_uniformComplex_iff, mem_uniformComplex_iff]
    cases hx : e.symm v with
    | inl i =>
      left; rw [isComplexLoop_def, hiff]
      intro ⟨h0, _⟩
      have hi : i ∈ (({v} : Finset ι).map e.symm.toEmbedding).preimage
          Sum.inl Sum.inl_injective.injOn := by
        simp [hx]
      exact Nat.not_succ_le_zero 0 (h0.trans' (Finset.card_pos.mpr ⟨i, hi⟩))
    | inr j =>
      right; rw [isComplexColoop_iff_forall_insert_mem]
      intro F hF
      rw [hiff] at hF ⊢
      refine ⟨?_, (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩
      have hpre_eq : ((insert v F).map e.symm.toEmbedding).preimage
          Sum.inl Sum.inl_injective.injOn =
          (F.map e.symm.toEmbedding).preimage Sum.inl Sum.inl_injective.injOn := by
        ext a; simp [hx]
      rw [hpre_eq]; exact hF.1

end MatroidComplex

end Papers.arxiv_2204_05777

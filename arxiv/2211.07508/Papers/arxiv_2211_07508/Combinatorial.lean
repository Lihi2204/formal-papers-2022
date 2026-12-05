module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.FiniteUnion
public import PaperLib.GroupTheory.Subgroup.IrredundantCover
public import PaperLib.LinearAlgebra.Submodule.FiniteUnion

import Mathlib.FieldTheory.Finite.Basic

/-!
# Combinatorial Results on Finite Unions (`arXiv:2211.07508`, Section 3)

Formalizes Section 3 (*Combinatorial results*) of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`).

## Main declarations

- `Papers.«arxiv-2211.07508».vec_ne_iUnion_proper_subspaces`,
  `Papers.«arxiv-2211.07508».vec_ne_biUnion_proper_subspaces`: a vector space over an infinite
  field cannot be covered by finitely many proper subspaces.
- `Papers.«arxiv-2211.07508».infinite_iInter_of_irredundant_cover`: a finite irredundant subgroup
  cover of an infinite group has infinite intersection.
- `Papers.«arxiv-2211.07508».field_ne_iUnion_proper_subfields`,
  `Papers.«arxiv-2211.07508».field_eq_top_of_iUnion_eq_univ`,
  `Papers.«arxiv-2211.07508».intermediateField_ne_iUnion_proper`: a field cannot be covered by
  finitely many proper subfields or intermediate fields (Białynicki-Birula–Browkin–Schinzel).
- `Papers.«arxiv-2211.07508».finite_extension_ne_iUnion_proper_intermediateFields`: direct proof
  for finite extensions `L / K` using subspace avoidance (infinite `K`) and cyclicity of `Lˣ`
  (finite `K`).

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - `\label{vecunion}`: `vec_ne_iUnion_proper_subspaces`, `vec_ne_biUnion_proper_subspaces`.
  - `\label{groupintersect}`: `infinite_iInter_of_irredundant_cover`.
  - `\label{fieldunion}`: `field_ne_iUnion_proper_subfields`, `field_eq_top_of_iUnion_eq_univ`,
    `intermediateField_ne_iUnion_proper`.
  - Remark following `\label{fieldunion}`: `finite_extension_ne_iUnion_proper_intermediateFields`.
-/

public section

namespace Papers.arxiv_2211_07508

/-- A vector space over an infinite field cannot be written as the union of finitely many proper
subspaces. -/
theorem vec_ne_iUnion_proper_subspaces {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] [Finite ι] {Vᵢ : ι → Submodule K V} (hproper : ∀ i, Vᵢ i ≠ ⊤) :
    (⋃ i, (Vᵢ i : Set V)) ≠ Set.univ := by
  intro hcov
  obtain ⟨i, hi⟩ := Submodule.eq_top_of_iUnion_eq_univ hcov
  exact hproper i hi

/-- A `Finset`-indexed collection of proper subspaces of a vector space over an infinite field has
union strictly smaller than `Set.univ`. -/
theorem vec_ne_biUnion_proper_subspaces {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] (s : Finset ι) {Vᵢ : ι → Submodule K V} (hproper : ∀ i ∈ s, Vᵢ i ≠ ⊤) :
    (⋃ i ∈ s, (Vᵢ i : Set V)) ≠ Set.univ := by
  intro hcov
  obtain ⟨i, hi, hitop⟩ := Submodule.eq_top_of_biUnion_eq_univ s hcov
  exact hproper i hi hitop

/-- For an infinite group `G` and a finite irredundant subgroup cover `(Gᵢ)_{i : ι}`, the common
intersection `⋂ i, Gᵢ` is infinite. -/
theorem infinite_iInter_of_irredundant_cover {G ι : Type*} [Group G] [Infinite G] [Finite ι]
    (Gᵢ : ι → Subgroup G) (hcov : (⋃ i, (Gᵢ i : Set G)) = Set.univ)
    (hirr : ∀ j, (⋃ (i) (_ : i ≠ j), (Gᵢ i : Set G)) ≠ Set.univ) :
    (⋂ i, (Gᵢ i : Set G)).Infinite :=
  Subgroup.infinite_iInter_of_iUnion_eq_univ_of_irredundant Gᵢ hcov hirr

/-- A field cannot be written as the union of finitely many proper subfields. -/
theorem field_ne_iUnion_proper_subfields {L ι : Type*} [Field L] [Finite ι] {Lᵢ : ι → Subfield L}
    (hproper : ∀ i, Lᵢ i ≠ ⊤) : (⋃ i, (Lᵢ i : Set L)) ≠ Set.univ := by
  intro hcov
  obtain ⟨i, hi⟩ := Subfield.eq_top_of_iUnion_eq_univ hcov
  exact hproper i hi

/-- If a finite union of subfields of `L` covers `L`, at least one subfield equals `⊤`. -/
theorem field_eq_top_of_iUnion_eq_univ {L ι : Type*} [Field L] [Finite ι] {Lᵢ : ι → Subfield L}
    (hcov : (⋃ i, (Lᵢ i : Set L)) = Set.univ) : ∃ i, Lᵢ i = ⊤ :=
  Subfield.eq_top_of_iUnion_eq_univ hcov

/-- For any field extension `L / K`, `L` cannot be written as the union of finitely many proper
intermediate fields. -/
theorem intermediateField_ne_iUnion_proper {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Finite ι] {E : ι → IntermediateField K L} (hproper : ∀ i, E i ≠ ⊤) :
    (⋃ i, (E i : Set L)) ≠ Set.univ := by
  intro hcov
  obtain ⟨i, hi⟩ := IntermediateField.eq_top_of_iUnion_eq_univ hcov
  exact hproper i hi

/-- Direct short proof that for a finite extension `L / K`, `L` cannot be the union of finitely
many proper intermediate fields, using subspace finite-union avoidance when `K` is infinite and
cyclicity of `Lˣ` when `K` (hence `L`) is finite. -/
theorem finite_extension_ne_iUnion_proper_intermediateFields {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Finite ι] {E : ι → IntermediateField K L}
    (hproper : ∀ i, E i ≠ ⊤) : (⋃ i, (E i : Set L)) ≠ Set.univ := by
  classical
  intro hcov
  rcases finite_or_infinite K with hK_fin | hK_inf
  · have hL_fin : Finite L := Module.finite_of_finite K
    let _ : Fintype L := Fintype.ofFinite L
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
    have hg_mem : (g : L) ∈ ⋃ i, (E i : Set L) := hcov ▸ Set.mem_univ (g : L)
    rcases Set.mem_iUnion.mp hg_mem with ⟨i, hgi⟩
    apply hproper i
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact (E i).zero_mem
    · obtain ⟨k, hk⟩ := hg (Units.mk0 x hx)
      have hxk : (g : L) ^ k = x := by simpa [Units.ext_iff] using hk
      rw [← hxk]
      exact (E i).toSubfield.zpow_mem hgi k
  · let U : ι → Submodule K L := fun i ↦ (E i).toSubmodule
    have hcov_U : (⋃ i, (U i : Set L)) = Set.univ := hcov
    obtain ⟨i, hi_top⟩ := Submodule.eq_top_of_iUnion_eq_univ hcov_U
    apply hproper i
    refine eq_top_iff.mpr fun x _ ↦ ?_
    change x ∈ U i
    exact hi_top ▸ Submodule.mem_top

end Papers.arxiv_2211_07508

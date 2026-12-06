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

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Positivity

/-!
# Relatively Open Simplices, Topological Realizations, and Zeroth Cohomology

For a finite index type `ι` (`[Fintype ι]`), each subset `F : Finset ι` determines the relatively
open standard simplex `openSimplex F` inside `ι → ℝ`, consisting of all nonnegative vectors
summing to `1` whose support is `F`. A family `Γ : Set (Finset ι)` determines a subspace
`openSimplexRealization Γ ⊆ (ι → ℝ)` equal to the union
`openSimplexUnion Γ = ⋃ F ∈ Γ, openSimplex F` when `∅ ∉ Γ` and to the cone at the origin over
`openSimplexUnion Γ` when `∅ ∈ Γ`.

We establish the convexity, barycenter, closure-incidence, and straight-line path properties of
relatively open simplices; identify the path components `ZerothHomotopy` of `openSimplexUnion Γ`
(when `∅ ∉ Γ`) with the connected components of the strict-inclusion comparability graph
`subsetGraph Γ`; and compute the degree-zero relative and reduced singular cohomology
spaces `H⁰(⟨Γ⟩, ⟨Γ'⟩; K)` and `H̃⁰(⟨Γ⟩; K)` together with their `K`-vector space dimensions in
terms of `subsetGraph Γ`.

## Main declarations

- `openSimplex`, `barycenterVec`: relatively open simplex `⟨F⟩ ⊆ (ι → ℝ)` and its
  barycenter vector, with `mem_openSimplex_iff_Icc`, `openSimplex_empty`,
  `barycenterVec_mem_openSimplex`, `openSimplex_nonempty_iff`,
  `disjoint_openSimplex_of_ne`, `convex_openSimplex`,
  `isPathConnected_openSimplex`, `closure_openSimplex_subset`,
  `openSimplex_inter_closure_nonempty_imp`, and
  `segment_subset_openSimplex_union`.
- `subsetGraph`: strict-inclusion comparability graph on `Γ : Set (Finset ι)`.
- `openSimplexUnion`, `openSimplexRealization`: union of open simplices and cone-augmented
  topological realization `⟨Γ⟩`, with `openSimplexRealization_mono`,
  `starConvex_openSimplexRealization`, `isPathConnected_openSimplexRealization`,
  `contractibleSpace_openSimplexRealization`, and `zerothHomotopyOpenSimplexUnionEquiv`.
- `openSimplexTopPair`, `subsetLocallyConstantSubmodule`, `subsetLocallyConstantConstMap`,
  `relativeSubsetLocallyConstantSubmodule`, `singularCohomologyZeroOpenSimplexEquiv`,
  `singularCohomologyZeroOpenSimplexPairEquiv`,
  `reducedSingularCohomologyZeroOpenSimplexEquiv`,
  `finrank_singularCohomology_zero_openSimplexPair`,
  `finrank_reducedSingularCohomology_zero_openSimplex`,
  `finrank_reducedSingularCohomology_zero_openSimplex_add_one`: degree-zero singular, relative,
  and reduced cohomology identifications and `K`-dimension formulas.

## Source correspondence

Formalizes the topological realization and degree-zero relative/reduced cohomology combinatorics
of `arXiv:2204.05777v1` (`BC_T1forMatroids.tex`):
- Section 2.2, lines 328--340 (`⟨F⟩` and `⟨Γ⟩`): `openSimplex`, `openSimplexUnion`,
  `openSimplexRealization`.
- Section 2.2 and Section 3 (,
  lines 354--366): `subsetGraph`, `zerothHomotopyOpenSimplexUnionEquiv`,
  `singularCohomologyZeroOpenSimplexPairEquiv`,
  `reducedSingularCohomologyZeroOpenSimplexEquiv`,
  `finrank_singularCohomology_zero_openSimplexPair`, and
  `finrank_reducedSingularCohomology_zero_openSimplex`.

## Formalization Notes

None.
-/

public section

open CategoryTheory Limits
open scoped Convex unitInterval

universe u

namespace Papers.arxiv_2204_05777

/-! ### 1. Relatively open simplices in `ι → ℝ` -/


section BarycenterVec
variable {ι : Type u}

/-- The **barycenter vector** of `F : Finset ι` in `ι → ℝ`, taking value `(|F| : ℝ)⁻¹` on `F` and
`0` outside `F` (and `0` when `F = ∅`). -/
@[nolint defsWithUnderscore]
noncomputable def barycenterVec (F : Finset ι) : ι → ℝ := by
  classical exact fun i ↦ if i ∈ F then (F.card : ℝ)⁻¹ else 0

/-- Explicit piecewise formula for `barycenterVec`. -/
lemma barycenterVec_def (F : Finset ι) [DecidablePred (· ∈ F)] :
    barycenterVec F = fun i ↦ if i ∈ F then (F.card : ℝ)⁻¹ else 0 := by
  ext i; unfold barycenterVec; split_ifs <;> rfl

@[simp, grind =] lemma barycenterVec_apply_of_mem {F : Finset ι} {i : ι} (hi : i ∈ F) :
    barycenterVec F i = (F.card : ℝ)⁻¹ := by
  classical simp [barycenterVec, hi]

@[simp, grind =] lemma barycenterVec_apply_of_notMem {F : Finset ι} {i : ι} (hi : i ∉ F) :
    barycenterVec F i = 0 := by
  classical simp [barycenterVec, hi]

@[simp, grind =] lemma barycenterVec_empty : barycenterVec (∅ : Finset ι) = 0 := by
  ext i; exact barycenterVec_apply_of_notMem (Finset.notMem_empty i)
end BarycenterVec

section OpenSimplex
variable {ι : Type u} [Fintype ι]

/-- The **relatively open simplex** `⟨F⟩ ⊆ (ι → ℝ)` associated to `F : Finset ι`, consisting of all
nonnegative coordinate vectors summing to `1` whose support is `F`. -/
@[nolint defsWithUnderscore]
def openSimplex (F : Finset ι) : Set (ι → ℝ) :=
  {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∀ i, α i ≠ 0 ↔ i ∈ F}

/-- Explicit set-builder formula for `openSimplex`. -/
lemma openSimplex_def (F : Finset ι) :
    openSimplex F = {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∀ i, α i ≠ 0 ↔ i ∈ F} := (rfl)

@[simp, grind =] lemma mem_openSimplex_iff {F : Finset ι} {α : ι → ℝ} :
    α ∈ openSimplex F ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∀ i, α i ≠ 0 ↔ i ∈ F := (Iff.rfl)

/-- Every coordinate of a point in `openSimplex F` is at most `1`. -/
theorem le_one_of_mem_openSimplex {F : Finset ι} {α : ι → ℝ} (hα : α ∈ openSimplex F) (i : ι) :
    α i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ i)).trans_eq hα.2.1

/-- Characterization of `openSimplex F` with coordinates valued in `Set.Icc 0 1`. -/
theorem mem_openSimplex_iff_Icc {F : Finset ι} {α : ι → ℝ} :
    α ∈ openSimplex F ↔ (∀ i, α i ∈ Set.Icc 0 1) ∧ ∑ i, α i = 1 ∧ ∀ i, α i ≠ 0 ↔ i ∈ F :=
  ⟨fun hα ↦ ⟨fun i ↦ ⟨hα.1 i, le_one_of_mem_openSimplex hα i⟩, hα.2⟩,
    fun hα ↦ ⟨fun i ↦ (hα.1 i).1, hα.2⟩⟩

/-- Coordinate positivity on `F` for a vector in `openSimplex F`. -/
lemma pos_of_mem_openSimplex {F : Finset ι} {α : ι → ℝ} (hα : α ∈ openSimplex F) {i : ι}
    (hi : i ∈ F) : 0 < α i :=
  lt_of_le_of_ne (hα.1 i) ((hα.2.2 i).mpr hi).symm

/-- Coordinate vanishing outside `F` for a vector in `openSimplex F`. -/
lemma apply_eq_zero_of_mem_openSimplex {F : Finset ι} {α : ι → ℝ} (hα : α ∈ openSimplex F) {i : ι}
    (hi : i ∉ F) : α i = 0 :=
  by_contra fun hne ↦ hi ((hα.2.2 i).mp hne)

/-- The relatively open simplex of the empty finset is empty. -/
@[simp, grind =] theorem openSimplex_empty : openSimplex (∅ : Finset ι) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_
  have hsum : ∑ i : ι, α i = 0 := Finset.sum_eq_zero fun i _ ↦
    apply_eq_zero_of_mem_openSimplex hα (Finset.notMem_empty i)
  exact one_ne_zero (hα.2.1.symm.trans hsum)

/-- For any nonempty `F : Finset ι`, `barycenterVec F` belongs to `openSimplex F`. -/
theorem barycenterVec_mem_openSimplex {F : Finset ι} (hF : F.Nonempty) :
    barycenterVec F ∈ openSimplex F := by
  classical
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · by_cases hi : i ∈ F
    · rw [barycenterVec_apply_of_mem hi]; positivity
    · rw [barycenterVec_apply_of_notMem hi]
  · have hsub : ∑ i : ι, barycenterVec F i = ∑ i ∈ F, barycenterVec F i :=
      (Finset.sum_subset (Finset.subset_univ F) fun i _ hi ↦
        barycenterVec_apply_of_notMem hi).symm
    rw [hsub, Finset.sum_congr rfl fun i hi ↦ barycenterVec_apply_of_mem hi,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · by_cases hi : i ∈ F
    · rw [barycenterVec_apply_of_mem hi]
      exact ⟨fun _ ↦ hi, fun _ ↦ inv_ne_zero hcard.ne'⟩
    · rw [barycenterVec_apply_of_notMem hi]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩

/-- `openSimplex F` is nonempty if and only if `F` is nonempty. -/
@[simp, grind =] theorem openSimplex_nonempty_iff {F : Finset ι} :
    (openSimplex F).Nonempty ↔ F.Nonempty := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun hF ↦ ⟨barycenterVec F, barycenterVec_mem_openSimplex hF⟩⟩
  by_contra hF
  rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
  rw [openSimplex_empty] at hα
  exact Set.notMem_empty α hα

/-- Distinct finsets have disjoint relatively open simplices. -/
theorem disjoint_openSimplex_of_ne {F₁ F₂ : Finset ι} (h : F₁ ≠ F₂) :
    Disjoint (openSimplex F₁) (openSimplex F₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (Finset.ext fun i ↦ (h₁.2.2 i).symm.trans (h₂.2.2 i))

/-- Every relatively open simplex `openSimplex F` is convex over `ℝ`. -/
theorem convex_openSimplex (F : Finset ι) : Convex ℝ (openSimplex F) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · change 0 ≤ a * α i + b * β i
    have hαi := hα.1 i; have hβi := hβ.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hα.2.1, hβ.2.1, mul_one, hab]
  · change a * α i + b * β i ≠ 0 ↔ i ∈ F
    refine ⟨fun hne ↦ by_contra fun hi ↦ hne ?_, fun hi ↦ ?_⟩
    · rw [apply_eq_zero_of_mem_openSimplex hα hi, apply_eq_zero_of_mem_openSimplex hβ hi,
        mul_zero, mul_zero, add_zero]
    · have hαi := pos_of_mem_openSimplex hα hi
      have hβi := pos_of_mem_openSimplex hβ hi
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; linarith
      · have h1 : 0 < a * α i := mul_pos ha_pos hαi
        have h2 : 0 ≤ b * β i := mul_nonneg hb hβi.le
        linarith

/-- For any nonempty `F : Finset ι`, `openSimplex F` is path-connected. -/
theorem isPathConnected_openSimplex {F : Finset ι} (hF : F.Nonempty) :
    IsPathConnected (openSimplex F) :=
  (convex_openSimplex F).isPathConnected (openSimplex_nonempty_iff.mpr hF)

/-- The topological closure of `openSimplex F` is contained in the closed simplex supported in
`F`. -/
theorem closure_openSimplex_subset (F : Finset ι) :
    closure (openSimplex F) ⊆
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∀ i, α i ≠ 0 → i ∈ F} := by
  refine closure_minimal (fun α hα ↦ ⟨hα.1, hα.2.1, fun i hne ↦ (hα.2.2 i).mp hne⟩) ?_
  have h1 : IsClosed {α : ι → ℝ | ∀ i, 0 ≤ α i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {α : ι → ℝ | ∑ i, α i = 1} := isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {α : ι → ℝ | ∀ i, α i ≠ 0 → i ∈ F} := by
    have heq : {α : ι → ℝ | ∀ i, α i ≠ 0 → i ∈ F} =
        ⋂ i : ι, ⋂ (_ : i ∉ F), {α : ι → ℝ | α i = 0} := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i hi ↦ by_contra fun hne ↦ hi (h i hne),
        fun h i hne ↦ by_contra fun hi ↦ hne (h i hi)⟩
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  exact h1.inter (h2.inter h3)

/-- If `openSimplex G` meets `closure (openSimplex F)`, then `G ⊆ F`. -/
theorem openSimplex_inter_closure_nonempty_imp {G F : Finset ι}
    (h : (openSimplex G ∩ closure (openSimplex F)).Nonempty) : G ⊆ F := by
  obtain ⟨α, hG, hF⟩ := h
  exact fun i hi ↦ (closure_openSimplex_subset F hF).2.2 i ((hG.2.2 i).mpr hi)

/-- When `F₁ ⊆ F₂`, the straight-line segment between any `α₁ ∈ openSimplex F₁` and
`α₂ ∈ openSimplex F₂` lies in `openSimplex F₁ ∪ openSimplex F₂`. -/
theorem segment_subset_openSimplex_union {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂) {α₁ α₂ : ι → ℝ}
    (hα₁ : α₁ ∈ openSimplex F₁) (hα₂ : α₂ ∈ openSimplex F₂) :
    [α₁ -[ℝ] α₂] ⊆ openSimplex F₁ ∪ openSimplex F₂ := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; rw [one_smul, zero_smul, add_zero]; exact Or.inl hα₁
  · refine Or.inr ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · change 0 ≤ a * α₁ i + b * α₂ i
      have h1 := hα₁.1 i; have h2 := hα₂.1 i; positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hα₁.2.1, hα₂.2.1, mul_one, hab]
    · change a * α₁ i + b * α₂ i ≠ 0 ↔ i ∈ F₂
      refine ⟨fun hne ↦ by_contra fun hi ↦ hne ?_, fun hi ↦ ?_⟩
      · rw [apply_eq_zero_of_mem_openSimplex hα₁ (fun h ↦ hi (hsub h)),
          apply_eq_zero_of_mem_openSimplex hα₂ hi, mul_zero, mul_zero, add_zero]
      · have h1 : 0 ≤ a * α₁ i := mul_nonneg ha (hα₁.1 i)
        have h2 : 0 < b * α₂ i := mul_pos hb_pos (pos_of_mem_openSimplex hα₂ hi)
        linarith

/-- When `F₁ ⊆ F₂` and `F₁` is nonempty, the straight-line segment between their barycenters lies
in `openSimplex F₁ ∪ openSimplex F₂`. -/
theorem segment_barycenterVec_subset_openSimplex_union {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂)
    (hF₁ : F₁.Nonempty) :
    [barycenterVec F₁ -[ℝ] barycenterVec F₂] ⊆ openSimplex F₁ ∪ openSimplex F₂ :=
  segment_subset_openSimplex_union hsub (barycenterVec_mem_openSimplex hF₁)
    (barycenterVec_mem_openSimplex (hF₁.mono hsub))
end OpenSimplex


/-! ### 2. Strict-inclusion comparability graph on a family of finsets -/


section SubsetGraph
variable {ι : Type u}

/-- The **comparability graph** on `Γ : Set (Finset ι)`, with an edge between `F₁, F₂ : Γ`
whenever `F₁.1 ⊂ F₂.1` or `F₂.1 ⊂ F₁.1`. -/
@[nolint defsWithUnderscore]
def subsetGraph (Γ : Set (Finset ι)) : SimpleGraph Γ where
  Adj F₁ F₂ := F₁.1 ⊂ F₂.1 ∨ F₂.1 ⊂ F₁.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (ssubset_irrefl x.1) (ssubset_irrefl x.1)⟩

/-- Explicit definition of `subsetGraph`. -/
lemma subsetGraph_def (Γ : Set (Finset ι)) :
    subsetGraph Γ =
      { Adj := fun F₁ F₂ ↦ F₁.1 ⊂ F₂.1 ∨ F₂.1 ⊂ F₁.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ h.elim (ssubset_irrefl x.1) (ssubset_irrefl x.1)⟩ } := (rfl)

@[simp, grind =] lemma subsetGraph_adj {Γ : Set (Finset ι)} {F₁ F₂ : Γ} :
    (subsetGraph Γ).Adj F₁ F₂ ↔ F₁.1 ⊂ F₂.1 ∨ F₂.1 ⊂ F₁.1 := (Iff.rfl)

/-- Nested faces in `Γ` lie in the same connected component of `subsetGraph Γ`. -/
lemma connectedComponentMk_subsetGraph_eq_of_subset {Γ : Set (Finset ι)} {F₁ F₂ : Γ}
    (h : F₁.1 ⊆ F₂.1) :
    (subsetGraph Γ).connectedComponentMk F₁ = (subsetGraph Γ).connectedComponentMk F₂ := by
  rcases eq_or_ne F₁ F₂ with rfl | hne
  · rfl
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (subsetGraph_adj.mpr (Or.inl (ssubset_of_subset_of_ne h (Subtype.coe_ne_coe.mpr hne))))

/-- Whenever `∅ ∈ Γ`, `subsetGraph Γ` is connected. -/
theorem connected_subsetGraph_of_mem_empty {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∈ Γ) :
    (subsetGraph Γ).Connected :=
  (subsetGraph Γ).connected_iff_exists_forall_reachable.mpr ⟨⟨∅, hempty⟩, fun F ↦
    SimpleGraph.ConnectedComponent.exact
      (connectedComponentMk_subsetGraph_eq_of_subset (Finset.empty_subset F.1))⟩
end SubsetGraph


/-! ### 3. Topological realization `⟨Γ⟩` and path-component bijection -/


section Realization
variable {ι : Type u} [Fintype ι]

/-- The union `⋃ F ∈ Γ, openSimplex F` of the relatively open simplices indexed by `Γ`. -/
@[nolint defsWithUnderscore]
def openSimplexUnion (Γ : Set (Finset ι)) : Set (ι → ℝ) :=
  ⋃ F ∈ Γ, openSimplex F

/-- Explicit definition of `openSimplexUnion`. -/
lemma openSimplexUnion_def (Γ : Set (Finset ι)) :
    openSimplexUnion Γ = ⋃ F ∈ Γ, openSimplex F := (rfl)

@[simp, grind =] lemma mem_openSimplexUnion_iff {Γ : Set (Finset ι)} {α : ι → ℝ} :
    α ∈ openSimplexUnion Γ ↔ ∃ F ∈ Γ, α ∈ openSimplex F := by
  simp only [openSimplexUnion, Set.mem_iUnion, exists_prop]

@[simp, grind =] lemma openSimplexUnion_empty : openSimplexUnion (∅ : Set (Finset ι)) = ∅ := by
  simp [openSimplexUnion]

/-- Monotonicity of `openSimplexUnion` under inclusion of set families. -/
theorem openSimplexUnion_mono {Γ' Γ : Set (Finset ι)} (h : Γ' ⊆ Γ) :
    openSimplexUnion Γ' ⊆ openSimplexUnion Γ :=
  Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

/-- The **topological realization** `⟨Γ⟩ ⊆ (ι → ℝ)` of `Γ : Set (Finset ι)`: when `∅ ∈ Γ`, the cone
at `0` over `openSimplexUnion Γ`; when `∅ ∉ Γ`, `openSimplexUnion Γ` itself. -/
@[nolint defsWithUnderscore]
noncomputable def openSimplexRealization (Γ : Set (Finset ι)) : Set (ι → ℝ) := by
  classical
  exact if (∅ : Finset ι) ∈ Γ then
    {0} ∪ {y : ι → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ α ∈ openSimplexUnion Γ, y = t • α}
  else
    openSimplexUnion Γ

/-- Explicit piecewise formula for `openSimplexRealization`. -/
lemma openSimplexRealization_def (Γ : Set (Finset ι)) [Decidable ((∅ : Finset ι) ∈ Γ)] :
    openSimplexRealization Γ =
      if (∅ : Finset ι) ∈ Γ then
        {0} ∪ {y : ι → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ α ∈ openSimplexUnion Γ, y = t • α}
      else
        openSimplexUnion Γ := by
  unfold openSimplexRealization; split_ifs <;> rfl

/-- When `∅ ∈ Γ`, `openSimplexRealization Γ` is the cone at `0` over `openSimplexUnion Γ`. -/
lemma openSimplexRealization_of_mem_empty {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∈ Γ) :
    openSimplexRealization Γ =
      {0} ∪ {y : ι → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ α ∈ openSimplexUnion Γ, y = t • α} := by
  classical simp [openSimplexRealization, hempty]

/-- When `∅ ∉ Γ`, `openSimplexRealization Γ` equals `openSimplexUnion Γ`. -/
lemma openSimplexRealization_of_notMem_empty {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∉ Γ) :
    openSimplexRealization Γ = openSimplexUnion Γ := by
  classical simp [openSimplexRealization, hempty]

@[simp, grind =] lemma openSimplexRealization_empty :
    openSimplexRealization (∅ : Set (Finset ι)) = ∅ := by
  rw [openSimplexRealization_of_notMem_empty (Set.notMem_empty _), openSimplexUnion_empty]

/-- `openSimplexUnion Γ` is always contained in `openSimplexRealization Γ`. -/
theorem openSimplexUnion_subset_openSimplexRealization (Γ : Set (Finset ι)) :
    openSimplexUnion Γ ⊆ openSimplexRealization Γ := by
  by_cases hempty : (∅ : Finset ι) ∈ Γ
  · rw [openSimplexRealization_of_mem_empty hempty]
    exact fun α hα ↦ Or.inr ⟨1, ⟨zero_lt_one, le_rfl⟩, α, hα, (one_smul ℝ α).symm⟩
  · rw [openSimplexRealization_of_notMem_empty hempty]

/-- Monotonicity of `openSimplexRealization` under inclusion `Γ' ⊆ Γ`. -/
theorem openSimplexRealization_mono {Γ' Γ : Set (Finset ι)} (h : Γ' ⊆ Γ) :
    openSimplexRealization Γ' ⊆ openSimplexRealization Γ := by
  by_cases hempty' : (∅ : Finset ι) ∈ Γ'
  · rw [openSimplexRealization_of_mem_empty hempty',
      openSimplexRealization_of_mem_empty (h hempty')]
    rintro y (hy | ⟨t, ht, α, hα, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨t, ht, α, openSimplexUnion_mono h hα, rfl⟩
  · rw [openSimplexRealization_of_notMem_empty hempty']
    exact (openSimplexUnion_mono h).trans (openSimplexUnion_subset_openSimplexRealization Γ)

/-- The origin belongs to `openSimplexRealization Γ` if and only if `∅ ∈ Γ`. -/
@[simp, grind =] theorem zero_mem_openSimplexRealization_iff {Γ : Set (Finset ι)} :
    (0 : ι → ℝ) ∈ openSimplexRealization Γ ↔ (∅ : Finset ι) ∈ Γ := by
  refine ⟨fun h0 ↦ by_contra fun hempty ↦ ?_, fun hempty ↦ ?_⟩
  · rw [openSimplexRealization_of_notMem_empty hempty, mem_openSimplexUnion_iff] at h0
    obtain ⟨F, _, hF0⟩ := h0
    have hsum : ∑ i : ι, (0 : ι → ℝ) i = 0 := by simp
    exact one_ne_zero (hF0.2.1.symm.trans hsum)
  · rw [openSimplexRealization_of_mem_empty hempty]
    exact Or.inl (Set.mem_singleton 0)

/-- For every `F ∈ Γ`, `barycenterVec F` belongs to `openSimplexRealization Γ`. -/
theorem barycenterVec_mem_openSimplexRealization {Γ : Set (Finset ι)} {F : Finset ι}
    (hF : F ∈ Γ) : barycenterVec F ∈ openSimplexRealization Γ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [barycenterVec_empty]; exact zero_mem_openSimplexRealization_iff.mpr hF
  · exact openSimplexUnion_subset_openSimplexRealization Γ
      (mem_openSimplexUnion_iff.mpr ⟨F, hF, barycenterVec_mem_openSimplex hne⟩)

/-- `openSimplexRealization Γ` is nonempty if and only if `Γ` is nonempty. -/
@[simp, grind =] theorem openSimplexRealization_nonempty_iff {Γ : Set (Finset ι)} :
    (openSimplexRealization Γ).Nonempty ↔ Γ.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_,
    fun ⟨F, hF⟩ ↦ ⟨barycenterVec F, barycenterVec_mem_openSimplexRealization hF⟩⟩
  by_contra hΓ
  rw [Set.not_nonempty_iff_eq_empty] at hΓ; subst hΓ
  rw [openSimplexRealization_empty] at hx
  exact Set.notMem_empty x hx

/-- When `∅ ∈ Γ`, `openSimplexRealization Γ` is star-convex at `0`. -/
theorem starConvex_openSimplexRealization {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∈ Γ) :
    StarConvex ℝ 0 (openSimplexRealization Γ) := by
  rw [openSimplexRealization_of_mem_empty hempty]
  intro y hy a b _ hb hab
  rw [smul_zero, zero_add]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [zero_smul]; exact Or.inl (Set.mem_singleton 0)
  · have hb_le : b ≤ 1 := by linarith
    rcases hy with rfl | ⟨t, ht, α, hα, rfl⟩
    · rw [smul_zero]; exact Or.inl (Set.mem_singleton 0)
    · rw [smul_smul]
      have hbt_le : b * t ≤ 1 :=
        (mul_le_mul_of_nonneg_left ht.2 hb_pos.le).trans ((mul_one b).le.trans hb_le)
      exact Or.inr ⟨b * t, ⟨mul_pos hb_pos ht.1, hbt_le⟩, α, hα, rfl⟩

/-- When `∅ ∈ Γ`, `openSimplexRealization Γ` is path-connected. -/
theorem isPathConnected_openSimplexRealization {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∈ Γ) :
    IsPathConnected (openSimplexRealization Γ) :=
  (starConvex_openSimplexRealization hempty).isPathConnected
    (zero_mem_openSimplexRealization_iff.mpr hempty)

/-- When `∅ ∈ Γ`, the subspace `↥(openSimplexRealization Γ)` is contractible. -/
theorem contractibleSpace_openSimplexRealization {Γ : Set (Finset ι)}
    (hempty : (∅ : Finset ι) ∈ Γ) : ContractibleSpace ↥(openSimplexRealization Γ) :=
  (starConvex_openSimplexRealization hempty).contractibleSpace
    ⟨0, zero_mem_openSimplexRealization_iff.mpr hempty⟩

/-- When `∅ ∈ Γ`, the subspace `↥(openSimplexRealization Γ)` is a `PathConnectedSpace`. -/
theorem pathConnectedSpace_openSimplexRealization {Γ : Set (Finset ι)}
    (hempty : (∅ : Finset ι) ∈ Γ) : PathConnectedSpace ↥(openSimplexRealization Γ) :=
  have := contractibleSpace_openSimplexRealization hempty
  inferInstance

/-- Nested faces `F₁ ⊆ F₂` in `Γ` have barycenters joined by a straight-line segment inside
`openSimplexRealization Γ`. -/
theorem segment_barycenterVec_subset_openSimplexRealization {Γ : Set (Finset ι)} {F₁ F₂ : Finset ι}
    (hF₁ : F₁ ∈ Γ) (hF₂ : F₂ ∈ Γ) (hsub : F₁ ⊆ F₂) :
    [barycenterVec F₁ -[ℝ] barycenterVec F₂] ⊆ openSimplexRealization Γ := by
  rcases F₁.eq_empty_or_nonempty with rfl | hne
  · rw [barycenterVec_empty]
    exact (starConvex_openSimplexRealization hF₁).segment_subset
      (barycenterVec_mem_openSimplexRealization hF₂)
  · refine (segment_barycenterVec_subset_openSimplex_union hsub hne).trans ?_
    refine (Set.union_subset ?_ ?_).trans (openSimplexUnion_subset_openSimplexRealization Γ)
    · exact fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨F₁, hF₁, hx⟩
    · exact fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨F₂, hF₂, hx⟩

private noncomputable def faceOfMemOpenSimplexUnion {Γ : Set (Finset ι)}
    (x : ↥(openSimplexUnion Γ)) : Γ :=
  ⟨(mem_openSimplexUnion_iff.mp x.2).choose, (mem_openSimplexUnion_iff.mp x.2).choose_spec.1⟩

private lemma mem_openSimplex_faceOfMemOpenSimplexUnion {Γ : Set (Finset ι)}
    (x : ↥(openSimplexUnion Γ)) : x.1 ∈ openSimplex (faceOfMemOpenSimplexUnion x).1 :=
  (mem_openSimplexUnion_iff.mp x.2).choose_spec.2

private lemma faceOfMemOpenSimplexUnion_eq_of_mem {Γ : Set (Finset ι)}
    (x : ↥(openSimplexUnion Γ)) {F : Γ} (hF : x.1 ∈ openSimplex F.1) :
    faceOfMemOpenSimplexUnion x = F := by
  apply Subtype.ext; by_contra hne
  exact Set.disjoint_left.mp (disjoint_openSimplex_of_ne hne)
    (mem_openSimplex_faceOfMemOpenSimplexUnion x) hF

private lemma isClosed_componentFiber {Γ : Set (Finset ι)}
    (c : (subsetGraph Γ).ConnectedComponent) :
    IsClosed {x : ↥(openSimplexUnion Γ) |
      (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = c} := by
  let S : Set ↥(openSimplexUnion Γ) :=
    {x | (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = c}
  suffices closure S ⊆ S from isClosed_of_closure_subset this
  intro x hx
  have hx_val : x.1 ∈ closure (Subtype.val '' S) := by rw [closure_subtype] at hx; exact hx
  have himg : Subtype.val '' S = ⋃ F ∈ c.supp, openSimplex F.1 := by
    ext α; refine ⟨?_, ?_⟩
    · rintro ⟨y, hyS, rfl⟩
      exact Set.mem_iUnion₂.mpr
        ⟨faceOfMemOpenSimplexUnion y, hyS, mem_openSimplex_faceOfMemOpenSimplexUnion y⟩
    · intro hα
      obtain ⟨F, hFc, hαF⟩ := Set.mem_iUnion₂.mp hα
      have hαU : α ∈ openSimplexUnion Γ := mem_openSimplexUnion_iff.mpr ⟨F.1, F.2, hαF⟩
      refine ⟨⟨α, hαU⟩, ?_, rfl⟩
      change (subsetGraph Γ).connectedComponentMk
        (faceOfMemOpenSimplexUnion ⟨α, hαU⟩) = c
      rw [faceOfMemOpenSimplexUnion_eq_of_mem ⟨α, hαU⟩ hαF]; exact hFc
  rw [himg, (Set.toFinite c.supp).closure_biUnion] at hx_val
  obtain ⟨F, hFc, hx_cl⟩ := Set.mem_iUnion₂.mp hx_val
  have hsub : (faceOfMemOpenSimplexUnion x).1 ⊆ F.1 :=
    openSimplex_inter_closure_nonempty_imp
      ⟨x.1, mem_openSimplex_faceOfMemOpenSimplexUnion x, hx_cl⟩
  exact (connectedComponentMk_subsetGraph_eq_of_subset hsub).trans hFc

private lemma isClopen_componentFiber {Γ : Set (Finset ι)}
    (c : (subsetGraph Γ).ConnectedComponent) :
    IsClopen {x : ↥(openSimplexUnion Γ) |
      (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = c} := by
  classical
  refine ⟨isClosed_componentFiber c, isClosed_compl_iff.mp ?_⟩
  have hcompl : {x : ↥(openSimplexUnion Γ) |
      (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = c}ᶜ =
      ⋃ d ∈ ({c}ᶜ : Set (subsetGraph Γ).ConnectedComponent),
        {x : ↥(openSimplexUnion Γ) |
          (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = d} := by
    ext x; simp
  rw [hcompl]
  exact (Set.toFinite _).isClosed_biUnion fun d _ ↦ isClosed_componentFiber d

private lemma component_eq_of_path {Γ : Set (Finset ι)} {x y : ↥(openSimplexUnion Γ)}
    (γ : Path x y) :
    (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) =
      (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion y) := by
  let c := (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x)
  let T : Set unitInterval := γ ⁻¹' {z : ↥(openSimplexUnion Γ) |
    (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion z) = c}
  have hT : IsClopen T := (isClopen_componentFiber c).preimage γ.continuous
  have hTu : T = Set.univ := hT.eq_univ ⟨0, by simp [T, c]⟩
  have h1 : (1 : unitInterval) ∈ T := hTu.symm ▸ Set.mem_univ 1
  simpa [T, c] using h1.symm

private lemma walk_barycenter_zerothHomotopy_eq {Γ : Set (Finset ι)} (hempty : (∅ : Finset ι) ∉ Γ)
    {F₁ F₂ : Γ} (p : (subsetGraph Γ).Walk F₁ F₂) :
    ZerothHomotopy.mk (X := TopCat.of ↥(openSimplexUnion Γ))
      ⟨barycenterVec F₁.1, mem_openSimplexUnion_iff.mpr
        ⟨F₁.1, F₁.2, barycenterVec_mem_openSimplex
          (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F₁.2))⟩⟩ =
    ZerothHomotopy.mk (X := TopCat.of ↥(openSimplexUnion Γ))
      ⟨barycenterVec F₂.1, mem_openSimplexUnion_iff.mpr
        ⟨F₂.1, F₂.2, barycenterVec_mem_openSimplex
          (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F₂.2))⟩⟩ := by
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    refine Eq.trans ?_ ih
    have hjoin : JoinedIn (openSimplexUnion Γ) (barycenterVec a.1) (barycenterVec b.1) := by
      rcases subsetGraph_adj.mp hadj with hab | hba
      · have ha : a.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ a.2)
        have hseg := segment_barycenterVec_subset_openSimplex_union hab.subset ha
        exact JoinedIn.of_segment_subset (hseg.trans (Set.union_subset
          (fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨a.1, a.2, hx⟩)
          (fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨b.1, b.2, hx⟩)))
      · have hb : b.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ b.2)
        have hseg := segment_barycenterVec_subset_openSimplex_union hba.subset hb
        exact (JoinedIn.of_segment_subset (hseg.trans (Set.union_subset
          (fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨b.1, b.2, hx⟩)
          (fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨a.1, a.2, hx⟩)))).symm
    exact ZerothHomotopy.sound hjoin.joined_subtype.somePath

/-- Canonical bijection between the path components `ZerothHomotopy` of `openSimplexUnion Γ`
and the connected components of `subsetGraph Γ` when `∅ ∉ Γ`. -/
@[nolint defsWithUnderscore]
noncomputable def zerothHomotopyOpenSimplexUnionEquiv {Γ : Set (Finset ι)}
    (hempty : (∅ : Finset ι) ∉ Γ) :
    ZerothHomotopy (TopCat.of ↥(openSimplexUnion Γ)) ≃
      (subsetGraph Γ).ConnectedComponent where
  toFun := ZerothHomotopy.lift
    (fun x : ↥(openSimplexUnion Γ) ↦
      (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x))
    (fun _ _ γ ↦ component_eq_of_path γ)
  invFun := SimpleGraph.ConnectedComponent.lift
    (fun F ↦ ZerothHomotopy.mk (X := TopCat.of ↥(openSimplexUnion Γ))
      ⟨barycenterVec F.1, mem_openSimplexUnion_iff.mpr
        ⟨F.1, F.2, barycenterVec_mem_openSimplex
          (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F.2))⟩⟩)
    (fun _ _ p _ ↦ walk_barycenter_zerothHomotopy_eq hempty p)
  left_inv z := by
    induction z with
    | mk x =>
      let F := faceOfMemOpenSimplexUnion x
      have hFne : F.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F.2)
      have hseg : [barycenterVec F.1 -[ℝ] x.1] ⊆ openSimplexUnion Γ :=
        ((convex_openSimplex F.1).segment_subset
          (barycenterVec_mem_openSimplex hFne)
          (mem_openSimplex_faceOfMemOpenSimplexUnion x)).trans
          (fun _ hx ↦ mem_openSimplexUnion_iff.mpr ⟨F.1, F.2, hx⟩)
      exact ZerothHomotopy.sound (JoinedIn.of_segment_subset hseg).joined_subtype.somePath
  right_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun F ↦ ?_) c
    have hFne : F.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F.2)
    let bF : ↥(openSimplexUnion Γ) :=
      ⟨barycenterVec F.1, mem_openSimplexUnion_iff.mpr
        ⟨F.1, F.2, barycenterVec_mem_openSimplex hFne⟩⟩
    change (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion bF) =
      (subsetGraph Γ).connectedComponentMk F
    rw [faceOfMemOpenSimplexUnion_eq_of_mem bF (barycenterVec_mem_openSimplex hFne)]

/-- Evaluating `zerothHomotopyOpenSimplexUnionEquiv` on the path component of a point in
`openSimplex F.1` yields `(subsetGraph Γ).connectedComponentMk F`. -/
lemma zerothHomotopyOpenSimplexUnionEquiv_mk_of_mem {Γ : Set (Finset ι)}
    (hempty : (∅ : Finset ι) ∉ Γ) {F : Γ} {α : ι → ℝ} (hα : α ∈ openSimplex F.1) :
    zerothHomotopyOpenSimplexUnionEquiv hempty
      (ZerothHomotopy.mk (X := TopCat.of ↥(openSimplexUnion Γ))
        ⟨α, mem_openSimplexUnion_iff.mpr ⟨F.1, F.2, hα⟩⟩) =
      (subsetGraph Γ).connectedComponentMk F := by
  let x : ↥(openSimplexUnion Γ) := ⟨α, mem_openSimplexUnion_iff.mpr ⟨F.1, F.2, hα⟩⟩
  change (subsetGraph Γ).connectedComponentMk (faceOfMemOpenSimplexUnion x) = _
  rw [faceOfMemOpenSimplexUnion_eq_of_mem x hα]

@[simp, grind =] lemma zerothHomotopyOpenSimplexUnionEquiv_symm_mk {Γ : Set (Finset ι)}
    (hempty : (∅ : Finset ι) ∉ Γ) (F : Γ) :
    (zerothHomotopyOpenSimplexUnionEquiv hempty).symm
      ((subsetGraph Γ).connectedComponentMk F) =
      ZerothHomotopy.mk (X := TopCat.of ↥(openSimplexUnion Γ))
        ⟨barycenterVec F.1, mem_openSimplexUnion_iff.mpr
          ⟨F.1, F.2, barycenterVec_mem_openSimplex
            (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F.2))⟩⟩ := (rfl)
end Realization

/-! ### 4. Degree-zero relative and reduced singular cohomology of `⟨Γ⟩` -/

section LocallyConstantModels
variable {ι : Type u}

/-- The `K`-submodule of functions `f : Γ → K` constant along face inclusions `F₁ ⊆ F₂`. -/
@[nolint defsWithUnderscore]
def subsetLocallyConstantSubmodule (K : Type u) [Semiring K] (Γ : Set (Finset ι)) :
    Submodule K (Γ → K) where
  carrier := {f : Γ → K | ∀ F₁ F₂ : Γ, F₁.1 ⊆ F₂.1 → f F₁ = f F₂}
  zero_mem' _ _ _ := rfl
  add_mem' {f g} hf hg F₁ F₂ h := by simp [hf F₁ F₂ h, hg F₁ F₂ h]
  smul_mem' c {f} hf F₁ F₂ h := by simp [hf F₁ F₂ h]

@[simp, grind =] lemma mem_subsetLocallyConstantSubmodule_iff {K : Type u} [Semiring K]
    {Γ : Set (Finset ι)} {f : Γ → K} :
    f ∈ subsetLocallyConstantSubmodule K Γ ↔ ∀ F₁ F₂ : Γ, F₁.1 ⊆ F₂.1 → f F₁ = f F₂ := (Iff.rfl)

/-- The constant-function inclusion `K →ₗ[K] subsetLocallyConstantSubmodule K Γ`. -/
@[nolint defsWithUnderscore]
def subsetLocallyConstantConstMap (K : Type u) [Semiring K] (Γ : Set (Finset ι)) :
    K →ₗ[K] subsetLocallyConstantSubmodule K Γ where
  toFun c := ⟨fun _ ↦ c, fun _ _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma subsetLocallyConstantConstMap_apply_coe {K : Type u} [Semiring K]
    {Γ : Set (Finset ι)} (c : K) (F : Γ) :
    (subsetLocallyConstantConstMap K Γ c).1 F = c := (rfl)

/-- The `K`-submodule of functions `f : Γ → K` constant along face inclusions `F₁ ⊆ F₂` and
vanishing on `Γ'`. -/
@[nolint defsWithUnderscore]
def relativeSubsetLocallyConstantSubmodule (K : Type u) [Semiring K] (Γ Γ' : Set (Finset ι)) :
    Submodule K (Γ → K) where
  carrier := {f : Γ → K |
    (∀ F₁ F₂ : Γ, F₁.1 ⊆ F₂.1 → f F₁ = f F₂) ∧ (∀ F : Γ, F.1 ∈ Γ' → f F = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun F₁ F₂ h ↦ by simp [hf.1 F₁ F₂ h, hg.1 F₁ F₂ h],
      fun F hF ↦ by simp [hf.2 F hF, hg.2 F hF]⟩
  smul_mem' c {f} hf :=
    ⟨fun F₁ F₂ h ↦ by simp [hf.1 F₁ F₂ h], fun F hF ↦ by simp [hf.2 F hF]⟩

@[simp, grind =] lemma mem_relativeSubsetLocallyConstantSubmodule_iff {K : Type u} [Semiring K]
    {Γ Γ' : Set (Finset ι)} {f : Γ → K} :
    f ∈ relativeSubsetLocallyConstantSubmodule K Γ Γ' ↔
      (∀ F₁ F₂ : Γ, F₁.1 ⊆ F₂.1 → f F₁ = f F₂) ∧ (∀ F : Γ, F.1 ∈ Γ' → f F = 0) := (Iff.rfl)

private lemma walk_subsetLocallyConstant_eq {K : Type u} [Semiring K] {Γ : Set (Finset ι)}
    (f : subsetLocallyConstantSubmodule K Γ) {F₁ F₂ : Γ}
    (p : (subsetGraph Γ).Walk F₁ F₂) : f.1 F₁ = f.1 F₂ := by
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rcases subsetGraph_adj.mp hadj with h | h
    · exact (f.2 a b h.subset).trans ih
    · exact (f.2 b a h.subset).symm.trans ih

private noncomputable def subsetLocallyConstantEquivConnectedComponent (K : Type u) [Semiring K]
    (Γ : Set (Finset ι)) :
    subsetLocallyConstantSubmodule K Γ ≃ₗ[K]
      ((subsetGraph Γ).ConnectedComponent → K) where
  toFun f := SimpleGraph.ConnectedComponent.lift f.1 fun _ _ p _ ↦
    walk_subsetLocallyConstant_eq f p
  map_add' _ _ := by ext c; exact SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) c
  map_smul' _ _ := by ext c; exact SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) c
  invFun g := ⟨fun F ↦ g ((subsetGraph Γ).connectedComponentMk F),
    fun F₁ F₂ h ↦ congrArg g (connectedComponentMk_subsetGraph_eq_of_subset h)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := funext fun c ↦ SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) c

private noncomputable def relativeSubsetLocallyConstantEquivConnectedComponent (K : Type u)
    [Semiring K] (Γ Γ' : Set (Finset ι)) :
    relativeSubsetLocallyConstantSubmodule K Γ Γ' ≃ₗ[K]
      ({c : (subsetGraph Γ).ConnectedComponent // ∀ F ∈ c.supp, F.1 ∉ Γ'} → K) where
  toFun f c := subsetLocallyConstantEquivConnectedComponent K Γ ⟨f.1, f.2.1⟩ c.1
  map_add' f g := by
    ext c
    exact congrFun (map_add (subsetLocallyConstantEquivConnectedComponent K Γ)
      ⟨f.1, f.2.1⟩ ⟨g.1, g.2.1⟩) c.1
  map_smul' r f := by
    ext c
    exact congrFun (map_smul (subsetLocallyConstantEquivConnectedComponent K Γ) r ⟨f.1, f.2.1⟩) c.1
  invFun g :=
    ⟨fun F ↦ by
      classical
      exact if h : ∀ E ∈ ((subsetGraph Γ).connectedComponentMk F).supp, E.1 ∉ Γ' then
        g ⟨(subsetGraph Γ).connectedComponentMk F, h⟩ else 0,
    ⟨fun F₁ F₂ hsub ↦ by
      classical
      have heq := connectedComponentMk_subsetGraph_eq_of_subset hsub
      dsimp only; split_ifs with h₁ h₂ h₂
      · exact congrArg g (Subtype.ext heq)
      · exact absurd (heq ▸ h₁) h₂
      · exact absurd (heq.symm ▸ h₂) h₁
      · rfl,
    fun F hF' ↦ by classical exact dite_eq_right fun h ↦ h F rfl hF'⟩⟩
  left_inv f := by
    classical
    ext F; dsimp only; split_ifs with h
    · rfl
    · push Not at h; obtain ⟨E, hE_supp, hE'⟩ := h
      have heq : subsetLocallyConstantEquivConnectedComponent K Γ ⟨f.1, f.2.1⟩
          ((subsetGraph Γ).connectedComponentMk E) =
        subsetLocallyConstantEquivConnectedComponent K Γ ⟨f.1, f.2.1⟩
          ((subsetGraph Γ).connectedComponentMk F) := congrArg _ hE_supp
      exact (heq.symm.trans (f.2.2 E hE')).symm
  right_inv g := by
    classical ext ⟨c, hc⟩; obtain ⟨F, rfl⟩ := Quot.exists_rep c; exact dite_eq_left hc
end LocallyConstantModels

section Cohomology
variable {ι : Type u} [Fintype ι]

/-- The topological pair `(⟨Γ⟩, ⟨Γ'⟩)` induced by a subset inclusion `Γ' ⊆ Γ`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev openSimplexTopPair {Γ' Γ : Set (Finset ι)} (hΓ' : Γ' ⊆ Γ) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of (ι → ℝ)) (openSimplexRealization_mono hΓ')

/-- Explicit definition of `openSimplexTopPair`. -/
lemma openSimplexTopPair_def {Γ' Γ : Set (Finset ι)} (hΓ' : Γ' ⊆ Γ) :
    openSimplexTopPair hΓ' =
      TopPair.ofInclusion (X := TopCat.of (ι → ℝ)) (openSimplexRealization_mono hΓ') := rfl

private lemma exists_joinedIn_barycenterVec_of_mem_subrealization {Γ' Γ : Set (Finset ι)}
    (hΓ' : Γ' ⊆ Γ) {x : ι → ℝ} (hx : x ∈ openSimplexRealization Γ') :
    ∃ F' ∈ Γ', JoinedIn (openSimplexRealization Γ) x (barycenterVec F') := by
  by_cases hempty' : (∅ : Finset ι) ∈ Γ'
  · refine ⟨∅, hempty', ?_⟩
    rw [barycenterVec_empty]
    exact (JoinedIn.of_segment_subset
      ((starConvex_openSimplexRealization (hΓ' hempty')).segment_subset
        (openSimplexRealization_mono hΓ' hx))).symm
  · rw [openSimplexRealization_of_notMem_empty hempty', mem_openSimplexUnion_iff] at hx
    obtain ⟨F', hF', hxF'⟩ := hx
    have hne : F'.Nonempty := openSimplex_nonempty_iff.mp ⟨x, hxF'⟩
    have hsub : openSimplex F' ⊆ openSimplexRealization Γ := fun _ hy ↦
      openSimplexUnion_subset_openSimplexRealization Γ
        (mem_openSimplexUnion_iff.mpr ⟨F', hΓ' hF', hy⟩)
    exact ⟨F', hF', JoinedIn.of_segment_subset (((convex_openSimplex F').segment_subset hxF'
      (barycenterVec_mem_openSimplex hne)).trans hsub)⟩

private def homeomorphZerothHomotopyEquiv {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) : ZerothHomotopy A ≃ ZerothHomotopy B where
  toFun := ZerothHomotopy.lift (fun a ↦ ZerothHomotopy.mk (h a))
    (fun _ _ γ ↦ ZerothHomotopy.sound (γ.map h.continuous))
  invFun := ZerothHomotopy.lift (fun b ↦ ZerothHomotopy.mk (h.symm b))
    (fun _ _ γ ↦ ZerothHomotopy.sound (γ.map h.symm.continuous))
  left_inv z := by induction z; simp
  right_inv z := by induction z; simp

section Field
variable (K : Type u) [Field K]

private def endModuleCatEquiv : (ModuleCat.of K K ⟶ ModuleCat.of K K) ≃ₗ[K] K where
  toFun φ := φ.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun k := ModuleCat.ofHom (LinearMap.lsmul K K k)
  left_inv φ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    simpa [LinearMap.lsmul_apply, mul_comm] using (φ.hom.map_smul x 1).symm)
  right_inv k := by simp

/-- **Degree-zero singular cohomology of `⟨Γ⟩`**: canonically `K`-linearly isomorphic to the space
of functions `f : Γ → K` constant along face inclusions `F₁ ⊆ F₂`. -/
@[nolint defsWithUnderscore]
noncomputable def singularCohomologyZeroOpenSimplexEquiv (Γ : Set (Finset ι)) :
    (TopCat.of ↥(openSimplexRealization Γ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      subsetLocallyConstantSubmodule K Γ := by
  let X : TopCat.{u} := TopCat.of ↥(openSimplexRealization Γ)
  let e₀ : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      (ZerothHomotopy X → K) :=
    (X.singularCohomology₀Equiv (ModuleCat.of K K) K (ModuleCat.of K K)).trans
      (LinearEquiv.piCongrRight fun _ ↦ endModuleCatEquiv K)
  let baryX (F : Γ) : X := ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩
  let Φ : (ZerothHomotopy X → K) →ₗ[K] subsetLocallyConstantSubmodule K Γ :=
    { toFun g := ⟨fun F ↦ g (ZerothHomotopy.mk (baryX F)), fun F₁ F₂ hsub ↦ by
        have hjoin : JoinedIn (openSimplexRealization Γ)
            (barycenterVec F₁.1) (barycenterVec F₂.1) :=
          JoinedIn.of_segment_subset
            (segment_barycenterVec_subset_openSimplexRealization F₁.2 F₂.2 hsub)
        exact congrArg g (ZerothHomotopy.sound hjoin.joined_subtype.somePath)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hΦ : Function.Bijective Φ := by
    by_cases hempty : (∅ : Finset ι) ∈ Γ
    · have : PathConnectedSpace X := pathConnectedSpace_openSimplexRealization hempty
      let F₀ : Γ := ⟨∅, hempty⟩
      refine ⟨fun g₁ g₂ hg ↦ ?_, fun f ↦ ⟨fun _ ↦ f.1 F₀, ?_⟩⟩
      · ext z; induction z with
        | mk x =>
          rw [ZerothHomotopy.sound (PathConnectedSpace.joined x (baryX F₀)).somePath]
          exact congrFun (congrArg Subtype.val hg) F₀
      · ext F; exact f.2 F₀ F (Finset.empty_subset F.1)
    · let U : TopCat.{u} := TopCat.of ↥(openSimplexUnion Γ)
      let hHomeo : X ≃ₜ U := Homeomorph.setCongr (openSimplexRealization_of_notMem_empty hempty)
      let eZ : ZerothHomotopy X ≃ (subsetGraph Γ).ConnectedComponent :=
        (homeomorphZerothHomotopyEquiv hHomeo).trans (zerothHomotopyOpenSimplexUnionEquiv hempty)
      have heZ_bary : ∀ F : Γ, eZ (ZerothHomotopy.mk (baryX F)) =
          (subsetGraph Γ).connectedComponentMk F := fun F ↦ by
        have hFne : F.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ F.2)
        change zerothHomotopyOpenSimplexUnionEquiv hempty
          (ZerothHomotopy.mk (hHomeo (baryX F))) = _
        exact zerothHomotopyOpenSimplexUnionEquiv_mk_of_mem hempty
          (barycenterVec_mem_openSimplex hFne)
      let Ψ : (ZerothHomotopy X → K) ≃ₗ[K] subsetLocallyConstantSubmodule K Γ :=
        (LinearEquiv.funCongrLeft K K eZ.symm).trans
          (subsetLocallyConstantEquivConnectedComponent K Γ).symm
      have hΨ : Φ = Ψ.toLinearMap := by
        ext g F
        change g (ZerothHomotopy.mk (baryX F)) =
          g (eZ.symm ((subsetGraph Γ).connectedComponentMk F))
        rw [← heZ_bary F, Equiv.symm_apply_apply]
      rw [hΨ]; exact Ψ.bijective
  exact e₀.trans (LinearEquiv.ofBijective Φ hΦ)

@[simp, grind =] lemma singularCohomologyZeroOpenSimplexEquiv_apply (Γ : Set (Finset ι))
    (α : (TopCat.of ↥(openSimplexRealization Γ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0) (F : Γ) :
    (singularCohomologyZeroOpenSimplexEquiv K Γ α).1 F =
      ((TopCat.of ↥(openSimplexRealization Γ)).singularCohomology₀Eval
        (ModuleCat.of K K) K (ModuleCat.of K K)
        ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩ α).hom 1 := by
  let X : TopCat.{u} := TopCat.of ↥(openSimplexRealization Γ)
  let R := ModuleCat.of K K
  let xF : X := ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩
  change (X.singularCohomology₀Equiv R K R α (ZerothHomotopy.mk xF)).hom 1 =
    (X.singularCohomology₀Eval R K R xF α).hom 1
  rw [TopCat.singularCohomology₀Equiv_apply_mk, TopCat.singularCohomology₀Eval_apply]

/-- **Degree-zero relative singular cohomology of `(⟨Γ⟩, ⟨Γ'⟩)`**: canonically `K`-linearly
isomorphic to the space of functions `f : Γ → K` constant along face inclusions `F₁ ⊆ F₂` and
vanishing on `Γ'`. -/
@[nolint defsWithUnderscore]
noncomputable def singularCohomologyZeroOpenSimplexPairEquiv {Γ' Γ : Set (Finset ι)}
    (hΓ' : Γ' ⊆ Γ) :
    (openSimplexTopPair hΓ').singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      relativeSubsetLocallyConstantSubmodule K Γ Γ' := by
  let P := openSimplexTopPair hΓ'
  let R := ModuleCat.of K K
  let π := P.singularCohomologyπ R K R 0
  let eX : P.fst.singularCohomology R K R 0 ≃ₗ[K] subsetLocallyConstantSubmodule K Γ :=
    singularCohomologyZeroOpenSimplexEquiv K Γ
  have heX_apply : ∀ (α : P.fst.singularCohomology R K R 0) (F : Γ),
      (eX α).1 F = (P.fst.singularCohomology₀Eval R K R
        ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩ α).hom 1 :=
    singularCohomologyZeroOpenSimplexEquiv_apply K Γ
  have hπ_inj : Function.Injective π := (ModuleCat.mono_iff_injective π).mp inferInstance
  have hexact := (ShortComplex.moduleCat_exact_iff _).mp
    (P.singularCohomology_exact_space R K R 0)
  have hker : ∀ α : P.fst.singularCohomology R K R 0,
      TopCat.singularCohomologyMap P.map 0 α = 0 ↔
        ∀ F : Γ, F.1 ∈ Γ' → (eX α).1 F = 0 := fun α ↦ by
    let eS := P.snd.singularCohomology₀Equiv R K R
    refine ⟨fun h0 F hF' ↦ ?_, fun hvan ↦ ?_⟩
    · rw [heX_apply]
      let x' : P.snd := ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization hF'⟩
      have heval : P.snd.singularCohomology₀Eval R K R x'
          (TopCat.singularCohomologyMap P.map 0 α) =
          P.fst.singularCohomology₀Eval R K R (P.map x') α :=
        ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp_singularCohomology₀Eval
          (R := R) (k := K) (M := R) P.map x') α
      have hmapx : P.map x' =
          ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩ := rfl
      rw [← hmapx, ← heval, h0, map_zero]; rfl
    · apply eS.injective; rw [map_zero]
      refine funext fun z' ↦ ?_
      induction z' with
      | mk y' =>
        rw [Pi.zero_apply, TopCat.singularCohomology₀Equiv_singularCohomologyMap,
          ZerothHomotopy.lift_mk]
        obtain ⟨F', hF', hjoin⟩ :=
          exists_joinedIn_barycenterVec_of_mem_subrealization hΓ' y'.2
        let FΓ : Γ := ⟨F', hΓ' hF'⟩
        let xF : P.fst := ⟨barycenterVec FΓ.1, barycenterVec_mem_openSimplexRealization FΓ.2⟩
        have hpath : ZerothHomotopy.mk (P.map y') = ZerothHomotopy.mk xF :=
          ZerothHomotopy.sound hjoin.joined_subtype.somePath
        rw [hpath, TopCat.singularCohomology₀Equiv_apply_mk,
          ← TopCat.singularCohomology₀Eval_apply]
        apply (endModuleCatEquiv K).injective; rw [map_zero]
        exact (heX_apply α FΓ).symm.trans (hvan FΓ hF')
  let toRel : P.singularCohomology R K R 0 →ₗ[K]
      relativeSubsetLocallyConstantSubmodule K Γ Γ' :=
    { toFun β := ⟨(eX (π β)).1, (eX (π β)).2,
        (hker (π β)).mp (ConcreteCategory.congr_hom
          (P.singularCohomologyπ_comp_singularCohomologyMap R K R 0) β)⟩
      map_add' β₁ β₂ := Subtype.ext (by
        change (eX (π (β₁ + β₂))).1 = (eX (π β₁)).1 + (eX (π β₂)).1; rw [map_add, map_add]; rfl)
      map_smul' c β := Subtype.ext (by
        change (eX (π (c • β))).1 = c • (eX (π β)).1; rw [map_smul, map_smul]; rfl) }
  refine LinearEquiv.ofBijective toRel ⟨fun β₁ β₂ h ↦ ?_, fun f ↦ ?_⟩
  · have hval : (eX (π β₁)).1 = (eX (π β₂)).1 :=
      congrArg (fun x : relativeSubsetLocallyConstantSubmodule K Γ Γ' ↦ x.1) h
    exact hπ_inj (eX.injective (Subtype.ext hval))
  · let α : P.fst.singularCohomology R K R 0 := eX.symm ⟨f.1, f.2.1⟩
    have hα_eq : eX α = ⟨f.1, f.2.1⟩ := eX.apply_symm_apply _
    have hα_ker : TopCat.singularCohomologyMap P.map 0 α = 0 :=
      (hker α).mpr fun F hF' ↦ by rw [hα_eq]; exact f.2.2 F hF'
    obtain ⟨β, hβ⟩ := hexact α hα_ker
    refine ⟨β, Subtype.ext ?_⟩
    change (eX (π β)).1 = f.1; rw [hβ, hα_eq]

@[simp, grind =] lemma singularCohomologyZeroOpenSimplexPairEquiv_apply {Γ' Γ : Set (Finset ι)}
    (hΓ' : Γ' ⊆ Γ)
    (β : (openSimplexTopPair hΓ').singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0) (F : Γ) :
    (singularCohomologyZeroOpenSimplexPairEquiv K hΓ' β).1 F =
      ((TopCat.of ↥(openSimplexRealization Γ)).singularCohomology₀Eval
        (ModuleCat.of K K) K (ModuleCat.of K K)
        ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩
        ((openSimplexTopPair hΓ').singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) 0 β)).hom 1 :=
  singularCohomologyZeroOpenSimplexEquiv_apply K Γ _ F

/-- **Degree-zero reduced singular cohomology of `⟨Γ⟩`**: canonically `K`-linearly isomorphic to
the quotient of `subsetLocallyConstantSubmodule K Γ` by the subspace of constant functions. -/
@[nolint defsWithUnderscore]
noncomputable def reducedSingularCohomologyZeroOpenSimplexEquiv (Γ : Set (Finset ι)) :
    TopCat.reducedSingularCohomology (TopCat.of ↥(openSimplexRealization Γ))
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      (subsetLocallyConstantSubmodule K Γ ⧸
        LinearMap.range (subsetLocallyConstantConstMap K Γ)) := by
  let X : TopCat.{u} := TopCat.of ↥(openSimplexRealization Γ)
  let R := ModuleCat.of K K
  let eX := singularCohomologyZeroOpenSimplexEquiv K Γ
  let W := LinearMap.range (subsetLocallyConstantConstMap K Γ)
  let q := W.mkQ.comp eX.toLinearMap
  have hη : X.singularCohomology₀η R K R ≫ ModuleCat.ofHom q = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    change W.mkQ (eX (X.singularCohomology₀η R K R φ)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨φ.hom 1, Subtype.ext (funext fun F ↦ ?_)⟩
    rw [subsetLocallyConstantConstMap_apply_coe, singularCohomologyZeroOpenSimplexEquiv_apply]
    have h := ConcreteCategory.congr_hom
      (X.singularCohomology₀η_comp_singularCohomology₀Eval R K R
        ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩) φ
    exact congrArg (fun ψ : R ⟶ R ↦ ψ.hom 1) h.symm
  let descMor : X.reducedSingularCohomology R K R 0 ⟶
      ModuleCat.of K (subsetLocallyConstantSubmodule K Γ ⧸ W) :=
    cokernel.desc (X.singularCohomology₀η R K R) (ModuleCat.ofHom q) hη
  refine LinearEquiv.ofBijective descMor.hom ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨α₁, rfl⟩ := (ModuleCat.epi_iff_surjective
      (X.reducedSingularCohomologyπ R K R 0)).mp inferInstance x₁
    obtain ⟨α₂, rfl⟩ := (ModuleCat.epi_iff_surjective
      (X.reducedSingularCohomologyπ R K R 0)).mp inferInstance x₂
    have hq_eq : q (α₁ - α₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      have hπdesc := cokernel.π_desc (X.singularCohomology₀η R K R) (ModuleCat.ofHom q) hη
      exact (ConcreteCategory.congr_hom hπdesc α₁).symm.trans
        (hx.trans (ConcreteCategory.congr_hom hπdesc α₂))
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq_eq
    obtain ⟨c, hc⟩ := hq_eq
    let φ : R ⟶ R := (endModuleCatEquiv K).symm c
    have hηφ : eX (X.singularCohomology₀η R K R φ) = subsetLocallyConstantConstMap K Γ c := by
      ext F
      rw [subsetLocallyConstantConstMap_apply_coe, singularCohomologyZeroOpenSimplexEquiv_apply]
      have h : X.singularCohomology₀Eval R K R
          ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩
          (X.singularCohomology₀η R K R φ) = φ :=
        ConcreteCategory.congr_hom (X.singularCohomology₀η_comp_singularCohomology₀Eval R K R
          ⟨barycenterVec F.1, barycenterVec_mem_openSimplexRealization F.2⟩) φ
      rw [h]; simp [φ, endModuleCatEquiv]
    have hα_sub : α₁ - α₂ = X.singularCohomology₀η R K R φ :=
      eX.injective (hc.symm.trans hηφ.symm)
    have hkill : X.reducedSingularCohomologyπ R K R 0 (α₁ - α₂) = 0 := by
      rw [hα_sub]
      exact ConcreteCategory.congr_hom
        (X.singularCohomology₀η_comp_reducedSingularCohomologyπ R K R) φ
    exact sub_eq_zero.mp (by rwa [map_sub] at hkill)
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective W y
    refine ⟨X.reducedSingularCohomologyπ R K R 0 (eX.symm f), ?_⟩
    have hπdesc := cokernel.π_desc (X.singularCohomology₀η R K R) (ModuleCat.ofHom q) hη
    refine (ConcreteCategory.congr_hom hπdesc (eX.symm f)).trans ?_
    change W.mkQ (eX (eX.symm f)) = Submodule.Quotient.mk f
    rw [eX.apply_symm_apply, Submodule.mkQ_apply]

@[simp, grind =] lemma reducedSingularCohomologyZeroOpenSimplexEquiv_π_apply (Γ : Set (Finset ι))
    (α : (TopCat.of ↥(openSimplexRealization Γ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0) :
    reducedSingularCohomologyZeroOpenSimplexEquiv K Γ
      ((TopCat.of ↥(openSimplexRealization Γ)).reducedSingularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) 0 α) =
      Submodule.Quotient.mk (singularCohomologyZeroOpenSimplexEquiv K Γ α) := by
  let X : TopCat.{u} := TopCat.of ↥(openSimplexRealization Γ)
  let R := ModuleCat.of K K
  change (cokernel.desc (X.singularCohomology₀η R K R) _ _)
    (cokernel.π (X.singularCohomology₀η R K R) α) = _
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) α

/-- Finite-dimensionality of `H⁰(⟨Γ⟩, ⟨Γ'⟩; K)` over `K`. -/
scoped instance moduleFinite_singularCohomology_zero_openSimplexPair {Γ' Γ : Set (Finset ι)}
    (hΓ' : Γ' ⊆ Γ) :
    Module.Finite K
      ((openSimplexTopPair hΓ').singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) := by
  classical
  exact Module.Finite.equiv ((singularCohomologyZeroOpenSimplexPairEquiv K hΓ').trans
    (relativeSubsetLocallyConstantEquivConnectedComponent K Γ Γ')).symm

/-- Finite-dimensionality of `H̃⁰(⟨Γ⟩; K)` over `K`. -/
scoped instance moduleFinite_reducedSingularCohomology_zero_openSimplex (Γ : Set (Finset ι)) :
    Module.Finite K
      (TopCat.reducedSingularCohomology (TopCat.of ↥(openSimplexRealization Γ))
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) := by
  classical
  have : Module.Finite K (subsetLocallyConstantSubmodule K Γ) :=
    Module.Finite.equiv (subsetLocallyConstantEquivConnectedComponent K Γ).symm
  exact Module.Finite.equiv (reducedSingularCohomologyZeroOpenSimplexEquiv K Γ).symm

/-- **Dimension formula for degree-zero relative cohomology `H⁰(⟨Γ⟩, ⟨Γ'⟩; K)`**: equals the
number of connected components of `subsetGraph Γ` disjoint from `Γ'`. -/
theorem finrank_singularCohomology_zero_openSimplexPair {Γ' Γ : Set (Finset ι)}
    (hΓ' : Γ' ⊆ Γ) :
    Module.finrank K
      ((openSimplexTopPair hΓ').singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) =
      Nat.card {c : (subsetGraph Γ).ConnectedComponent //
        ∀ F ∈ c.supp, F.1 ∉ Γ'} := by
  classical
  let Comp := {c : (subsetGraph Γ).ConnectedComponent // ∀ F ∈ c.supp, F.1 ∉ Γ'}
  have : Fintype Comp := Fintype.ofFinite Comp
  let e := (singularCohomologyZeroOpenSimplexPairEquiv K hΓ').trans
    (relativeSubsetLocallyConstantEquivConnectedComponent K Γ Γ')
  rw [e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Subtraction-free dimension identity for `H̃⁰(⟨Γ⟩; K)` when `Γ` is nonempty:
`finrank K H̃⁰(⟨Γ⟩; K) + 1 = Nat.card (subsetGraph Γ).ConnectedComponent`. -/
theorem finrank_reducedSingularCohomology_zero_openSimplex_add_one {Γ : Set (Finset ι)}
    (hΓ : Γ.Nonempty) :
    Module.finrank K
      (TopCat.reducedSingularCohomology (TopCat.of ↥(openSimplexRealization Γ))
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) + 1 =
      Nat.card (subsetGraph Γ).ConnectedComponent := by
  classical
  obtain ⟨F₀, hF₀⟩ := hΓ
  let Comp := (subsetGraph Γ).ConnectedComponent
  have : Fintype Comp := Fintype.ofFinite Comp
  have : Module.Finite K (subsetLocallyConstantSubmodule K Γ) :=
    Module.Finite.equiv (subsetLocallyConstantEquivConnectedComponent K Γ).symm
  have hinj : Function.Injective (subsetLocallyConstantConstMap K Γ) := fun _ _ h ↦
    congrFun (congrArg Subtype.val h) ⟨F₀, hF₀⟩
  have hrange : Module.finrank K (LinearMap.range (subsetLocallyConstantConstMap K Γ)) = 1 := by
    rw [← (LinearEquiv.ofInjective (subsetLocallyConstantConstMap K Γ) hinj).finrank_eq]
    exact Module.finrank_self K
  rw [(reducedSingularCohomologyZeroOpenSimplexEquiv K Γ).finrank_eq, ← hrange,
    Submodule.finrank_quotient_add_finrank,
    (subsetLocallyConstantEquivConnectedComponent K Γ).finrank_eq,
    Module.finrank_pi, Nat.card_eq_fintype_card]

/-- **Dimension formula for degree-zero reduced cohomology `H̃⁰(⟨Γ⟩; K)`**: equals
`Nat.card (subsetGraph Γ).ConnectedComponent - 1`. -/
theorem finrank_reducedSingularCohomology_zero_openSimplex (Γ : Set (Finset ι)) :
    Module.finrank K
      (TopCat.reducedSingularCohomology (TopCat.of ↥(openSimplexRealization Γ))
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) =
      Nat.card (subsetGraph Γ).ConnectedComponent - 1 := by
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · have : IsEmpty (TopCat.of ↥(openSimplexRealization (∅ : Set (Finset ι)))) := by
      rw [openSimplexRealization_empty]; exact Subtype.isEmpty_false
    have hZ := TauCeti.isZero_reducedSingularCohomology_of_isEmpty
      (ModuleCat.of K K) K (ModuleCat.of K K)
      (TopCat.of ↥(openSimplexRealization (∅ : Set (Finset ι)))) 0
    have : Subsingleton (TopCat.reducedSingularCohomology
        (TopCat.of ↥(openSimplexRealization (∅ : Set (Finset ι))))
        (ModuleCat.of K K) K (ModuleCat.of K K) 0) :=
      ModuleCat.subsingleton_of_isZero hZ
    have : IsEmpty (subsetGraph (∅ : Set (Finset ι))).ConnectedComponent :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr inferInstance
    rw [Module.finrank_zero_of_subsingleton, Nat.card_of_isEmpty]
  · rw [← finrank_reducedSingularCohomology_zero_openSimplex_add_one K hΓ, Nat.add_sub_cancel]
end Field
end Cohomology


end Papers.arxiv_2204_05777

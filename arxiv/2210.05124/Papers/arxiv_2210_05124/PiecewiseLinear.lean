module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.SimplexPairing
public import Papers.arxiv_2210_05124.VineyardUpdates

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic

/-!
# Piecewise-Linear Fibered Filtrations and Polyhedral Stratifications

Formalization of Sections 3.1
and 4.1 of Hickok (`arXiv:2210.05124v2`), proved under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.IsOpenAffineHalfSpace`,
  `Papers.arxiv_2210_05124.isOpenAffineHalfSpace_iff`,
  `Papers.arxiv_2210_05124.IsOpenPolyhedron`,
  `Papers.arxiv_2210_05124.IsOpenPolyhedron.convex`,
  `Papers.arxiv_2210_05124.IsOpenPolyhedron.isPathConnected`.
- `Papers.arxiv_2210_05124.openFace`,
  `Papers.arxiv_2210_05124.disjoint_openFace`,
  `Papers.arxiv_2210_05124.existsUnique_face_mem_openFace`,
  `Papers.arxiv_2210_05124.isOpenPolyhedron_openFace`.
- `Papers.arxiv_2210_05124.polyhedralStrata`,
  `Papers.arxiv_2210_05124.prop_polyhedrons_constant`.
- `Papers.arxiv_2210_05124.rgbImageFiltration`,
  `Papers.arxiv_2210_05124.isPiecewiseLinearFiltration_rgbImage_of_const`,
  `Papers.arxiv_2210_05124.isPiecewiseLinearFiltration_rgbImage_of_subdivision`,
  `Papers.arxiv_2210_05124.orbitPointCloud`,
  `Papers.arxiv_2210_05124.orbitVietorisRipsFiltration`,
  `Papers.arxiv_2210_05124.kdeWeight`,
  `Papers.arxiv_2210_05124.kdeLowerStarFiltration`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- `\label{ex:image}`: `incidentTriangles`, `rgbImageFiltration`, `rgbImageFiberedFiltration`,
  `rgbImageFiltration_red`, `rgbImageFiltration_green`, `rgbImageFiltration_blue`,
  `isPiecewiseLinearFiltration_rgbImage_of_const`,
  `isPiecewiseLinearFiltration_rgbImage_of_subdivision`. Note: `theory.tex:304` prints `(1, 1)`
  for the blue vertex, whereas `(0, 0) ∈ rgbWeightComplex.space` yields the blue channel and
  `(1, 1) ∉ rgbWeightComplex.space`. Moreover, when distinct pixels have crossing RGB affine
  maps, piecewise linearity holds on a subdivision of `rgbWeightComplex`.
- `\label{ex:orbits}`: `orbitIterate`, `orbitPointCloud`, `orbitVietorisRipsFiltration`,
  `isContinuous_orbitVietorisRipsFiltration`.
- `\label{ex:sublevel}`: `kdeWeight`, `kdeLowerStarFiltration`, `continuous_kdeWeight`,
  `isContinuous_kdeLowerStarFiltration`, `weightSublevel_kdeLowerStarFiltration_iff`.
- `\label{sec:partition}` (Section 4.1):
  `IsOpenAffineHalfSpace`, `isOpenAffineHalfSpace_iff`, `IsOpenPolyhedron`, `openFace`,
  `disjoint_openFace`, `existsUnique_face_mem_openFace`, `isOpenPolyhedron_openFace`,
  `polyhedralStrata`, `prop_polyhedrons_constant`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open Set
universe u v

/-! ### 1. Open Affine Half-Spaces and Open Polyhedra -/

section OpenPolyhedra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine zero-locus subspace `{x : E | ℓ x = 0}` of a continuous affine functional `ℓ`. -/
def affineZeroSubspace (ℓ : E →ᴬ[ℝ] ℝ) : AffineSubspace ℝ E :=
  ((0 : Submodule ℝ ℝ).toAffineSubspace).comap ℓ.toAffineMap

lemma affineZeroSubspace_def (ℓ : E →ᴬ[ℝ] ℝ) :
    affineZeroSubspace ℓ = ((0 : Submodule ℝ ℝ).toAffineSubspace).comap ℓ.toAffineMap := by
  rw [affineZeroSubspace]

@[simp, grind =] lemma mem_affineZeroSubspace_iff {ℓ : E →ᴬ[ℝ] ℝ} {x : E} :
    x ∈ affineZeroSubspace ℓ ↔ ℓ x = 0 := by
  simp [affineZeroSubspace]

lemma coe_affineZeroSubspace (ℓ : E →ᴬ[ℝ] ℝ) :
    (affineZeroSubspace ℓ : Set E) = {x : E | ℓ x = 0} := by
  ext x; simp

/-- Open affine half-space of `A`: one of the two connected components of `(A : Set E) \ H`
for an affine hyperplane `H = {x ∈ (A : Set E) | ℓ x = 0}` with nonconstant `ℓ` on `A`. -/
def IsOpenAffineHalfSpace (A : AffineSubspace ℝ E) (S : Set E) : Prop :=
  ∃ ℓ : E →ᴬ[ℝ] ℝ, ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0 ∧
    S ∈ connectedComponentsOf ((A : Set E) \ {x ∈ (A : Set E) | ℓ x = 0})

lemma isOpenAffineHalfSpace_def (A : AffineSubspace ℝ E) (S : Set E) :
    IsOpenAffineHalfSpace A S =
      (∃ ℓ : E →ᴬ[ℝ] ℝ, ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0 ∧
        S ∈ connectedComponentsOf ((A : Set E) \ {x ∈ (A : Set E) | ℓ x = 0})) := by
  rw [IsOpenAffineHalfSpace]

private lemma continuousAffineMap_vadd_apply (ℓ : E →ᴬ[ℝ] ℝ) (v a : E) :
    ℓ (v +ᵥ a) = ℓ.contLinear v + ℓ a := by
  simpa [vadd_eq_add] using ℓ.map_vadd a v

private lemma continuousAffineMap_smul_add_smul {ℓ : E →ᴬ[ℝ] ℝ} {x y : E} {a b : ℝ}
    (hab : a + b = 1) : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
  have hlin : ∀ z : E, ℓ z = ℓ.contLinear z + ℓ 0 := fun z ↦ by
    simpa [vadd_eq_add] using ℓ.map_vadd (0 : E) z
  rw [hlin (a • x + b • y), hlin x, hlin y, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  calc a * ℓ.contLinear x + b * ℓ.contLinear y + ℓ 0
      = a * ℓ.contLinear x + b * ℓ.contLinear y + (a + b) * ℓ 0 := by rw [hab, one_mul]
    _ = a * (ℓ.contLinear x + ℓ 0) + b * (ℓ.contLinear y + ℓ 0) := by ring

private lemma convex_inter_pos (A : AffineSubspace ℝ E) (ℓ : E →ᴬ[ℝ] ℝ) :
    Convex ℝ {x ∈ (A : Set E) | 0 < ℓ x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨A.convex hx.1 hy.1 ha hb hab, ?_⟩
  rw [continuousAffineMap_smul_add_smul hab]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    rw [zero_mul, zero_add, hb1, one_mul]
    exact hy.2
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * ℓ x := mul_pos ha_pos hx.2
    have h2 : 0 ≤ b * ℓ y := mul_nonneg hb hy.2.le
    linarith

private lemma nonempty_of_contLinear_comp_ne_zero {A : AffineSubspace ℝ E} {ℓ : E →ᴬ[ℝ] ℝ}
    (hℓ : ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0) :
    ∃ x ∈ (A : Set E), 0 < ℓ x := by
  have hne_bot : A ≠ ⊥ := by
    intro hbot; subst hbot; apply hℓ; ext v
    have hv : v.1 ∈ (⊥ : Submodule ℝ E) := by
      rw [← AffineSubspace.direction_bot ℝ E E]; exact v.2
    change ℓ.contLinear v.1 = 0
    rw [(Submodule.mem_bot ℝ).mp hv, map_zero]
  have hneA : (A : Set E).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; exact mt (AffineSubspace.coe_eq_bot_iff A).mp hne_bot
  obtain ⟨a, ha⟩ := hneA
  have hv_ex : ∃ v : A.direction, ℓ.contLinear v.1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hℓ; ext v; exact h0 v
  obtain ⟨v, hv⟩ := hv_ex
  let t : ℝ := (1 - ℓ a) / ℓ.contLinear v.1
  refine ⟨t • v.1 +ᵥ a, A.vadd_mem_of_mem_direction (A.direction.smul_mem t v.2) ha, ?_⟩
  rw [continuousAffineMap_vadd_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  linarith

private lemma connectedComponentIn_eq_pos {A : AffineSubspace ℝ E} {ℓ : E →ᴬ[ℝ] ℝ}
    {x : E} (hxA : x ∈ (A : Set E)) (hxpos : 0 < ℓ x) :
    connectedComponentIn ((A : Set E) \ {y ∈ (A : Set E) | ℓ y = 0}) x =
      {y ∈ (A : Set E) | 0 < ℓ y} := by
  let H := {y ∈ (A : Set E) | ℓ y = 0}
  let T := (A : Set E) \ H
  let P := {y ∈ (A : Set E) | 0 < ℓ y}
  have hxT : x ∈ T := ⟨hxA, fun hxH ↦ hxpos.ne' hxH.2⟩
  refine Subset.antisymm ?_ ?_
  · have hC_pre : IsPreconnected (connectedComponentIn T x) := isPreconnected_connectedComponentIn
    have hU : IsOpen {y : E | 0 < ℓ y} := isOpen_lt continuous_const ℓ.continuous
    have hV : IsOpen {y : E | ℓ y < 0} := isOpen_lt ℓ.continuous continuous_const
    have hUV : Disjoint {y : E | 0 < ℓ y} {y : E | ℓ y < 0} :=
      Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2
    have hsub_union : connectedComponentIn T x ⊆ {y : E | 0 < ℓ y} ∪ {y : E | ℓ y < 0} := by
      intro y hy
      have hyT : y ∈ T := connectedComponentIn_subset T x hy
      have hne0 : ℓ y ≠ 0 := fun hy0 ↦ hyT.2 ⟨hyT.1, hy0⟩
      exact (lt_or_gt_of_ne hne0).symm
    have hxC : x ∈ connectedComponentIn T x := mem_connectedComponentIn hxT
    have hsubU : connectedComponentIn T x ⊆ {y : E | 0 < ℓ y} :=
      hC_pre.subset_left_of_subset_union hU hV hUV hsub_union ⟨x, hxC, hxpos⟩
    intro y hy
    exact ⟨(connectedComponentIn_subset T x hy).1, hsubU hy⟩
  · have hP_pc : IsPreconnected P :=
      ((convex_inter_pos A ℓ).isPathConnected ⟨x, hxA, hxpos⟩).isConnected.isPreconnected
    have hPT : P ⊆ T := fun y ⟨hyA, hypos⟩ ↦ ⟨hyA, fun hyH ↦ hypos.ne' hyH.2⟩
    exact hP_pc.subset_connectedComponentIn ⟨hxA, hxpos⟩ hPT

/-- Explicit strict-inequality characterization of `IsOpenAffineHalfSpace`. -/
theorem isOpenAffineHalfSpace_iff {A : AffineSubspace ℝ E} {S : Set E} :
    IsOpenAffineHalfSpace A S ↔
      ∃ ℓ : E →ᴬ[ℝ] ℝ, ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0 ∧
        S = {x ∈ (A : Set E) | 0 < ℓ x} := by
  rw [isOpenAffineHalfSpace_def]
  constructor
  · rintro ⟨ℓ, hℓ, hS⟩
    rw [mem_connectedComponentsOf_iff] at hS
    rcases hS with ⟨x, hx, rfl⟩
    have hxA : x ∈ (A : Set E) := hx.1
    have hne : ℓ x ≠ 0 := fun h0 ↦ hx.2 ⟨hxA, h0⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-ℓ, ?_, ?_⟩
      · intro h0; apply hℓ; ext v
        have hv := LinearMap.congr_fun h0 v
        simpa using hv
      · have hzero : {y ∈ (A : Set E) | (-ℓ) y = 0} = {y ∈ (A : Set E) | ℓ y = 0} := by
          ext y; simp
        rw [← hzero]
        exact connectedComponentIn_eq_pos hxA (neg_pos.mpr hlt)
    · exact ⟨ℓ, hℓ, connectedComponentIn_eq_pos hxA hgt⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    obtain ⟨x, hxA, hxpos⟩ := nonempty_of_contLinear_comp_ne_zero hℓ
    refine ⟨ℓ, hℓ, ?_⟩
    rw [mem_connectedComponentsOf_iff]
    exact ⟨x, ⟨hxA, fun hx0 ↦ hxpos.ne' hx0.2⟩, connectedComponentIn_eq_pos hxA hxpos⟩

/-- Every functional `ℓ` nonconstant on `A` cuts out an open half-space `{x ∈ A | 0 < ℓ x}`. -/
theorem isOpenAffineHalfSpace_of_pos {A : AffineSubspace ℝ E} {ℓ : E →ᴬ[ℝ] ℝ}
    (hℓ : ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0) :
    IsOpenAffineHalfSpace A {x ∈ (A : Set E) | 0 < ℓ x} :=
  isOpenAffineHalfSpace_iff.mpr ⟨ℓ, hℓ, rfl⟩

/-- Every functional `ℓ` nonconstant on `A` cuts out an open half-space `{x ∈ A | ℓ x < 0}`. -/
theorem isOpenAffineHalfSpace_of_neg {A : AffineSubspace ℝ E} {ℓ : E →ᴬ[ℝ] ℝ}
    (hℓ : ℓ.contLinear.toLinearMap.comp A.direction.subtype ≠ 0) :
    IsOpenAffineHalfSpace A {x ∈ (A : Set E) | ℓ x < 0} := by
  refine isOpenAffineHalfSpace_iff.mpr ⟨-ℓ, ?_, ?_⟩
  · intro h0; apply hℓ; ext v
    have hv := LinearMap.congr_fun h0 v
    simpa using hv
  · ext x; simp

/-- Every open affine half-space of `A` is a subset of `(A : Set E)`. -/
theorem IsOpenAffineHalfSpace.subset {A : AffineSubspace ℝ E} {S : Set E}
    (hS : IsOpenAffineHalfSpace A S) : S ⊆ (A : Set E) := by
  obtain ⟨_, _, rfl⟩ := isOpenAffineHalfSpace_iff.mp hS
  exact fun _ hx ↦ hx.1

/-- Every open affine half-space is nonempty. -/
theorem IsOpenAffineHalfSpace.nonempty {A : AffineSubspace ℝ E} {S : Set E}
    (hS : IsOpenAffineHalfSpace A S) : S.Nonempty := by
  obtain ⟨_, hℓ, rfl⟩ := isOpenAffineHalfSpace_iff.mp hS
  obtain ⟨x, hxA, hxpos⟩ := nonempty_of_contLinear_comp_ne_zero hℓ
  exact ⟨x, hxA, hxpos⟩

/-- Every open affine half-space is convex. -/
theorem IsOpenAffineHalfSpace.convex {A : AffineSubspace ℝ E} {S : Set E}
    (hS : IsOpenAffineHalfSpace A S) : Convex ℝ S := by
  obtain ⟨ℓ, _, rfl⟩ := isOpenAffineHalfSpace_iff.mp hS
  exact convex_inter_pos A ℓ

/-- Every open affine half-space is path-connected. -/
theorem IsOpenAffineHalfSpace.isPathConnected {A : AffineSubspace ℝ E} {S : Set E}
    (hS : IsOpenAffineHalfSpace A S) : IsPathConnected S :=
  hS.convex.isPathConnected hS.nonempty

/-- An open polyhedron in an affine space `A`: a finite intersection of open affine half-spaces
of `A`, intersected with `(A : Set E)` (so the empty intersection is `(A : Set E)`). -/
def IsOpenPolyhedron (A : AffineSubspace ℝ E) (P : Set E) : Prop :=
  ∃ ℱ : Set (Set E), ℱ.Finite ∧ (∀ S ∈ ℱ, IsOpenAffineHalfSpace A S) ∧
    P = (A : Set E) ∩ ⋂₀ ℱ

lemma isOpenPolyhedron_def (A : AffineSubspace ℝ E) (P : Set E) :
    IsOpenPolyhedron A P =
      (∃ ℱ : Set (Set E), ℱ.Finite ∧ (∀ S ∈ ℱ, IsOpenAffineHalfSpace A S) ∧
        P = (A : Set E) ∩ ⋂₀ ℱ) := by
  rw [IsOpenPolyhedron]

/-- The full affine space `(A : Set E)` is an open polyhedron in `A`. -/
theorem isOpenPolyhedron_self (A : AffineSubspace ℝ E) : IsOpenPolyhedron A (A : Set E) := by
  rw [isOpenPolyhedron_def]
  exact ⟨∅, Set.finite_empty, fun _ h ↦ False.elim h, by simp⟩

/-- Every open affine half-space of `A` is an open polyhedron in `A`. -/
theorem IsOpenAffineHalfSpace.isOpenPolyhedron {A : AffineSubspace ℝ E} {S : Set E}
    (hS : IsOpenAffineHalfSpace A S) : IsOpenPolyhedron A S := by
  rw [isOpenPolyhedron_def]
  exact ⟨{S}, Set.finite_singleton S, fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hS, by
    simpa using (Set.inter_eq_right.mpr hS.subset).symm⟩

/-- Every open polyhedron in `A` is a subset of `(A : Set E)`. -/
theorem IsOpenPolyhedron.subset {A : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) : P ⊆ (A : Set E) := by
  rw [isOpenPolyhedron_def] at hP
  rcases hP with ⟨_, _, _, rfl⟩
  exact Set.inter_subset_left

/-- Binary intersection of open polyhedra in `A` is an open polyhedron in `A`. -/
theorem IsOpenPolyhedron.inter {A : AffineSubspace ℝ E} {P₁ P₂ : Set E}
    (h₁ : IsOpenPolyhedron A P₁) (h₂ : IsOpenPolyhedron A P₂) :
    IsOpenPolyhedron A (P₁ ∩ P₂) := by
  rw [isOpenPolyhedron_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨ℱ₁, hfin₁, hh₁, rfl⟩
  rcases h₂ with ⟨ℱ₂, hfin₂, hh₂, rfl⟩
  refine ⟨ℱ₁ ∪ ℱ₂, hfin₁.union hfin₂, fun S hS ↦ hS.elim (hh₁ S) (hh₂ S), ?_⟩
  rw [Set.sInter_union]; ext x; simp only [Set.mem_inter_iff]; tauto

/-- Every open polyhedron is convex. -/
theorem IsOpenPolyhedron.convex {A : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) : Convex ℝ P := by
  rw [isOpenPolyhedron_def] at hP
  rcases hP with ⟨ℱ, _, hℱ, rfl⟩
  exact A.convex.inter (convex_sInter fun S hS ↦ (hℱ S hS).convex)

/-- Every nonempty open polyhedron is path-connected. -/
theorem IsOpenPolyhedron.isPathConnected {A : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) (hne : P.Nonempty) : IsPathConnected P :=
  hP.convex.isPathConnected hne

/-- Every open polyhedron is preconnected. -/
theorem IsOpenPolyhedron.isPreconnected {A : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) : IsPreconnected P := by
  by_cases hne : P.Nonempty
  · exact (hP.isPathConnected hne).isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

/-- Every open polyhedron in `A` is relatively open in `A`. -/
theorem IsOpenPolyhedron.isOpen_preimage_coe {A : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) : IsOpen (((↑) : A → E) ⁻¹' P) := by
  classical
  rw [isOpenPolyhedron_def] at hP
  rcases hP with ⟨ℱ, hfin, hℱ, rfl⟩
  have hpre : ((↑) : A → E) ⁻¹' ((A : Set E) ∩ ⋂₀ ℱ) =
      ⋂ S ∈ hfin.toFinset, ((↑) : A → E) ⁻¹' S := by
    ext x; simp
  rw [hpre]
  refine isOpen_biInter_finset fun S hS ↦ ?_
  obtain ⟨ℓ, _, hSeq⟩ := isOpenAffineHalfSpace_iff.mp (hℱ S (hfin.mem_toFinset.mp hS))
  rw [hSeq]
  have heq : ((↑) : A → E) ⁻¹' {x ∈ (A : Set E) | 0 < ℓ x} = {x : A | 0 < ℓ x.1} := by
    ext x; simp
  rw [heq]
  exact isOpen_lt continuous_const (ℓ.continuous.comp continuous_subtype_val)

/-- A nonempty subset of `A` defined by finitely many strict continuous affine inequalities
`0 < ℓ i x` is an open polyhedron in `A`. -/
theorem isOpenPolyhedron_of_finset_pos {A : AffineSubspace ℝ E} {ι : Type*}
    (I : Finset ι) (ℓ : ι → E →ᴬ[ℝ] ℝ)
    (hne : {x ∈ (A : Set E) | ∀ i ∈ I, 0 < ℓ i x}.Nonempty) :
    IsOpenPolyhedron A {x ∈ (A : Set E) | ∀ i ∈ I, 0 < ℓ i x} := by
  classical
  obtain ⟨x₀, hx₀A, hx₀pos⟩ := hne
  let I' := I.filter fun i ↦ (ℓ i).contLinear.toLinearMap.comp A.direction.subtype ≠ 0
  let ℱ : Set (Set E) := (I'.image fun i ↦ {x ∈ (A : Set E) | 0 < ℓ i x} : Finset (Set E))
  rw [isOpenPolyhedron_def]
  refine ⟨ℱ, Finset.finite_toSet _, ?_, ?_⟩
  · intro S hS
    simp only [ℱ, Finset.mem_coe, Finset.mem_image] at hS
    rcases hS with ⟨i, hi, rfl⟩
    exact isOpenAffineHalfSpace_of_pos (Finset.mem_filter.mp hi).2
  · ext x
    simp only [ℱ, Set.mem_inter_iff, Set.mem_sInter, Finset.mem_coe, Finset.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxA, hpos⟩
      refine ⟨hxA, ?_⟩
      rintro S ⟨i, hi, rfl⟩
      exact ⟨hxA, hpos i (Finset.mem_filter.mp hi).1⟩
    · rintro ⟨hxA, hS⟩
      refine ⟨hxA, fun i hi ↦ ?_⟩
      by_cases hi_ne : (ℓ i).contLinear.toLinearMap.comp A.direction.subtype ≠ 0
      · exact (hS _ ⟨i, Finset.mem_filter.mpr ⟨hi, hi_ne⟩, rfl⟩).2
      · push Not at hi_ne
        have hv : x -ᵥ x₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hx₀A
        have hdiff : (ℓ i).contLinear (x -ᵥ x₀) = 0 :=
          LinearMap.congr_fun hi_ne ⟨x -ᵥ x₀, hv⟩
        have hval : ℓ i x = ℓ i x₀ := by
          have h := continuousAffineMap_vadd_apply (ℓ i) (x -ᵥ x₀) x₀
          rw [vsub_vadd, hdiff, zero_add] at h
          exact h
        rw [hval]
        exact hx₀pos i hi

/-- Restricting an open polyhedron in `A` to a sub-affine-space `A' ≤ A` produces an open
polyhedron in `A'` whenever the intersection is nonempty. -/
theorem IsOpenPolyhedron.inter_affineSubspace {A A' : AffineSubspace ℝ E} {P : Set E}
    (hP : IsOpenPolyhedron A P) (hle : A' ≤ A) (hne : (P ∩ (A' : Set E)).Nonempty) :
    IsOpenPolyhedron A' (P ∩ (A' : Set E)) := by
  classical
  rw [isOpenPolyhedron_def] at hP
  rcases hP with ⟨ℱ, hfin, hℱ, rfl⟩
  let ℓ : Set E → E →ᴬ[ℝ] ℝ := fun S ↦
    if hS : S ∈ ℱ then (isOpenAffineHalfSpace_iff.mp (hℱ S hS)).choose else 0
  have hℓ : ∀ S ∈ ℱ, S = {x ∈ (A : Set E) | 0 < ℓ S x} := fun S hS ↦ by
    dsimp [ℓ]; rw [dite_eq_left hS]
    exact (isOpenAffineHalfSpace_iff.mp (hℱ S hS)).choose_spec.2
  have heq : ((A : Set E) ∩ ⋂₀ ℱ) ∩ (A' : Set E) =
      {x ∈ (A' : Set E) | ∀ S ∈ hfin.toFinset, 0 < ℓ S x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨_, hS⟩, hxA'⟩
      refine ⟨hxA', fun S hSF ↦ ?_⟩
      have hxS : x ∈ S := hS S hSF
      rw [hℓ S hSF] at hxS
      exact hxS.2
    · rintro ⟨hxA', hpos⟩
      refine ⟨⟨hle hxA', fun S hSF ↦ ?_⟩, hxA'⟩
      rw [hℓ S hSF]
      exact ⟨hle hxA', hpos S hSF⟩
  rw [heq]
  exact isOpenPolyhedron_of_finset_pos hfin.toFinset ℓ (heq ▸ hne)

end OpenPolyhedra

/-! ### 2. Open Face Partition of Geometric Simplicial Complexes -/

section OpenFacePartition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open face (relative interior of the convex hull) of a simplex `s` in `B`: points of
`convexHull ℝ (s : Set E)` lying in no proper subface `t ⊂ s`. -/
def openFace (_B : Geometry.SimplicialComplex ℝ E) (s : Finset E) : Set E :=
  {x ∈ convexHull ℝ (s : Set E) | ∀ t : Finset E, t ⊂ s → x ∉ convexHull ℝ (t : Set E)}

lemma openFace_def (B : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    openFace B s =
      {x ∈ convexHull ℝ (s : Set E) | ∀ t : Finset E, t ⊂ s → x ∉ convexHull ℝ (t : Set E)} := by
  rw [openFace]

@[simp, grind =] lemma mem_openFace_iff {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    {x : E} :
    x ∈ openFace B s ↔
      x ∈ convexHull ℝ (s : Set E) ∧ ∀ t : Finset E, t ⊂ s → x ∉ convexHull ℝ (t : Set E) := by
  rw [openFace]; rfl

/-- Every `openFace B s` is contained in `convexHull ℝ (s : Set E)`. -/
theorem openFace_subset_convexHull (B : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    openFace B s ⊆ convexHull ℝ (s : Set E) := fun _ hx ↦ (mem_openFace_iff.mp hx).1

/-- Every `openFace B s` of a face `s ∈ B.faces` is contained in `B.space`. -/
theorem openFace_subset_space {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) : openFace B s ⊆ B.space :=
  (openFace_subset_convexHull B s).trans (B.convexHull_subset_space hs)

/-- Open face of a vertex `{v}` is the singleton `{v}`. -/
@[simp] theorem openFace_singleton (B : Geometry.SimplicialComplex ℝ E) (v : E) :
    openFace B {v} = {v} := by
  ext x
  simp only [mem_openFace_iff, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  intro hx t ht
  rw [Finset.ssubset_singleton_iff.mp ht]
  simp

/-- Distinct simplices of `B` have disjoint open faces. -/
theorem disjoint_openFace {B : Geometry.SimplicialComplex ℝ E} {s₁ s₂ : Finset E}
    (hs₁ : s₁ ∈ B.faces) (hs₂ : s₂ ∈ B.faces) (hne : s₁ ≠ s₂) :
    Disjoint (openFace B s₁) (openFace B s₂) := by
  classical
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_openFace_iff] at hx₁ hx₂
  have hinter : x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← B.convexHull_inter_convexHull hs₁ hs₂]
    exact ⟨hx₁.1, hx₂.1⟩
  by_cases h1 : s₁ ∩ s₂ = s₁
  · have hsub12 : s₁ ⊆ s₂ := Finset.inter_eq_left.mp h1
    have hss : s₁ ∩ s₂ ⊂ s₂ := by
      rw [h1]; exact ssubset_iff_subset_ne.mpr ⟨hsub12, hne⟩
    exact hx₂.2 (s₁ ∩ s₂) hss hinter
  · have hss : s₁ ∩ s₂ ⊂ s₁ := ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, h1⟩
    exact hx₁.2 (s₁ ∩ s₂) hss hinter

/-- Every point `x ∈ B.space` lies in `openFace B s` for a unique face `s ∈ B.faces`. -/
theorem existsUnique_face_mem_openFace {B : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ B.space) : ∃! s, s ∈ B.faces ∧ x ∈ openFace B s := by
  classical
  obtain ⟨s₀, hs₀, hxs₀⟩ := B.mem_space_iff.mp hx
  let F : Finset (Finset E) := s₀.powerset.filter fun t ↦ x ∈ convexHull ℝ (t : Set E)
  have hs₀F : s₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self s₀, hxs₀⟩
  obtain ⟨s, hsF, hsmin⟩ := Finset.exists_min_image F Finset.card ⟨s₀, hs₀F⟩
  have hs_sub : s ⊆ s₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hsF).1
  have hxs : x ∈ convexHull ℝ (s : Set E) := (Finset.mem_filter.mp hsF).2
  have hs_ne : s.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hxs
    simp at hxs
  have hsB : s ∈ B.faces := B.down_closed hs₀ hs_sub hs_ne
  have hxopen : x ∈ openFace B s := mem_openFace_iff.mpr ⟨hxs, fun t hts hxt ↦ by
    have htF : t ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.subset.trans hs_sub), hxt⟩
    exact (Nat.not_lt_of_ge (hsmin t htF)) (Finset.card_lt_card hts)⟩
  refine ⟨s, ⟨hsB, hxopen⟩, fun s' ⟨hs'B, hxs'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_openFace hs'B hsB hne) hxs' hxopen

/-- The open faces `{openFace B s | s ∈ B.faces}` cover `B.space`. -/
theorem iUnion_openFace (B : Geometry.SimplicialComplex ℝ E) :
    (⋃ s ∈ B.faces, openFace B s) = B.space := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hxs⟩; exact openFace_subset_space hs hxs
  · intro hx
    obtain ⟨s, ⟨hs, hxs⟩, _⟩ := existsUnique_face_mem_openFace hx
    exact ⟨s, hs, hxs⟩

private lemma exists_continuousAffineMap_eqOn {A : AffineSubspace ℝ E} [Nonempty A]
    [FiniteDimensional ℝ A.direction] (φ : A →ᵃ[ℝ] ℝ) :
    ∃ ℓ : E →ᴬ[ℝ] ℝ, ∀ x : A, ℓ x.1 = φ x := by
  let φL : StrongDual ℝ A.direction :=
    ⟨φ.linear, φ.linear.continuous_of_finiteDimensional⟩
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq A.direction φL
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let ℓ : E →ᴬ[ℝ] ℝ :=
    g.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (φ a₀ - g a₀.1)
  refine ⟨ℓ, fun x ↦ ?_⟩
  have hx : ℓ x.1 = g (x.1 - a₀.1) + φ a₀ := by
    simp only [ℓ, ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousAffineMap.coe_const, Function.const_apply, map_sub]
    ring
  rw [hx]
  have hv : x.1 - a₀.1 = ((x -ᵥ a₀ : A.direction) : E) := rfl
  rw [hv, hg (x -ᵥ a₀)]
  have hφ := φ.map_vadd a₀ (x -ᵥ a₀)
  rw [vsub_vadd] at hφ
  rw [hφ, vadd_eq_add]
  rfl

private lemma nonempty_affineSpan_of_mem_faces {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) : Nonempty (affineSpan ℝ (s : Set E)) := by
  classical
  have hs_ne := B.nonempty_of_mem_faces hs
  exact ⟨⟨hs_ne.choose, subset_affineSpan ℝ (s : Set E) hs_ne.choose_spec⟩⟩

private noncomputable def faceAffineBasis {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) [Nonempty (affineSpan ℝ (s : Set E))] :
    AffineBasis (↥s) ℝ (affineSpan ℝ (s : Set E)) := by
  let A := affineSpan ℝ (s : Set E)
  let pts : ↥s → A := fun v ↦ ⟨v.1, subset_affineSpan ℝ (s : Set E) v.2⟩
  have hind : AffineIndependent ℝ pts := by
    have hcomp : (A.subtype ∘ pts) = ((↑) : ↥s → E) := rfl
    exact AffineIndependent.of_comp A.subtype (hcomp ▸ B.indep hs)
  have htot : affineSpan ℝ (Set.range pts) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hrange : A.subtype '' Set.range pts = (s : Set E) := by
      ext y
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact v.2
      · intro hy; exact ⟨pts ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    have hq_span : A.subtype q ∈ (affineSpan ℝ (Set.range pts)).map A.subtype := by
      rw [AffineSubspace.map_span, hrange]
      exact q.2
    rcases hq_span with ⟨q', hq', hqq'⟩
    exact (A.subtype_injective hqq') ▸ hq'
  exact ⟨pts, hind, htot⟩

private lemma mem_openFace_iff_coord_pos {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) [Nonempty (affineSpan ℝ (s : Set E))] {x : E} :
    x ∈ openFace B s ↔
      ∃ hx : x ∈ affineSpan ℝ (s : Set E),
        ∀ v : ↥s, 0 < (faceAffineBasis hs).coord v ⟨x, hx⟩ := by
  classical
  let A := affineSpan ℝ (s : Set E)
  let b := faceAffineBasis hs
  have hcomb_coe : ∀ (U : Finset (↥s)) (w : ↥s → ℝ), ∑ u ∈ U, w u = 1 →
      A.subtype (U.affineCombination ℝ b w) = ∑ u ∈ U, w u • u.1 := fun U w hw ↦ by
    rw [Finset.map_affineCombination U b w hw A.subtype,
      Finset.affineCombination_eq_linear_combination _ _ _ hw]
    rfl
  rw [mem_openFace_iff]
  constructor
  · rintro ⟨hx_hull, hx_prop⟩
    have hxA : x ∈ A := convexHull_subset_affineSpan (s : Set E) hx_hull
    refine ⟨hxA, fun v ↦ ?_⟩
    rw [Finset.mem_convexHull'] at hx_hull
    rcases hx_hull with ⟨w, hw0, hw1, hwx⟩
    let w' : ↥s → ℝ := fun u ↦ w u.1
    have hw'1 : ∑ u ∈ Finset.univ, w' u = 1 := hw1 ▸ Finset.sum_bij (fun u _ ↦ u.1)
      (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    have hx_comb : Finset.univ.affineCombination ℝ b w' = ⟨x, hxA⟩ := by
      apply A.subtype_injective
      rw [hcomb_coe Finset.univ w' hw'1]
      exact (Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).trans hwx
    have hnn : ∀ u : ↥s, 0 ≤ b.coord u ⟨x, hxA⟩ := fun u ↦ by
      rw [← hx_comb, b.coord_apply_combination_of_mem (Finset.mem_univ u) hw'1]
      exact hw0 u.1 u.2
    by_contra hle
    have hzero : b.coord v ⟨x, hxA⟩ = 0 := le_antisymm (not_lt.mp hle) (hnn v)
    let t := s.erase v.1
    apply hx_prop t (Finset.erase_ssubset v.2)
    let U : Finset (↥s) := Finset.univ.erase v
    have hUsum : ∑ u ∈ U, b.coord u ⟨x, hxA⟩ = 1 := by
      have htot_sum := b.sum_coord_apply_eq_one ⟨x, hxA⟩
      rw [← Finset.add_sum_erase Finset.univ (fun u ↦ b.coord u ⟨x, hxA⟩) (Finset.mem_univ v),
        hzero, zero_add] at htot_sum
      exact htot_sum
    let wt : E → ℝ := fun y ↦ if hy : y ∈ s then b.coord ⟨y, hy⟩ ⟨x, hxA⟩ else 0
    refine Finset.mem_convexHull'.mpr ⟨wt, fun y hy ↦ ?_, ?_, ?_⟩
    · have hys : y ∈ s := (Finset.mem_erase.mp hy).2
      simp only [wt, dite_eq_left hys]; exact hnn ⟨y, hys⟩
    · rw [← hUsum]
      refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).2⟩)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ fun y hy ↦ by
          simp [wt, (Finset.mem_erase.mp hy).2]
      intro u hu
      exact ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩,
        Subtype.ext rfl⟩
    · have hfull : ∑ u : ↥s, b.coord u ⟨x, hxA⟩ • u.1 = x := by
        have h := congrArg A.subtype (b.affineCombination_coord_eq_self ⟨x, hxA⟩)
        rw [hcomb_coe Finset.univ _ (b.sum_coord_apply_eq_one ⟨x, hxA⟩)] at h
        exact h
      rw [← hfull, ← Finset.add_sum_erase Finset.univ (fun u : ↥s ↦ b.coord u ⟨x, hxA⟩ • u.1)
        (Finset.mem_univ v), hzero, zero_smul, zero_add]
      refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).2⟩)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ fun y hy ↦ by
          simp [wt, (Finset.mem_erase.mp hy).2]
      intro u hu
      exact ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩,
        Subtype.ext rfl⟩
  · rintro ⟨hxA, hpos⟩
    have hsum1 := b.sum_coord_apply_eq_one ⟨x, hxA⟩
    have hx_comb : Finset.univ.affineCombination ℝ (fun v : ↥s ↦ v.1)
        (fun v ↦ b.coord v ⟨x, hxA⟩) = x := by
      have h := congrArg A.subtype (b.affineCombination_coord_eq_self ⟨x, hxA⟩)
      rw [hcomb_coe Finset.univ _ hsum1] at h
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
      exact h
    have hrange_sub : Set.range (fun v : ↥s ↦ v.1) ⊆ (s : Set E) := by
      rintro y ⟨v, rfl⟩; exact v.2
    have hx_hull : x ∈ convexHull ℝ (s : Set E) := by
      rw [← hx_comb]
      exact convexHull_mono hrange_sub
        (affineCombination_mem_convexHull (fun v _ ↦ (hpos v).le) hsum1)
    refine ⟨hx_hull, fun t hts hxt ↦ ?_⟩
    obtain ⟨v₀, hv₀s, hv₀t⟩ := Finset.exists_of_ssubset hts
    rw [Finset.mem_convexHull'] at hxt
    rcases hxt with ⟨w, _, hw1, hwx⟩
    let U : Finset (↥s) := Finset.univ.filter fun u : ↥s ↦ u.1 ∈ t
    let w' : ↥s → ℝ := fun u ↦ w u.1
    have hUsum : ∑ u ∈ U, w' u = 1 := hw1 ▸ Finset.sum_bij (fun u _ ↦ u.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, hts.subset hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
      fun _ _ ↦ rfl
    have hx_eq : U.affineCombination ℝ b w' = ⟨x, hxA⟩ := by
      apply A.subtype_injective
      rw [hcomb_coe U w' hUsum]
      exact (Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hts.subset hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
        fun _ _ ↦ rfl).trans hwx
    have hv₀_notU : (⟨v₀, hv₀s⟩ : ↥s) ∉ U := by simp [U, hv₀t]
    have hzero := b.coord_apply_combination_of_notMem hv₀_notU hUsum
    rw [hx_eq] at hzero
    exact (hpos ⟨v₀, hv₀s⟩).ne' hzero

/-- Every open face of `s ∈ B.faces` is nonempty. -/
theorem nonempty_openFace {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) : (openFace B s).Nonempty := by
  classical
  have hA : Nonempty (affineSpan ℝ (s : Set E)) := nonempty_affineSpan_of_mem_faces hs
  let b := faceAffineBasis hs
  let c := Finset.univ.centroid ℝ b
  refine ⟨c.1, (mem_openFace_iff_coord_pos hs).mpr ⟨c.2, fun v ↦ ?_⟩⟩
  have hc : (⟨c.1, c.2⟩ : affineSpan ℝ (s : Set E)) = c := Subtype.eta c c.2
  rw [hc, b.coord_apply_centroid (Finset.mem_univ v)]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_univ v⟩))

/-- Every open face of `s ∈ B.faces` is an open polyhedron in `affineSpan ℝ (s : Set E)`. -/
theorem isOpenPolyhedron_openFace {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) :
    IsOpenPolyhedron (affineSpan ℝ (s : Set E)) (openFace B s) := by
  classical
  let A := affineSpan ℝ (s : Set E)
  have hA : Nonempty A := nonempty_affineSpan_of_mem_faces hs
  have hfd : FiniteDimensional ℝ A.direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ s.finite_toSet
  let b := faceAffineBasis hs
  have hℓ : ∀ v : ↥s, ∃ ℓ : E →ᴬ[ℝ] ℝ, ∀ x : A, ℓ x.1 = b.coord v x :=
    fun v ↦ exists_continuousAffineMap_eqOn (b.coord v)
  choose ℓ hℓ using hℓ
  have heq : openFace B s = {x ∈ (A : Set E) | ∀ v ∈ (Finset.univ : Finset ↥s), 0 < ℓ v x} := by
    ext x
    rw [mem_openFace_iff_coord_pos hs]
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left]
    exact ⟨fun ⟨hxA, hpos⟩ ↦ ⟨hxA, fun v ↦ (hℓ v ⟨x, hxA⟩) ▸ hpos v⟩,
      fun ⟨hxA, hpos⟩ ↦ ⟨hxA, fun v ↦ (hℓ v ⟨x, hxA⟩) ▸ hpos v⟩⟩
  rw [heq]
  exact isOpenPolyhedron_of_finset_pos Finset.univ ℓ (heq ▸ nonempty_openFace hs)

/-- Every open face of `s ∈ B.faces` is convex. -/
theorem convex_openFace {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) : Convex ℝ (openFace B s) :=
  (isOpenPolyhedron_openFace hs).convex

/-- Every open face of `s ∈ B.faces` is path-connected. -/
theorem isPathConnected_openFace {B : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ B.faces) : IsPathConnected (openFace B s) :=
  (isOpenPolyhedron_openFace hs).isPathConnected (nonempty_openFace hs)

end OpenFacePartition

/-! ### 3. Polyhedral Stratification -/

section PolyhedralStratification
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*}

/-- Polyhedral strata partitioning `B.space` into equivalence classes of points sharing both
their containing open face `openFace B s` and their induced `simplexOrder`. -/
def polyhedralStrata (B : Geometry.SimplicialComplex ℝ E)
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B.space → ℝ) : Set (Set B.space) :=
  {P : Set B.space | ∃ s ∈ B.faces, ∃ p₀ : B.space, p₀.1 ∈ openFace B s ∧
    P = {p : B.space | p.1 ∈ openFace B s ∧
      simplexOrder K (fun σ ↦ f σ p) = simplexOrder K (fun σ ↦ f σ p₀)}}

lemma polyhedralStrata_def (B : Geometry.SimplicialComplex ℝ E)
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B.space → ℝ) :
    polyhedralStrata B K f =
      {P : Set B.space | ∃ s ∈ B.faces, ∃ p₀ : B.space, p₀.1 ∈ openFace B s ∧
        P = {p : B.space | p.1 ∈ openFace B s ∧
          simplexOrder K (fun σ ↦ f σ p) = simplexOrder K (fun σ ↦ f σ p₀)}} := by
  rw [polyhedralStrata]

lemma mem_polyhedralStrata_iff {B : Geometry.SimplicialComplex ℝ E}
    {K : PreAbstractSimplicialComplex V} {f : Finset V → B.space → ℝ} {P : Set B.space} :
    P ∈ polyhedralStrata B K f ↔ ∃ s ∈ B.faces, ∃ p₀ : B.space, p₀.1 ∈ openFace B s ∧
      P = {p : B.space | p.1 ∈ openFace B s ∧
        simplexOrder K (fun σ ↦ f σ p) = simplexOrder K (fun σ ↦ f σ p₀)} := by
  rw [polyhedralStrata]; rfl

/-- Every stratum in `polyhedralStrata B K f` is nonempty. -/
theorem nonempty_of_mem_polyhedralStrata {B : Geometry.SimplicialComplex ℝ E}
    {K : PreAbstractSimplicialComplex V} {f : Finset V → B.space → ℝ} {P : Set B.space}
    (hP : P ∈ polyhedralStrata B K f) : P.Nonempty := by
  rcases mem_polyhedralStrata_iff.mp hP with ⟨_, _, p₀, hp₀, rfl⟩
  exact ⟨p₀, hp₀, rfl⟩

/-- Distinct strata in `polyhedralStrata B K f` are pairwise disjoint. -/
theorem pairwiseDisjoint_polyhedralStrata (B : Geometry.SimplicialComplex ℝ E)
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B.space → ℝ) :
    (polyhedralStrata B K f).PairwiseDisjoint id := by
  rintro P₁ hP₁ P₂ hP₂ hne
  rcases mem_polyhedralStrata_iff.mp hP₁ with ⟨s₁, hs₁, p₁, _, rfl⟩
  rcases mem_polyhedralStrata_iff.mp hP₂ with ⟨s₂, hs₂, p₂, _, rfl⟩
  refine Set.disjoint_left.mpr fun p ⟨hp1_open, hp1_ord⟩ ⟨hp2_open, hp2_ord⟩ ↦ hne ?_
  have hs_eq : s₁ = s₂ := by
    by_contra hne_s
    exact Set.disjoint_left.mp (disjoint_openFace hs₁ hs₂ hne_s) hp1_open hp2_open
  subst hs_eq
  have hord_eq : simplexOrder K (fun σ ↦ f σ p₁) = simplexOrder K (fun σ ↦ f σ p₂) :=
    hp1_ord.symm.trans hp2_ord
  ext q
  simp only [Set.mem_ofPred_eq, hord_eq]

/-- The strata of `polyhedralStrata B K f` cover `Set.univ : Set B.space`. -/
theorem iUnion_polyhedralStrata (B : Geometry.SimplicialComplex ℝ E)
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B.space → ℝ) :
    (⋃ P ∈ polyhedralStrata B K f, P) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨s, ⟨hs, hps⟩, _⟩ := existsUnique_face_mem_openFace p.2
  refine Set.mem_iUnion₂.mpr ⟨{q : B.space | q.1 ∈ openFace B s ∧
    simplexOrder K (fun σ ↦ f σ q) = simplexOrder K (fun σ ↦ f σ p)},
    mem_polyhedralStrata_iff.mpr ⟨s, hs, p, hps, rfl⟩, hps, rfl⟩

/-- Every basepoint `p : B.space` belongs to a unique stratum in `polyhedralStrata B K f`. -/
theorem existsUnique_mem_polyhedralStrata (B : Geometry.SimplicialComplex ℝ E)
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B.space → ℝ) (p : B.space) :
    ∃! P ∈ polyhedralStrata B K f, p ∈ P := by
  have hp : p ∈ ⋃ P ∈ polyhedralStrata B K f, P :=
    (iUnion_polyhedralStrata B K f).symm ▸ Set.mem_univ p
  rcases Set.mem_iUnion₂.mp hp with ⟨P, hP, hpP⟩
  refine ⟨P, ⟨hP, hpP⟩, fun P' ⟨hP', hpP'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwiseDisjoint_polyhedralStrata B K f hP' hP hne) hpP' hpP

/-- Under `IsPiecewiseLinearFiltration` and finite `K`, the image `((↑) '' P) ⊆ E` of each
stratum `P ∈ polyhedralStrata B K f` is an `IsOpenPolyhedron` in an affine subspace `A_P`. -/
theorem isOpenPolyhedron_image_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f : Finset V → B.space → ℝ}
    (hf_pl : IsPiecewiseLinearFiltration K B f) {P : Set B.space}
    (hP : P ∈ polyhedralStrata B K f) :
    ∃ A_P : AffineSubspace ℝ E, IsOpenPolyhedron A_P ((↑) '' P) := by
  classical
  rcases mem_polyhedralStrata_iff.mp hP with ⟨s, hs, p₀, hp₀, rfl⟩
  have hA : ∀ σ : TauCeti.SetLike.Face K, ∃ A : E →ᴬ[ℝ] ℝ,
      ∀ p : B.space, p.1 ∈ convexHull ℝ (s : Set E) → f σ.1 p = A p.1 :=
    fun σ ↦ hf_pl s hs σ.1 σ.2
  choose A hA using hA
  let U : Finset (TauCeti.SetLike.Face K) :=
    hK.toFinset.attach.image fun σ ↦ ⟨σ.1, hK.mem_toFinset.mp σ.2⟩
  have hU_mem : ∀ σ : TauCeti.SetLike.Face K, σ ∈ U := fun σ ↦
    Finset.mem_image.mpr ⟨⟨σ.1, hK.mem_toFinset.mpr σ.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  let J := (U ×ˢ U).filter fun p : TauCeti.SetLike.Face K × TauCeti.SetLike.Face K ↦
    f p.1.1 p₀ = f p.2.1 p₀
  let I := (U ×ˢ U).filter fun p : TauCeti.SetLike.Face K × TauCeti.SetLike.Face K ↦
    f p.1.1 p₀ < f p.2.1 p₀
  let A_P : AffineSubspace ℝ E :=
    affineSpan ℝ (s : Set E) ⊓ ⨅ p ∈ J, affineZeroSubspace (A p.1 - A p.2)
  have hA_le : A_P ≤ affineSpan ℝ (s : Set E) := inf_le_left
  have hA_mem : ∀ {x : E}, x ∈ A_P ↔
      x ∈ affineSpan ℝ (s : Set E) ∧ ∀ p ∈ J, (A p.1 - A p.2) x = 0 := fun {x} ↦ by
    change x ∈ (A_P : Set E) ↔ _
    simp [A_P, AffineSubspace.coe_inf, AffineSubspace.coe_iInf]
  have him_eq : ((↑) '' {p : B.space | p.1 ∈ openFace B s ∧
      simplexOrder K (fun σ ↦ f σ p) = simplexOrder K (fun σ ↦ f σ p₀)}) =
      (openFace B s ∩ (A_P : Set E)) ∩
        {x ∈ (A_P : Set E) | ∀ p ∈ I, 0 < (A p.2 - A p.1) x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.exists]
    constructor
    · rintro ⟨x', hx', ⟨hx_open, hord⟩, rfl⟩
      have hx_hull : x' ∈ convexHull ℝ (s : Set E) := openFace_subset_convexHull B s hx_open
      obtain ⟨hlt, heq⟩ := simplexOrder_eq_iff.mp hord
      have hxA_P : x' ∈ A_P := hA_mem.mpr ⟨convexHull_subset_affineSpan (s : Set E) hx_hull,
        fun p hp ↦ by
          have hp_eq' := (heq p.1 p.2).mpr (Finset.mem_filter.mp hp).2
          simp only [ContinuousAffineMap.sub_apply, sub_eq_zero]
          rw [← hA p.1 ⟨x', hx'⟩ hx_hull, ← hA p.2 ⟨x', hx'⟩ hx_hull, hp_eq']⟩
      refine ⟨⟨hx_open, hxA_P⟩, hxA_P, fun p hp ↦ ?_⟩
      have hp_lt' := (hlt p.1 p.2).mpr (Finset.mem_filter.mp hp).2
      simp only [ContinuousAffineMap.sub_apply, sub_pos]
      rw [← hA p.1 ⟨x', hx'⟩ hx_hull, ← hA p.2 ⟨x', hx'⟩ hx_hull]
      exact hp_lt'
    · rintro ⟨⟨hx_open, hxA_P⟩, _, hpos⟩
      have hx' : x ∈ B.space := openFace_subset_space hs hx_open
      have hx_hull : x ∈ convexHull ℝ (s : Set E) := openFace_subset_convexHull B s hx_open
      have hpos' : ∀ {σ τ : TauCeti.SetLike.Face K},
          f σ.1 p₀ < f τ.1 p₀ → f σ.1 ⟨x, hx'⟩ < f τ.1 ⟨x, hx'⟩ :=
        fun {σ τ} h0 ↦ by
          have hp := hpos (σ, τ)
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU_mem σ, hU_mem τ⟩, h0⟩)
          simp only [ContinuousAffineMap.sub_apply, sub_pos,
            ← hA σ ⟨x, hx'⟩ hx_hull, ← hA τ ⟨x, hx'⟩ hx_hull] at hp
          exact hp
      have heq' : ∀ {σ τ : TauCeti.SetLike.Face K},
          f σ.1 p₀ = f τ.1 p₀ → f σ.1 ⟨x, hx'⟩ = f τ.1 ⟨x, hx'⟩ :=
        fun {σ τ} h0 ↦ by
          have hz := (hA_mem.mp hxA_P).2 (σ, τ)
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU_mem σ, hU_mem τ⟩, h0⟩)
          simp only [ContinuousAffineMap.sub_apply, sub_eq_zero,
            ← hA σ ⟨x, hx'⟩ hx_hull, ← hA τ ⟨x, hx'⟩ hx_hull] at hz
          exact hz
      refine ⟨x, hx', ⟨hx_open, simplexOrder_eq_iff.mpr ⟨fun σ τ ↦ ⟨fun hlt ↦ ?_, hpos'⟩,
        fun σ τ ↦ ⟨fun heq_x ↦ ?_, heq'⟩⟩⟩, rfl⟩
      · rcases lt_trichotomy (f σ.1 p₀) (f τ.1 p₀) with h0 | h0 | h0
        · exact h0
        · exact (hlt.ne (heq' h0)).elim
        · exact (lt_asymm hlt (hpos' h0)).elim
      · rcases lt_trichotomy (f σ.1 p₀) (f τ.1 p₀) with h0 | h0 | h0
        · exact ((hpos' h0).ne heq_x).elim
        · exact h0
        · exact ((hpos' h0).ne' heq_x).elim
  have hp₀_hull : p₀.1 ∈ convexHull ℝ (s : Set E) := openFace_subset_convexHull B s hp₀
  have hp₀_AP : p₀.1 ∈ A_P :=
    hA_mem.mpr ⟨convexHull_subset_affineSpan (s : Set E) hp₀_hull, fun p hp ↦ by
      simp only [ContinuousAffineMap.sub_apply, sub_eq_zero, ← hA p.1 p₀ hp₀_hull,
        ← hA p.2 p₀ hp₀_hull, (Finset.mem_filter.mp hp).2]⟩
  have hQ : IsOpenPolyhedron A_P (openFace B s ∩ (A_P : Set E)) :=
    (isOpenPolyhedron_openFace hs).inter_affineSubspace hA_le ⟨p₀.1, hp₀, hp₀_AP⟩
  have hR : IsOpenPolyhedron A_P {x ∈ (A_P : Set E) | ∀ p ∈ I, 0 < (A p.2 - A p.1) x} :=
    isOpenPolyhedron_of_finset_pos I (fun p ↦ A p.2 - A p.1) ⟨p₀.1, hp₀_AP, fun p hp ↦ by
      simp only [ContinuousAffineMap.sub_apply, sub_pos, ← hA p.1 p₀ hp₀_hull,
        ← hA p.2 p₀ hp₀_hull]
      exact (Finset.mem_filter.mp hp).2⟩
  exact ⟨A_P, him_eq ▸ hQ.inter hR⟩

/-- Under `IsPiecewiseLinearFiltration` and finite `K`, the image `((↑) '' P)` of each stratum
is convex in `E`. -/
theorem convex_image_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f : Finset V → B.space → ℝ}
    (hf_pl : IsPiecewiseLinearFiltration K B f) {P : Set B.space}
    (hP : P ∈ polyhedralStrata B K f) : Convex ℝ ((Subtype.val : B.space → E) '' P) := by
  obtain ⟨_, hpoly⟩ := isOpenPolyhedron_image_of_mem_polyhedralStrata hK hf_pl hP
  exact hpoly.convex

/-- Under `IsPiecewiseLinearFiltration` and finite `K`, every stratum `P ∈ polyhedralStrata B K f`
is path-connected in `B.space`. -/
theorem isPathConnected_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f : Finset V → B.space → ℝ}
    (hf_pl : IsPiecewiseLinearFiltration K B f) {P : Set B.space}
    (hP : P ∈ polyhedralStrata B K f) : IsPathConnected P := by
  obtain ⟨_, hpoly⟩ := isOpenPolyhedron_image_of_mem_polyhedralStrata hK hf_pl hP
  have hne := nonempty_of_mem_polyhedralStrata hP
  have him : IsPathConnected ((Subtype.val : B.space → E) '' P) :=
    hpoly.isPathConnected (hne.image _)
  exact (Topology.IsInducing.subtypeVal (t := B.space)).isPathConnected_iff.mpr him

/-- On every stratum `P ∈ polyhedralStrata B K f`, each coincidence locus `I(σ, τ)` either
misses `P` or contains `P`. -/
theorem coincidenceLocus_inter_eq_empty_or_self_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    {f : Finset V → B.space → ℝ} {P : Set B.space} (hP : P ∈ polyhedralStrata B K f)
    (σ τ : TauCeti.SetLike.Face K) :
    coincidenceLocus f σ.1 τ.1 ∩ P = ∅ ∨ coincidenceLocus f σ.1 τ.1 ∩ P = P := by
  rcases mem_polyhedralStrata_iff.mp hP with ⟨_, _, p₀, _, rfl⟩
  by_cases heq0 : f σ.1 p₀ = f τ.1 p₀
  · refine Or.inr (Set.inter_eq_right.mpr fun p ⟨_, hord⟩ ↦ ?_)
    rw [mem_coincidenceLocus_iff]
    exact ((simplexOrder_eq_iff.mp hord).2 σ τ).mpr heq0
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hfp, _, hord⟩ ↦ heq0 ?_)
    rw [mem_coincidenceLocus_iff] at hfp
    exact ((simplexOrder_eq_iff.mp hord).2 σ τ).mp hfp

/-- On every stratum `P ∈ polyhedralStrata B K f`, `simplexOrder K (fun σ ↦ f σ p)` is
constant across all `p ∈ P`. -/
theorem simplexOrder_eq_on_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    {f : Finset V → B.space → ℝ} {P : Set B.space} (hP : P ∈ polyhedralStrata B K f) :
    ∃ prec_P : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop,
      ∀ p ∈ P, simplexOrder K (fun σ ↦ f σ p) = prec_P := by
  rcases mem_polyhedralStrata_iff.mp hP with ⟨_, _, p₀, _, rfl⟩
  exact ⟨simplexOrder K (fun σ ↦ f σ p₀), fun _ hp ↦ hp.2⟩

/-- On every stratum `P ∈ polyhedralStrata B K f`, the induced simplex indexing, birth/death
template, and persistence diagram evaluation are constant. -/
theorem birthDeathTemplate_eq_on_of_mem_polyhedralStrata
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {N : ℕ} {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → B.space → ℝ}
    (hf : ∀ p : B.space, K.IsFaceMonotone (fun σ ↦ f σ p))
    {P : Set B.space} (hP : P ∈ polyhedralStrata B K f) (q : ℕ) :
    ∃ (idx_P : TauCeti.SetLike.Face K ≃ Fin N) (T_P : Finset (BirthDeathEntry K)),
      IsFaceCompatibleOrder K idx_P ∧
      ∀ p ∈ P, inducedSimplexIndexing idx₀ (fun σ ↦ f σ p) = idx_P ∧
        birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ (hf p)) q = T_P ∧
        persistenceDiagramSet hK (hf p) q =
          diagramDiagonal ∪
            evalBirthDeathEntry (fun σ ↦ f σ p) '' (T_P : Set (BirthDeathEntry K)) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_polyhedralStrata hP
  obtain ⟨prec_P, hprec⟩ := simplexOrder_eq_on_of_mem_polyhedralStrata hP
  let idx_P := inducedSimplexIndexing idx₀ (fun σ ↦ f σ p₀)
  let hidx_P := isFaceCompatibleOrder_induced hidx₀ (hf p₀)
  let T_P := birthDeathTemplate hidx_P q
  refine ⟨idx_P, T_P, hidx_P, fun p hp ↦ ?_⟩
  have hord : simplexOrder K (fun σ ↦ f σ p) = simplexOrder K (fun σ ↦ f σ p₀) :=
    (hprec p hp).trans (hprec p₀ hp₀).symm
  obtain ⟨hidx_eq, hT_eq⟩ :=
    birthDeathTemplate_induced_eq_of_simplexOrder_eq hidx₀ (hf p) (hf p₀) hord q
  have hpd := persistenceDiagramSet_eq_union_image_birthDeathTemplate hK (hf p)
    (isCompatibleSimplexIndexing_induced hidx₀ (hf p)) q
  rw [hT_eq] at hpd
  exact ⟨hidx_eq, hT_eq, hpd⟩

/-- Proposition 4.5: every piecewise-linear fibered
filtration on a finite complex `K` over `B : Geometry.SimplicialComplex ℝ E` partitions `B.space`
into pairwise disjoint nonempty strata `polyhedralStrata B K f` whose ambient images are open
polyhedra (hence convex and path-connected), on each of which `simplexOrder`,
`inducedSimplexIndexing`, and `birthDeathTemplate` are constant and recover
`persistenceDiagramSet`. -/
theorem prop_polyhedrons_constant
    {B : Geometry.SimplicialComplex ℝ E} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {N : ℕ} {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → B.space → ℝ}
    (hf_pl : IsPiecewiseLinearFiltration K B f)
    (hf : ∀ p : B.space, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ) :
    (polyhedralStrata B K f).PairwiseDisjoint id ∧
      (⋃ P ∈ polyhedralStrata B K f, P) = Set.univ ∧
      ∀ P ∈ polyhedralStrata B K f,
        P.Nonempty ∧
        (∃ A_P : AffineSubspace ℝ E, IsOpenPolyhedron A_P ((↑) '' P)) ∧
        IsPathConnected P ∧
        (∃ prec_P : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop,
          ∀ p ∈ P, simplexOrder K (fun σ ↦ f σ p) = prec_P) ∧
        (∃ (idx_P : TauCeti.SetLike.Face K ≃ Fin N) (T_P : Finset (BirthDeathEntry K)),
          ∀ p ∈ P, inducedSimplexIndexing idx₀ (fun σ ↦ f σ p) = idx_P ∧
            birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ (hf p)) q = T_P ∧
            persistenceDiagramSet hK (hf p) q =
              diagramDiagonal ∪
                evalBirthDeathEntry (fun σ ↦ f σ p) '' (T_P : Set (BirthDeathEntry K))) := by
  refine ⟨pairwiseDisjoint_polyhedralStrata B K f, iUnion_polyhedralStrata B K f, fun P hP ↦ ?_⟩
  obtain ⟨idx_P, T_P, _, hconst⟩ :=
    birthDeathTemplate_eq_on_of_mem_polyhedralStrata hK hidx₀ hf hP q
  exact ⟨nonempty_of_mem_polyhedralStrata hP,
    isOpenPolyhedron_image_of_mem_polyhedralStrata hK hf_pl hP,
    isPathConnected_of_mem_polyhedralStrata hK hf_pl hP,
    simplexOrder_eq_on_of_mem_polyhedralStrata hP,
    ⟨idx_P, T_P, hconst⟩⟩

end PolyhedralStratification

/-! ### 4. Concrete Fibered Filtration Examples -/

section ColorImageExample
variable {V Pixel : Type*}

private lemma continuous_finset_inf'_real {B α : Type*} [TopologicalSpace B] (s : Finset α)
    (hs : s.Nonempty) {g : α → B → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous fun p ↦ s.inf' hs (fun a ↦ g a p) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have h_eq : (fun p ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun x ↦ g x p)) =
        fun p ↦ min (g a p) (t.inf' ht (fun x ↦ g x p)) := funext fun _ ↦ Finset.inf'_cons ht _
    exact h_eq ▸ (hg a (Finset.mem_cons_self a t)).min
      (ih fun x hx ↦ hg x (Finset.mem_cons_of_mem hx))

/-- Set of 2-simplices (triangles, cardinality 3) of `K` containing a given simplex `σ`. -/
noncomputable def incidentTriangles (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (σ : Finset V) : Finset (Finset V) := by
  classical exact hK.toFinset.filter fun τ ↦ τ.card = 3 ∧ σ ⊆ τ

lemma incidentTriangles_def (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (σ : Finset V) [DecidablePred fun τ : Finset V ↦ τ.card = 3 ∧ σ ⊆ τ] :
    incidentTriangles K hK σ = hK.toFinset.filter (fun τ ↦ τ.card = 3 ∧ σ ⊆ τ) := by
  classical rw [incidentTriangles]; convert rfl

@[simp, grind =] lemma mem_incidentTriangles_iff {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {σ τ : Finset V} :
    τ ∈ incidentTriangles K hK σ ↔ τ ∈ K ∧ τ.card = 3 ∧ σ ⊆ τ := by
  classical
  rw [incidentTriangles]
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- Multi-pixel color image filtration on a finite triangulated pixel
complex `K` with pixel assignment `pixelOf : Face K → Pixel` and channel values `r, g, b`.
On a 2-simplex `σ`, it evaluates `rgbAffineMap` at `pixelOf σ`; on lower-dimensional
simplices, it takes the minimum over incident 2-simplices. -/
noncomputable def rgbImageFiltration (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) :
    Finset V → rgbWeightComplex.space → ℝ := fun σ w ↦
  if h : (incidentTriangles K hK σ).Nonempty then
    (incidentTriangles K hK σ).attach.inf' h.attach fun τ ↦
      have hτK : τ.1 ∈ K := (mem_incidentTriangles_iff.mp τ.2).1
      rgbAffineMap (r (pixelOf ⟨τ.1, hτK⟩)) (g (pixelOf ⟨τ.1, hτK⟩))
        (b (pixelOf ⟨τ.1, hτK⟩)) w.1
  else 0

/-- Evaluation of `rgbImageFiltration` on any 2-simplex `σ ∈ K` (`σ.card = 3`). -/
theorem rgbImageFiltration_of_card_three (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ)
    {σ : Finset V} (hσ : σ ∈ K) (hcard : σ.card = 3) (w : rgbWeightComplex.space) :
    rgbImageFiltration K hK pixelOf r g b σ w =
      rgbAffineMap (r (pixelOf ⟨σ, hσ⟩)) (g (pixelOf ⟨σ, hσ⟩)) (b (pixelOf ⟨σ, hσ⟩)) w.1 := by
  have hmem : σ ∈ incidentTriangles K hK σ :=
    mem_incidentTriangles_iff.mpr ⟨hσ, hcard, Subset.rfl⟩
  have hne : (incidentTriangles K hK σ).Nonempty := ⟨σ, hmem⟩
  rw [rgbImageFiltration, dite_eq_left hne]
  have hsing : ∀ τ : ↥(incidentTriangles K hK σ), τ = ⟨σ, hmem⟩ := fun τ ↦ by
    have hτ := mem_incidentTriangles_iff.mp τ.2
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hτ.2.2 (by omega)).symm
  exact le_antisymm (Finset.inf'_le (f := fun τ : ↥(incidentTriangles K hK σ) ↦
    rgbAffineMap (r (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩))
      (g (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩))
      (b (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩)) w.1)
    (Finset.mem_attach _ ⟨σ, hmem⟩)) (Finset.le_inf' _ _ fun τ _ ↦ (hsing τ) ▸ le_rfl)

/-- Face-monotonicity of `rgbImageFiltration` at every `w : rgbWeightComplex.space` when every
simplex of `K` lies in a 2-simplex. -/
theorem isFaceMonotone_rgbImageFiltration (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (hpure : ∀ σ ∈ K, ∃ τ ∈ K, τ.card = 3 ∧ σ ⊆ τ)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ)
    (w : rgbWeightComplex.space) :
    K.IsFaceMonotone (fun σ ↦ rgbImageFiltration K hK pixelOf r g b σ w) := by
  intro σ τ hσ _ hτσ
  obtain ⟨τ_big, hτ_bigK, hτ_big_card, hστ⟩ := hpure σ hσ
  have hne_σ : (incidentTriangles K hK σ).Nonempty :=
    ⟨τ_big, mem_incidentTriangles_iff.mpr ⟨hτ_bigK, hτ_big_card, hστ⟩⟩
  have hne_τ : (incidentTriangles K hK τ).Nonempty :=
    ⟨τ_big, mem_incidentTriangles_iff.mpr ⟨hτ_bigK, hτ_big_card, hτσ.trans hστ⟩⟩
  dsimp only
  rw [rgbImageFiltration, dite_eq_left hne_τ, rgbImageFiltration, dite_eq_left hne_σ]
  refine Finset.le_inf' _ _ fun ρ _ ↦ ?_
  have hρ := mem_incidentTriangles_iff.mp ρ.2
  have hmem_τ : ρ.1 ∈ incidentTriangles K hK τ :=
    mem_incidentTriangles_iff.mpr ⟨hρ.1, hρ.2.1, hτσ.trans hρ.2.2⟩
  exact Finset.inf'_le (f := fun ξ : ↥(incidentTriangles K hK τ) ↦
      rgbAffineMap (r (pixelOf ⟨ξ.1, (mem_incidentTriangles_iff.mp ξ.2).1⟩))
        (g (pixelOf ⟨ξ.1, (mem_incidentTriangles_iff.mp ξ.2).1⟩))
        (b (pixelOf ⟨ξ.1, (mem_incidentTriangles_iff.mp ξ.2).1⟩)) w.1)
    (Finset.mem_attach _ ⟨ρ.1, hmem_τ⟩)

/-- Continuity of `rgbImageFiltration` in `w : rgbWeightComplex.space` on all `σ ∈ K`. -/
theorem isContinuousFiltration_rgbImageFiltration (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) :
    IsContinuousFiltration K (rgbImageFiltration K hK pixelOf r g b) := by
  intro σ _
  by_cases hne : (incidentTriangles K hK σ).Nonempty
  · have heq : (fun w : rgbWeightComplex.space ↦ rgbImageFiltration K hK pixelOf r g b σ w) =
        fun w ↦ (incidentTriangles K hK σ).attach.inf' hne.attach fun τ ↦
          rgbAffineMap (r (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩))
            (g (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩))
            (b (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩)) w.1 := by
      ext w; rw [rgbImageFiltration, dite_eq_left hne]
    rw [heq]
    exact continuous_finset_inf'_real (incidentTriangles K hK σ).attach hne.attach fun τ _ ↦
      (rgbAffineMap _ _ _).continuous.comp continuous_subtype_val
  · have heq : (fun w : rgbWeightComplex.space ↦ rgbImageFiltration K hK pixelOf r g b σ w) =
        fun _ ↦ 0 := by
      ext w; rw [rgbImageFiltration, dite_eq_right hne]
    exact heq ▸ continuous_const

/-- Bundled `FiberedFiltration` for the multi-pixel RGB image example. -/
noncomputable def rgbImageFiberedFiltration (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (hpure : ∀ σ ∈ K, ∃ τ ∈ K, τ.card = 3 ∧ σ ⊆ τ)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) :
    FiberedFiltration rgbWeightComplex.space V :=
  FiberedFiltration.ofConst K hK (rgbImageFiltration K hK pixelOf r g b)
    (isFaceMonotone_rgbImageFiltration K hK hpure pixelOf r g b)

private lemma mem_rgbWeightComplex_space_iff (w : Fin 2 → ℝ) :
    w ∈ rgbWeightComplex.space ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1 := by
  let p : Fin 3 → Fin 2 → ℝ := ![0, Pi.single 0 1, Pi.single 1 1]
  let V₀ : Finset (Fin 2 → ℝ) := Finset.univ.image p
  have hfaces : rgbWeightComplex.faces = (PreAbstractSimplicialComplex.simplex V₀).faces := rfl
  have hsp : rgbWeightComplex.space = convexHull ℝ (V₀ : Set (Fin 2 → ℝ)) := by
    rw [Geometry.SimplicialComplex.space, hfaces]
    refine Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) (Set.subset_iUnion₂_of_subset
      V₀ (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty.image _,
        Subset.rfl⟩) Subset.rfl)
    exact convexHull_mono
      (Finset.coe_subset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hs).2)
  have h01 : (0 : Fin 2 → ℝ) ≠ Pi.single 0 1 := fun h ↦ by simpa using congrFun h 0
  have h02 : (0 : Fin 2 → ℝ) ≠ Pi.single 1 1 := fun h ↦ by simpa using congrFun h 1
  have h12 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ Pi.single 1 1 := fun h ↦ by
    simpa using congrFun h 0
  have hV₀_list : V₀ = {0, Pi.single 0 1, Pi.single 1 1} := by
    ext y
    simp only [V₀, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, p]
    tauto
  have hsum_V₀_r : ∀ (g : (Fin 2 → ℝ) → ℝ),
      ∑ y ∈ V₀, g y = g 0 + (g (Pi.single 0 1) + g (Pi.single 1 1)) := fun g ↦ by
    rw [hV₀_list, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
  have hsum_V₀_v : ∀ (g : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ∑ y ∈ V₀, g y = g 0 + (g (Pi.single 0 1) + g (Pi.single 1 1)) := fun g ↦ by
    rw [hV₀_list, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
  rw [hsp, Finset.mem_convexHull']
  constructor
  · rintro ⟨c, hc0, hc1, hcw⟩
    rw [hV₀_list] at hc0
    rw [hsum_V₀_r c] at hc1
    rw [hsum_V₀_v (fun y ↦ c y • y)] at hcw
    have h01' : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp
    have h10' : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
    have hw0 : w 0 = c (Pi.single 0 1) := by
      have h := congrFun hcw 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add,
        Pi.single_eq_same, mul_one, h10', add_zero] at h
      exact h.symm
    have hw1 : w 1 = c (Pi.single 1 1) := by
      have h := congrFun hcw 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add,
        h01', Pi.single_eq_same, mul_one] at h
      exact h.symm
    refine ⟨hw0 ▸ hc0 (Pi.single 0 1) (by simp), hw1 ▸ hc0 (Pi.single 1 1) (by simp), ?_⟩
    linarith [hc0 0 (by simp)]
  · rintro ⟨hw0, hw1, hw01⟩
    let c : (Fin 2 → ℝ) → ℝ := fun y ↦
      if y = 0 then 1 - w 0 - w 1 else if y = Pi.single 0 1 then w 0
      else if y = Pi.single 1 1 then w 1 else 0
    refine ⟨c, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [hV₀_list] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp [c]; linarith
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · simp [c, h01.symm, hw0]
        · rw [Finset.mem_singleton.mp hy]; simp [c, h02.symm, h12.symm, hw1]
    · rw [hsum_V₀_r c]; simp [c, h01.symm, h02.symm, h12.symm]
    · rw [hsum_V₀_v (fun y ↦ c y • y)]
      simp only [c, ↓reduceIte, smul_zero, zero_add, h01.symm, h02.symm, h12.symm]
      ext j; fin_cases j <;> simp

/-- Red channel corner `(1, 0) ∈ rgbWeightComplex.space`. -/
noncomputable def rgbWeightRed : rgbWeightComplex.space :=
  ⟨![1, 0], (mem_rgbWeightComplex_space_iff ![1, 0]).mpr (by norm_num)⟩

/-- Green channel corner `(0, 1) ∈ rgbWeightComplex.space`. -/
noncomputable def rgbWeightGreen : rgbWeightComplex.space :=
  ⟨![0, 1], (mem_rgbWeightComplex_space_iff ![0, 1]).mpr (by norm_num)⟩

/-- Blue channel corner `(0, 0) ∈ rgbWeightComplex.space` (`theory.tex:304` prints `(1, 1)`
by typo, whereas `(1, 1) ∉ rgbWeightComplex.space` and `(0, 0)` gives weight `1` to blue). -/
noncomputable def rgbWeightBlue : rgbWeightComplex.space :=
  ⟨![0, 0], (mem_rgbWeightComplex_space_iff ![0, 0]).mpr (by norm_num)⟩

/-- Note documenting `theory.tex:304`: `(![1, 1] : Fin 2 → ℝ)` does not lie in
`rgbWeightComplex.space`. -/
theorem notMem_rgbWeightComplex_one_one : (![1, 1] : Fin 2 → ℝ) ∉ rgbWeightComplex.space := by
  rw [mem_rgbWeightComplex_space_iff]; norm_num

/-- At `rgbWeightRed = (1, 0)`, `rgbImageFiltration` recovers the red-channel filtration. -/
theorem rgbImageFiltration_red (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) {σ : Finset V}
    (hne : (incidentTriangles K hK σ).Nonempty) :
    rgbImageFiltration K hK pixelOf r g b σ rgbWeightRed =
      (incidentTriangles K hK σ).attach.inf' hne.attach
        fun τ ↦ r (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩) := by
  rw [rgbImageFiltration, dite_eq_left hne]
  refine Finset.inf'_congr hne.attach rfl fun τ _ ↦ ?_
  simp [rgbWeightRed]

/-- At `rgbWeightGreen = (0, 1)`, `rgbImageFiltration` recovers the green-channel filtration. -/
theorem rgbImageFiltration_green (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) {σ : Finset V}
    (hne : (incidentTriangles K hK σ).Nonempty) :
    rgbImageFiltration K hK pixelOf r g b σ rgbWeightGreen =
      (incidentTriangles K hK σ).attach.inf' hne.attach
        fun τ ↦ g (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩) := by
  rw [rgbImageFiltration, dite_eq_left hne]
  refine Finset.inf'_congr hne.attach rfl fun τ _ ↦ ?_
  simp [rgbWeightGreen]

/-- At `rgbWeightBlue = (0, 0)`, `rgbImageFiltration` recovers the blue-channel filtration. -/
theorem rgbImageFiltration_blue (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ) {σ : Finset V}
    (hne : (incidentTriangles K hK σ).Nonempty) :
    rgbImageFiltration K hK pixelOf r g b σ rgbWeightBlue =
      (incidentTriangles K hK σ).attach.inf' hne.attach
        fun τ ↦ b (pixelOf ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩) := by
  rw [rgbImageFiltration, dite_eq_left hne]
  refine Finset.inf'_congr hne.attach rfl fun τ _ ↦ ?_
  simp [rgbWeightBlue]

/-- In the single-pixel case (constant `pixelOf`), `rgbImageFiltration` is piecewise-linear
directly on `rgbWeightComplex`. -/
theorem isPiecewiseLinearFiltration_rgbImage_of_const (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (hpure : ∀ σ ∈ K, ∃ τ ∈ K, τ.card = 3 ∧ σ ⊆ τ)
    (i₀ : Pixel) (r g b : Pixel → ℝ) :
    IsPiecewiseLinearFiltration K rgbWeightComplex
      (rgbImageFiltration K hK (fun _ ↦ i₀) r g b) := by
  intro _ _ σ hσ
  obtain ⟨τ₀, hτ₀, hcard₀, hστ₀⟩ := hpure σ hσ
  have hmem : τ₀ ∈ incidentTriangles K hK σ :=
    mem_incidentTriangles_iff.mpr ⟨hτ₀, hcard₀, hστ₀⟩
  have hne : (incidentTriangles K hK σ).Nonempty := ⟨τ₀, hmem⟩
  refine ⟨rgbAffineMap (r i₀) (g i₀) (b i₀), fun w _ ↦ ?_⟩
  rw [rgbImageFiltration, dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le
      (f := fun τ : ↥(incidentTriangles K hK σ) ↦ rgbAffineMap (r i₀) (g i₀) (b i₀) w.1)
      (Finset.mem_attach _ ⟨τ₀, hmem⟩)
  · exact Finset.le_inf' _ _ fun _ _ ↦ le_rfl

private lemma finset_exists_min_on {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → β → ℝ)
    {C : Set β}
    (htot : ∀ a₁ ∈ s, ∀ a₂ ∈ s, (∀ x ∈ C, f a₁ x ≤ f a₂ x) ∨ (∀ x ∈ C, f a₂ x ≤ f a₁ x)) :
    ∃ a₀ ∈ s, ∀ a ∈ s, ∀ x ∈ C, f a₀ x ≤ f a x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun _ h x _ ↦
      (Finset.mem_singleton.mp h) ▸ le_rfl⟩
  | cons a t hat ht ih =>
    have htot' : ∀ a₁ ∈ t, ∀ a₂ ∈ t,
        (∀ x ∈ C, f a₁ x ≤ f a₂ x) ∨ (∀ x ∈ C, f a₂ x ≤ f a₁ x) :=
      fun a₁ h1 a₂ h2 ↦ htot a₁ (Finset.mem_cons_of_mem h1) a₂ (Finset.mem_cons_of_mem h2)
    obtain ⟨a₀, ha₀t, ha₀min⟩ := ih htot'
    rcases htot a (Finset.mem_cons_self a t) a₀ (Finset.mem_cons_of_mem ha₀t) with ha | ha₀
    · refine ⟨a, Finset.mem_cons_self a t, fun b hb x hx ↦ (Finset.mem_cons.mp hb).elim
        (fun h ↦ h ▸ le_rfl) (fun hbt ↦ (ha x hx).trans (ha₀min b hbt x hx))⟩
    · refine ⟨a₀, Finset.mem_cons_of_mem ha₀t, fun b hb x hx ↦ (Finset.mem_cons.mp hb).elim
        (fun h ↦ h ▸ ha₀ x hx) (fun hbt ↦ ha₀min b hbt x hx)⟩

/-- On any subdivision `B'` of `rgbWeightComplex` whose simplices preserve the pairwise ordering
of pixel affine maps, multi-pixel `rgbImageFiltration` is `IsPiecewiseLinearFiltration K B'`. -/
theorem isPiecewiseLinearFiltration_rgbImage_of_subdivision (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (hpure : ∀ σ ∈ K, ∃ τ ∈ K, τ.card = 3 ∧ σ ⊆ τ)
    (pixelOf : TauCeti.SetLike.Face K → Pixel) (r g b : Pixel → ℝ)
    (B' : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ))
    (hsub : B'.space = rgbWeightComplex.space)
    (horder : ∀ s ∈ B'.faces, ∀ τ₁ τ₂ : TauCeti.SetLike.Face K,
      (∀ w ∈ convexHull ℝ (s : Set (Fin 2 → ℝ)),
        rgbAffineMap (r (pixelOf τ₁)) (g (pixelOf τ₁)) (b (pixelOf τ₁)) w ≤
          rgbAffineMap (r (pixelOf τ₂)) (g (pixelOf τ₂)) (b (pixelOf τ₂)) w) ∨
      (∀ w ∈ convexHull ℝ (s : Set (Fin 2 → ℝ)),
        rgbAffineMap (r (pixelOf τ₂)) (g (pixelOf τ₂)) (b (pixelOf τ₂)) w ≤
          rgbAffineMap (r (pixelOf τ₁)) (g (pixelOf τ₁)) (b (pixelOf τ₁)) w)) :
    IsPiecewiseLinearFiltration K B'
      (fun σ w ↦ rgbImageFiltration K hK pixelOf r g b σ ⟨w.1, hsub ▸ w.2⟩) := by
  intro s hs σ hσ
  obtain ⟨τ_ex, hτ_exK, hτ_excard, hστ_ex⟩ := hpure σ hσ
  have hne : (incidentTriangles K hK σ).Nonempty :=
    ⟨τ_ex, mem_incidentTriangles_iff.mpr ⟨hτ_exK, hτ_excard, hστ_ex⟩⟩
  let gfn : ↥(incidentTriangles K hK σ) → (Fin 2 → ℝ) → ℝ := fun τ w ↦
    let τ' : TauCeti.SetLike.Face K := ⟨τ.1, (mem_incidentTriangles_iff.mp τ.2).1⟩
    rgbAffineMap (r (pixelOf τ')) (g (pixelOf τ')) (b (pixelOf τ')) w
  obtain ⟨τ₀, _, hτ₀min⟩ := finset_exists_min_on (incidentTriangles K hK σ).attach hne.attach gfn
    fun τ₁ _ τ₂ _ ↦ horder s hs ⟨τ₁.1, (mem_incidentTriangles_iff.mp τ₁.2).1⟩
      ⟨τ₂.1, (mem_incidentTriangles_iff.mp τ₂.2).1⟩
  let τ₀' : TauCeti.SetLike.Face K := ⟨τ₀.1, (mem_incidentTriangles_iff.mp τ₀.2).1⟩
  refine ⟨rgbAffineMap (r (pixelOf τ₀')) (g (pixelOf τ₀')) (b (pixelOf τ₀')), fun w hw ↦ ?_⟩
  dsimp only
  rw [rgbImageFiltration, dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (f := fun τ : ↥(incidentTriangles K hK σ) ↦ gfn τ w.1)
      (Finset.mem_attach _ τ₀)
  · exact Finset.le_inf' _ _ fun τ hτ ↦ hτ₀min τ hτ w.1 hw

end ColorImageExample

section DynamicalOrbitExample
variable {B X : Type*}

/-- `i`-th iterate of a parameter-dependent discrete dynamical system `(x₀, step)`. -/
def orbitIterate (x₀ : B → X) (step : B → X → X) (μ : B) : ℕ → X
  | 0 => x₀ μ
  | i + 1 => step μ (orbitIterate x₀ step μ i)

lemma orbitIterate_zero (x₀ : B → X) (step : B → X → X) (μ : B) :
    orbitIterate x₀ step μ 0 = x₀ μ := by rw [orbitIterate]

lemma orbitIterate_succ (x₀ : B → X) (step : B → X → X) (μ : B) (i : ℕ) :
    orbitIterate x₀ step μ (i + 1) = step μ (orbitIterate x₀ step μ i) := by
  rw [orbitIterate]

/-- Orbit point cloud `X(μ) = {x₀^μ, ..., x_k^μ}` after the first `k` time steps. -/
def orbitPointCloud (x₀ : B → X) (step : B → X → X) (k : ℕ) (μ : B) : Fin (k + 1) → X :=
  fun i ↦ orbitIterate x₀ step μ i.1

@[simp] lemma orbitPointCloud_apply (x₀ : B → X) (step : B → X → X) (k : ℕ) (μ : B)
    (i : Fin (k + 1)) : orbitPointCloud x₀ step k μ i = orbitIterate x₀ step μ i.1 := by
  rw [orbitPointCloud]

/-- Vietoris–Rips fibered filtration of discrete dynamical system orbits. -/
noncomputable def orbitVietorisRipsFiltration [TopologicalSpace B] [PseudoMetricSpace X]
    (x₀ : B → X) (step : B → X → X) (k : ℕ) : FiberedFiltration B (Fin (k + 1)) :=
  vietorisRipsFiberedFiltration (orbitPointCloud x₀ step k)

/-- Face-monotonicity of `orbitVietorisRipsFiltration` at every parameter `μ : B`. -/
theorem isFaceMonotone_orbitVietorisRipsFiltration [TopologicalSpace B] [PseudoMetricSpace X]
    (x₀ : B → X) (step : B → X → X) (k : ℕ) (μ : B) :
    (orbitVietorisRipsFiltration x₀ step k).complex μ |>.IsFaceMonotone
      ((orbitVietorisRipsFiltration x₀ step k).val μ) :=
  (orbitVietorisRipsFiltration x₀ step k).isFaceMonotone μ

/-- Continuity of `orbitVietorisRipsFiltration` when initial state `x₀` and update map `step`
are continuous. -/
theorem isContinuous_orbitVietorisRipsFiltration [TopologicalSpace B] [PseudoMetricSpace X]
    {x₀ : B → X} {step : B → X → X} (hx₀ : Continuous x₀)
    (hstep : Continuous (Function.uncurry step)) (k : ℕ) :
    (orbitVietorisRipsFiltration x₀ step k).IsContinuous := by
  have hiter : ∀ n : ℕ, Continuous fun μ ↦ orbitIterate x₀ step μ n := fun n ↦ by
    induction n with
    | zero =>
      exact (funext fun μ ↦ orbitIterate_zero x₀ step μ) ▸ hx₀
    | succ n ih =>
      exact (funext fun μ ↦ orbitIterate_succ x₀ step μ n) ▸
        hstep.comp (continuous_id.prodMk ih)
  exact isContinuous_vietorisRipsFiberedFiltration fun i ↦
    (funext fun μ ↦ orbitPointCloud_apply x₀ step k μ i) ▸ hiter i.1

end DynamicalOrbitExample

section KDESublevelExample
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel density estimate `ρ_h(v, t) = (k * h^d)⁻¹ ∑_j κ((v - x_j(t)) / h)` over base
parameters `(t, h) ∈ ℝ × Set.Ioi (0 : ℝ)`. -/
noncomputable def kdeWeight {k : ℕ} (d : ℕ) (κ : E → ℝ) (x : ℝ → Fin k → E)
    (th : ℝ × Set.Ioi (0 : ℝ)) (v : E) : ℝ :=
  (k : ℝ)⁻¹ * (th.2.1 ^ d)⁻¹ * ∑ j : Fin k, κ ((th.2.1)⁻¹ • (v - x th.1 j))

lemma kdeWeight_def {k : ℕ} (d : ℕ) (κ : E → ℝ) (x : ℝ → Fin k → E)
    (th : ℝ × Set.Ioi (0 : ℝ)) (v : E) :
    kdeWeight d κ x th v =
      (k : ℝ)⁻¹ * (th.2.1 ^ d)⁻¹ * ∑ j : Fin k, κ ((th.2.1)⁻¹ • (v - x th.1 j)) := by
  rw [kdeWeight]

private lemma continuous_finset_sum_real {B α : Type*} [TopologicalSpace B] (s : Finset α)
    {g : α → B → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous fun p ↦ ∑ a ∈ s, g a p := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have h_eq : (fun p ↦ ∑ x ∈ insert a t, g x p) = fun p ↦ g a p + ∑ x ∈ t, g x p :=
      funext fun _ ↦ Finset.sum_insert hat
    exact h_eq ▸ (hg a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- Continuity of `(t, h) ↦ kdeWeight d κ x (t, h) v` whenever `κ` and each trajectory
`t ↦ x t j` are continuous. -/
theorem continuous_kdeWeight {k : ℕ} (d : ℕ) {κ : E → ℝ} {x : ℝ → Fin k → E}
    (hκ : Continuous κ) (hx : ∀ j : Fin k, Continuous fun t ↦ x t j) (v : E) :
    Continuous fun th : ℝ × Set.Ioi (0 : ℝ) ↦ kdeWeight d κ x th v := by
  have hh : Continuous fun th : ℝ × Set.Ioi (0 : ℝ) ↦ th.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hne0 : ∀ th : ℝ × Set.Ioi (0 : ℝ), th.2.1 ≠ 0 := fun th ↦ ne_of_gt th.2.2
  have hpow_ne0 : ∀ th : ℝ × Set.Ioi (0 : ℝ), th.2.1 ^ d ≠ 0 :=
    fun th ↦ pow_ne_zero d (hne0 th)
  have hinv : Continuous fun th : ℝ × Set.Ioi (0 : ℝ) ↦ (th.2.1)⁻¹ := hh.inv₀ hne0
  have hpow_inv : Continuous fun th : ℝ × Set.Ioi (0 : ℝ) ↦ (th.2.1 ^ d)⁻¹ :=
    (hh.pow d).inv₀ hpow_ne0
  have hsum : Continuous fun th : ℝ × Set.Ioi (0 : ℝ) ↦
      ∑ j : Fin k, κ ((th.2.1)⁻¹ • (v - x th.1 j)) :=
    continuous_finset_sum_real Finset.univ fun j _ ↦
      hκ.comp (hinv.smul (continuous_const.sub ((hx j).comp continuous_fst)))
  have heq : (fun th : ℝ × Set.Ioi (0 : ℝ) ↦ kdeWeight d κ x th v) =
      fun th ↦ (k : ℝ)⁻¹ * (th.2.1 ^ d)⁻¹ * ∑ j : Fin k, κ ((th.2.1)⁻¹ • (v - x th.1 j)) :=
    funext fun th ↦ kdeWeight_def d κ x th v
  rw [heq]
  exact (continuous_const.fun_mul hpow_inv).fun_mul hsum

/-- Lower-star KDE density sublevel fibered filtration on a finite
triangulation `K` with vertex positions `pos : V → E`. -/
noncomputable def kdeLowerStarFiltration {k : ℕ} (d : ℕ) (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (pos : V → E) (κ : E → ℝ) (x : ℝ → Fin k → E) :
    FiberedFiltration (ℝ × Set.Ioi (0 : ℝ)) V :=
  lowerStarFiberedFiltration K hK fun th v ↦ kdeWeight d κ x th (pos v)

/-- Face-monotonicity of `kdeLowerStarFiltration` at every `(t, h) : ℝ × Set.Ioi (0 : ℝ)`. -/
theorem isFaceMonotone_kdeLowerStarFiltration {k : ℕ} (d : ℕ)
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (pos : V → E)
    (κ : E → ℝ) (x : ℝ → Fin k → E) (th : ℝ × Set.Ioi (0 : ℝ)) :
    (kdeLowerStarFiltration d K hK pos κ x).complex th |>.IsFaceMonotone
      ((kdeLowerStarFiltration d K hK pos κ x).val th) :=
  (kdeLowerStarFiltration d K hK pos κ x).isFaceMonotone th

private lemma continuous_finset_sup'_real {B α : Type*} [TopologicalSpace B] (s : Finset α)
    (hs : s.Nonempty) {g : α → B → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous fun p ↦ s.sup' hs (fun a ↦ g a p) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have h_eq : (fun p ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun x ↦ g x p)) =
        fun p ↦ max (g a p) (t.sup' ht (fun x ↦ g x p)) := funext fun _ ↦ Finset.sup'_cons ht _
    exact h_eq ▸ (hg a (Finset.mem_cons_self a t)).max
      (ih fun x hx ↦ hg x (Finset.mem_cons_of_mem hx))

private lemma lowerStarWeight_of_nonempty {V : Type*} (ρ : V → ℝ) {σ : Finset V}
    (hσ : σ.Nonempty) : lowerStarWeight ρ σ = σ.sup' hσ ρ := by
  classical
  have h1 : lowerStarWeight ρ σ = (σ.image ρ).max' (hσ.image ρ) := by
    change (if h : σ.Nonempty then (σ.image ρ).max' (h.image ρ) else 0) = _
    rw [dite_eq_left hσ]
  rw [h1]
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.sup'_le hσ _ fun v hv ↦ ?_)
  · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact Finset.le_sup' ρ hv
  · refine Finset.le_max' _ _ ?_
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

/-- Continuity of `kdeLowerStarFiltration` in `(t, h)` whenever `κ` and all trajectories
`x · j` are continuous. -/
theorem isContinuous_kdeLowerStarFiltration {k : ℕ} (d : ℕ)
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (pos : V → E)
    {κ : E → ℝ} {x : ℝ → Fin k → E} (hκ : Continuous κ)
    (hx : ∀ j : Fin k, Continuous fun t ↦ x t j) :
    (kdeLowerStarFiltration d K hK pos κ x).IsContinuous := by
  intro _ σ _
  by_cases hσ : σ.Nonempty
  · have heq : (fun th : ℝ × Set.Ioi (0 : ℝ) ↦
        (kdeLowerStarFiltration d K hK pos κ x).val th σ) =
        fun th ↦ σ.sup' hσ (fun v ↦ kdeWeight d κ x th (pos v)) := funext fun th ↦ by
      change lowerStarWeight (fun v ↦ kdeWeight d κ x th (pos v)) σ = _
      exact lowerStarWeight_of_nonempty _ hσ
    rw [heq]
    exact continuous_finset_sup'_real σ hσ fun v _ ↦ continuous_kdeWeight d hκ hx (pos v)
  · have heq : (fun th : ℝ × Set.Ioi (0 : ℝ) ↦
        (kdeLowerStarFiltration d K hK pos κ x).val th σ) = fun _ ↦ 0 := funext fun th ↦ by
      change lowerStarWeight (fun v ↦ kdeWeight d κ x th (pos v)) σ = 0
      exact dite_eq_right hσ
    exact heq ▸ continuous_const

/-- Sublevel characterization of `kdeLowerStarFiltration`: a nonempty
simplex `σ ∈ K` belongs to the `r`-sublevel at `(t, h)` iff `kdeWeight d κ x (t, h) (pos v) ≤ r`
for every vertex `v ∈ σ`. -/
theorem weightSublevel_kdeLowerStarFiltration_iff {k : ℕ} (d : ℕ)
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (pos : V → E)
    (κ : E → ℝ) (x : ℝ → Fin k → E) (th : ℝ × Set.Ioi (0 : ℝ)) (r : ℝ)
    {σ : Finset V} (hσ : σ.Nonempty) :
    σ ∈ ((kdeLowerStarFiltration d K hK pos κ x).complex th).weightSublevel
        ((kdeLowerStarFiltration d K hK pos κ x).isFaceMonotone th) r ↔
      σ ∈ K ∧ ∀ v ∈ σ, kdeWeight d κ x th (pos v) ≤ r := by
  rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff]
  change (σ ∈ K ∧ lowerStarWeight (fun v ↦ kdeWeight d κ x th (pos v)) σ ≤ r) ↔ _
  rw [lowerStarWeight_of_nonempty _ hσ, Finset.sup'_le_iff]

end KDESublevelExample

end Papers.arxiv_2210_05124

end

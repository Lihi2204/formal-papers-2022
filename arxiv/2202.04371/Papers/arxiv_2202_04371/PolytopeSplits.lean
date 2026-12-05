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
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.EarDecomposition

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Polyhedral Splits, Base-Hull Cube Geometry, Flat Faces, and Split Flacets

This module formalizes the polyhedral definitions and base-polytope face/affine-hull foundations
for split matroids in Euclidean space from Section 1 and Section 2 of Bérczi, Király, Schwarcz,
Yamaguchi, and Yokoi, *"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`),
following Joswig and Schröter (2017):

- **Polytope splits, split compatibility, and half-space split calculus**:
  `IsPolytopeSplit`, `splitHyperplane`, `IsSplitHyperplane`, and
  `AreCompatibleSplitHyperplanes`, built directly on `Convex.IsPolytope`, `Convex.IsFace`,
  `affineSpan ℝ`, and `intrinsicInterior ℝ`, together with half-space face, polytope, relative
  interior, and affine-span lemmas for continuous affine functionals.
- **Matroid base-hull cube, flat hyperplanes, flacets, split flacets, and split matroids**:
  working on the finite-dimensional coordinate space `M.E → ℝ` of `M.restrictSubtype M.E`, we
  define `ambientCube`, `baseHullCube`
  ($\mathrm{aff}(P(M)) \cap [0, 1]^{E(M)}$, coinciding with the hypersimplex $\Delta(r, E(M))$
  whenever $M$ is connected), `flatHyperplane`, `halfspaceLe`,
  `halfspaceGe`, `flatFace`, `IsFlacet`, `IsSplitFlacet`,
  `IsHypersimplexSplitFlacet`, and `IsSplitMatroid`.
- **Flat-face direct-sum decomposition, dimension formula, and affine hull**:
  we identify `flatFace M F` with the base polytope of the direct sum `(M ↾ F) ⊕ (M ／ F)`, deduce
  its affine dimension formula and the connectedness characterization of full-dimensionality, prove
  that `affineSpan ℝ P(M)` is cut out by the connected-component rank equations, and establish that
  `baseHullCube M = hypersimplex M.E M.rank` (and hence `IsSplitFlacet ↔ IsHypersimplexSplitFlacet`)
  on connected matroids.

## Main declarations

- `splitHyperplane`, `IsPolytopeSplit`, `IsSplitHyperplane`,
  `AreCompatibleSplitHyperplanes`, `IsPolytopeSplit.inter_nonempty`: polyhedral
  splits, split hyperplanes, relative-interior compatibility, and nonempty common walls.
- `isFace_inter_zero_of_nonpos`, `isPolytope_inter_nonpos`,
  `exists_mem_intrinsicInterior_eq_zero`, `coe_affineSpan_inter_eq_zero`: half-space
  face, polytope, relative-interior zero, and hyperplane affine-span lemmas.
- `ambientCube`, `baseHullCube`, `groundFinset`, `flatCoordLM`,
  `flatHyperplane`, `halfspaceLe`, `halfspaceGe`, `flatFace`,
  `IsFlacet`, `IsSplitFlacet`, `IsHypersimplexSplitFlacet`,
  `IsSplitMatroid`: matroid polytope hyperplanes, half-spaces, faces, flacets, split
  flacets, and split matroids.
- `restrictSubtypeIso`, `restrictSubtype_connected_iff`,
  `restrictSubtype_rank_eq`, `restrictSubtype_rk_eq`,
  `restrictSubtype_rk_groundFinset`, `isPolytope_basePolytope_restrictSubtype`,
  `mem_extremePoints_of_zero_one`, `extremePoints_basePolytope_eq`,
  `flatContinuousAffineMap`: ground-subtype isomorphism, rank transport, extreme points of
  base polytopes, and continuous affine rank functionals.
- `isFace_flatFace`, `restrict_contract_disjoint`,
  `isBase_restrict_disjointSum_contract`, `flatFace_eq_basePolytope_disjointSum`,
  `flatFace_eq_disjointSum`, `affineDim_flatFace_eq`,
  `basePolytopeDim_restrictSubtype_le_and_iff`: flat-face direct-sum structure and affine
  dimension characterizations.
- `connectedComponents_of_connected`, `connectedComponents_restrict_separator`,
  `coe_affineSpan_basePolytope_eq`,
  `mem_baseHullCube_iff_forall_connectedComponents`,
  `baseHullCube_eq_hypersimplex_of_connected`,
  `isSplitFlacet_iff_isHypersimplexSplitFlacet`: connected-component rank description of
  `affineSpan ℝ P(M)` and `baseHullCube M`, and coincidence with the hypersimplex on connected
  matroids.

## Source correspondence

In `split.tex`:

- Section 1 (polyhedral definitions of faces, facets, splits, split hyperplanes, compatible splits,
  the matroid base polytope $P(M)$, hypersimplex $\Delta(r, S)$, $F$-hyperplane $H(F)$, flat face
  $P(M) \cap H(F)$, flacets, split flacets, and split matroids via
  $\mathrm{aff}(P(M)) \cap [0, 1]^S$): `IsPolytopeSplit`, `splitHyperplane`,
  `IsSplitHyperplane`, `AreCompatibleSplitHyperplanes`, `ambientCube`,
  `baseHullCube`, `baseHullCube_eq_hypersimplex_of_connected`,
  `flatHyperplane`, `halfspaceLe`, `halfspaceGe`, `flatFace`,
  `IsFlacet`, `IsSplitFlacet`, `IsHypersimplexSplitFlacet`,
  `isSplitFlacet_iff_isHypersimplexSplitFlacet`, `IsSplitMatroid`.
- Section 2 (, polyhedral geometry of flat faces $P(M) \cap H(F)$, direct-sum
  identification with $P(M|F \oplus M/F)$, base-polytope dimension via connected components, and
  component rank equations for $\mathrm{aff}(P(M))$): `isFace_flatFace`,
  `flatFace_eq_basePolytope_disjointSum`, `flatFace_eq_disjointSum`,
  `affineDim_flatFace_eq`, `basePolytopeDim_restrictSubtype_le_and_iff`,
  `coe_affineSpan_basePolytope_eq`,
  `mem_baseHullCube_iff_forall_connectedComponents`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Filter Topology Convex Matroid

/-! ### 1. General Polytope Splits and Split Compatibility -/

section PolytopeSplitsDefs

variable {E : Type*}

/-- The **split hyperplane** (or split affine subspace) `affineSpan ℝ (P₁ ∩ P₂)` spanned by the
common wall `P₁ ∩ P₂` of two cells `P₁` and `P₂`. -/
def splitHyperplane [AddCommGroup E] [Module ℝ E] (P₁ P₂ : Set E) : AffineSubspace ℝ E :=
  affineSpan ℝ (P₁ ∩ P₂)

/-- Definitional unfolding of `splitHyperplane`. -/
theorem splitHyperplane_def [AddCommGroup E] [Module ℝ E] (P₁ P₂ : Set E) :
    splitHyperplane P₁ P₂ = affineSpan ℝ (P₁ ∩ P₂) := rfl

/-- Symmetry of `splitHyperplane` in the two cells. -/
theorem splitHyperplane_comm [AddCommGroup E] [Module ℝ E] (P₁ P₂ : Set E) :
    splitHyperplane P₁ P₂ = splitHyperplane P₂ P₁ := by
  rw [splitHyperplane_def, splitHyperplane_def, inter_comm]

/-- A **polytope split** of a convex polytope `P` into two maximal cells `P₁` and `P₂`: `P`, `P₁`,
and `P₂` are convex polytopes with `P₁ ⊂ P`, `P₂ ⊂ P`, and `P₁ ∪ P₂ = P`, no new vertices are
introduced (`Pᵢ.extremePoints ℝ ⊆ P.extremePoints ℝ`), and `P₁ ∩ P₂` is a face of both cells. -/
def IsPolytopeSplit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P P₁ P₂ : Set E) : Prop :=
  IsPolytope P ∧ IsPolytope P₁ ∧ IsPolytope P₂ ∧ P₁ ⊂ P ∧ P₂ ⊂ P ∧ P₁ ∪ P₂ = P ∧
    P₁.extremePoints ℝ ⊆ P.extremePoints ℝ ∧ P₂.extremePoints ℝ ⊆ P.extremePoints ℝ ∧
    IsFace P₁ (P₁ ∩ P₂) ∧ IsFace P₂ (P₁ ∩ P₂)

/-- Definitional unfolding of `IsPolytopeSplit`. -/
theorem isPolytopeSplit_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P P₁ P₂ : Set E) :
    IsPolytopeSplit P P₁ P₂ ↔
      IsPolytope P ∧ IsPolytope P₁ ∧ IsPolytope P₂ ∧ P₁ ⊂ P ∧ P₂ ⊂ P ∧ P₁ ∪ P₂ = P ∧
        P₁.extremePoints ℝ ⊆ P.extremePoints ℝ ∧ P₂.extremePoints ℝ ⊆ P.extremePoints ℝ ∧
        IsFace P₁ (P₁ ∩ P₂) ∧ IsFace P₂ (P₁ ∩ P₂) := Iff.rfl

@[simp, grind =] theorem isPolytopeSplit_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P P₁ P₂ : Set E} :
    IsPolytopeSplit P P₁ P₂ ↔
      IsPolytope P ∧ IsPolytope P₁ ∧ IsPolytope P₂ ∧ P₁ ⊂ P ∧ P₂ ⊂ P ∧ P₁ ∪ P₂ = P ∧
        P₁.extremePoints ℝ ⊆ P.extremePoints ℝ ∧ P₂.extremePoints ℝ ⊆ P.extremePoints ℝ ∧
        IsFace P₁ (P₁ ∩ P₂) ∧ IsFace P₂ (P₁ ∩ P₂) := Iff.rfl

/-- Symmetry of `IsPolytopeSplit` under swapping the two cells `P₁` and `P₂`. -/
theorem IsPolytopeSplit.symm [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P P₁ P₂ : Set E}
    (h : IsPolytopeSplit P P₁ P₂) : IsPolytopeSplit P P₂ P₁ := by
  obtain ⟨hP, hP₁, hP₂, hss₁, hss₂, hun, hext₁, hext₂, hf₁, hf₂⟩ := h
  exact ⟨hP, hP₂, hP₁, hss₂, hss₁, union_comm P₁ P₂ ▸ hun, hext₂, hext₁,
    inter_comm P₁ P₂ ▸ hf₂, inter_comm P₁ P₂ ▸ hf₁⟩

/-- An affine subspace `H` is a **split hyperplane** of `P` if `H = splitHyperplane P₁ P₂` for some
polytope split `(P₁, P₂)` of `P`. -/
def IsSplitHyperplane [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (H : AffineSubspace ℝ E) : Prop :=
  ∃ P₁ P₂, IsPolytopeSplit P P₁ P₂ ∧ H = splitHyperplane P₁ P₂

/-- Definitional unfolding of `IsSplitHyperplane`. -/
theorem isSplitHyperplane_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (H : AffineSubspace ℝ E) :
    IsSplitHyperplane P H ↔ ∃ P₁ P₂, IsPolytopeSplit P P₁ P₂ ∧ H = splitHyperplane P₁ P₂ := Iff.rfl

/-- Two affine subspaces `H₁` and `H₂` are **compatible** with respect to `P` if their intersection
does not meet the relative interior `intrinsicInterior ℝ P`. -/
def AreCompatibleSplitHyperplanes [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (H₁ H₂ : AffineSubspace ℝ E) : Prop :=
  Disjoint ((H₁ : Set E) ∩ (H₂ : Set E)) (intrinsicInterior ℝ P)

/-- Definitional unfolding of `AreCompatibleSplitHyperplanes`. -/
theorem areCompatibleSplitHyperplanes_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (H₁ H₂ : AffineSubspace ℝ E) :
    AreCompatibleSplitHyperplanes P H₁ H₂ =
      Disjoint ((H₁ : Set E) ∩ (H₂ : Set E)) (intrinsicInterior ℝ P) := rfl

@[simp, grind =] theorem areCompatibleSplitHyperplanes_iff [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P : Set E} {H₁ H₂ : AffineSubspace ℝ E} :
    AreCompatibleSplitHyperplanes P H₁ H₂ ↔
      Disjoint ((H₁ : Set E) ∩ (H₂ : Set E)) (intrinsicInterior ℝ P) := Iff.rfl

/-- Symmetry of `AreCompatibleSplitHyperplanes`. -/
theorem AreCompatibleSplitHyperplanes.symm [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {H₁ H₂ : AffineSubspace ℝ E} (h : AreCompatibleSplitHyperplanes P H₁ H₂) :
    AreCompatibleSplitHyperplanes P H₂ H₁ := by rwa [areCompatibleSplitHyperplanes_iff, inter_comm]

end PolytopeSplitsDefs

section NormedPolytopeSplits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every polytope split in a real normed space has a nonempty common wall `P₁ ∩ P₂`. -/
theorem IsPolytopeSplit.inter_nonempty {P P₁ P₂ : Set E} (h : IsPolytopeSplit P P₁ P₂) :
    (P₁ ∩ P₂).Nonempty := by
  obtain ⟨hP, hP₁, hP₂, hss₁, hss₂, hun, -, -, -, -⟩ := h
  obtain ⟨x, hxP, hx₂⟩ := exists_of_ssubset hss₂
  obtain ⟨y, hyP, hy₁⟩ := exists_of_ssubset hss₁
  have hx₁ : x ∈ P₁ := (hun ▸ hxP).resolve_right hx₂
  have hy₂ : y ∈ P₂ := (hun ▸ hyP).resolve_left hy₁
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcov : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' P₁ ∪ γ ⁻¹' P₂ := fun t ht ↦ by
    rw [← preimage_union, hun]
    exact hP.convex hxP hyP (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨t, -, ht₁, ht₂⟩ := (isPreconnected_closed_iff.mp isPreconnected_Icc)
    (γ ⁻¹' P₁) (γ ⁻¹' P₂)
    (hP₁.isCompact.isClosed.preimage hγcont) (hP₂.isCompact.isClosed.preimage hγcont) hcov
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx₁⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy₂⟩
  exact ⟨γ t, ht₁, ht₂⟩

/-- Intersecting a subset `Q` on which a continuous affine functional `g` is nonpositive with the
zero locus `{y | g y = 0}` yields a face of `Q`. -/
theorem isFace_inter_zero_of_nonpos {Q : Set E} (g : E →ᴬ[ℝ] ℝ) (hQ : ∀ y ∈ Q, g y ≤ 0) :
    IsFace Q (Q ∩ {y | g y = 0}) := by
  rw [isFace_def]
  rintro ⟨x₀, hx₀Q, hx₀0⟩
  change g x₀ = 0 at hx₀0
  refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have h1 := g.contLinear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at h1
    linarith
  ext y
  refine and_congr_right fun hyQ ↦ ⟨fun hy0 z hzQ ↦ ?_, fun hmax ↦ ?_⟩
  · change g y = 0 at hy0
    have hz := hQ z hzQ
    rw [hval z] at hz
    rw [hval y] at hy0
    linarith
  · change g y = 0
    have hy := hQ y hyQ
    have hx := hmax x₀ hx₀Q
    rw [hval x₀] at hx₀0
    rw [hval y] at hy ⊢
    linarith

section FiniteDimSplitCalculus

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, intersecting a convex polytope `P` with a closed
half-space `{x | g x ≤ 0}` of a continuous affine functional `g` yields a convex polytope. -/
theorem isPolytope_inter_nonpos {P : Set E} (hP : IsPolytope P) (g : E →ᴬ[ℝ] ℝ) :
    IsPolytope (P ∩ {x | g x ≤ 0}) := by
  rcases (P ∩ {x | g x ≤ 0}).eq_empty_or_nonempty with hemp | hne
  · exact hemp ▸ isPolytope_empty
  · have hPcp : IsCompactPolyhedron P :=
      isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne.mono inter_subset_left, hP⟩
    have hQcp : IsCompactPolyhedron (P ∩ {x | g x ≤ 0}) :=
      ⟨hne, hPcp.isCompact.inter_right (isClosed_le g.continuous continuous_const),
        hPcp.isConvexPolyhedron.inter (TauCeti.isConvexPolyhedron_setOf_le g)⟩
    exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hQcp).2

/-- In a finite-dimensional real normed space, if a continuous affine functional `g` takes both
strictly negative and strictly positive values on a convex set `P`, then `g` vanishes at some point
of `intrinsicInterior ℝ P`. -/
theorem exists_mem_intrinsicInterior_eq_zero {P : Set E} (hP : Convex ℝ P)
    (g : E →ᴬ[ℝ] ℝ) (hneg : ∃ x ∈ P, g x < 0) (hpos : ∃ x ∈ P, 0 < g x) :
    ∃ y ∈ intrinsicInterior ℝ P, g y = 0 := by
  obtain ⟨x₁, hx₁P, hx₁⟩ := hneg
  obtain ⟨x₂, hx₂P, hx₂⟩ := hpos
  have hPne : P.Nonempty := ⟨x₁, hx₁P⟩
  obtain ⟨q, hq⟩ := hPne.intrinsicInterior hP
  rcases lt_trichotomy (g q) 0 with hq_neg | hq_zero | hq_pos
  · let t : ℝ := (-g q) / (g x₂ - g q)
    have hden : 0 < g x₂ - g q := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(1 - t) • q + t • x₂,
      hP.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hq
        (subset_intrinsicClosure hx₂P)
        ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩, ?_⟩
    have hg1 := g.contLinear_apply_vsub ((1 - t) • q + t • x₂) q
    have hg2 := g.contLinear_apply_vsub x₂ q
    rw [show (1 - t) • q + t • x₂ -ᵥ q = t • (x₂ -ᵥ q) by
      simp only [vsub_eq_sub]; module, map_smul, smul_eq_mul, hg2] at hg1
    simp only [vsub_eq_sub] at hg1
    have hval : g ((1 - t) • q + t • x₂) = g q + t * (g x₂ - g q) := by linarith
    rw [hval]; dsimp [t]; field_simp; ring
  · exact ⟨q, hq, hq_zero⟩
  · let t : ℝ := g q / (g q - g x₁)
    have hden : 0 < g q - g x₁ := by linarith
    have ht0 : 0 < t := div_pos hq_pos hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(1 - t) • q + t • x₁,
      hP.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hq
        (subset_intrinsicClosure hx₁P)
        ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩, ?_⟩
    have hg1 := g.contLinear_apply_vsub ((1 - t) • q + t • x₁) q
    have hg2 := g.contLinear_apply_vsub x₁ q
    rw [show (1 - t) • q + t • x₁ -ᵥ q = t • (x₁ -ᵥ q) by
      simp only [vsub_eq_sub]; module, map_smul, smul_eq_mul, hg2] at hg1
    simp only [vsub_eq_sub] at hg1
    have hval : g ((1 - t) • q + t • x₁) = g q + t * (g x₁ - g q) := by linarith
    rw [hval]; dsimp [t]; field_simp; ring

/-- In a finite-dimensional real normed space, if a continuous affine functional `g` takes both
strictly negative and strictly positive values on a convex set `P`, then the affine span of
`P ∩ {x | g x = 0}` equals `(affineSpan ℝ P) ∩ {x | g x = 0}`. -/
theorem coe_affineSpan_inter_eq_zero {P : Set E} (hP : Convex ℝ P) (g : E →ᴬ[ℝ] ℝ)
    (hneg : ∃ x ∈ P, g x < 0) (hpos : ∃ x ∈ P, 0 < g x) :
    (affineSpan ℝ (P ∩ {x | g x = 0}) : Set E) =
      (affineSpan ℝ P : Set E) ∩ {x | g x = 0} := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    refine ⟨affineSpan_mono ℝ inter_subset_left hz, ?_⟩
    exact AffineMap.eqOn_affineSpan (f := g.toAffineMap) (g := AffineMap.const ℝ E (0 : ℝ))
      (s := P ∩ {x | g x = 0}) (fun _ hx ↦ hx.2) hz
  · rintro z ⟨hzA, hgz⟩
    change g z = 0 at hgz
    obtain ⟨y₀, hy₀int, hgy₀⟩ := exists_mem_intrinsicInterior_eq_zero hP g hneg hpos
    have hy₀P : y₀ ∈ P := intrinsicInterior_subset hy₀int
    have hy₀A : y₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P hy₀P
    obtain ⟨-, hev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.mp hy₀int
    have hcont : Continuous (fun ε : ℝ ↦ y₀ + ε • (z - y₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun ε : ℝ ↦ y₀ + ε • (z - y₀)) (𝓝[>] (0 : ℝ)) (𝓝 y₀) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, hε_pos, hε_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (htend.eventually hev)).exists
    have hε0 : (0 : ℝ) < ε := hε_pos
    have hyεA : y₀ + ε • (z - y₀) ∈ affineSpan ℝ P := by
      rw [show y₀ + ε • (z - y₀) = AffineMap.lineMap y₀ z ε by
        simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]]
      exact AffineMap.lineMap_mem ε hy₀A hzA
    have hyεP : y₀ + ε • (z - y₀) ∈ P := hε_mem hyεA
    have hgyε : g (y₀ + ε • (z - y₀)) = 0 := by
      have h1 := g.contLinear_apply_vsub (y₀ + ε • (z - y₀)) y₀
      have h2 := g.contLinear_apply_vsub z y₀
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, hgy₀] at h1 h2
      rw [hgz] at h2
      nlinarith
    have hz_line : z = AffineMap.lineMap y₀ (y₀ + ε • (z - y₀)) ε⁻¹ := by
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inv_smul_smul₀ hε0.ne', add_comm]
    rw [hz_line]
    exact AffineMap.lineMap_mem ε⁻¹
      (subset_affineSpan ℝ _ ⟨hy₀P, hgy₀⟩) (subset_affineSpan ℝ _ ⟨hyεP, hgyε⟩)

end FiniteDimSplitCalculus

end NormedPolytopeSplits

/-! ### 2. Matroid Base-Hull Cube, Flat Hyperplanes, Flacets, and Split Matroids -/

section PolyhedralDefs

variable {α : Type*}

/-- The unit hypercube `[0, 1]^{M.E}` in the ground-set coordinate space `M.E → ℝ`. -/
def ambientCube (M : Matroid α) : Set (M.E → ℝ) := {x | ∀ e, 0 ≤ x e ∧ x e ≤ 1}

/-- Definitional unfolding of `ambientCube`. -/
theorem ambientCube_def (M : Matroid α) : ambientCube M = {x | ∀ e, 0 ≤ x e ∧ x e ≤ 1} := rfl

@[simp, grind =] theorem mem_ambientCube_iff {M : Matroid α} {x : M.E → ℝ} :
    x ∈ ambientCube M ↔ ∀ e, 0 ≤ x e ∧ x e ≤ 1 := Iff.rfl

/-- The **base-hull cube** $\mathrm{aff}(P(M)) \cap [0, 1]^{E(M)}$ in `M.E → ℝ`, obtained by
intersecting the affine span of `(M.restrictSubtype M.E).basePolytope` with `ambientCube M`. -/
noncomputable def baseHullCube (M : Matroid α) : Set (M.E → ℝ) :=
  (affineSpan ℝ (M.restrictSubtype M.E).basePolytope : Set (M.E → ℝ)) ∩ ambientCube M

/-- Definitional unfolding of `baseHullCube`. -/
theorem baseHullCube_def (M : Matroid α) :
    baseHullCube M =
      (affineSpan ℝ (M.restrictSubtype M.E).basePolytope : Set (M.E → ℝ)) ∩ ambientCube M := rfl

@[simp, grind =] theorem mem_baseHullCube_iff {M : Matroid α} {x : M.E → ℝ} :
    x ∈ baseHullCube M ↔
      x ∈ affineSpan ℝ (M.restrictSubtype M.E).basePolytope ∧ ∀ e, 0 ≤ x e ∧ x e ≤ 1 := Iff.rfl

/-- The base polytope `(M.restrictSubtype M.E).basePolytope` is contained in `baseHullCube M`. -/
theorem basePolytope_subset_baseHullCube (M : Matroid α) :
    (M.restrictSubtype M.E).basePolytope ⊆ baseHullCube M := fun _ hx ↦
  ⟨subset_affineSpan ℝ _ hx, (mem_basePolytope_bounds hx).1⟩

/-- The finite set of ground-set subtype elements `{e : M.E | e.1 ∈ F}` of a finite matroid `M`. -/
noncomputable def groundFinset (M : Matroid α) [M.Finite] (F : Set α) : Finset M.E :=
  have _ : Finite M.E := M.ground_finite.to_subtype
  (Set.toFinite ((↑) ⁻¹' F : Set M.E)).toFinset

@[simp, grind =] lemma mem_groundFinset_iff {M : Matroid α} [M.Finite] {F : Set α} {e : M.E} :
    e ∈ groundFinset M F ↔ e.1 ∈ F := by simp [groundFinset]

/-- Linear functional summing coordinates over `groundFinset M F`. -/
noncomputable def flatCoordLM (M : Matroid α) [M.Finite] (F : Set α) : (M.E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ groundFinset M F, LinearMap.proj (R := ℝ) e

@[simp] lemma flatCoordLM_apply {M : Matroid α} [M.Finite] (F : Set α) (x : M.E → ℝ) :
    flatCoordLM M F x = ∑ e ∈ groundFinset M F, x e := by simp [flatCoordLM]

/-- The **flat hyperplane** $H(F) = \{x \in \mathbb{R}^{E(M)} \mid \sum_{e \in F} x_e = r_M(F)\}$
associated to a subset `F : Set α` in a finite matroid `M`. -/
noncomputable def flatHyperplane (M : Matroid α) [M.Finite] (F : Set α) :
    AffineSubspace ℝ (M.E → ℝ) :=
  (affineSpan ℝ {(M.rk F : ℝ)}).comap (flatCoordLM M F).toAffineMap

/-- Definitional unfolding of `flatHyperplane`. -/
theorem flatHyperplane_def (M : Matroid α) [M.Finite] (F : Set α) :
    flatHyperplane M F =
      (affineSpan ℝ {(M.rk F : ℝ)}).comap (flatCoordLM M F).toAffineMap := rfl

@[simp, grind =] theorem mem_flatHyperplane_iff {M : Matroid α} [M.Finite] {F : Set α}
    {x : M.E → ℝ} :
    x ∈ flatHyperplane M F ↔ ∑ e ∈ groundFinset M F, x e = (M.rk F : ℝ) := by
  rw [flatHyperplane_def, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton,
    LinearMap.coe_toAffineMap, flatCoordLM_apply]

/-- Under `[Fintype M.E]` and `[DecidablePred (· ∈ F)]`, membership in `flatHyperplane M F` is
equivalent to `∑ e : M.E, (if e.1 ∈ F then x e else 0) = (M.rk F : ℝ)`. -/
theorem mem_flatHyperplane_iff_sum (M : Matroid α) [M.Finite] [Fintype M.E]
    {F : Set α} [DecidablePred (· ∈ F)] {x : M.E → ℝ} :
    x ∈ flatHyperplane M F ↔ ∑ e : M.E, (if e.1 ∈ F then x e else 0) = (M.rk F : ℝ) := by
  rw [mem_flatHyperplane_iff, ← Finset.sum_filter,
    show Finset.univ.filter (fun e : M.E ↦ e.1 ∈ F) = groundFinset M F by ext e; simp]

/-- The lower rank half-space $\{x \in \mathbb{R}^{E(M)} \mid \sum_{e \in F} x_e \le r_M(F)\}$. -/
noncomputable def halfspaceLe (M : Matroid α) [M.Finite] (F : Set α) : Set (M.E → ℝ) :=
  {x | ∑ e ∈ groundFinset M F, x e ≤ (M.rk F : ℝ)}

/-- Definitional unfolding of `halfspaceLe`. -/
theorem halfspaceLe_def (M : Matroid α) [M.Finite] (F : Set α) :
    halfspaceLe M F = {x | ∑ e ∈ groundFinset M F, x e ≤ (M.rk F : ℝ)} := rfl

@[simp, grind =] theorem mem_halfspaceLe_iff {M : Matroid α} [M.Finite] {F : Set α}
    {x : M.E → ℝ} : x ∈ halfspaceLe M F ↔ ∑ e ∈ groundFinset M F, x e ≤ (M.rk F : ℝ) := Iff.rfl

/-- The upper rank half-space $\{x \in \mathbb{R}^{E(M)} \mid r_M(F) \le \sum_{e \in F} x_e\}$. -/
noncomputable def halfspaceGe (M : Matroid α) [M.Finite] (F : Set α) : Set (M.E → ℝ) :=
  {x | (M.rk F : ℝ) ≤ ∑ e ∈ groundFinset M F, x e}

/-- Definitional unfolding of `halfspaceGe`. -/
theorem halfspaceGe_def (M : Matroid α) [M.Finite] (F : Set α) :
    halfspaceGe M F = {x | (M.rk F : ℝ) ≤ ∑ e ∈ groundFinset M F, x e} := rfl

@[simp, grind =] theorem mem_halfspaceGe_iff {M : Matroid α} [M.Finite] {F : Set α}
    {x : M.E → ℝ} : x ∈ halfspaceGe M F ↔ (M.rk F : ℝ) ≤ ∑ e ∈ groundFinset M F, x e := Iff.rfl

/-- The **face defined by `F`** on the matroid base polytope:
$P(M) \cap H(F) = \{x \in P(M) \mid \sum_{e \in F} x_e = r_M(F)\}$. -/
noncomputable def flatFace (M : Matroid α) [M.Finite] (F : Set α) : Set (M.E → ℝ) :=
  (M.restrictSubtype M.E).basePolytope ∩ (flatHyperplane M F : Set (M.E → ℝ))

/-- Definitional unfolding of `flatFace`. -/
theorem flatFace_def (M : Matroid α) [M.Finite] (F : Set α) :
    flatFace M F =
      (M.restrictSubtype M.E).basePolytope ∩ (flatHyperplane M F : Set (M.E → ℝ)) := rfl

@[simp, grind =] theorem mem_flatFace_iff {M : Matroid α} [M.Finite] {F : Set α} {x : M.E → ℝ} :
    x ∈ flatFace M F ↔
      x ∈ (M.restrictSubtype M.E).basePolytope ∧ ∑ e ∈ groundFinset M F, x e = (M.rk F : ℝ) := by
  rw [flatFace_def, mem_inter_iff, SetLike.mem_coe, mem_flatHyperplane_iff]

/-- A flat `F` of a finite matroid `M` is a **flacet** if `flatFace M F` is a facet of
`(M.restrictSubtype M.E).basePolytope` and `F` is inclusionwise minimal among flats defining it. -/
def IsFlacet (M : Matroid α) [M.Finite] (F : Set α) : Prop :=
  M.IsFlat F ∧ IsFacet (M.restrictSubtype M.E).basePolytope (flatFace M F) ∧
    ∀ F', M.IsFlat F' → flatFace M F' = flatFace M F → F ⊆ F'

/-- Definitional unfolding of `IsFlacet`. -/
theorem isFlacet_def (M : Matroid α) [M.Finite] (F : Set α) :
    IsFlacet M F ↔ M.IsFlat F ∧
      IsFacet (M.restrictSubtype M.E).basePolytope (flatFace M F) ∧
      ∀ F', M.IsFlat F' → flatFace M F' = flatFace M F → F ⊆ F' := Iff.rfl

/-- Every flacet of `M` is a flat of `M`. -/
lemma IsFlacet.isFlat {M : Matroid α} [M.Finite] {F : Set α} (hF : IsFlacet M F) : M.IsFlat F :=
  hF.1

/-- The face `flatFace M F` of a flacet `F` is a facet of `(M.restrictSubtype M.E).basePolytope`. -/
lemma IsFlacet.isFacet {M : Matroid α} [M.Finite] {F : Set α} (hF : IsFlacet M F) :
    IsFacet (M.restrictSubtype M.E).basePolytope (flatFace M F) := hF.2.1

/-- Inclusionwise minimality of a flacet `F` among flats defining `flatFace M F`. -/
lemma IsFlacet.minimal {M : Matroid α} [M.Finite] {F F' : Set α} (hF : IsFlacet M F)
    (hF' : M.IsFlat F') (heq : flatFace M F' = flatFace M F) : F ⊆ F' := hF.2.2 F' hF' heq

/-- Every flacet of `M` is contained in `M.E`. -/
lemma IsFlacet.subset_ground {M : Matroid α} [M.Finite] {F : Set α} (hF : IsFlacet M F) :
    F ⊆ M.E := hF.isFlat.subset_ground

/-- A flacet `F` of a finite matroid `M` is a **split flacet** if `halfspaceLe M F` and
`halfspaceGe M F` induce a polytope split of `baseHullCube M`
($\mathrm{aff}(P(M)) \cap [0, 1]^{E(M)}$). -/
def IsSplitFlacet (M : Matroid α) [M.Finite] (F : Set α) : Prop :=
  IsFlacet M F ∧ IsPolytopeSplit (baseHullCube M)
    (baseHullCube M ∩ halfspaceLe M F) (baseHullCube M ∩ halfspaceGe M F)

/-- Definitional unfolding of `IsSplitFlacet`. -/
theorem isSplitFlacet_def (M : Matroid α) [M.Finite] (F : Set α) :
    IsSplitFlacet M F ↔ IsFlacet M F ∧ IsPolytopeSplit (baseHullCube M)
      (baseHullCube M ∩ halfspaceLe M F) (baseHullCube M ∩ halfspaceGe M F) := Iff.rfl

/-- Every split flacet of `M` is a flacet of `M`. -/
lemma IsSplitFlacet.isFlacet {M : Matroid α} [M.Finite] {F : Set α} (hF : IsSplitFlacet M F) :
    IsFlacet M F := hF.1

/-- Every split flacet induces a polytope split of `baseHullCube M`. -/
lemma IsSplitFlacet.isPolytopeSplit {M : Matroid α} [M.Finite] {F : Set α}
    (hF : IsSplitFlacet M F) : IsPolytopeSplit (baseHullCube M)
      (baseHullCube M ∩ halfspaceLe M F) (baseHullCube M ∩ halfspaceGe M F) := hF.2

/-- For any finite matroid `M` and subset `F`, the intersection of the two `F`-half-space cells in
`baseHullCube M` is `baseHullCube M ∩ flatHyperplane M F`. -/
lemma baseHullCube_halfspaceLe_inter_halfspaceGe (M : Matroid α) [M.Finite] (F : Set α) :
    (baseHullCube M ∩ halfspaceLe M F) ∩ (baseHullCube M ∩ halfspaceGe M F) =
      baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ)) := by
  ext x; simp only [mem_inter_iff, mem_halfspaceLe_iff, mem_halfspaceGe_iff, SetLike.mem_coe,
    mem_flatHyperplane_iff]
  exact ⟨fun ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩ ↦ ⟨hx, le_antisymm hle hge⟩,
    fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.le⟩, ⟨hx, heq.ge⟩⟩⟩

/-- For every split flacet `F`, `affineSpan ℝ (baseHullCube M ∩ flatHyperplane M F)` is a split
hyperplane of `baseHullCube M`. -/
lemma IsSplitFlacet.isSplitHyperplane {M : Matroid α} [M.Finite] {F : Set α}
    (hF : IsSplitFlacet M F) : IsSplitHyperplane (baseHullCube M)
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ)))) :=
  ⟨baseHullCube M ∩ halfspaceLe M F, baseHullCube M ∩ halfspaceGe M F, hF.isPolytopeSplit, by
    rw [splitHyperplane_def, baseHullCube_halfspaceLe_inter_halfspaceGe]⟩

/-- Direct hypersimplex split-flacet predicate when `[Fintype M.E]` is available: `F` is a flacet
whose `F`-half-spaces induce a polytope split of `hypersimplex M.E M.rank`. On connected matroids
this coincides literally with `IsSplitFlacet`. -/
def IsHypersimplexSplitFlacet (M : Matroid α) [M.Finite] [Fintype M.E] (F : Set α) : Prop :=
  IsFlacet M F ∧ IsPolytopeSplit (hypersimplex M.E M.rank)
    (hypersimplex M.E M.rank ∩ halfspaceLe M F) (hypersimplex M.E M.rank ∩ halfspaceGe M F)

/-- Definitional unfolding of `IsHypersimplexSplitFlacet`. -/
theorem isHypersimplexSplitFlacet_def (M : Matroid α) [M.Finite] [Fintype M.E] (F : Set α) :
    IsHypersimplexSplitFlacet M F ↔ IsFlacet M F ∧ IsPolytopeSplit (hypersimplex M.E M.rank)
      (hypersimplex M.E M.rank ∩ halfspaceLe M F)
      (hypersimplex M.E M.rank ∩ halfspaceGe M F) := Iff.rfl

/-- A matroid `M` is a **split matroid** if it is finite and any two distinct split flacets of `M`
define compatible split hyperplanes of `baseHullCube M`
($\mathrm{aff}(P(M)) \cap [0, 1]^{E(M)}$). -/
def IsSplitMatroid (M : Matroid α) : Prop :=
  ∃ (_ : M.Finite), ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G → F ≠ G →
    AreCompatibleSplitHyperplanes (baseHullCube M)
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))))

/-- Definitional unfolding of `IsSplitMatroid`. -/
theorem isSplitMatroid_def (M : Matroid α) :
    IsSplitMatroid M ↔ ∃ (_ : M.Finite), ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G → F ≠ G →
      AreCompatibleSplitHyperplanes (baseHullCube M)
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ)))) := Iff.rfl

/-- Every split matroid is finite. -/
lemma IsSplitMatroid.finite {M : Matroid α} (hM : IsSplitMatroid M) : M.Finite := hM.1

/-- Characterization of `IsSplitMatroid` on a finite matroid `M`. -/
theorem isSplitMatroid_iff {M : Matroid α} [hfin : M.Finite] :
    IsSplitMatroid M ↔ ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G → F ≠ G →
      AreCompatibleSplitHyperplanes (baseHullCube M)
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ)))) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hfin, h⟩⟩

end PolyhedralDefs

/-! ### 3. Flat Faces, Base-Hull Cube Geometry, Extreme Points, and Affine Hull -/

section BaseHullCubeAndFaces

variable {α : Type*}

/-- Canonical matroid isomorphism between `M` and `M.restrictSubtype M.E`. -/
def restrictSubtypeIso (M : Matroid α) : M.Iso (M.restrictSubtype M.E) :=
  let f : M.E ≃ (M.restrictSubtype M.E).E :=
    ⟨fun x ↦ ⟨x, by simp⟩, fun y ↦ y.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  Iso.ofForallIndep f fun I ↦ by
    rw [restrictSubtype_indep_iff,
      show ((↑) '' ((↑) '' (f '' I) : Set M.E) : Set α) = (↑) '' I by ext a; simp [f]]

/-- `M.restrictSubtype M.E` is connected if and only if `M` is connected. -/
lemma restrictSubtype_connected_iff (M : Matroid α) :
    (M.restrictSubtype M.E).Connected ↔ M.Connected := (restrictSubtypeIso M).connected_iff.symm

/-- `M.restrictSubtype M.E` has the same rank as `M`. -/
lemma restrictSubtype_rank_eq (M : Matroid α) :
    (M.restrictSubtype M.E).rank = M.rank := (restrictSubtypeIso M).rank_eq.symm

/-- For any subset `S : Set M.E` of a matroid `M`, the rank of `S` in
`M.restrictSubtype M.E` equals `M.rk ((↑) '' S)`. -/
lemma restrictSubtype_rk_eq (M : Matroid α) (S : Set M.E) :
    (M.restrictSubtype M.E).rk S = M.rk ((↑) '' S) := by
  obtain ⟨I, hI⟩ := (M.restrictSubtype M.E).exists_isBasis S (by simp)
  have hIM : M.IsBasis ((↑) '' I) ((↑) '' S) := restrictSubtype_ground_isBasis_iff.mp hI
  rw [hI.rk_eq_ncard, hIM.rk_eq_ncard, Set.ncard_image_of_injective I Subtype.val_injective]

/-- For any subset `F : Set α` and finite matroid `M`, the rank of `groundFinset M F` in
`M.restrictSubtype M.E` equals `M.rk F`. -/
lemma restrictSubtype_rk_groundFinset (M : Matroid α) [M.Finite] (F : Set α) :
    (M.restrictSubtype M.E).rk (groundFinset M F : Set M.E) = M.rk F := by
  rw [restrictSubtype_rk_eq,
    show ((↑) '' (groundFinset M F : Set M.E) : Set α) = F ∩ M.E by
      ext a; simp only [mem_image, Finset.mem_coe, mem_groundFinset_iff, mem_inter_iff,
        Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right],
    rk_inter_ground]

/-- For every finite matroid `M`, `(M.restrictSubtype M.E).basePolytope` is a convex polytope. -/
theorem isPolytope_basePolytope_restrictSubtype (M : Matroid α) [M.Finite] :
    IsPolytope (M.restrictSubtype M.E).basePolytope := by
  have _ : Finite M.E := M.ground_finite.to_subtype
  exact ⟨(Set.toFinite _).toFinset, by rw [Set.Finite.coe_toFinset, basePolytope_def]⟩

/-- Every `{0, 1}`-valued vector belonging to a subset `Q ⊆ [0, 1]^ι` is an extreme point of `Q`. -/
lemma mem_extremePoints_of_zero_one {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : ∀ x ∈ Q, ∀ i, 0 ≤ x i ∧ x i ≤ 1) {v : ι → ℝ} (hvQ : v ∈ Q)
    (hv01 : ∀ i, v i = 0 ∨ v i = 1) : v ∈ Q.extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hvQ, fun x hx y hy hvseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hvseg
  constructor <;> ext i <;>
    (have hc := congr_fun hcomb i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
     rcases hv01 i with hv0 | hv1
     · nlinarith [(hQ x hx i).1, (hQ y hy i).1]
     · nlinarith [(hQ x hx i).2, (hQ y hy i).2])

/-- On any index type `ι`, the extreme points of `N.basePolytope` are precisely the
characteristic vectors of the bases of `N`. -/
lemma extremePoints_basePolytope_eq {ι : Type*} (N : Matroid ι) :
    N.basePolytope.extremePoints ℝ = baseIndicator '' {B | N.IsBase B} := by
  refine Subset.antisymm (by rw [basePolytope_def]; exact extremePoints_convexHull_subset) ?_
  rintro _ ⟨B, hB, rfl⟩
  exact mem_extremePoints_of_zero_one (fun _ hx ↦ (mem_basePolytope_bounds hx).1)
    (baseIndicator_mem_basePolytope hB) fun i ↦ by
      by_cases hi : i ∈ B <;> simp [hi]

/-- Existence of the continuous affine functional `x ↦ ∑ e ∈ groundFinset M F, x e - M.rk F` on
`M.E → ℝ` for any subset `F` in a finite matroid `M`. -/
lemma flatContinuousAffineMap (M : Matroid α) [M.Finite] (F : Set α) :
    let _ : Fintype M.E := M.ground_finite.fintype
    ∃ g : (M.E → ℝ) →ᴬ[ℝ] ℝ, ∀ x, g x = ∑ e ∈ groundFinset M F, x e - (M.rk F : ℝ) := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let l : StrongDual ℝ (M.E → ℝ) := ∑ e ∈ groundFinset M F, ContinuousLinearMap.proj (R := ℝ) e
  exact ⟨{ toFun := fun x ↦ l x - (M.rk F : ℝ)
           linear := l.toLinearMap
           map_vadd' := fun p v ↦ by
             simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
           cont := l.continuous.sub continuous_const },
    fun x ↦ by simp [l]⟩

/-- For every finite matroid `M` and subset `F : Set α`, `flatFace M F` is a nonempty face of
`(M.restrictSubtype M.E).basePolytope`. -/
theorem isFace_flatFace (M : Matroid α) [M.Finite] (F : Set α) :
    IsFace (M.restrictSubtype M.E).basePolytope (flatFace M F) ∧
      (flatFace M F).Nonempty := by
  let _ : Fintype M.E := M.ground_finite.fintype
  obtain ⟨g, hg⟩ := flatContinuousAffineMap M F
  have hle : ∀ y ∈ (M.restrictSubtype M.E).basePolytope, g y ≤ 0 := fun y hy ↦ by
    rw [hg, sub_nonpos, ← restrictSubtype_rk_groundFinset]
    exact sum_subset_le_rk_of_mem_basePolytope (groundFinset M F) hy
  have hface_eq : flatFace M F = (M.restrictSubtype M.E).basePolytope ∩ {y | g y = 0} := by
    ext y; simp [mem_flatFace_iff, hg, sub_eq_zero]
  refine ⟨hface_eq ▸ isFace_inter_zero_of_nonpos g hle, ?_⟩
  obtain ⟨I, hI⟩ := M.exists_isBasis (F ∩ M.E) inter_subset_right
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  let B₀ : Set M.E := (↑) ⁻¹' B
  have hB₀_img : ((↑) '' B₀ : Set α) = B :=
    image_preimage_eq_iff.mpr (by simpa using hB.subset_ground)
  have hB₀ : (M.restrictSubtype M.E).IsBase B₀ :=
    restrictSubtype_ground_isBase_iff.mpr (hB₀_img ▸ hB)
  refine ⟨baseIndicator B₀, mem_flatFace_iff.mpr ⟨baseIndicator_mem_basePolytope hB₀, ?_⟩⟩
  rw [sum_baseIndicator_finset]
  have hcard : (B₀ ∩ (groundFinset M F : Set M.E)).ncard = (B ∩ F).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext a; simp only [mem_image, mem_inter_iff, Finset.mem_coe, mem_groundFinset_iff,
      Subtype.exists, exists_and_right, exists_eq_right, B₀, mem_preimage]
    exact ⟨fun ⟨⟨_, haB⟩, haF⟩ ↦ ⟨haB, haF⟩, fun ⟨haB, haF⟩ ↦ ⟨⟨hB.subset_ground haB, haB⟩, haF⟩⟩
  rw [hcard]; norm_cast
  have hle1 : M.rk F ≤ (B ∩ F).ncard := by
    rw [← rk_inter_ground, hI.rk_eq_ncard]
    exact ncard_le_ncard (subset_inter hIB (hI.subset.trans inter_subset_left))
      (M.set_finite _ (inter_subset_left.trans hB.subset_ground))
  have hle2 : (B ∩ F).ncard ≤ M.rk F := by
    rw [← (hB.indep.subset inter_subset_left).rk_eq_ncard]
    exact M.rk_mono inter_subset_right
  omega

private lemma ncard_inter_groundFinset_eq (M : Matroid α) [M.Finite]
    (B₀ : Set M.E) (F : Set α) :
    (B₀ ∩ (groundFinset M F : Set M.E)).ncard = (((↑) '' B₀) ∩ F).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext a
  simp only [mem_image, mem_inter_iff, Finset.mem_coe, mem_groundFinset_iff, Subtype.exists]
  exact ⟨fun ⟨b, hbM, ⟨hbB, hbF⟩, hba⟩ ↦ ⟨⟨b, hbM, hbB, hba⟩, hba ▸ hbF⟩,
    fun ⟨⟨b, hbM, hbB, hba⟩, haF⟩ ↦ ⟨b, hbM, ⟨hbB, hba.symm ▸ haF⟩, hba⟩⟩

/-- For any matroid `M` and subset `F`, the ground sets of `M ↾ F` and `M ／ F` are disjoint. -/
lemma restrict_contract_disjoint (M : Matroid α) (F : Set α) :
    Disjoint (M ↾ F).E (M ／ F).E := by
  rw [restrict_ground_eq, contract_ground]; exact disjoint_sdiff_right

/-- For `F ⊆ M.E` in a finite matroid `M`, the bases of `(M ↾ F) ⊕ (M ／ F)` are precisely the
bases `B` of `M` satisfying `(B ∩ F).ncard = M.rk F`. -/
lemma isBase_restrict_disjointSum_contract {M : Matroid α} [M.Finite] {F B : Set α}
    (hF : F ⊆ M.E) :
    ((M ↾ F).disjointSum (M ／ F) (restrict_contract_disjoint M F)).IsBase B ↔
      M.IsBase B ∧ (B ∩ F).ncard = M.rk F := by
  rw [disjointSum_isBase_iff, restrict_ground_eq, contract_ground, union_sdiff_cancel hF]
  have hcrk := M.contract_rk_add_rk_eq F (M.E \ F)
  rw [sdiff_union_of_subset hF, rk_ground, ← contract_ground, rk_ground] at hcrk
  refine ⟨fun ⟨hBF, hBC, hBE⟩ ↦ ?_, fun ⟨hB, hcard⟩ ↦ ?_⟩
  · have hbasis : M.IsBasis (B ∩ F) F := (isBase_restrict_iff hF).mp hBF
    have hsdiff : B ∩ (M.E \ F) = B \ F := by tauto_set
    rw [hsdiff] at hBC
    have hind : M.Indep B := by
      have h1 := (hbasis.contract_indep_sdiff_iff (J := B)).mp hBC.indep
      rwa [sdiff_union_inter] at h1
    have hBcard : B.ncard = M.rank := by
      have hsplit : (B \ F).ncard + (B ∩ F).ncard = B.ncard :=
        (ncard_union_eq disjoint_sdiff_inter (M.set_finite _ (sdiff_subset.trans hBE))
          (M.set_finite _ (inter_subset_left.trans hBE))).symm.trans
          (congr_arg Set.ncard (sdiff_union_inter B F))
      rw [hBC.ncard_eq_rank, ← hbasis.rk_eq_ncard] at hsplit
      omega
    obtain ⟨B', hB', hBB'⟩ := hind.exists_isBase_superset
    have hEq := eq_of_subset_of_ncard_le hBB' (by rw [hB'.ncard_eq_rank, hBcard])
      (M.set_finite B' hB'.subset_ground)
    exact ⟨hEq ▸ hB', hbasis.rk_eq_ncard.symm⟩
  · have hBE := hB.subset_ground
    have hBF_ind : (M ↾ F).Indep (B ∩ F) :=
      restrict_indep_iff.mpr ⟨hB.indep.subset inter_subset_left, inter_subset_right⟩
    obtain ⟨J, hJ, hBFJ⟩ := hBF_ind.exists_isBase_superset
    have hJrk : J.ncard = M.rk F := by
      rw [hJ.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
    have hJeq := eq_of_subset_of_ncard_le hBFJ (by rw [hJrk, hcard])
      (M.set_finite J (hJ.subset_ground.trans hF))
    have hBF_base : (M ↾ F).IsBase (B ∩ F) := hJeq ▸ hJ
    have hbasis : M.IsBasis (B ∩ F) F := (isBase_restrict_iff hF).mp hBF_base
    have hsdiff : B ∩ (M.E \ F) = B \ F := by tauto_set
    rw [hsdiff]
    have hBC_ind : (M ／ F).Indep (B \ F) :=
      (hbasis.contract_indep_sdiff_iff (J := B)).mpr (by rw [sdiff_union_inter]; exact hB.indep)
    obtain ⟨K, hK, hBCK⟩ := hBC_ind.exists_isBase_superset
    have hBsplit : (B \ F).ncard + (B ∩ F).ncard = B.ncard :=
      (ncard_union_eq disjoint_sdiff_inter (M.set_finite _ (sdiff_subset.trans hBE))
        (M.set_finite _ (inter_subset_left.trans hBE))).symm.trans
        (congr_arg Set.ncard (sdiff_union_inter B F))
    have hKeq := eq_of_subset_of_ncard_le hBCK
      (by have := hK.ncard_eq_rank; have := hB.ncard_eq_rank; omega)
      (M.set_finite K (hK.subset_ground.trans sdiff_subset))
    exact ⟨hBF_base, hKeq ▸ hK, hBE⟩

/-- For `F ⊆ M.E` in a finite matroid `M`, the face `flatFace M F` equals the base polytope of the
direct sum `((M ↾ F) ⊕ (M ／ F)).restrictSubtype M.E`. -/
lemma flatFace_eq_basePolytope_disjointSum (M : Matroid α) [M.Finite] {F : Set α}
    (hF : F ⊆ M.E) :
    flatFace M F =
      (((M ↾ F).disjointSum (M ／ F)
        (restrict_contract_disjoint M F)).restrictSubtype M.E).basePolytope := by
  let _ : Fintype M.E := M.ground_finite.fintype
  set N := (M ↾ F).disjointSum (M ／ F) (restrict_contract_disjoint M F)
  have hNE : N.E = M.E := by
    rw [disjointSum_ground_eq, restrict_ground_eq, contract_ground, union_sdiff_cancel hF]
  have hbase_iff : ∀ B₀ : Set M.E, (N.restrictSubtype M.E).IsBase B₀ ↔
      (M.restrictSubtype M.E).IsBase B₀ ∧ (((↑) '' B₀) ∩ F).ncard = M.rk F := fun B₀ ↦ by
    set S : Set α := (↑) '' B₀
    rw [restrictSubtype_isBase_iff, restrictSubtype_ground_isBase_iff]
    change N.IsBasis' S M.E ↔ M.IsBase S ∧ (S ∩ F).ncard = M.rk F
    rw [← hNE, isBasis'_iff_isBasis, isBasis_ground_iff, isBase_restrict_disjointSum_contract hF]
  have hP := isPolytope_basePolytope_restrictSubtype M
  have hface := (isFace_flatFace M F).1
  rw [hface.eq_convexHull_extremePoints hP, extremePoints_basePolytope_eq, basePolytope_def]
  congr 1; ext v; simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_flatFace_iff]
  constructor
  · rintro ⟨⟨B₀, hB₀, rfl⟩, -, hsum⟩
    rw [sum_baseIndicator_finset, ncard_inter_groundFinset_eq M B₀ F] at hsum
    exact ⟨B₀, (hbase_iff B₀).mpr ⟨hB₀, by exact_mod_cast hsum⟩, rfl⟩
  · rintro ⟨B₀, hB₀, rfl⟩
    rw [← baseIndicator_def B₀]
    obtain ⟨hBM, hsum⟩ := (hbase_iff B₀).mp hB₀
    exact ⟨⟨B₀, hBM, rfl⟩, baseIndicator_mem_basePolytope hBM,
      by rw [sum_baseIndicator_finset, ncard_inter_groundFinset_eq M B₀ F]; exact_mod_cast hsum⟩

private lemma mem_restrictSubtype_basePolytope_iff {N : Matroid α} {X : Set α}
    [DecidablePred (· ∈ X)] (hNX : N.E = X) (x : X → ℝ) :
    x ∈ (N.restrictSubtype X).basePolytope ↔
      (fun a : α ↦ if h : a ∈ X then x ⟨a, h⟩ else 0) ∈ N.basePolytope := by
  let emb : X ↪ α := Function.Embedding.subtype (· ∈ X)
  have hmap : (N.restrictSubtype X).mapEmbedding emb = N := by
    refine ext_indep (by simp [emb, hNX]) fun I hIE ↦ ?_
    have hIX : I ⊆ X := by simpa [emb] using hIE
    rw [mapEmbedding_indep_iff, restrictSubtype_indep_iff,
      show Subtype.val '' (emb ⁻¹' I) = I by
        ext a; simp only [mem_image, mem_preimage, emb, Embedding.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hIX ha, ha⟩⟩]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [emb] using hIX⟩⟩
  let y : α → ℝ := fun a ↦ if h : a ∈ X then x ⟨a, h⟩ else 0
  have h1 := basePolytope_mapEmbedding (N.restrictSubtype X) emb
  rw [hmap] at h1
  have hmem : y ∈ N.basePolytope ↔ (y ∘ emb) ∈ (N.restrictSubtype X).basePolytope ∧
      ∀ b ∉ Set.range emb, y b = 0 := by rw [h1]; rfl
  rw [hmem, show y ∘ emb = x by ext ⟨a, ha⟩; simp [y, emb, ha],
    and_iff_left fun b hb ↦ by simp [y, show b ∉ X from fun h ↦ hb ⟨⟨b, h⟩, rfl⟩]]

/-- **Direct-Sum Characterization of `flatFace`**: for `F ⊆ M.E` in a finite matroid `M`, a point
`x : M.E → ℝ` belongs to `flatFace M F` if and only if its restriction to `F` lies in the base
polytope of `M ↾ F` and its restriction to `M.E \ F` lies in the base polytope of `M ／ F`. -/
theorem flatFace_eq_disjointSum (M : Matroid α) [M.Finite] {F : Set α} (hF : F ⊆ M.E) :
    flatFace M F =
      {x : M.E → ℝ |
        (fun e : F ↦ x ⟨e.1, hF e.2⟩) ∈ ((M ↾ F).restrictSubtype F).basePolytope ∧
        (fun e : (M.E \ F : Set α) ↦ x ⟨e.1, e.2.1⟩) ∈
          ((M ／ F).restrictSubtype (M.E \ F)).basePolytope} := by
  classical
  rw [flatFace_eq_basePolytope_disjointSum M hF]
  set N := (M ↾ F).disjointSum (M ／ F) (restrict_contract_disjoint M F)
  have hNE : N.E = M.E := by
    rw [disjointSum_ground_eq, restrict_ground_eq, contract_ground, union_sdiff_cancel hF]
  ext x
  simp only [mem_ofPred_eq]
  rw [mem_restrictSubtype_basePolytope_iff hNE x, mem_basePolytope_disjointSum_iff,
    mem_restrictSubtype_basePolytope_iff (restrict_ground_eq (M := M) (R := F)),
    mem_restrictSubtype_basePolytope_iff (contract_ground M F)]
  simp only [restrict_ground_eq, contract_ground, union_sdiff_cancel hF]
  have h1 : Set.indicator F (fun a ↦ if h : a ∈ M.E then x ⟨a, h⟩ else 0) =
      fun a ↦ if h : a ∈ F then x ⟨a, hF h⟩ else 0 := by
    ext a
    by_cases ha : a ∈ F
    · simp [Set.indicator, ha, hF ha]
    · simp [Set.indicator, ha]
  have h2 : Set.indicator (M.E \ F) (fun a ↦ if h : a ∈ M.E then x ⟨a, h⟩ else 0) =
      fun a ↦ if h : a ∈ M.E \ F then x ⟨a, h.1⟩ else 0 := by
    ext a
    by_cases ha : a ∈ M.E \ F
    · simp [Set.indicator, ha, ha.1]
    · simp [Set.indicator, ha]
  rw [h1, h2, ← and_assoc]
  exact and_iff_left fun e he ↦ by simp [he]

/-- For `F ⊆ M.E` in a finite matroid `M`, the affine dimension of `flatFace M F` equals the sum of
the base-polytope dimensions of `(M ↾ F).restrictSubtype F` and
`(M ／ F).restrictSubtype (M.E \ F)`. -/
lemma affineDim_flatFace_eq (M : Matroid α) [M.Finite] {F : Set α} (hF : F ⊆ M.E) :
    affineDim (flatFace M F) =
      ((M ↾ F).restrictSubtype F).basePolytopeDim +
        ((M ／ F).restrictSubtype (M.E \ F)).basePolytopeDim := by
  have _ : Finite M.E := M.ground_finite.to_subtype
  have _ : Finite F := (M.set_finite F hF).to_subtype
  have _ : Finite (M.E \ F : Set α) := M.ground_finite.sdiff.to_subtype
  rw [flatFace_eq_basePolytope_disjointSum M hF, affineDim_def, ← basePolytopeDim_def]
  set N := (M ↾ F).disjointSum (M ／ F) (restrict_contract_disjoint M F)
  have hNE : N.E = M.E := by
    rw [disjointSum_ground_eq, restrict_ground_eq, contract_ground, union_sdiff_cancel hF]
  let fN : N.E ≃ (N.restrictSubtype M.E).E :=
    { toFun := fun x ↦ ⟨⟨x.1, hNE ▸ x.2⟩, by simp⟩
      invFun := fun y ↦ ⟨y.1.1, hNE.symm ▸ y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eN : N.Iso (N.restrictSubtype M.E) :=
    Iso.ofForallIndep fN fun I ↦ by
      rw [restrictSubtype_indep_iff, show ((↑) '' ((↑) '' (fN '' I) : Set M.E) : Set α) =
          (↑) '' I by
        ext a; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hxI, rfl⟩
        · rintro ⟨x, hxI, rfl⟩; exact ⟨(fN x).1, ⟨fN x, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩]
  let S₀ : Set M.E := (↑) ⁻¹' F
  have hS₀_img : eN.image F = S₀ := by
    ext ⟨a, haM⟩
    rw [Iso.image_def]
    simp only [eN, Iso.ofForallIndep_toEquiv, mem_image, mem_preimage, S₀]
    constructor
    · rintro ⟨y, ⟨x, hxF, rfl⟩, hy⟩
      have hax : x.1 = a := by simpa [fN] using congr_arg Subtype.val hy
      exact hax ▸ hxF
    · intro haF
      exact ⟨fN ⟨a, hNE.symm ▸ haM⟩, ⟨⟨a, hNE.symm ▸ haM⟩, haF, rfl⟩, Subtype.ext rfl⟩
  have hsepN : N.IsSeparator F := by
    have h1 := disjointSum_isSeparator_left (M ↾ F) (M ／ F) (restrict_contract_disjoint M F)
    rwa [restrict_ground_eq] at h1
  have hsep₀ : (N.restrictSubtype M.E).IsSeparator S₀ :=
    hS₀_img ▸ (eN.isSeparator_image_iff (hNE.symm ▸ hF)).mpr hsepN
  rw [basePolytopeDim_of_isSeparator hsep₀]
  have hN_indep : ∀ J : Set M.E, (N.restrictSubtype M.E).Indep J ↔ N.Indep ((↑) '' J) := fun J ↦ by
    rw [restrictSubtype_indep_iff]
  have hiso₁ : ((N.restrictSubtype M.E) ↾ S₀).Iso ((M ↾ F).restrictSubtype F) := by
    let f₁ : ((N.restrictSubtype M.E) ↾ S₀).E ≃ ((M ↾ F).restrictSubtype F).E :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, by simp⟩
        invFun := fun y ↦ ⟨⟨y.1.1, hF y.1.2⟩, y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Iso.ofForallIndep f₁ fun I ↦ ?_
    set A : Set α := (↑) '' ((↑) '' I : Set M.E)
    have hsubF : A ⊆ F := by rintro a ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact x.2
    have himg : ((↑) '' ((↑) '' (f₁ '' I) : Set F) : Set α) = A := by
      ext a; simp only [A, mem_image]
      constructor
      · rintro ⟨_, ⟨z, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨(f₁ x).1, ⟨f₁ x, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
    rw [restrict_indep_iff, hN_indep, restrictSubtype_indep_iff, himg,
      and_iff_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)]
    change N.Indep A ↔ (M ↾ F).Indep A
    conv_rhs => rw [← disjointSum_restrict_left (M ↾ F) (M ／ F) (restrict_contract_disjoint M F)]
    rw [restrict_indep_iff, restrict_ground_eq, and_iff_left hsubF]
  have hiso₂ : ((N.restrictSubtype M.E) ↾ ((N.restrictSubtype M.E).E \ S₀)).Iso
      ((M ／ F).restrictSubtype (M.E \ F)) := by
    let f₂ : ((N.restrictSubtype M.E) ↾ ((N.restrictSubtype M.E).E \ S₀)).E ≃
        ((M ／ F).restrictSubtype (M.E \ F)).E :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.1.2, x.2.2⟩, by simp⟩
        invFun := fun y ↦ ⟨⟨y.1.1, y.1.2.1⟩, by simp, y.1.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Iso.ofForallIndep f₂ fun I ↦ ?_
    set A : Set α := (↑) '' ((↑) '' I : Set M.E)
    have hsubC : A ⊆ M.E \ F := by rintro a ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact ⟨x.1.2, x.2.2⟩
    have himg : ((↑) '' ((↑) '' (f₂ '' I) : Set (M.E \ F : Set α)) : Set α) = A := by
      ext a; simp only [A, mem_image]
      constructor
      · rintro ⟨_, ⟨z, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨(f₂ x).1, ⟨f₂ x, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
    rw [restrict_indep_iff, hN_indep, restrictSubtype_indep_iff, himg,
      and_iff_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)]
    change N.Indep A ↔ (M ／ F).Indep A
    conv_rhs => rw [← disjointSum_restrict_right (M ↾ F) (M ／ F) (restrict_contract_disjoint M F)]
    rw [restrict_indep_iff, contract_ground, and_iff_left hsubC]
  rw [hiso₁.basePolytopeDim_eq, hiso₂.basePolytopeDim_eq]

/-- On a finite nonempty matroid `K` with `K.E.ncard ≤ n`, the dimension of
`(K.restrictSubtype K.E).basePolytope` is at most `K.E.ncard - 1`, with equality if and only if `K`
is connected. -/
lemma basePolytopeDim_restrictSubtype_le_and_iff :
    ∀ (n : ℕ) {K : Matroid α} [K.Finite], K.E.ncard ≤ n → K.E.Nonempty →
      (K.restrictSubtype K.E).basePolytopeDim ≤ K.E.ncard - 1 ∧
        ((K.restrictSubtype K.E).basePolytopeDim = K.E.ncard - 1 ↔ K.Connected)
  | 0, K, _, hn, hne => by
    have := (ncard_pos K.ground_finite).mpr hne; omega
  | n + 1, K, _, hn, hne => by
    have _ : Finite K.E := K.ground_finite.to_subtype
    by_cases hconn : K.Connected
    · have _ : (K.restrictSubtype K.E).Connected := (restrictSubtype_connected_iff K).mpr hconn
      have hdim : (K.restrictSubtype K.E).basePolytopeDim = K.E.ncard - 1 := by
        rw [basePolytopeDim_eq_card_sub_one_of_connected, restrictSubtype_ground, ncard_univ,
          Nat.card_coe_set_eq]
      exact ⟨hdim.le, iff_of_true hdim hconn⟩
    · have hnot := (connected_iff K).not.mp hconn
      push Not at hnot
      obtain ⟨S, hSsep, hSne, hSneE⟩ := hnot
      have hTne : (K.E \ S).Nonempty :=
        sdiff_nonempty.mpr fun hsub ↦ hSneE (Subset.antisymm hSsep.subset_ground hsub)
      have _ : (K ↾ S).Finite := ⟨K.set_finite S hSsep.subset_ground⟩
      have _ : (K ↾ (K.E \ S)).Finite := ⟨K.ground_finite.sdiff⟩
      have hcard_sum : S.ncard + (K.E \ S).ncard = K.E.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_right (K.set_finite S hSsep.subset_ground)
          K.ground_finite.sdiff, union_sdiff_cancel hSsep.subset_ground]
      have hSpos : 1 ≤ S.ncard := (ncard_pos (K.set_finite S hSsep.subset_ground)).mpr hSne
      have hTpos : 1 ≤ (K.E \ S).ncard := (ncard_pos K.ground_finite.sdiff).mpr hTne
      have ihS := basePolytopeDim_restrictSubtype_le_and_iff n (K := K ↾ S)
        (by rw [restrict_ground_eq]; omega) (by rwa [restrict_ground_eq])
      have ihT := basePolytopeDim_restrictSubtype_le_and_iff n (K := K ↾ (K.E \ S))
        (by rw [restrict_ground_eq]; omega) (by rwa [restrict_ground_eq])
      rw [restrict_ground_eq] at ihS ihT
      have hsplit : (K.restrictSubtype K.E).basePolytopeDim =
          ((K ↾ S).restrictSubtype S).basePolytopeDim +
            ((K ↾ (K.E \ S)).restrictSubtype (K.E \ S)).basePolytopeDim := by
        have h1 := affineDim_flatFace_eq K hSsep.subset_ground
        rw [← hSsep.delete_eq_contract, delete_eq_restrict] at h1
        have hfaceP : flatFace K S = (K.restrictSubtype K.E).basePolytope := by
          let _ : Fintype K.E := K.ground_finite.fintype
          ext x; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun hx ↦ ?_
          rw [← flatCoordLM_apply]
          refine basePolytope_linear_eq (flatCoordLM K S) (K.rk S : ℝ) (fun B₀ hB₀ ↦ ?_) hx
          rw [flatCoordLM_apply, sum_indicator_eq_ncard_inter,
            ncard_inter_groundFinset_eq K B₀ S]; norm_cast
          have hBM : K.IsBase ((↑) '' B₀) := restrictSubtype_ground_isBase_iff.mp hB₀
          have hN := hSsep.eq_disjointSum
          have hBM' : ((K ↾ S).disjointSum (K ↾ (K.E \ S)) disjoint_sdiff_right).IsBase
              ((↑) '' B₀) := hN ▸ hBM
          have hBS := (disjointSum_isBase_iff.mp hBM').1
          rw [restrict_ground_eq] at hBS
          rw [hBS.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
        rwa [hfaceP, affineDim_def, ← basePolytopeDim_def] at h1
      exact ⟨by omega, iff_of_false (by omega) hconn⟩

/-- Every connected finitary matroid `K` with nonempty ground set has `K.E` as its unique connected
component. -/
lemma connectedComponents_of_connected {K : Matroid α} [Finitary K] [K.Connected]
    (hne : K.E.Nonempty) : K.connectedComponents = {K.E} := by
  ext C; rw [mem_singleton_iff]; constructor
  · intro hC
    exact (isSeparator_of_mem_connectedComponents hC).eq_empty_or_eq_ground.resolve_left
      (nonempty_of_mem_connectedComponents hC).ne_empty
  · rintro rfl
    obtain ⟨e, he⟩ := hne
    rw [mem_connectedComponents_iff]
    exact ⟨e, he, Subset.antisymm (fun x hx ↦ ⟨hx, (connected_iff_forall_circuitRel.mp
      ‹K.Connected›) e he x hx⟩) fun _ hx ↦ hx.1⟩

/-- Restricting a matroid `K` to a separator `S` retains precisely the connected
components of `K` contained in `S`. -/
lemma connectedComponents_restrict_separator {K : Matroid α}
    {S : Set α} (hS : K.IsSeparator S) :
    (K ↾ S).connectedComponents = {C ∈ K.connectedComponents | C ⊆ S} := by
  ext C; simp only [mem_connectedComponents_iff, restrict_ground_eq, mem_ofPred_eq]
  have hrel : ∀ e ∈ S, ∀ f, (K ↾ S).CircuitRel e f ↔ K.CircuitRel e f := fun e heS f ↦ by
    refine ⟨fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ heq ▸ circuitRel_refl (hS.subset_ground heS))
      fun ⟨D, hD, heD, hfD⟩ ↦ ((restrict_isCircuit_iff hS.subset_ground).mp hD).1.circuitRel
        heD hfD, fun h ↦ ?_⟩
    rcases h with ⟨rfl, _⟩ | ⟨D, hD, heD, hfD⟩
    · exact circuitRel_refl heS
    · have hDS : D ⊆ S := (hS.subset_or_disjoint_of_isCircuit hD).resolve_right
        fun hdj ↦ hdj.notMem_of_mem_left heD heS
      exact (hD.isCircuit_restrict_of_subset hDS).circuitRel heD hfD
  constructor
  · rintro ⟨e, heS, rfl⟩
    have hEq : {f ∈ S | (K ↾ S).CircuitRel e f} = {f ∈ K.E | K.CircuitRel e f} := by
      ext f; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨hfS, hr⟩ ↦ ⟨hS.subset_ground hfS, (hrel e heS f).mp hr⟩,
        fun ⟨_, hr⟩ ↦ ⟨hS.mem_of_circuitRel heS hr, (hrel e heS f).mpr hr⟩⟩
    rw [hEq]
    exact ⟨⟨e, hS.subset_ground heS, rfl⟩, fun f hf ↦ hS.mem_of_circuitRel heS hf.2⟩
  · rintro ⟨⟨e, heE, rfl⟩, hsub⟩
    have heS : e ∈ S := hsub ⟨heE, circuitRel_refl heE⟩
    refine ⟨e, heS, Subset.antisymm (fun f hf ↦ ⟨hsub hf, (hrel e heS f).mpr hf.2⟩) ?_⟩
    exact fun f ⟨hfS, hr⟩ ↦ ⟨hS.subset_ground hfS, (hrel e heS f).mp hr⟩

private lemma mem_affineSpan_basePolytope_of_connected {M : Matroid α} [M.Finite]
    [M.Connected] (hEne : M.E.Nonempty) {x : M.E → ℝ}
    (hx : ∀ C ∈ M.connectedComponents, ∑ e ∈ groundFinset M C, x e = (M.rk C : ℝ)) :
    x ∈ affineSpan ℝ (M.restrictSubtype M.E).basePolytope := by
  let _ : Fintype M.E := M.ground_finite.fintype
  have hsumx : ∑ e : M.E, x e = (M.rank : ℝ) := by
    have hmemC : M.E ∈ M.connectedComponents := by
      rw [connectedComponents_of_connected (K := M) hEne]; exact mem_singleton M.E
    have hxE := hx M.E hmemC
    rwa [show groundFinset M M.E = Finset.univ by ext e; simp [e.2], rk_ground] at hxE
  obtain ⟨p₀, hp₀⟩ := basePolytope_nonempty (M.restrictSubtype M.E)
  have hsump₀ : ∑ e : M.E, p₀ e = (M.rank : ℝ) := by
    simpa [restrictSubtype_rank_eq] using sum_eq_rank_of_mem_basePolytope hp₀
  let φ : Module.Dual ℝ (M.E → ℝ) := ∑ e : M.E, LinearMap.proj (R := ℝ) e
  have hvs_le : vectorSpan ℝ (M.restrictSubtype M.E).basePolytope ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.sum_apply,
      LinearMap.proj_apply, Pi.sub_apply, Finset.sum_sub_distrib,
      sum_eq_rank_of_mem_basePolytope ha, sum_eq_rank_of_mem_basePolytope hb, sub_self]
  obtain ⟨e₀, he₀⟩ := hEne
  have hφne : φ ≠ 0 := fun h0 ↦ by
    classical
    have h1 : φ (Pi.single ⟨e₀, he₀⟩ 1) = 1 := by simp [φ]
    rw [h0] at h1; norm_num at h1
  have hker_dim := Module.Dual.finrank_ker_add_one_of_ne_zero hφne
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hker_dim
  have _ : (M.restrictSubtype M.E).Connected := (restrictSubtype_connected_iff M).mpr ‹_›
  have hvs_dim : Module.finrank ℝ (vectorSpan ℝ (M.restrictSubtype M.E).basePolytope) =
      M.E.ncard - 1 := by
    rw [← basePolytopeDim_def, basePolytopeDim_eq_card_sub_one_of_connected,
      restrictSubtype_ground, ncard_univ, Nat.card_coe_set_eq]
  have hvs_eq : vectorSpan ℝ (M.restrictSubtype M.E).basePolytope = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hvs_le (by omega)
  have hker_mem : x - p₀ ∈ LinearMap.ker φ := by
    simp [LinearMap.mem_ker, φ, Finset.sum_sub_distrib, hsumx, hsump₀]
  rw [← hvs_eq, ← direction_affineSpan] at hker_mem
  simpa [vadd_eq_add] using
    AffineSubspace.vadd_mem_of_mem_direction hker_mem (subset_affineSpan ℝ _ hp₀)

/-- For any finite matroid `M` with `M.E.ncard ≤ n`, the affine span of
`(M.restrictSubtype M.E).basePolytope` is cut out by the component rank equations
`∑ e ∈ groundFinset M C, x e = M.rk C` as `C` ranges over `M.connectedComponents`. -/
lemma coe_affineSpan_basePolytope_eq :
    ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      (affineSpan ℝ (M.restrictSubtype M.E).basePolytope : Set (M.E → ℝ)) =
        {x : M.E → ℝ | ∀ C ∈ M.connectedComponents,
          ∑ e ∈ groundFinset M C, x e = (M.rk C : ℝ)}
  | n, M, _, hn => by
    classical
    let _ : Fintype M.E := M.ground_finite.fintype
    refine Subset.antisymm ?_ ?_
    · intro x hx C hC
      rw [← flatCoordLM_apply]
      have hsep := isSeparator_of_mem_connectedComponents hC
      refine AffineMap.eqOn_affineSpan (f := (flatCoordLM M C).toAffineMap)
        (g := AffineMap.const ℝ (M.E → ℝ) (M.rk C : ℝ))
        (s := (M.restrictSubtype M.E).basePolytope) (fun y hy ↦ ?_) hx
      refine basePolytope_linear_eq (flatCoordLM M C) (M.rk C : ℝ) (fun B₀ hB₀ ↦ ?_) hy
      rw [flatCoordLM_apply, sum_indicator_eq_ncard_inter,
        ncard_inter_groundFinset_eq M B₀ C]; norm_cast
      have hBM : M.IsBase ((↑) '' B₀) := restrictSubtype_ground_isBase_iff.mp hB₀
      have hBM' : ((M ↾ C).disjointSum (M ↾ (M.E \ C)) disjoint_sdiff_right).IsBase
          ((↑) '' B₀) := hsep.eq_disjointSum ▸ hBM
      have hBC := (disjointSum_isBase_iff.mp hBM').1
      rw [restrict_ground_eq] at hBC
      rw [hBC.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
    · rcases M.E.eq_empty_or_nonempty with hE0 | hEne
      · intro x _
        have : IsEmpty M.E := ⟨fun ⟨a, ha⟩ ↦ by simp [hE0] at ha⟩
        obtain ⟨p₀, hp₀⟩ := basePolytope_nonempty (M.restrictSubtype M.E)
        exact Subsingleton.elim x p₀ ▸ subset_affineSpan ℝ _ hp₀
      · by_cases hconn : M.Connected
        · intro x hx
          exact mem_affineSpan_basePolytope_of_connected hEne hx
        · cases n with
          | zero => have := (ncard_pos M.ground_finite).mpr hEne; omega
          | succ m =>
            intro x hx
            have hnot := (connected_iff M).not.mp hconn
            push Not at hnot
            obtain ⟨S, hSsep, hSne, hSneE⟩ := hnot
            set T := M.E \ S
            have hTne : T.Nonempty :=
              sdiff_nonempty.mpr fun hsub ↦ hSneE (Subset.antisymm hSsep.subset_ground hsub)
            have _ : (M ↾ S).Finite := ⟨M.set_finite S hSsep.subset_ground⟩
            have _ : (M ↾ T).Finite := ⟨M.ground_finite.sdiff⟩
            have hcard_sum : S.ncard + T.ncard = M.E.ncard := by
              rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite S hSsep.subset_ground)
                M.ground_finite.sdiff, union_sdiff_cancel hSsep.subset_ground]
            have hSpos : 1 ≤ S.ncard := (ncard_pos (M.set_finite S hSsep.subset_ground)).mpr hSne
            have hTpos : 1 ≤ T.ncard := (ncard_pos M.ground_finite.sdiff).mpr hTne
            have ihS := coe_affineSpan_basePolytope_eq m (M ↾ S)
              (by rw [restrict_ground_eq]; omega)
            have ihT := coe_affineSpan_basePolytope_eq m (M ↾ T)
              (by rw [restrict_ground_eq]; omega)
            let xS : (M ↾ S).E → ℝ := fun e ↦ x ⟨e.1, hSsep.subset_ground e.2⟩
            let xT : (M ↾ T).E → ℝ := fun e ↦ x ⟨e.1, e.2.1⟩
            have hxS_aff : xS ∈ affineSpan ℝ ((M ↾ S).restrictSubtype (M ↾ S).E).basePolytope := by
              rw [← SetLike.mem_coe, ihS]
              intro C hC
              rw [connectedComponents_restrict_separator hSsep] at hC
              rw [restrict_rk_eq', inter_eq_self_of_subset_left hC.2, ← hx C hC.1]
              let embS : (M ↾ S).E ↪ M.E :=
                ⟨fun e ↦ ⟨e.1, hSsep.subset_ground e.2⟩,
                  fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
              have himg : (groundFinset (M ↾ S) C).map embS = groundFinset M C := by
                ext e; rw [Finset.mem_map, mem_groundFinset_iff]
                refine ⟨fun ⟨a, haC, hae⟩ ↦ ?_, fun heC ↦ ⟨⟨e.1, by
                    rw [restrict_ground_eq]; exact hC.2 heC⟩,
                  mem_groundFinset_iff.mpr heC, Subtype.ext rfl⟩⟩
                have ha1 : a.1 ∈ C := mem_groundFinset_iff.mp haC
                have hae1 : a.1 = e.1 := congr_arg Subtype.val hae
                exact hae1 ▸ ha1
              rw [← himg, Finset.sum_map]; rfl
            have hxT_aff : xT ∈ affineSpan ℝ ((M ↾ T).restrictSubtype (M ↾ T).E).basePolytope := by
              rw [← SetLike.mem_coe, ihT]
              intro C hC
              rw [connectedComponents_restrict_separator hSsep.compl] at hC
              rw [restrict_rk_eq', inter_eq_self_of_subset_left hC.2, ← hx C hC.1]
              let embT : (M ↾ T).E ↪ M.E :=
                ⟨fun e ↦ ⟨e.1, e.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
              have himg : (groundFinset (M ↾ T) C).map embT = groundFinset M C := by
                ext e; rw [Finset.mem_map, mem_groundFinset_iff]
                refine ⟨fun ⟨a, haC, hae⟩ ↦ ?_, fun heC ↦ ⟨⟨e.1, by
                    rw [restrict_ground_eq]; exact hC.2 heC⟩,
                  mem_groundFinset_iff.mpr heC, Subtype.ext rfl⟩⟩
                have ha1 : a.1 ∈ C := mem_groundFinset_iff.mp haC
                have hae1 : a.1 = e.1 := congr_arg Subtype.val hae
                exact hae1 ▸ ha1
              rw [← himg, Finset.sum_map]; rfl
            obtain ⟨pS, hpS⟩ := basePolytope_nonempty ((M ↾ S).restrictSubtype (M ↾ S).E)
            obtain ⟨pT, hpT⟩ := basePolytope_nonempty ((M ↾ T).restrictSubtype (M ↾ T).E)
            let glue : ((M ↾ S).E → ℝ) → ((M ↾ T).E → ℝ) → (M.E → ℝ) :=
              fun u v e ↦ if h : e.1 ∈ S then u ⟨e.1, by rwa [restrict_ground_eq]⟩
                else v ⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, h⟩⟩
            have hglue_mem : ∀ {u v}, u ∈ ((M ↾ S).restrictSubtype (M ↾ S).E).basePolytope →
                v ∈ ((M ↾ T).restrictSubtype (M ↾ T).E).basePolytope →
                glue u v ∈ (M.restrictSubtype M.E).basePolytope := fun {u v} hu hv ↦ by
              have hface := flatFace_eq_disjointSum M hSsep.subset_ground
              rw [← hSsep.delete_eq_contract, delete_eq_restrict] at hface
              have hmem : glue u v ∈ flatFace M S := by
                rw [hface]; refine ⟨?_, ?_⟩
                · rw [mem_restrictSubtype_basePolytope_iff (restrict_ground_eq (M := M) (R := S))]
                  have hu' := (mem_restrictSubtype_basePolytope_iff rfl u).mp hu
                  convert hu' using 1; ext a
                  by_cases ha : a ∈ S <;> simp [glue, ha]
                · rw [mem_restrictSubtype_basePolytope_iff (restrict_ground_eq (M := M) (R := T))]
                  have hv' := (mem_restrictSubtype_basePolytope_iff rfl v).mp hv
                  convert hv' using 1; ext a
                  by_cases ha : a ∈ T
                  · simp [glue, ha, ha.2]
                  · simp [ha]
              exact (mem_flatFace_iff.mp hmem).1
            let LS : ((M ↾ S).E → ℝ) →ᵃ[ℝ] (M.E → ℝ) :=
              { toFun := fun u ↦ glue u pT
                linear :=
                  { toFun := fun u ↦ glue u 0
                    map_add' := fun u₁ u₂ ↦ by
                      ext e; change glue (u₁ + u₂) 0 e = glue u₁ 0 e + glue u₂ 0 e
                      dsimp only [glue]; split_ifs with h
                      exacts [Pi.add_apply u₁ u₂ _, by rw [Pi.zero_apply, add_zero]]
                    map_smul' := fun c u ↦ by
                      ext e; change glue (c • u) 0 e = c * glue u 0 e
                      dsimp only [glue]; split_ifs with h
                      exacts [Pi.smul_apply c u _, by rw [Pi.zero_apply, mul_zero]] }
                map_vadd' := fun p u ↦ by
                  ext e; change glue (u + p) pT e = glue u 0 e + glue p pT e
                  dsimp only [glue]; split_ifs with h
                  exacts [Pi.add_apply u p _, by rw [Pi.zero_apply, zero_add]] }
            let LT : ((M ↾ T).E → ℝ) →ᵃ[ℝ] (M.E → ℝ) :=
              { toFun := fun v ↦ glue pS v
                linear :=
                  { toFun := fun v ↦ glue 0 v
                    map_add' := fun v₁ v₂ ↦ by
                      ext e; change glue 0 (v₁ + v₂) e = glue 0 v₁ e + glue 0 v₂ e
                      dsimp only [glue]; split_ifs with h
                      exacts [by rw [Pi.zero_apply, add_zero], Pi.add_apply v₁ v₂ _]
                    map_smul' := fun c v ↦ by
                      ext e; change glue 0 (c • v) e = c * glue 0 v e
                      dsimp only [glue]; split_ifs with h
                      exacts [by rw [Pi.zero_apply, mul_zero], Pi.smul_apply c v _] }
                map_vadd' := fun p v ↦ by
                  ext e; change glue pS (v + p) e = glue 0 v e + glue pS p e
                  dsimp only [glue]; split_ifs with h
                  exacts [by rw [Pi.zero_apply, zero_add], Pi.add_apply v p _] }
            have hLS_mem : glue xS pT ∈ affineSpan ℝ (M.restrictSubtype M.E).basePolytope := by
              have hmap : LS xS ∈ (affineSpan ℝ
                  ((M ↾ S).restrictSubtype (M ↾ S).E).basePolytope).map LS :=
                AffineSubspace.mem_map.mpr ⟨xS, hxS_aff, rfl⟩
              rw [AffineSubspace.map_span] at hmap
              exact affineSpan_mono ℝ (by rintro _ ⟨u, hu, rfl⟩; exact hglue_mem hu hpT) hmap
            have hLT_mem : glue pS xT ∈ affineSpan ℝ (M.restrictSubtype M.E).basePolytope := by
              have hmap : LT xT ∈ (affineSpan ℝ
                  ((M ↾ T).restrictSubtype (M ↾ T).E).basePolytope).map LT :=
                AffineSubspace.mem_map.mpr ⟨xT, hxT_aff, rfl⟩
              rw [AffineSubspace.map_span] at hmap
              exact affineSpan_mono ℝ (by rintro _ ⟨v, hv, rfl⟩; exact hglue_mem hpS hv) hmap
            have hp0_mem : glue pS pT ∈ affineSpan ℝ (M.restrictSubtype M.E).basePolytope :=
              subset_affineSpan ℝ _ (hglue_mem hpS hpT)
            have hx_eq : x = (glue xS pT -ᵥ glue pS pT) +ᵥ glue pS xT := by
              ext e; by_cases h : e.1 ∈ S <;> simp [glue, h, xS, xT, vsub_eq_sub, vadd_eq_add]
            rw [hx_eq]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (AffineSubspace.vsub_mem_direction hLS_mem hp0_mem) hLT_mem

/-- Component-sum characterization of `baseHullCube M` on any finite matroid `M`: a vector
`x : M.E → ℝ` lies in `baseHullCube M` if and only if `0 ≤ x e ≤ 1` for every `e` and
`∑ e ∈ groundFinset M C, x e = M.rk C` on every connected component `C ∈ M.connectedComponents`. -/
theorem mem_baseHullCube_iff_forall_connectedComponents {M : Matroid α} [M.Finite] {x : M.E → ℝ} :
    x ∈ baseHullCube M ↔ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ C ∈ M.connectedComponents, ∑ e ∈ groundFinset M C, x e = (M.rk C : ℝ) := by
  rw [mem_baseHullCube_iff, ← SetLike.mem_coe, coe_affineSpan_basePolytope_eq M.E.ncard M le_rfl,
    and_comm]; rfl

/-- On any connected matroid `M` with `[Fintype M.E]`, the base-hull cube `baseHullCube M`
coincides literally with the hypersimplex `hypersimplex M.E M.rank`. -/
theorem baseHullCube_eq_hypersimplex_of_connected (M : Matroid α) [Fintype M.E] [M.Connected] :
    baseHullCube M = hypersimplex M.E M.rank := by
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  ext x; rw [mem_baseHullCube_iff_forall_connectedComponents, mem_hypersimplex_iff]
  rcases M.E.eq_empty_or_nonempty with hE0 | hEne
  · have : IsEmpty M.E := ⟨fun ⟨a, ha⟩ ↦ by simp [hE0] at ha⟩
    have hrk0 : M.rank = 0 := by rw [← rk_ground, hE0, rk_empty]
    refine ⟨fun _ ↦ ⟨fun e ↦ isEmptyElim e, fun e ↦ isEmptyElim e, by simp [hrk0]⟩,
      fun _ ↦ ⟨fun e ↦ isEmptyElim e, fun C hC ↦ False.elim
        ((nonempty_of_mem_connectedComponents hC).ne_empty
          (eq_empty_of_subset (subset_ground_of_mem_connectedComponents hC) hE0))⟩⟩
  · rw [connectedComponents_of_connected (K := M) hEne]
    simp only [mem_singleton_iff, forall_eq, rk_ground,
      show groundFinset M M.E = Finset.univ by ext e; simp [e.2]]
    exact ⟨fun ⟨h01, hsum⟩ ↦ ⟨fun e ↦ (h01 e).1, fun e ↦ (h01 e).2, hsum⟩,
      fun ⟨h0, h1, hsum⟩ ↦ ⟨fun e ↦ ⟨h0 e, h1 e⟩, hsum⟩⟩

/-- On any finite connected matroid `M` with `[Fintype M.E]`, `IsSplitFlacet` and
`IsHypersimplexSplitFlacet` coincide literally. -/
theorem isSplitFlacet_iff_isHypersimplexSplitFlacet (M : Matroid α) [M.Finite] [Fintype M.E]
    [M.Connected] (F : Set α) : IsSplitFlacet M F ↔ IsHypersimplexSplitFlacet M F := by
  rw [isSplitFlacet_def, isHypersimplexSplitFlacet_def,
    baseHullCube_eq_hypersimplex_of_connected M]

end BaseHullCubeAndFaces

end Papers.arxiv_2202_04371

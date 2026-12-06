module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.KnotTheory.Reidemeister.DiagramCode
public import PaperLib.KnotTheory.Reidemeister.PolygonalEquivalence
public import PaperLib.KnotTheory.Reidemeister.PolygonalLink
public import PaperLib.KnotTheory.Reidemeister.ReidemeisterTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Polygon.AmbientIsotopy
public import TauCeti.Geometry.Polygon.RegularProjection
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence

/-!
# Polygonal Links, Regular Projections, and Reidemeister Invariance

This module formalizes Section 2.1 of Matthew Stevens, *Knots, Braids, and Knot Invariants*
(`arXiv:2202.06118v1`), together with the polygonal triangle unknot evaluation for the Jones
polynomial (`jonesPolynomialLink_trianglePolygonalKnot`). It develops polygonal curves, links,
and knots in `ℝ³` on the canonical `KnotTheory` carriers (`PaperLib.KnotTheory.Reidemeister.*`),
elementary Δ-deformations and link equivalence (together with ambient isotopy realization for
elementary deformations and polygonal knots), planar projections and regularity of link diagrams,
oriented polygonal links, and Reidemeister's theorem and Reidemeister-invariant descent to
`LinkEquiv` (including `jonesPolynomialLink`). Section 2.2 (`IsJonesInvariant` through
`jonesPolynomial_hopfLink`) now lives in `Papers.arxiv_2202_06118.JonesPolynomial`
(`Papers/arxiv_2202_06118/JonesPolynomial.lean`).

## Main declarations

- `Papers.arxiv_2202_06118.PolygonalCurve3D`, `Papers.arxiv_2202_06118.segment3D`,
  `Papers.arxiv_2202_06118.IsSimplePolygonalCurve`,
  `Papers.arxiv_2202_06118.trianglePolygonalCurve`: closed polygonal curves in `ℝ³`, line
  segments, simplicity, and a non-degenerate triangle witness.
- `Papers.arxiv_2202_06118.PolygonalLink`, `Papers.arxiv_2202_06118.PolygonalKnot`,
  `Papers.arxiv_2202_06118.polygonalKnotEquivSimplePolygon`,
  `Papers.arxiv_2202_06118.emptyPolygonalLink`: `m`-component polygonal links in `ℝ³`,
  equivalence between `1`-component polygonal links and `TauCeti.SimplePolygon`, and the empty
  link.
- `Papers.arxiv_2202_06118.IsDeltaExpansion`, `Papers.arxiv_2202_06118.IsElementaryDeformation`,
  `Papers.arxiv_2202_06118.LinkEquiv`: elementary Δ-deformations, their symmetry and ambient
  isotopy realization, combinatorial link equivalence, and ambient isotopy for polygonal knots.
- `Papers.arxiv_2202_06118.xyProjection`, `Papers.arxiv_2202_06118.IsRegularProjectionLink`,
  `Papers.arxiv_2202_06118.IsRegularLinkDiagram`,
  `Papers.arxiv_2202_06118.exists_regular_projection_direction`: planar `xy`-projection,
  regular link diagrams, and existence of regular projection directions in `ℝ³`.
- `Papers.arxiv_2202_06118.OrientedPolygonalKnot`,
  `Papers.arxiv_2202_06118.OrientedPolygonalLink`,
  `Papers.arxiv_2202_06118.reverseSimplePolygon`,
  `Papers.arxiv_2202_06118.linkEquiv_rotateComponent`,
  `Papers.arxiv_2202_06118.boundary_reverseComponent`: oriented polygonal knots and links,
  cyclic vertex relabelling preserving `LinkEquiv`, and orientation reversal preserving support.
- `Papers.arxiv_2202_06118.diagramOfRegular`,
  `Papers.arxiv_2202_06118.isPlanar_diagramOfRegular`,
  `Papers.arxiv_2202_06118.reidemeisterEquiv_diagramOfRegular_iff`,
  `Papers.arxiv_2202_06118.linkInvariantOfReidemeister`,
  `Papers.arxiv_2202_06118.jonesPolynomialLink`,
  `Papers.arxiv_2202_06118.jonesPolynomialLink_eq_of_linkEquiv`,
  `Papers.arxiv_2202_06118.trianglePolygonalKnot`,
  `Papers.arxiv_2202_06118.jonesPolynomialLink_trianglePolygonalKnot`: canonical regular-diagram
  extraction, unconditional Reidemeister equivalence (Theorem 2.8), descent of Reidemeister
  invariants and the Jones polynomial to `LinkEquiv`, and value `1` on the polygonal triangle
  unknot.

## Source correspondence

- Section 2.1 (`confusion.tex`, lines 523–644):
  - Definition 2.1: `PolygonalCurve3D`, `segment3D`, `IsSimplePolygonalCurve`,
    `trianglePolygonalCurve`, `isSimplePolygonalCurve_trianglePolygonalCurve`.
  - Definition 2.2: `PolygonalLink`, `PolygonalKnot`, `polygonalKnotEquivSimplePolygon`,
    `emptyPolygonalLink`.
  - Definition 2.3: `IsDeltaExpansion`, `isDeltaExpansion_triangle_inter_support`,
    `IsElementaryDeformation`, `isElementaryDeformation_symm`,
    `exists_ambientIsotopy_of_isElementaryDeformation`.
  - Definition 2.4: `LinkEquiv`, `linkEquiv_equivalence`,
    `linkEquiv_combinatoriallyEquivalent_of_knot`, `linkEquiv_exists_ambientIsotopy_knot`.
  - Definition 2.5: `xyProjection`, `xyProjection_eq_iff_projAlong`.
  - Definition 2.6: `IsRegularProjectionLink`, `IsRegularLinkDiagram`,
    `exists_regular_projection_direction`.
  - Definition 2.7: `OrientedPolygonalKnot`, `OrientedPolygonalLink`, `reverseSimplePolygon`,
    `linkEquiv_rotateComponent`, `boundary_reverseComponent`, `boundaryParam_reverseComponent`.
  - Theorem 2.8 (Reidemeister's Theorem): `diagramOfRegular`, `isPlanar_diagramOfRegular`,
    `diagramOfRegular_componentCount`, `reidemeisterEquiv_diagramOfRegular_iff`,
    `jonesPolynomial_eq_of_reidemeisterEquiv`, `componentCount_eq_of_reidemeisterEquiv`,
    `linkInvariantOfReidemeister`, `linkInvariantOfReidemeister_eq_diagramOfRegular`,
    `linkInvariantOfReidemeister_eq_of_linkEquiv`, `jonesPolynomialLink`,
    `jonesPolynomialLink_eq_diagramOfRegular`, `jonesPolynomialLink_eq_of_linkEquiv`.
  - Polygonal unknot witness (Definition 2.9(ii)): `trianglePolygonalKnot`,
    `jonesPolynomialLink_trianglePolygonalKnot`.
- Section 2.2 (`confusion.tex`, lines 645–726): moved to `JonesPolynomial.lean`
  (`Papers.arxiv_2202_06118.JonesPolynomial`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open Set Function AffineMap LaurentPolynomial Module TauCeti

/-! ### Section 2.1: Polygonal Curves, Links, and Knots in `ℝ³` -/

/-- A closed polygonal curve with `n` vertices in three-dimensional Euclidean space `ℝ³`. -/
abbrev PolygonalCurve3D (n : ℕ) :=
  Polygon (EuclideanSpace ℝ (Fin 3)) n

/-- The closed linear line segment `[p, q]` joining two points `p, q ∈ ℝ³`. -/
def segment3D (p q : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  affineSegment ℝ p q

/-- Defining equation for `segment3D`. -/
theorem segment3D_def (p q : EuclideanSpace ℝ (Fin 3)) :
    segment3D p q = affineSegment ℝ p q :=
  (rfl)

/-- A closed polygonal curve in `ℝ³` is **simple** when its edges are nondegenerate and distinct
edges meet only at the common vertex of consecutive edges. -/
abbrev IsSimplePolygonalCurve {n : ℕ} (poly : PolygonalCurve3D n) : Prop :=
  poly.IsSimple ℝ

private def stdVertex0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![0, 0, 0] : Fin 3 → ℝ)

private def stdVertex1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)

private def stdVertex2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)

private lemma affineIndependent_standardTriangle3D :
    AffineIndependent ℝ (![stdVertex0, stdVertex1, stdVertex2] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    (![stdVertex0, stdVertex1, stdVertex2] : Fin 3 → EuclideanSpace ℝ (Fin 3)) (0 : Fin 3),
    Fintype.linearIndependent_iff]
  intro g hg ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · have hg' := congrArg (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) hg
    rw [map_sum, map_zero] at hg'
    have h0 := congrFun hg' 0
    rw [Finset.sum_apply, Pi.zero_apply] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hsum :
        (∑ x : { x : Fin 3 // x ≠ 0 },
          (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
            (g x • ((![stdVertex0, stdVertex1, stdVertex2] :
              Fin 3 → EuclideanSpace ℝ (Fin 3)) x.1 -ᵥ stdVertex0))) 0) =
        g ⟨1, hi⟩ := by
      rw [Finset.sum_eq_single ⟨1, hi⟩]
      · simp [stdVertex0, stdVertex1]
      · rintro ⟨j, hj⟩ - hne
        fin_cases j
        · exact absurd rfl hj
        · exact absurd rfl hne
        · simp [stdVertex0, stdVertex2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h0
    exact h0
  · have hg' := congrArg (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) hg
    rw [map_sum, map_zero] at hg'
    have h1 := congrFun hg' 1
    rw [Finset.sum_apply, Pi.zero_apply] at h1
    simp only [Matrix.cons_val_zero] at h1
    have hsum :
        (∑ x : { x : Fin 3 // x ≠ 0 },
          (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
            (g x • ((![stdVertex0, stdVertex1, stdVertex2] :
              Fin 3 → EuclideanSpace ℝ (Fin 3)) x.1 -ᵥ stdVertex0))) 1) =
        g ⟨2, hi⟩ := by
      rw [Finset.sum_eq_single ⟨2, hi⟩]
      · simp [stdVertex0, stdVertex2]
      · rintro ⟨j, hj⟩ - hne
        fin_cases j
        · exact absurd rfl hj
        · simp [stdVertex0, stdVertex1]
        · exact absurd rfl hne
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h1
    exact h1

/-- The standard non-degenerate triangle in `ℝ³` with vertices `(0, 0, 0)`, `(1, 0, 0)`, and
`(0, 1, 0)`. -/
def standardTriangle3D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨![stdVertex0, stdVertex1, stdVertex2], affineIndependent_standardTriangle3D⟩

/-- A three-vertex polygonal unknot in `ℝ³` formed by the edges of `standardTriangle3D`. -/
def trianglePolygonalCurve : PolygonalCurve3D 3 :=
  standardTriangle3D.toPolygon

/-- `trianglePolygonalCurve` is a simple closed polygonal curve in `ℝ³`. -/
theorem isSimplePolygonalCurve_trianglePolygonalCurve :
    IsSimplePolygonalCurve trianglePolygonalCurve :=
  standardTriangle3D.toPolygon_isSimple

/-- A **polygonal link** with `m` components in `ℝ³`, instantiated on the canonical
`KnotTheory.PolygonalLink` carrier. -/
abbrev PolygonalLink (m : ℕ) :=
  KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) m

/-- Defining union for `KnotTheory.PolygonalLink.support` in `ℝ³`. -/
theorem polygonalLink_support_def {m : ℕ} (L : PolygonalLink m) :
    L.support = ⋃ i : Fin m, (L.component i).toPolygon.boundary ℝ :=
  L.support_def

/-- A **polygonal knot** in `ℝ³` is a polygonal link with one component. -/
abbrev PolygonalKnot :=
  KnotTheory.PolygonalKnot ℝ (EuclideanSpace ℝ (Fin 3))

/-- Polygonal knots (`PolygonalKnot`) are canonically equivalent to simple polygons in `ℝ³`. -/
abbrev polygonalKnotEquivSimplePolygon :
    PolygonalKnot ≃ TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)) :=
  KnotTheory.polygonalKnotEquivSimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))

/-- Evaluating `polygonalKnotEquivSimplePolygon` extracts the single component `K.component 0`. -/
theorem polygonalKnotEquivSimplePolygon_apply (K : PolygonalKnot) :
    polygonalKnotEquivSimplePolygon K = K.component 0 :=
  KnotTheory.polygonalKnotEquivSimplePolygon_apply K

/-- The unique component of `polygonalKnotEquivSimplePolygon.symm p` is `p`. -/
theorem polygonalKnotEquivSimplePolygon_symm_component
    (p : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 1) :
    (polygonalKnotEquivSimplePolygon.symm p).component i = p :=
  KnotTheory.polygonalKnotEquivSimplePolygon_symm_component p i

/-- The empty polygonal link in `ℝ³` with `0` components. -/
abbrev emptyPolygonalLink : PolygonalLink 0 :=
  KnotTheory.emptyPolygonalLink ℝ (EuclideanSpace ℝ (Fin 3))

/-! ### Elementary Deformations and Link Equivalence -/

/-- One-step Δ-expansion between `m`-component polygonal links in `ℝ³`. -/
abbrev IsDeltaExpansion {m : ℕ} (K J : PolygonalLink m) : Prop :=
  KnotTheory.IsDeltaExpansion K J

/-- In a one-step Δ-expansion, the triangle spanned by the new vertex and the replaced edge meets
the entire polygonal link `K` exclusively along the replaced edge. -/
theorem isDeltaExpansion_triangle_inter_support {m : ℕ} {K J : PolygonalLink m}
    (h : IsDeltaExpansion K J) :
    ∃ (i₀ : Fin m) (idx : Fin (K.component i₀).numVertices) (p₀ : EuclideanSpace ℝ (Fin 3))
      (hΔ : (K.component i₀).toPolygon.IsDeltaMove ℝ idx p₀),
      hΔ.triangle.closedInterior ∩ K.support = (K.component i₀).toPolygon.edgeSet ℝ idx :=
  KnotTheory.IsDeltaExpansion.triangle_inter_support h

/-- Elementary deformation of `m`-component polygonal links in `ℝ³`. -/
abbrev IsElementaryDeformation {m : ℕ} (K J : PolygonalLink m) : Prop :=
  KnotTheory.IsElementaryDeformation K J

/-- Elementary deformation of polygonal links is symmetric. -/
theorem isElementaryDeformation_symm {m : ℕ} {K J : PolygonalLink m}
    (h : IsElementaryDeformation K J) : IsElementaryDeformation J K :=
  KnotTheory.IsElementaryDeformation.symm h

/-- Every elementary deformation between `m`-component polygonal links is realized on the moved
component by an ambient isotopy of `ℝ³`, leaving all other components fixed. -/
theorem exists_ambientIsotopy_of_isElementaryDeformation {m : ℕ} {K J : PolygonalLink m}
    (h : IsElementaryDeformation K J) :
    ∃ (i₀ : Fin m) (Φ : TauCeti.AmbientIsotopy (EuclideanSpace ℝ (Fin 3))),
      (∀ j ≠ i₀, J.component j = K.component j) ∧
      Φ.final '' (K.component i₀).toPolygon.boundary ℝ =
        (J.component i₀).toPolygon.boundary ℝ :=
  KnotTheory.IsElementaryDeformation.exists_ambientIsotopy h

/-- Equivalence of `m`-component polygonal links in `ℝ³`, generated by elementary
Δ-deformations, cyclic vertex rotations, and component permutations. -/
abbrev LinkEquiv {m : ℕ} (K J : PolygonalLink m) : Prop :=
  KnotTheory.LinkEquiv K J

/-- `LinkEquiv` is an equivalence relation on `m`-component polygonal links. -/
theorem linkEquiv_equivalence (m : ℕ) : Equivalence (LinkEquiv (m := m)) :=
  KnotTheory.LinkEquiv.equivalence m

/-- Equivalent polygonal knots (`m = 1`) have combinatorially equivalent underlying simple
polygons. -/
theorem linkEquiv_combinatoriallyEquivalent_of_knot {K J : PolygonalKnot} (h : LinkEquiv K J) :
    TauCeti.SimplePolygon.CombinatoriallyEquivalent (K.component 0) (J.component 0) :=
  KnotTheory.LinkEquiv.combinatoriallyEquivalent_of_knot h

/-- Equivalent polygonal knots in `ℝ³` are ambient isotopic. -/
theorem linkEquiv_exists_ambientIsotopy_knot {K J : PolygonalKnot} (h : LinkEquiv K J) :
    ∃ Φ : TauCeti.AmbientIsotopy (EuclideanSpace ℝ (Fin 3)),
      Φ.final '' (K.component 0).toPolygon.boundary ℝ = (J.component 0).toPolygon.boundary ℝ :=
  KnotTheory.LinkEquiv.exists_ambientIsotopy_knot h

/-! ### Planar Projections, Regular Link Diagrams, and Orientations -/

private def xyProjectionLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 fun i : Fin 2 ↦ p i.castSucc
  map_add' p q := by
    ext i
    simp
  map_smul' r p := by
    ext i
    simp

/-- The standard orthogonal projection `π : ℝ³ → ℝ²` sending `(x, y, z) ↦ (x, y)`. -/
def xyProjection : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  xyProjectionLinear.toAffineMap

/-- Coordinate evaluation of `xyProjection`. -/
@[simp]
theorem xyProjection_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    xyProjection p i = p i.castSucc :=
  (rfl)

/-- Two points of `ℝ³` have the same `xyProjection` if and only if they lie on the same vertical
line parallel to `(0, 0, 1)`, i.e. have the same image under `Polygon.projAlong`. -/
theorem xyProjection_eq_iff_projAlong (x y : EuclideanSpace ℝ (Fin 3)) :
    xyProjection x = xyProjection y ↔
      Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1) x =
        Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1) y := by
  rw [Polygon.projAlong_eq_projAlong_iff]
  constructor
  · intro h
    refine ⟨x 2 - y 2, ?_⟩
    ext j
    fin_cases j
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [xyProjection_apply, Fin.castSucc_zero] at h0
      simp [h0]
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp only [xyProjection_apply, Fin.castSucc_one] at h1
      simp [h1]
    · simp
  · rintro ⟨a, ha⟩
    ext i
    fin_cases i
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ha
      have hsingle0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 :=
        Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2) (1 : ℝ)
      simp only [PiLp.smul_apply, hsingle0, smul_zero, vsub_eq_sub, PiLp.sub_apply] at h0
      change x 0 = y 0
      linarith
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ha
      have hsingle1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 :=
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2) (1 : ℝ)
      simp only [PiLp.smul_apply, hsingle1, smul_zero, vsub_eq_sub, PiLp.sub_apply] at h1
      change x 1 = y 1
      linarith

/-- Regularity predicate for a projection `π` out of `ℝ³` on an `m`-component polygonal link. -/
abbrev IsRegularProjectionLink {Q : Type*} {m : ℕ} (L : PolygonalLink m)
    (π : EuclideanSpace ℝ (Fin 3) → Q) : Prop :=
  KnotTheory.IsRegularProjectionLink L π

/-- A polygonal link `L` in `ℝ³` has a **regular link diagram** when `xyProjection` is a regular
projection for `L`. -/
def IsRegularLinkDiagram {m : ℕ} (L : PolygonalLink m) : Prop :=
  IsRegularProjectionLink L xyProjection

/-- Regularity of `xyProjection` is equivalent to regularity of vertical projection along
`(0, 0, 1)`. -/
theorem isRegularLinkDiagram_iff_projAlong {m : ℕ} (L : PolygonalLink m) :
    IsRegularLinkDiagram L ↔
      IsRegularProjectionLink L (Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1)) :=
  KnotTheory.IsRegularProjectionLink.congr fun x _ y _ ↦ xyProjection_eq_iff_projAlong x y

/-- Every `m`-component polygonal link in `ℝ³` admits a nonzero direction `d` along which the
orthogonal projection `Polygon.projAlong ℝ 0 d` is regular. -/
theorem exists_regular_projection_direction {m : ℕ} (L : PolygonalLink m) :
    ∃ d : EuclideanSpace ℝ (Fin 3), d ≠ 0 ∧
      IsRegularProjectionLink L (Polygon.projAlong ℝ 0 d) :=
  KnotTheory.exists_regular_projection_direction finrank_euclideanSpace_fin L 0

/-- An **oriented polygonal knot** in `ℝ³` is a simple closed polygon equipped with the cyclic
ordering of its vertices. -/
abbrev OrientedPolygonalKnot :=
  TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))

/-- An **oriented polygonal link** of `m` components in `ℝ³`. -/
abbrev OrientedPolygonalLink (m : ℕ) :=
  PolygonalLink m

/-- Cyclically permuting the vertex ordering of component `i₀` preserves `LinkEquiv`. -/
theorem linkEquiv_rotateComponent {m : ℕ} (L : PolygonalLink m) (i₀ : Fin m) :
    LinkEquiv L (L.rotateComponent i₀) :=
  L.linkEquiv_rotateComponent i₀

/-- Reverse the cyclic vertex ordering of a simple polygon in `ℝ³`, keeping the same underlying
geometric curve while reversing traversal direction. -/
abbrev reverseSimplePolygon
    (p : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)) :=
  KnotTheory.reverseSimplePolygon p

/-- Reversing the orientation of component `i₀` leaves the geometric boundary of every component
unchanged. -/
theorem boundary_reverseComponent {m : ℕ} (L : PolygonalLink m) (i₀ j : Fin m) :
    ((L.reverseComponent i₀).component j).toPolygon.boundary ℝ =
      (L.component j).toPolygon.boundary ℝ :=
  L.boundary_reverseComponent i₀ j

/-- Reversing the orientation of component `i₀` traverses its boundary parametrization backwards. -/
theorem boundaryParam_reverseComponent {m : ℕ} (L : PolygonalLink m) (i₀ : Fin m) (t : ℝ) :
    ((L.reverseComponent i₀).component i₀).toPolygon.boundaryParam t =
      (L.component i₀).toPolygon.boundaryParam (-t) :=
  L.boundaryParam_reverseComponent i₀ t

/-! ### Reidemeister Invariance and Reidemeister's Theorem -/

private theorem single_two_one_ne_zero :
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  have hs : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
  have hz : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  rw [hs, hz] at h2
  exact one_ne_zero h2

private def stdBasis3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The canonical oriented PD-code attached to a polygonal link `L` in `ℝ³` equipped with a
regular `xy`-diagram (`IsRegularLinkDiagram L`). -/
def diagramOfRegular {m : ℕ} (L : PolygonalLink m) (hL : IsRegularLinkDiagram L) :
    TauCeti.OrientedPDCode
      ((L.doublePoints ℝ (Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1))).ncard / 2) :=
  L.toOrientedPDCode 0 (EuclideanSpace.single 2 1)
    ((isRegularLinkDiagram_iff_projAlong L).mp hL) stdBasis3

/-- Every regular `xy`-link diagram yields a planar oriented PD-code. -/
theorem isPlanar_diagramOfRegular {m : ℕ} (L : PolygonalLink m) (hL : IsRegularLinkDiagram L) :
    (diagramOfRegular L hL).toPDCode.IsPlanar :=
  KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode L 0 (EuclideanSpace.single 2 1)
    single_two_one_ne_zero ((isRegularLinkDiagram_iff_projAlong L).mp hL) stdBasis3

/-- The oriented PD-code associated to a regular `m`-component `xy`-link diagram has `m`
components. -/
theorem diagramOfRegular_componentCount {m : ℕ} (L : PolygonalLink m)
    (hL : IsRegularLinkDiagram L) :
    (diagramOfRegular L hL).toPDCode.componentCount = m :=
  L.toOrientedPDCode_componentCount 0 _ _ stdBasis3

/-- **Reidemeister's theorem** (Theorem 2.8) for regular `xy`-link diagrams in `ℝ³`: two
`m`-component polygonal links with regular `xy`-diagrams are combinatorially link-equivalent if and
only if their oriented PD-codes `diagramOfRegular` are Reidemeister equivalent. -/
theorem reidemeisterEquiv_diagramOfRegular_iff {m : ℕ} {K J : PolygonalLink m}
    (hK : IsRegularLinkDiagram K) (hJ : IsRegularLinkDiagram J) :
    LinkEquiv K J ↔
      (diagramOfRegular K hK).ReidemeisterEquiv (diagramOfRegular J hJ) :=
  KnotTheory.reidemeisterEquiv_toOrientedPDCode_iff 0 (EuclideanSpace.single 2 1)
    single_two_one_ne_zero ((isRegularLinkDiagram_iff_projAlong K).mp hK) 0
    (EuclideanSpace.single 2 1) single_two_one_ne_zero
    ((isRegularLinkDiagram_iff_projAlong J).mp hJ) stdBasis3

/-- Reidemeister-equivalent oriented link diagrams have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂}
    (h : TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂) :
    D₁.jonesPolynomial = D₂.jonesPolynomial :=
  h.jonesPolynomial_eq

/-- Reidemeister-equivalent oriented link diagrams have the same number of components. -/
theorem componentCount_eq_of_reidemeisterEquiv {n₁ n₂ : ℕ}
    {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂}
    (h : TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂) :
    D₁.componentCount = D₂.componentCount :=
  h.componentCount_eq

/-- Canonical descent of a diagram function `I` on oriented PD-codes to `m`-component polygonal
links in `ℝ³`. -/
def linkInvariantOfReidemeister {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α) {m : ℕ} (L : PolygonalLink m) : α :=
  L.descentInvariant I stdBasis3

/-- Any Reidemeister-invariant diagram function descended via `linkInvariantOfReidemeister` agrees
with its value on the regular `xy`-diagram `diagramOfRegular L hL`. -/
theorem linkInvariantOfReidemeister_eq_diagramOfRegular {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α)
    (hI : ∀ {n₁ n₂ : ℕ} {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂},
      TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂ → I D₁ = I D₂)
    {m : ℕ} (L : PolygonalLink m) (hL : IsRegularLinkDiagram L) :
    linkInvariantOfReidemeister I L = I (diagramOfRegular L hL) :=
  L.descentInvariant_eq_toOrientedPDCode I hI stdBasis3 0 (EuclideanSpace.single 2 1)
    single_two_one_ne_zero ((isRegularLinkDiagram_iff_projAlong L).mp hL)

/-- Any Reidemeister-invariant function on oriented PD-codes assigns equal values to equivalent
polygonal links in `ℝ³`. -/
theorem linkInvariantOfReidemeister_eq_of_linkEquiv {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α)
    (hI : ∀ {n₁ n₂ : ℕ} {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂},
      TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂ → I D₁ = I D₂)
    {m : ℕ} {K J : PolygonalLink m} (h : LinkEquiv K J) :
    linkInvariantOfReidemeister I K = linkInvariantOfReidemeister I J :=
  KnotTheory.PolygonalLink.descentInvariant_eq_of_linkEquiv I hI stdBasis3 h

/-- The Jones polynomial invariant of `m`-component polygonal links in `ℝ³`, descended from
`TauCeti.OrientedPDCode.jonesPolynomial`. -/
def jonesPolynomialLink {m : ℕ} (L : PolygonalLink m) : ℤ[T;T⁻¹] :=
  linkInvariantOfReidemeister (fun {n} (D : TauCeti.OrientedPDCode n) ↦ D.jonesPolynomial) L

/-- On any polygonal link in `ℝ³` with a regular `xy`-diagram, `jonesPolynomialLink L` equals
`(diagramOfRegular L hL).jonesPolynomial`. -/
theorem jonesPolynomialLink_eq_diagramOfRegular {m : ℕ} (L : PolygonalLink m)
    (hL : IsRegularLinkDiagram L) :
    jonesPolynomialLink L = (diagramOfRegular L hL).jonesPolynomial :=
  linkInvariantOfReidemeister_eq_diagramOfRegular _ (fun h ↦ h.jonesPolynomial_eq) L hL

/-- Equivalent polygonal links in `ℝ³` have the same Jones polynomial. -/
theorem jonesPolynomialLink_eq_of_linkEquiv {m : ℕ} {K J : PolygonalLink m}
    (h : LinkEquiv K J) :
    jonesPolynomialLink K = jonesPolynomialLink J :=
  linkInvariantOfReidemeister_eq_of_linkEquiv _ (fun hre ↦ hre.jonesPolynomial_eq) h

private def triangleSimplePolygon : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨3, trianglePolygonalCurve, isSimplePolygonalCurve_trianglePolygonalCurve⟩

private lemma trianglePolygonalCurve_coord_two {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ trianglePolygonalCurve.boundary ℝ) : x 2 = 0 := by
  rw [Polygon.boundary, Set.mem_iUnion] at hx
  obtain ⟨i, hx⟩ := hx
  rw [Polygon.edgeSet_eq_image_edgePath] at hx
  obtain ⟨u, -, rfl⟩ := hx
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
  have hv : ∀ k : Fin 3, trianglePolygonalCurve k 2 = 0 := fun k ↦ by
    fin_cases k <;> rfl
  simp [hv i, hv (i + 1)]

/-- The standard `3`-vertex triangle unknot as a `1`-component `PolygonalKnot`. -/
def trianglePolygonalKnot : PolygonalKnot :=
  polygonalKnotEquivSimplePolygon.symm triangleSimplePolygon

/-- `xyProjection` is injective on `trianglePolygonalKnot.support`, hence regular and
crossing-free, so its Jones polynomial equals `1`. -/
theorem jonesPolynomialLink_trianglePolygonalKnot :
    jonesPolynomialLink trianglePolygonalKnot = 1 := by
  have hsupp : ∀ x ∈ trianglePolygonalKnot.support, x 2 = 0 := by
    intro x hx
    rw [KnotTheory.PolygonalLink.mem_support_iff] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Subsingleton.elim i 0, trianglePolygonalKnot,
      polygonalKnotEquivSimplePolygon_symm_component] at hi
    exact trianglePolygonalCurve_coord_two hi
  have hinj : ∀ ⦃x y : EuclideanSpace ℝ (Fin 3)⦄,
      x ∈ trianglePolygonalKnot.support → y ∈ trianglePolygonalKnot.support →
      Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1) x =
        Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1) y → x = y := by
    intro x y hx hy hxy
    have hxy' := (xyProjection_eq_iff_projAlong x y).mpr hxy
    ext i
    fin_cases i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy'
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy'
    · change x 2 = y 2
      rw [hsupp x hx, hsupp y hy]
  have hπ : IsRegularLinkDiagram trianglePolygonalKnot := by
    rw [isRegularLinkDiagram_iff_projAlong]
    refine ⟨fun i ↦ ⟨fun x y z _ _ _ hxy _ ↦ ?_, fun v x hx hxv ↦ ?_⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun x y z hx hy _ hxy _ ↦ Or.inl (hinj hx hy hxy)⟩
    · refine Or.inl (hinj ?_ ?_ hxy)
      all_goals exact (KnotTheory.PolygonalLink.mem_support_iff _).mpr ⟨i, ‹_›⟩
    · exact hinj ((KnotTheory.PolygonalLink.mem_support_iff _).mpr ⟨i, hx⟩)
        ((KnotTheory.PolygonalLink.mem_support_iff _).mpr
          ⟨i, (trianglePolygonalKnot.component i).toPolygon.apply_mem_boundary ℝ v⟩) hxv
  have hdp : trianglePolygonalKnot.doublePoints ℝ
      (Polygon.projAlong ℝ 0 (EuclideanSpace.single 2 1)) = ∅ := by
    ext x
    simp only [KnotTheory.PolygonalLink.mem_doublePoints, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro hx ⟨y, hy, hne, hxy⟩
    exact hne (hinj hy hx hxy)
  have hre := trianglePolygonalKnot.reidemeisterEquiv_unlink_of_doublePoints_eq_empty 0
    (EuclideanSpace.single 2 1) ((isRegularLinkDiagram_iff_projAlong _).mp hπ) stdBasis3 hdp
  have hunlink : TauCeti.OrientedPDCode.unlink (Multiset.replicate 1 true) =
      TauCeti.OrientedPDCode.unknot true :=
    TauCeti.OrientedPDCode.unlinkEquiv.symm.injective (by simp)
  rw [jonesPolynomialLink_eq_diagramOfRegular _ hπ, diagramOfRegular, hre.jonesPolynomial_eq,
    hunlink, TauCeti.OrientedPDCode.jonesPolynomial_unknot]

end Papers.arxiv_2202_06118

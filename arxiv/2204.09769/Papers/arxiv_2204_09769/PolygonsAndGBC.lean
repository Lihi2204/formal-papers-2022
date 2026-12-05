module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Triangulation
public import Papers.arxiv_2204_09769.BoundaryAndSurjectivity

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Polygonal
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Degree
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Geometry.Polygon.Subdivision

/-!
# Planar Polygons, Generalized Barycentric Coordinates, and Harmonic GBC Maps

Jordan-domain topology, convexity, `planeToComplexL2` bridges, and inactive collinear vertex
insertion for planar polygons; generalized barycentric coordinate (GBC) families and harmonic GBC
existence and uniqueness via the continuous Dirichlet problem on Jordan domains; the GBC map
`gbcMap`, convex target confinement, piecewise-linear boundary correspondence, and boundary
orientation preservation between positively oriented simple polygons; and global injectivity when
the target is a triangle. Harmonic GBCs on polygonal domains with a hole are developed in
`Papers.«arxiv-2204.09769».HoleGBC`.

## Main declarations

* `isJordanDomain_interiorRegion`, `closure_interiorRegion_eq_closedRegion`,
  `frontier_interiorRegion_eq_boundary`, `convex_interiorRegion_iff_convex_closedRegion`:
  Jordan-domain structure and interior/closure convexity equivalence for simple planar polygons.
* `isPositivelyOriented_map_planeToComplexL2`, `convex_closedRegion_map_planeToComplexL2`: bridge
  from strictly positively convex polygons in `EuclideanSpace ℝ (Fin 2)` to `Polygon ℂ n`.
* `interiorRegion_insertVertex_edgePath`, `closedRegion_insertVertex_edgePath`,
  `isPositivelyOriented_insertVertex_edgePath`: preservation of boundary, regions, positive
  orientation, and convexity under inactive collinear vertex insertion.
* `IsGBCFamily`, `IsHarmonicGBCFamily`,
  `exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`, `exists_isHarmonicGBCFamily`,
  `eqOn_of_isHarmonicGBCFamily`: GBC axioms, harmonic GBCs, continuous Dirichlet solver on Jordan
  domains, and canonical existence and uniqueness of harmonic GBCs on every simple polygon.
* `gbcMap`, `mapsTo_gbcMap_closedRegion_of_convex`, `gbcMap_edgePath`, `gbcMap_boundaryParam`,
  `bijOn_boundary_gbcMap`, `circleDegree_dirLoop_polygonBoundaryHomeomorph`,
  `isOrientationPreservingOnBoundary_gbcMap`: GBC mapping properties, direction-loop degree
  identity with `jordanSign`, and boundary orientation preservation.
* `injOn_gbcMap_of_triangle`: global injectivity of any GBC map into a nondegenerate triangle.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Equation (1) (`lines 115-127`): `IsGBCFamily`, `IsHarmonicGBCFamily`,
    `exists_isHarmonicGBCFamily`, `eqOn_of_isHarmonicGBCFamily`.
  - Equation (3) (`lines 156-168`): `gbcMap`, `mapsTo_gbcMap_closedRegion_of_convex`.
  - Inactive boundary vertices (`lines 208-213`): `boundary_insertVertex_edgePath_eq`,
    `interiorRegion_insertVertex_edgePath`, `closedRegion_insertVertex_edgePath`,
    `isPositivelyOriented_insertVertex_edgePath`.
  - Piecewise-linear boundary homeomorphism & orientation preservation (`lines 280-288`):
    `gbcMap_edgePath`, `gbcMap_boundaryParam`, `bijOn_boundary_gbcMap`,
    `circleDegree_dirLoop_polygonBoundaryHomeomorph`, `isOrientationPreservingOnBoundary_gbcMap`.
  - Triangle GBC injectivity (`lines 415-431`): `injOn_gbcMap_of_triangle`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex EuclideanGeometry Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped unitInterval

section PlanarPolygons

/-- The open interior region of any nonempty simple planar polygon is a Jordan domain. -/
theorem isJordanDomain_interiorRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : IsJordanDomain poly.interiorRegion := by
  rw [Polygon.interiorRegion_def]
  exact h.isJordanCurve_boundary.isJordanDomain_filledHull_sdiff

/-- For any nonempty simple planar polygon, `closure poly.interiorRegion = poly.closedRegion`. -/
theorem closure_interiorRegion_eq_closedRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : closure poly.interiorRegion = poly.closedRegion := by
  rw [Polygon.interiorRegion_def, Polygon.closedRegion_def,
    h.isJordanCurve_boundary.closure_filledHull_sdiff]

/-- For any nonempty simple planar polygon, `frontier poly.interiorRegion = poly.boundary ℝ`. -/
theorem frontier_interiorRegion_eq_boundary {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : frontier poly.interiorRegion = poly.boundary ℝ := by
  rw [Polygon.interiorRegion_def, h.isJordanCurve_boundary.frontier_filledHull_sdiff]

/-- For any nonempty simple planar polygon, `interior poly.closedRegion = poly.interiorRegion`. -/
theorem interior_closedRegion_eq_interiorRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : interior poly.closedRegion = poly.interiorRegion := by
  rw [← closure_interiorRegion_eq_closedRegion h,
    interior_closure_eq_of_isJordanDomain (isJordanDomain_interiorRegion h)]

/-- For any nonempty simple planar polygon, convexity of `poly.interiorRegion` is equivalent to
convexity of `poly.closedRegion`. -/
theorem convex_interiorRegion_iff_convex_closedRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : Convex ℝ poly.interiorRegion ↔ Convex ℝ poly.closedRegion :=
  ⟨fun hc ↦ closure_interiorRegion_eq_closedRegion h ▸ hc.closure,
   fun hc ↦ interior_closedRegion_eq_interiorRegion h ▸ hc.interior⟩

/-- Mapping a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` to `ℂ` via
`planeToComplexL2` produces a positively oriented simple polygon. -/
theorem isPositivelyOriented_map_planeToComplexL2 {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    (poly.map planeToComplexL2).IsPositivelyOriented := by
  have : NeZero n := ⟨by have := hconv.three_le; omega⟩
  have hS : poly.IsSimple ℝ := hconv.isSimple
  have harea := hS.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion
  have hpos_area : 0 < poly.signedArea stdPlaneOrientation := hconv.signedArea_pos
  have hpos_vol : 0 < MeasureTheory.volume.real poly.enclosedRegion :=
    hS.measureReal_enclosedRegion_pos
  have hjs_pos :
      0 < (TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n : ℝ) := by
    nlinarith
  have hjs : TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n = 1 := by
    rcases TauCeti.Contour.jordanSign_eq_one_or_neg_one_or_zero
        (poly.map planeToComplexL2).boundaryParam 0 n with h1 | hm1 | h0
    · exact h1
    · exfalso; rw [hm1] at hjs_pos; norm_num at hjs_pos
    · exfalso; rw [h0] at hjs_pos; norm_num at hjs_pos
  exact hS.map_planeToComplexL2.isPositivelyOriented_iff_jordanSign_eq_one.mpr hjs

/-- Mapping a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` to `ℂ` via
`planeToComplexL2` yields a convex closed polygonal region. -/
theorem convex_closedRegion_map_planeToComplexL2 {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    Convex ℝ (poly.map planeToComplexL2).closedRegion := by
  have himg : (poly.map planeToComplexL2).closedRegion =
      planeToComplexL2 '' poly.enclosedRegion := by
    rw [Polygon.closedRegion_def, poly.enclosedRegion_eq_preimage_filledHull]
    exact (planeToComplexL2.surjective.image_preimage _).symm
  rw [himg, hconv.enclosedRegion_eq_hull]
  exact (poly.convex_hull ℝ).linear_image planeToComplexL2.toLinearMap

/-- Inserting a collinear inactive vertex along `poly.edgePath ℝ i s` for `s ∈ Ioo 0 1` preserves
`poly.boundary ℝ`. -/
theorem boundary_insertVertex_edgePath_eq {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).boundary ℝ = poly.boundary ℝ :=
  poly.boundary_insertVertex_edgePath i (Ioo_subset_Icc_self hs)

/-- Inserting a collinear inactive vertex along `poly.edgePath ℝ i s` for `s ∈ Ioo 0 1` preserves
`poly.interiorRegion`. -/
theorem interiorRegion_insertVertex_edgePath {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).interiorRegion = poly.interiorRegion := by
  rw [Polygon.interiorRegion_def, Polygon.interiorRegion_def,
    boundary_insertVertex_edgePath_eq poly i hs]

/-- Inserting a collinear inactive vertex along `poly.edgePath ℝ i s` for `s ∈ Ioo 0 1` preserves
`poly.closedRegion`. -/
theorem closedRegion_insertVertex_edgePath {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).closedRegion = poly.closedRegion := by
  rw [Polygon.closedRegion_def, Polygon.closedRegion_def,
    boundary_insertVertex_edgePath_eq poly i hs]

/-- Inserting a collinear inactive vertex strictly inside an edge of a positively oriented planar
polygon preserves `Polygon.IsPositivelyOriented`. -/
theorem isPositivelyOriented_insertVertex_edgePath {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).IsPositivelyOriented := by
  let poly' := poly.insertVertex i (poly.edgePath ℝ i s)
  have hS' : poly'.IsSimple ℝ := hpos.isSimple.insertVertex_edgePath i hs
  have hmid_mem : s / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by linarith [hs.2]⟩
  have hpath_eq : poly'.edgePath ℝ i.castSucc (1 / 2 : ℝ) = poly.edgePath ℝ i (s / 2) := by
    rw [poly.edgePath_insertVertex_castSucc_self]
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module]
    module
  have hout_eq : poly'.outVec i.castSucc = s • poly.outVec i := by
    have h0 : poly'.edgePath ℝ i.castSucc (0 : ℝ) = poly' i.castSucc := by
      simp [Polygon.edgePath]
    have h1 : poly'.edgePath ℝ i.castSucc (1 : ℝ) = poly' (finRotate (n + 1) i.castSucc) := by
      simp [Polygon.edgePath]
    calc poly'.outVec i.castSucc
        = poly'.edgePath ℝ i.castSucc (1 : ℝ) - poly'.edgePath ℝ i.castSucc (0 : ℝ) := by
            rw [Polygon.outVec_def, h0, h1]
      _ = AffineMap.lineMap (poly i) (poly.edgePath ℝ i s) (1 : ℝ) -
            AffineMap.lineMap (poly i) (poly.edgePath ℝ i s) (0 : ℝ) := by
            rw [poly.edgePath_insertVertex_castSucc_self]
      _ = s • poly.outVec i := by
            simp only [Polygon.edgePath, Polygon.outVec_def, AffineMap.lineMap_apply_module]
            module
  have hcont0 : Tendsto (fun ε : ℝ ↦ ε * s) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id'.mul_const s).continuousAt (x := (0 : ℝ))).tendsto
  have htendsto : Tendsto (fun ε : ℝ ↦ ε * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hcont0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ε hε ↦ mul_pos hε hs.1⟩
  have hev' : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      poly'.edgePath ℝ i.castSucc (1 / 2 : ℝ) + ε • (Complex.I * poly'.outVec i.castSucc) ∈
        poly'.interiorRegion := by
    filter_upwards [htendsto.eventually (hpos.left_eventually_mem_interiorRegion i (s / 2)
      hmid_mem)] with ε hmem
    rw [interiorRegion_insertVertex_edgePath poly i hs, hpath_eq, hout_eq]
    have hsmul : ε • (Complex.I * (s • poly.outVec i)) =
        (ε * s) • (Complex.I * poly.outVec i) := by
      simp [Complex.real_smul]; ring
    rwa [hsmul]
  exact hS'.isPositivelyOriented_of_frequently_left_mem i.castSucc ⟨by norm_num, by norm_num⟩
    hev'.frequently

/-- Inserting a collinear inactive vertex along `poly.edgePath ℝ i s` for `s ∈ Ioo 0 1` preserves
convexity of `closedRegion`. -/
theorem convex_closedRegion_insertVertex_edgePath_iff {n : ℕ} (poly : Polygon ℂ n) (i : Fin n)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Convex ℝ (poly.insertVertex i (poly.edgePath ℝ i s)).closedRegion ↔
      Convex ℝ poly.closedRegion := by
  rw [closedRegion_insertVertex_edgePath poly i hs]

/-- Inserting a collinear inactive vertex along `poly.edgePath ℝ i s` for `s ∈ Ioo 0 1` preserves
convexity of `interiorRegion`. -/
theorem convex_interiorRegion_insertVertex_edgePath_iff {n : ℕ} (poly : Polygon ℂ n) (i : Fin n)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Convex ℝ (poly.insertVertex i (poly.edgePath ℝ i s)).interiorRegion ↔
      Convex ℝ poly.interiorRegion := by
  rw [interiorRegion_insertVertex_edgePath poly i hs]

end PlanarPolygons

section GBCAndDirichlet

/-- A family `ϕ : Fin n → ℂ → ℝ` is a **generalized barycentric coordinate (GBC) family** over a
planar polygon `Vpoly : Polygon ℂ n` if on `Vpoly.closedRegion` it forms a nonnegative partition
of unity that linearly reproduces points from the vertices `Vpoly i`, is affine along each edge of
`Vpoly`, and satisfies the Kronecker delta condition at the vertices. -/
def IsGBCFamily {n : ℕ} (Vpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) : Prop :=
  (∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z = 1) ∧
  (∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z • Vpoly i = z) ∧
  (∀ i : Fin n, ∀ z ∈ Vpoly.closedRegion, 0 ≤ ϕ i z) ∧
  (∀ i j : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
    ϕ i (Vpoly.edgePath ℝ j s) =
      (1 - s) * ϕ i (Vpoly j) + s * ϕ i (Vpoly (finRotate n j))) ∧
  (∀ i j : Fin n, ϕ i (Vpoly j) = if i = j then 1 else 0)

/-- Definitional expansion of `IsGBCFamily`. -/
theorem isGBCFamily_def {n : ℕ} (Vpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) :
    IsGBCFamily Vpoly ϕ =
      ((∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z = 1) ∧
      (∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z • Vpoly i = z) ∧
      (∀ i : Fin n, ∀ z ∈ Vpoly.closedRegion, 0 ≤ ϕ i z) ∧
      (∀ i j : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
        ϕ i (Vpoly.edgePath ℝ j s) =
          (1 - s) * ϕ i (Vpoly j) + s * ϕ i (Vpoly (finRotate n j))) ∧
      (∀ i j : Fin n, ϕ i (Vpoly j) = if i = j then 1 else 0)) := by
  rfl

/-- Logical equivalence for `IsGBCFamily`. -/
@[simp]
theorem isGBCFamily_iff {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ} :
    IsGBCFamily Vpoly ϕ ↔
      (∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z = 1) ∧
      (∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z • Vpoly i = z) ∧
      (∀ i : Fin n, ∀ z ∈ Vpoly.closedRegion, 0 ≤ ϕ i z) ∧
      (∀ i j : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
        ϕ i (Vpoly.edgePath ℝ j s) =
          (1 - s) * ϕ i (Vpoly j) + s * ϕ i (Vpoly (finRotate n j))) ∧
      (∀ i j : Fin n, ϕ i (Vpoly j) = if i = j then 1 else 0) := by
  rfl

/-- Partition-of-unity property of a GBC family. -/
theorem IsGBCFamily.sum_eq_one {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) {z : ℂ} (hz : z ∈ Vpoly.closedRegion) :
    ∑ i : Fin n, ϕ i z = 1 := (isGBCFamily_iff.mp h).1 z hz

/-- Linear-reproduction property of a GBC family. -/
theorem IsGBCFamily.sum_smul_eq {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) {z : ℂ} (hz : z ∈ Vpoly.closedRegion) :
    ∑ i : Fin n, ϕ i z • Vpoly i = z := (isGBCFamily_iff.mp h).2.1 z hz

/-- Nonnegativity of each coordinate function in a GBC family. -/
theorem IsGBCFamily.nonneg {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) (i : Fin n) {z : ℂ} (hz : z ∈ Vpoly.closedRegion) :
    0 ≤ ϕ i z := (isGBCFamily_iff.mp h).2.2.1 i z hz

/-- Edge-linearity of each coordinate function in a GBC family. -/
theorem IsGBCFamily.edgePath_eq {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) (i j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ϕ i (Vpoly.edgePath ℝ j s) =
      (1 - s) * ϕ i (Vpoly j) + s * ϕ i (Vpoly (finRotate n j)) :=
  (isGBCFamily_iff.mp h).2.2.2.1 i j s hs

/-- Kronecker-delta vertex values of a GBC family. -/
theorem IsGBCFamily.vertex_eq {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) (i j : Fin n) :
    ϕ i (Vpoly j) = if i = j then 1 else 0 := (isGBCFamily_iff.mp h).2.2.2.2 i j

/-- Each coordinate function in a GBC family is bounded above by `1` on `Vpoly.closedRegion`. -/
theorem IsGBCFamily.le_one {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsGBCFamily Vpoly ϕ) (i : Fin n) {z : ℂ} (hz : z ∈ Vpoly.closedRegion) :
    ϕ i z ≤ 1 := by
  rw [← h.sum_eq_one hz]
  exact Finset.single_le_sum (fun j _ ↦ h.nonneg j hz) (Finset.mem_univ i)

/-- A **harmonic GBC family** over `Vpoly` is a GBC family whose coordinate functions are
continuous on `Vpoly.closedRegion` and harmonic on `Vpoly.interiorRegion`. -/
def IsHarmonicGBCFamily {n : ℕ} (Vpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) : Prop :=
  IsGBCFamily Vpoly ϕ ∧
    ∀ i : Fin n, ContinuousOn (ϕ i) Vpoly.closedRegion ∧
      HarmonicOnNhd (ϕ i) Vpoly.interiorRegion

/-- Definitional expansion of `IsHarmonicGBCFamily`. -/
theorem isHarmonicGBCFamily_def {n : ℕ} (Vpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) :
    IsHarmonicGBCFamily Vpoly ϕ =
      (IsGBCFamily Vpoly ϕ ∧
        ∀ i : Fin n, ContinuousOn (ϕ i) Vpoly.closedRegion ∧
          HarmonicOnNhd (ϕ i) Vpoly.interiorRegion) := by
  rfl

/-- Logical equivalence for `IsHarmonicGBCFamily`. -/
@[simp]
theorem isHarmonicGBCFamily_iff {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ} :
    IsHarmonicGBCFamily Vpoly ϕ ↔
      IsGBCFamily Vpoly ϕ ∧
        ∀ i : Fin n, ContinuousOn (ϕ i) Vpoly.closedRegion ∧
          HarmonicOnNhd (ϕ i) Vpoly.interiorRegion := by
  rfl

/-- Underlying `IsGBCFamily` of a harmonic GBC family. -/
theorem IsHarmonicGBCFamily.isGBCFamily {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsHarmonicGBCFamily Vpoly ϕ) : IsGBCFamily Vpoly ϕ := (isHarmonicGBCFamily_iff.mp h).1

/-- Continuity on `Vpoly.closedRegion` of each coordinate of a harmonic GBC family. -/
theorem IsHarmonicGBCFamily.continuousOn {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsHarmonicGBCFamily Vpoly ϕ) (i : Fin n) : ContinuousOn (ϕ i) Vpoly.closedRegion :=
  ((isHarmonicGBCFamily_iff.mp h).2 i).1

/-- Interior harmonicity on `Vpoly.interiorRegion` of each coordinate of a harmonic GBC family. -/
theorem IsHarmonicGBCFamily.harmonicOnNhd {n : ℕ} {Vpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (h : IsHarmonicGBCFamily Vpoly ϕ) (i : Fin n) : HarmonicOnNhd (ϕ i) Vpoly.interiorRegion :=
  ((isHarmonicGBCFamily_iff.mp h).2 i).2

/-- Analytic pullback preserves harmonicity at a point in `ℂ`. -/
theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {ψ : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (ψ z)) (hψ : AnalyticAt ℂ ψ z) :
    HarmonicAt (u ∘ ψ) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (ψ z) hu
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  have hcomp : AnalyticAt ℂ (F ∘ ψ) z := (hFa (ψ z) (mem_ball_self hr)).comp hψ
  have hev : (fun w ↦ (F (ψ w)).re) =ᶠ[𝓝 z] u ∘ ψ := by
    filter_upwards [hψ.continuousAt.preimage_mem_nhds (ball_mem_nhds (ψ z) hr)] with w hw
    exact hFre hw
  exact (harmonicAt_congr_nhds hev).mp hcomp.harmonicAt_re

/-- Maximum-principle nonnegativity on `closure Ω` for harmonic functions nonnegative on
`frontier Ω`. -/
theorem nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier {Ω : Set ℂ} {u : ℂ → ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (hfr : ∀ z ∈ frontier Ω, 0 ≤ u z) :
    ∀ z ∈ closure Ω, 0 ≤ u z := by
  intro z hz
  have hle := hu.neg.subharmonicOn.le_of_le_frontier hΩo hΩb huc.neg
    (harmonicOnNhd_const (0 : ℝ)) continuousOn_const (fun x hx ↦ neg_nonpos.mpr (hfr x hx)) z hz
  simp only [Pi.neg_apply, neg_nonpos] at hle
  exact hle

/-- Maximum-principle uniqueness on `closure Ω` for harmonic functions agreeing on `frontier Ω`. -/
theorem eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier {Ω : Set ℂ} {u₁ u₂ : ℂ → ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu₁ : HarmonicOnNhd u₁ Ω) (hu₂ : HarmonicOnNhd u₂ Ω)
    (huc₁ : ContinuousOn u₁ (closure Ω)) (huc₂ : ContinuousOn u₂ (closure Ω))
    (hfr : EqOn u₁ u₂ (frontier Ω)) :
    EqOn u₁ u₂ (closure Ω) := by
  intro z hz
  have h1 : 0 ≤ (u₁ - u₂) z :=
    nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hΩo hΩb (hu₁.sub hu₂) (huc₁.sub huc₂)
      (fun x hx ↦ sub_nonneg.mpr (hfr hx).ge) z hz
  have h2 : 0 ≤ (u₂ - u₁) z :=
    nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hΩo hΩb (hu₂.sub hu₁) (huc₂.sub huc₁)
      (fun x hx ↦ sub_nonneg.mpr (hfr hx).le) z hz
  simp only [Pi.sub_apply] at h1 h2
  linarith

/-- Finite sum of real-valued functions harmonic on `U` is harmonic on `U`. -/
theorem harmonicOnNhd_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    {U : Set ℂ} (hf : ∀ i ∈ s, HarmonicOnNhd (f i) U) :
    HarmonicOnNhd (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact harmonicOnNhd_const (0 : ℝ)
  | @insert a s ha ih =>
      have h1 : HarmonicOnNhd (f a) U := hf a (Finset.mem_insert_self a s)
      have h2 : HarmonicOnNhd (fun z ↦ ∑ i ∈ s, f i z) U :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
        ext z; simp [Finset.sum_insert ha]
      rw [heq]
      exact h1.add h2

private lemma continuousOn_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℂ → E} {U : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : E)) U)
  | @insert a s ha ih =>
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
        ext z; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a weighted vertex sum against piecewise-linear edge interpolation weights. -/
theorem sum_ite_edgePath_smul {n : ℕ} (P : Polygon ℂ n) (j : Fin n) (s : ℝ) :
    ∑ i : Fin n, ((1 - s) * (if i = j then (1 : ℝ) else 0) +
      s * (if i = finRotate n j then (1 : ℝ) else 0)) • P i = P.edgePath ℝ j s := by
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin n, ((1 - s) * (if i = j then (1 : ℝ) else 0)) • P i =
      (1 - s) • P j := by
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj]; simp)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  have hs2 : ∑ i : Fin n, (s * (if i = finRotate n j then (1 : ℝ) else 0)) • P i =
      s • P (finRotate n j) := by
    rw [Finset.sum_eq_single (finRotate n j)
      (fun k _ hkj ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj]; simp)
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]; simp
  rw [hs1, hs2]
  simp [Polygon.edgePath, AffineMap.lineMap_apply_module]

/-- **Continuous Dirichlet problem on planar Jordan domains**: for every Jordan domain `Ω ⊆ ℂ`
and every continuous real-valued boundary function `g` on `frontier Ω`, there exists `u : ℂ → ℝ`
harmonic on `Ω`, continuous on `closure Ω`, and agreeing with `g` on `frontier Ω`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier {Ω : Set ℂ}
    (hΩ : IsJordanDomain Ω) {g : ℂ → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
      EqOn u g (frontier Ω) := by
  obtain ⟨h, hh_cont, hh_diff, hh_bij, e, he⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hΩ.isOpen hΩ.isConnected
      hΩ.isBounded hΩ.isJordanCurve_frontier
  let b := boundaryHomeomorphOfCaratheodory hΩ hh_bij e he
  have hh_sph_maps : MapsTo h (sphere (0 : ℂ) 1) (frontier Ω) := by
    intro ζ hζ
    have hEq : h ζ = (b ⟨ζ, hζ⟩ : ℂ) :=
      (coe_boundaryHomeomorphOfCaratheodory_apply hΩ hh_bij e he ⟨ζ, hζ⟩).symm
    exact hEq ▸ (b ⟨ζ, hζ⟩).2
  let G : ℂ → ℝ := g ∘ h
  have hG_cont : ContinuousOn G (sphere (0 : ℂ) 1) :=
    hg.comp (hh_cont.mono sphere_subset_closedBall) hh_sph_maps
  have hG_int : CircleIntegrable G 0 1 := hG_cont.circleIntegrable zero_le_one
  let U_disk : ℂ → ℝ := fun w ↦
    if ‖w‖ < 1 then TauCeti.planarPoissonIntegral G 0 1 w else G w
  have hU_harm : HarmonicOnNhd U_disk (ball (0 : ℂ) 1) := by
    have hP_harm := TauCeti.harmonicOnNhd_planarPoissonIntegral hG_int
    intro w hw
    have hw_compl : w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
      simp only [abs_one, mem_compl_iff, mem_sphere_zero_iff_norm]
      exact (mem_ball_zero_iff.mp hw).ne
    have hev : TauCeti.planarPoissonIntegral G 0 1 =ᶠ[𝓝 w] U_disk := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      simp [U_disk, mem_ball_zero_iff.mp hy]
    exact (harmonicAt_congr_nhds hev).mp (hP_harm w hw_compl)
  have hU_cont : ContinuousOn U_disk (closedBall (0 : ℂ) 1) := by
    intro z₀ hz₀
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz₀) with hlt | heq_norm
    · have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      exact (hU_harm.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_ball)).continuousWithinAt
    · have hz₀_sph : z₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq_norm
      have hU_z₀ : U_disk z₀ = G z₀ := by simp [U_disk, heq_norm]
      rw [ContinuousWithinAt, hU_z₀]
      have ht_ball : Tendsto U_disk (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 (G z₀)) := by
        have hP := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
          (by simpa using hG_cont) (by simpa using hz₀_sph)
        simp only [abs_one] at hP
        refine hP.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [U_disk, mem_ball_zero_iff.mp hy]
      have ht_sph : Tendsto U_disk (𝓝[sphere (0 : ℂ) 1] z₀) (𝓝 (G z₀)) := by
        refine (hG_cont z₀ hz₀_sph).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [U_disk, mem_sphere_zero_iff_norm.mp hy]
      have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
        intro y hy
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with hy1 | hy1
        · exact Or.inl (mem_ball_zero_iff.mpr hy1)
        · exact Or.inr (mem_sphere_zero_iff_norm.mpr hy1)
      exact (ht_ball.sup ht_sph).mono_left
        (nhdsWithin_union z₀ (ball (0 : ℂ) 1) (sphere (0 : ℂ) 1) ▸ nhdsWithin_mono z₀ hsub)
  classical
  let u : ℂ → ℝ := fun z ↦ if hz : z ∈ closure Ω then U_disk (e.symm ⟨z, hz⟩ : ℂ) else 0
  have hu_cont : ContinuousOn u (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : (closure Ω).domRestrict u = fun x : closure Ω ↦ U_disk (e.symm x : ℂ) := by
      ext x; exact dite_eq_left_of_eq_true (eq_true x.2)
    rw [hrestr]
    exact hU_cont.comp_continuous (continuous_subtype_val.comp e.symm.continuous)
      fun x ↦ (e.symm x).2
  have hu_fr : EqOn u g (frontier Ω) := by
    intro z hz
    have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
    let w : closedBall (0 : ℂ) 1 := e.symm ⟨z, hz_cl⟩
    have hew : e w = ⟨z, hz_cl⟩ := e.apply_symm_apply ⟨z, hz_cl⟩
    have hhw : h (w : ℂ) = z := by
      have hval := congrArg Subtype.val hew
      rwa [he w] at hval
    have hw_not_ball : ¬ ‖(w : ℂ)‖ < 1 := by
      intro hlt
      have hzΩ : z ∈ Ω := hhw ▸ hh_bij.mapsTo (mem_ball_zero_iff.mpr hlt)
      exact (hΩ.isOpen.frontier_eq ▸ hz).2 hzΩ
    simp [u, hz_cl, w, U_disk, hw_not_ball, G, hhw]
  have hu_harm : HarmonicOnNhd u Ω := by
    let φ := hh_diff.toOpenPartialHomeomorph isOpen_ball hh_bij.injOn
    have hφ_img : h '' ball (0 : ℂ) 1 = Ω := hh_bij.image_eq
    have hφ_diff : DifferentiableOn ℂ φ.symm Ω :=
      hφ_img ▸ hh_diff.differentiableOn_toOpenPartialHomeomorph_symm isOpen_ball hh_bij.injOn
    have hu_eq_on_Ω : ∀ y ∈ Ω, u y = U_disk (φ.symm y) ∧ φ.symm y ∈ ball (0 : ℂ) 1 := by
      intro y hy
      obtain ⟨x, hx_ball, rfl⟩ := hh_bij.surjOn hy
      have hx_src : x ∈ φ.source := by
        rw [DifferentiableOn.toOpenPartialHomeomorph_source]
        exact hx_ball
      have hφx : φ x = h x := DifferentiableOn.toOpenPartialHomeomorph_apply _ _ _ x
      have hsymm_x : φ.symm (h x) = x := by rw [← hφx, φ.left_inv hx_src]
      have hx_cl : h x ∈ closure Ω := subset_closure hy
      have hex : e ⟨x, ball_subset_closedBall hx_ball⟩ = ⟨h x, hx_cl⟩ := by
        ext; exact he ⟨x, ball_subset_closedBall hx_ball⟩
      have hesymm : e.symm ⟨h x, hx_cl⟩ = ⟨x, ball_subset_closedBall hx_ball⟩ :=
        e.symm_apply_eq.mpr hex.symm
      refine ⟨?_, by rw [hsymm_x]; exact hx_ball⟩
      simp [u, hx_cl, hesymm, hsymm_x]
    intro z hz
    have hψ_ana : AnalyticAt ℂ φ.symm z := hφ_diff.analyticAt (hΩ.isOpen.mem_nhds hz)
    have hz_ball : φ.symm z ∈ ball (0 : ℂ) 1 := (hu_eq_on_Ω z hz).2
    have hcomp_harm : HarmonicAt (U_disk ∘ φ.symm) z :=
      harmonicAt_comp_analyticAt (hU_harm (φ.symm z) hz_ball) hψ_ana
    have hev : U_disk ∘ φ.symm =ᶠ[𝓝 z] u := by
      filter_upwards [hΩ.isOpen.mem_nhds hz] with y hy
      exact ((hu_eq_on_Ω y hy).1).symm
    exact (harmonicAt_congr_nhds hev).mp hcomp_harm
  exact ⟨u, hu_harm, hu_cont, hu_fr⟩

private def kroneckerRealPolygon (n : ℕ) (i : Fin n) : Polygon ℝ n :=
  ⟨fun j ↦ if i = j then 1 else 0⟩

/-- Piecewise-linear hat boundary function along `Vpoly.boundary ℝ` equal to `1` at vertex
`Vpoly i` and `0` at all other vertices, extended by `0` outside `Vpoly.boundary ℝ`. -/
noncomputable def gbcBoundaryHat {n : ℕ} [NeZero n] (Vpoly : Polygon ℂ n)
    (hS : Vpoly.IsSimple ℝ) (i : Fin n) (z : ℂ) : ℝ := by
  classical
  exact if hz : z ∈ Vpoly.boundary ℝ then
    (kroneckerRealPolygon n i).boundaryParamCircle
      (hS.isClosedEmbedding_boundaryParamCircle.isEmbedding.toHomeomorph.symm
        ⟨z, Vpoly.range_boundaryParamCircle.symm ▸ hz⟩)
  else 0

private lemma gbcBoundaryHat_boundaryParam {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) (i : Fin n) (t : ℝ) :
    gbcBoundaryHat Vpoly hS i (Vpoly.boundaryParam t) =
      (kroneckerRealPolygon n i).boundaryParam t := by
  let eB := hS.isClosedEmbedding_boundaryParamCircle.isEmbedding.toHomeomorph
  have hz : Vpoly.boundaryParam t ∈ Vpoly.boundary ℝ := Vpoly.boundaryParam_mem_boundary t
  have hsymm : eB.symm ⟨Vpoly.boundaryParam t, Vpoly.range_boundaryParamCircle.symm ▸ hz⟩ =
      (t : AddCircle (n : ℝ)) := by
    have hpt : (⟨Vpoly.boundaryParam t, Vpoly.range_boundaryParamCircle.symm ▸ hz⟩ :
        range Vpoly.boundaryParamCircle) =
        ⟨Vpoly.boundaryParamCircle (t : AddCircle (n : ℝ)), mem_range_self _⟩ := by
      ext; exact (Vpoly.boundaryParamCircle_coe t).symm
    rw [hpt]
    exact hS.isClosedEmbedding_boundaryParamCircle.isEmbedding.toHomeomorph_symm_apply _
  have hhat : gbcBoundaryHat Vpoly hS i (Vpoly.boundaryParam t) =
      (kroneckerRealPolygon n i).boundaryParamCircle
        (eB.symm ⟨Vpoly.boundaryParam t, Vpoly.range_boundaryParamCircle.symm ▸ hz⟩) :=
    dite_eq_left_of_eq_true (eq_true hz)
  rw [hhat, hsymm, Polygon.boundaryParamCircle_coe]

/-- At vertex `Vpoly j`, `gbcBoundaryHat Vpoly hS i` equals `if i = j then 1 else 0`. -/
theorem gbcBoundaryHat_vertex {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) (i j : Fin n) :
    gbcBoundaryHat Vpoly hS i (Vpoly j) = if i = j then 1 else 0 := by
  rw [← Vpoly.boundaryParam_natCast j, gbcBoundaryHat_boundaryParam hS i (j : ℕ),
    Polygon.boundaryParam_natCast]
  rfl

/-- Along edge `j` (`s ∈ Icc 0 1`), `gbcBoundaryHat Vpoly hS i` interpolates linearly between
`if i = j then 1 else 0` and `if i = finRotate n j then 1 else 0`. -/
theorem gbcBoundaryHat_edgePath {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) (i j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gbcBoundaryHat Vpoly hS i (Vpoly.edgePath ℝ j s) =
      (1 - s) * (if i = j then 1 else 0) +
        s * (if i = finRotate n j then 1 else 0) := by
  rw [← Vpoly.boundaryParam_natCast_add j hs,
    gbcBoundaryHat_boundaryParam hS i ((j : ℕ) + s),
    (kroneckerRealPolygon n i).boundaryParam_natCast_add j hs]
  simp [Polygon.edgePath, AffineMap.lineMap_apply_module, kroneckerRealPolygon]

/-- Continuity of `gbcBoundaryHat Vpoly hS i` on `Vpoly.boundary ℝ`. -/
theorem continuousOn_gbcBoundaryHat {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) (i : Fin n) :
    ContinuousOn (gbcBoundaryHat Vpoly hS i) (Vpoly.boundary ℝ) := by
  let eB := hS.isClosedEmbedding_boundaryParamCircle.isEmbedding.toHomeomorph
  let cRange : Vpoly.boundary ℝ ≃ₜ range Vpoly.boundaryParamCircle :=
    Homeomorph.setCongr Vpoly.range_boundaryParamCircle.symm
  rw [continuousOn_iff_continuous_domRestrict]
  have hrestr : (Vpoly.boundary ℝ).domRestrict (gbcBoundaryHat Vpoly hS i) =
      (kroneckerRealPolygon n i).boundaryParamCircle ∘ eB.symm ∘ cRange := by
    ext x; exact dite_eq_left_of_eq_true (eq_true x.2)
  rw [hrestr]
  exact (kroneckerRealPolygon n i).continuous_boundaryParamCircle.comp
    (eB.symm.continuous.comp cRange.continuous)

/-- **Existence of harmonic GBCs on any simple planar polygon**: for every nonempty simple polygon
`Vpoly : Polygon ℂ n`, there exists a harmonic GBC family `ϕ : Fin n → ℂ → ℝ` on `Vpoly`. -/
theorem exists_isHarmonicGBCFamily {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) : ∃ ϕ : Fin n → ℂ → ℝ, IsHarmonicGBCFamily Vpoly ϕ := by
  have hJ : IsJordanDomain Vpoly.interiorRegion := isJordanDomain_interiorRegion hS
  have hcl : closure Vpoly.interiorRegion = Vpoly.closedRegion :=
    closure_interiorRegion_eq_closedRegion hS
  have hfr : frontier Vpoly.interiorRegion = Vpoly.boundary ℝ :=
    frontier_interiorRegion_eq_boundary hS
  have hex (i : Fin n) : ∃ u : ℂ → ℝ, HarmonicOnNhd u Vpoly.interiorRegion ∧
      ContinuousOn u Vpoly.closedRegion ∧
      EqOn u (gbcBoundaryHat Vpoly hS i) (Vpoly.boundary ℝ) := by
    obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
      exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hJ
        (hfr.symm ▸ continuousOn_gbcBoundaryHat hS i)
    exact ⟨u, hu_harm, hcl ▸ hu_cont, hfr ▸ hu_fr⟩
  let ϕ : Fin n → ℂ → ℝ := fun i ↦ Classical.choose (hex i)
  have hϕ_harm (i : Fin n) : HarmonicOnNhd (ϕ i) Vpoly.interiorRegion :=
    (Classical.choose_spec (hex i)).1
  have hϕ_cont (i : Fin n) : ContinuousOn (ϕ i) Vpoly.closedRegion :=
    (Classical.choose_spec (hex i)).2.1
  have hϕ_bdry (i : Fin n) : EqOn (ϕ i) (gbcBoundaryHat Vpoly hS i) (Vpoly.boundary ℝ) :=
    (Classical.choose_spec (hex i)).2.2
  have hvertex (i j : Fin n) : ϕ i (Vpoly j) = if i = j then 1 else 0 := by
    rw [hϕ_bdry i (Vpoly.apply_mem_boundary ℝ j), gbcBoundaryHat_vertex hS i j]
  have hedge (i j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ϕ i (Vpoly.edgePath ℝ j s) =
        (1 - s) * ϕ i (Vpoly j) + s * ϕ i (Vpoly (finRotate n j)) := by
    have hmem : Vpoly.edgePath ℝ j s ∈ Vpoly.boundary ℝ :=
      Polygon.mem_boundary_iff.mpr ⟨j, s, hs, rfl⟩
    rw [hϕ_bdry i hmem, gbcBoundaryHat_edgePath hS i j hs, hvertex i j, hvertex i (finRotate n j)]
  have hnonneg (i : Fin n) : ∀ z ∈ Vpoly.closedRegion, 0 ≤ ϕ i z := by
    rw [← hcl]
    refine nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hJ.isOpen hJ.isBounded
      (hϕ_harm i) (hcl.symm ▸ hϕ_cont i) fun z hz ↦ ?_
    obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp (hfr ▸ hz)
    rw [hedge i j hs, hvertex i j, hvertex i (finRotate n j)]
    have h1 : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ (if i = finRotate n j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    nlinarith [hs.1, hs.2]
  have hsum_one : ∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z = 1 := by
    have hS_harm : HarmonicOnNhd (fun z ↦ ∑ i : Fin n, ϕ i z) Vpoly.interiorRegion :=
      harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦ hϕ_harm i
    have hS_cont : ContinuousOn (fun z ↦ ∑ i : Fin n, ϕ i z) (closure Vpoly.interiorRegion) :=
      hcl.symm ▸ continuousOn_finset_sum_aux Finset.univ fun i _ ↦ hϕ_cont i
    have heq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hJ.isOpen hJ.isBounded
      hS_harm (harmonicOnNhd_const (1 : ℝ)) hS_cont continuousOn_const fun z hz ↦ by
        obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp (hfr ▸ hz)
        simp only [hedge _ j hs, hvertex]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    exact fun z hz ↦ heq (hcl.symm ▸ hz)
  have hreprod : ∀ z ∈ Vpoly.closedRegion, ∑ i : Fin n, ϕ i z • Vpoly i = z := by
    have hbdry_reprod : ∀ z ∈ frontier Vpoly.interiorRegion,
        ∑ i : Fin n, ϕ i z • Vpoly i = z := by
      intro z hz
      obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp (hfr ▸ hz)
      simp_rw [hedge _ j hs, hvertex]
      exact sum_ite_edgePath_smul Vpoly j s
    have hre_harm : HarmonicOnNhd (fun z ↦ (∑ i : Fin n, ϕ i z • Vpoly i).re)
        Vpoly.interiorRegion := by
      have heq' : (fun z ↦ (∑ i : Fin n, ϕ i z • Vpoly i).re) =
          fun z ↦ ∑ i : Fin n, ((Vpoly i).re • ϕ i) z := by
        ext z; simp [Complex.re_sum, mul_comm]
      rw [heq']
      exact harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
        (hϕ_harm i).const_smul (c := (Vpoly i).re)
    have him_harm : HarmonicOnNhd (fun z ↦ (∑ i : Fin n, ϕ i z • Vpoly i).im)
        Vpoly.interiorRegion := by
      have heq' : (fun z ↦ (∑ i : Fin n, ϕ i z • Vpoly i).im) =
          fun z ↦ ∑ i : Fin n, ((Vpoly i).im • ϕ i) z := by
        ext z; simp [Complex.im_sum, mul_comm]
      rw [heq']
      exact harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
        (hϕ_harm i).const_smul (c := (Vpoly i).im)
    have hsum_cont : ContinuousOn (fun z ↦ ∑ i : Fin n, ϕ i z • Vpoly i)
        (closure Vpoly.interiorRegion) :=
      hcl.symm ▸ continuousOn_finset_sum_aux Finset.univ fun i _ ↦
        (hϕ_cont i).smul continuousOn_const
    have hid_re_harm : HarmonicOnNhd (fun z : ℂ ↦ z.re) Vpoly.interiorRegion :=
      fun _ _ ↦ analyticAt_id.harmonicAt_re
    have hid_im_harm : HarmonicOnNhd (fun z : ℂ ↦ z.im) Vpoly.interiorRegion :=
      fun _ _ ↦ analyticAt_id.harmonicAt_im
    have hre_eq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hJ.isOpen hJ.isBounded
      hre_harm hid_re_harm (Complex.continuous_re.comp_continuousOn hsum_cont)
      Complex.continuous_re.continuousOn fun z hz ↦ congrArg Complex.re (hbdry_reprod z hz)
    have him_eq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hJ.isOpen hJ.isBounded
      him_harm hid_im_harm (Complex.continuous_im.comp_continuousOn hsum_cont)
      Complex.continuous_im.continuousOn fun z hz ↦ congrArg Complex.im (hbdry_reprod z hz)
    exact fun z hz ↦ Complex.ext (hre_eq (hcl.symm ▸ hz)) (him_eq (hcl.symm ▸ hz))
  exact ⟨ϕ, ⟨hsum_one, hreprod, hnonneg, fun i j s hs ↦ hedge i j hs, hvertex⟩,
    fun i ↦ ⟨hϕ_cont i, hϕ_harm i⟩⟩

/-- **Uniqueness of harmonic GBCs on `Vpoly.closedRegion`**: any two harmonic GBC families on a
nonempty simple polygon `Vpoly` agree at every point of `Vpoly.closedRegion`. -/
theorem eqOn_of_isHarmonicGBCFamily {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n}
    (hS : Vpoly.IsSimple ℝ) {ϕ₁ ϕ₂ : Fin n → ℂ → ℝ}
    (h₁ : IsHarmonicGBCFamily Vpoly ϕ₁) (h₂ : IsHarmonicGBCFamily Vpoly ϕ₂) (i : Fin n) :
    EqOn (ϕ₁ i) (ϕ₂ i) Vpoly.closedRegion := by
  have hJ : IsJordanDomain Vpoly.interiorRegion := isJordanDomain_interiorRegion hS
  have hcl : closure Vpoly.interiorRegion = Vpoly.closedRegion :=
    closure_interiorRegion_eq_closedRegion hS
  have hfr : frontier Vpoly.interiorRegion = Vpoly.boundary ℝ :=
    frontier_interiorRegion_eq_boundary hS
  rw [← hcl]
  refine eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hJ.isOpen hJ.isBounded
    (h₁.harmonicOnNhd i) (h₂.harmonicOnNhd i) (hcl.symm ▸ h₁.continuousOn i)
    (hcl.symm ▸ h₂.continuousOn i) fun z hz ↦ ?_
  obtain ⟨j, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp (hfr ▸ hz)
  rw [h₁.isGBCFamily.edgePath_eq i j hs, h₂.isGBCFamily.edgePath_eq i j hs,
    h₁.isGBCFamily.vertex_eq, h₂.isGBCFamily.vertex_eq,
    h₁.isGBCFamily.vertex_eq, h₂.isGBCFamily.vertex_eq]

/-- **Canonical existence and uniqueness on `Vpoly.closedRegion`** of harmonic GBCs on any
nonempty simple planar polygon `Vpoly`. -/
theorem existsUnique_on_closedRegion_isHarmonicGBCFamily {n : ℕ} [NeZero n]
    {Vpoly : Polygon ℂ n} (hS : Vpoly.IsSimple ℝ) :
    ∃ ϕ : Fin n → ℂ → ℝ, IsHarmonicGBCFamily Vpoly ϕ ∧
      ∀ ψ : Fin n → ℂ → ℝ, IsHarmonicGBCFamily Vpoly ψ →
        ∀ i : Fin n, EqOn (ψ i) (ϕ i) Vpoly.closedRegion := by
  obtain ⟨ϕ, hϕ⟩ := exists_isHarmonicGBCFamily hS
  exact ⟨ϕ, hϕ, fun ψ hψ i ↦ eqOn_of_isHarmonicGBCFamily hS hψ hϕ i⟩

end GBCAndDirichlet

section GBCMapAndOrientation

/-- The **GBC map** `z ↦ ∑ i : Fin n, ϕ i z • Wpoly i` associated to target polygon `Wpoly` and
coordinate family `ϕ : Fin n → ℂ → ℝ`. -/
noncomputable def gbcMap {n : ℕ} (Wpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, ϕ i z • Wpoly i

/-- Unapplied definitional equality for `gbcMap`. -/
theorem gbcMap_def {n : ℕ} (Wpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) :
    gbcMap Wpoly ϕ = fun z ↦ ∑ i : Fin n, ϕ i z • Wpoly i := by
  rfl

/-- Pointwise evaluation of `gbcMap`. -/
@[simp]
theorem gbcMap_apply {n : ℕ} (Wpoly : Polygon ℂ n) (ϕ : Fin n → ℂ → ℝ) (z : ℂ) :
    gbcMap Wpoly ϕ z = ∑ i : Fin n, ϕ i z • Wpoly i := by
  rfl

/-- If `ϕ` is a GBC family over `Vpoly` and `Wpoly.closedRegion` is convex, then `gbcMap Wpoly ϕ`
maps `Vpoly.closedRegion` into `Wpoly.closedRegion`. -/
theorem mapsTo_gbcMap_closedRegion_of_convex {n : ℕ} {Vpoly Wpoly : Polygon ℂ n}
    {ϕ : Fin n → ℂ → ℝ} (hϕ : IsGBCFamily Vpoly ϕ) (hW : Convex ℝ Wpoly.closedRegion) :
    MapsTo (gbcMap Wpoly ϕ) Vpoly.closedRegion Wpoly.closedRegion := by
  intro z hz
  rw [gbcMap_apply]
  exact hW.sum_mem (fun i _ ↦ hϕ.nonneg i hz) (hϕ.sum_eq_one hz)
    fun i _ ↦ Wpoly.boundary_subset_closedRegion (Wpoly.apply_mem_boundary ℝ i)

/-- A GBC map sends each vertex `Vpoly j` to the corresponding target vertex `Wpoly j`. -/
theorem gbcMap_vertex {n : ℕ} {Vpoly : Polygon ℂ n} (Wpoly : Polygon ℂ n) {ϕ : Fin n → ℂ → ℝ}
    (hϕ : IsGBCFamily Vpoly ϕ) (j : Fin n) :
    gbcMap Wpoly ϕ (Vpoly j) = Wpoly j := by
  rw [gbcMap_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hϕ.vertex_eq, hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [hϕ.vertex_eq]

/-- A GBC map carries each edge parameter `Vpoly.edgePath ℝ j s` (`s ∈ Icc 0 1`) to the matching
edge parameter `Wpoly.edgePath ℝ j s` of `Wpoly`. -/
theorem gbcMap_edgePath {n : ℕ} {Vpoly : Polygon ℂ n} (Wpoly : Polygon ℂ n) {ϕ : Fin n → ℂ → ℝ}
    (hϕ : IsGBCFamily Vpoly ϕ) (j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gbcMap Wpoly ϕ (Vpoly.edgePath ℝ j s) = Wpoly.edgePath ℝ j s := by
  rw [gbcMap_apply]
  simp_rw [hϕ.edgePath_eq _ j hs, hϕ.vertex_eq]
  exact sum_ite_edgePath_smul Wpoly j s

/-- A GBC map intertwines the canonical periodic boundary parametrizations:
`gbcMap Wpoly ϕ (Vpoly.boundaryParam t) = Wpoly.boundaryParam t` for all `t : ℝ`. -/
theorem gbcMap_boundaryParam {n : ℕ} [NeZero n] {Vpoly : Polygon ℂ n} (Wpoly : Polygon ℂ n)
    {ϕ : Fin n → ℂ → ℝ} (hϕ : IsGBCFamily Vpoly ϕ) (t : ℝ) :
    gbcMap Wpoly ϕ (Vpoly.boundaryParam t) = Wpoly.boundaryParam t := by
  rw [Vpoly.boundaryParam_eq_edgePath_edgeIndexAt, Wpoly.boundaryParam_eq_edgePath_edgeIndexAt]
  exact gbcMap_edgePath Wpoly hϕ (Polygon.edgeIndexAt n t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- For any polygon `Vpoly` with a GBC family `ϕ` and any nonempty simple target polygon `Wpoly`
with the same number of vertices, `gbcMap Wpoly ϕ` restricts to a bijection from
`Vpoly.boundary ℝ` onto `Wpoly.boundary ℝ`. -/
theorem bijOn_boundary_gbcMap {n : ℕ} [NeZero n] {Vpoly Wpoly : Polygon ℂ n}
    {ϕ : Fin n → ℂ → ℝ} (hW : Wpoly.IsSimple ℝ) (hϕ : IsGBCFamily Vpoly ϕ) :
    BijOn (gbcMap Wpoly ϕ) (Vpoly.boundary ℝ) (Wpoly.boundary ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [← Vpoly.range_boundaryParam] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [gbcMap_boundaryParam Wpoly hϕ t]
    exact Wpoly.boundaryParam_mem_boundary t
  · intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨t₁, ht₁, rfl⟩ := Vpoly.exists_mem_Ico_boundaryParam_eq hz₁
    obtain ⟨t₂, ht₂, rfl⟩ := Vpoly.exists_mem_Ico_boundaryParam_eq hz₂
    rw [gbcMap_boundaryParam Wpoly hϕ t₁, gbcMap_boundaryParam Wpoly hϕ t₂] at hEq
    rw [hW.injOn_boundaryParam ht₁ ht₂ hEq]
  · intro w hw
    rw [← Wpoly.range_boundaryParam] at hw
    obtain ⟨t, rfl⟩ := hw
    exact ⟨Vpoly.boundaryParam t, Vpoly.boundaryParam_mem_boundary t,
      gbcMap_boundaryParam Wpoly hϕ t⟩

/-- For any harmonic GBC family `ϕ` on `Vpoly`, `gbcMap Wpoly ϕ` is continuous on
`Vpoly.closedRegion`. -/
theorem continuousOn_gbcMap {n : ℕ} {Vpoly : Polygon ℂ n} (Wpoly : Polygon ℂ n)
    {ϕ : Fin n → ℂ → ℝ} (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    ContinuousOn (gbcMap Wpoly ϕ) Vpoly.closedRegion := by
  rw [gbcMap_def]
  exact continuousOn_finset_sum_aux Finset.univ fun i _ ↦
    (hϕ.continuousOn i).smul continuousOn_const

/-- For any harmonic GBC family `ϕ` on `Vpoly`, `gbcMap Wpoly ϕ` is harmonic on
`Vpoly.interiorRegion`. -/
theorem harmonicOnNhd_gbcMap {n : ℕ} {Vpoly : Polygon ℂ n} (Wpoly : Polygon ℂ n)
    {ϕ : Fin n → ℂ → ℝ} (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    HarmonicOnNhd (gbcMap Wpoly ϕ) Vpoly.interiorRegion := by
  rw [harmonicOnNhd_complex_iff]
  constructor
  · have heq : (fun w ↦ (gbcMap Wpoly ϕ w).re) =
        fun w ↦ ∑ i : Fin n, ((Wpoly i).re • ϕ i) w := by
      ext w; simp [gbcMap_apply, Complex.re_sum, mul_comm]
    rw [heq]
    exact harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
      (hϕ.harmonicOnNhd i).const_smul (c := (Wpoly i).re)
  · have heq : (fun w ↦ (gbcMap Wpoly ϕ w).im) =
        fun w ↦ ∑ i : Fin n, ((Wpoly i).im • ϕ i) w := by
      ext w; simp [gbcMap_apply, Complex.im_sum, mul_comm]
    rw [heq]
    exact harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
      (hϕ.harmonicOnNhd i).const_smul (c := (Wpoly i).im)

/-- Canonical boundary circle homeomorphism `Circle ≃ₜ frontier poly.interiorRegion` induced by
`SimplePolygon.realize` for a nonempty simple planar polygon `poly`. -/
noncomputable def polygonBoundaryHomeomorph {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) : Circle ≃ₜ frontier poly.interiorRegion :=
  let sp : SimplePolygon ℝ ℂ := ⟨n, poly, hS⟩
  sp.isClosedEmbedding_realize.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (sp.range_realize.trans (frontier_interiorRegion_eq_boundary hS).symm))

/-- Definitional unfolding of `polygonBoundaryHomeomorph`. -/
theorem polygonBoundaryHomeomorph_def {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) :
    polygonBoundaryHomeomorph hS =
      (SimplePolygon.mk n poly hS).isClosedEmbedding_realize.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr ((SimplePolygon.mk n poly hS).range_realize.trans
          (frontier_interiorRegion_eq_boundary hS).symm)) := by
  rfl

/-- Coercion to `ℂ` of `polygonBoundaryHomeomorph hS u` equals
`(SimplePolygon.mk n poly hS).realize u`. -/
@[simp]
theorem coe_polygonBoundaryHomeomorph_apply {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) (u : Circle) :
    (polygonBoundaryHomeomorph hS u : ℂ) = (SimplePolygon.mk n poly hS).realize u := by
  rfl

private lemma coe_polygonBoundaryHomeomorph_toCircle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) (t : ℝ) :
    (polygonBoundaryHomeomorph hS (AddCircle.toCircle (t : AddCircle (n : ℝ))) : ℂ) =
      poly.boundaryParam t := by
  rw [coe_polygonBoundaryHomeomorph_apply]
  exact (SimplePolygon.mk n poly hS).realize_toCircle t

private lemma coe_polygonBoundaryHomeomorph_expLoop {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) (t : I) :
    (polygonBoundaryHomeomorph hS (Circle.expLoop t) : ℂ) =
      poly.boundaryParam ((n : ℝ) * (t : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp : Circle.expLoop t =
      AddCircle.toCircle (((n : ℝ) * (t : ℝ) : ℝ) : AddCircle (n : ℝ)) := by
    rw [Circle.expLoop_apply, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp [hn]
  rw [hexp, coe_polygonBoundaryHomeomorph_toCircle]

/-- **Direction-loop degree equals `jordanSign`**: for any nonempty simple planar polygon `poly`
and any interior point `p ∈ poly.interiorRegion`, the circle degree of the boundary direction map
induced by `polygonBoundaryHomeomorph hS` equals `TauCeti.Contour.jordanSign poly.boundaryParam
0 n`. -/
theorem circleDegree_dirLoop_polygonBoundaryHomeomorph {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) {p : ℂ} (hp : p ∈ poly.interiorRegion) :
    (dirCircleMap (frontierLoop (polygonBoundaryHomeomorph hS)) p
      (frontierLoop_ne_of_mem (isJordanDomain_interiorRegion hS) hp _)).circleDegree =
      TauCeti.Contour.jordanSign poly.boundaryParam 0 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let x₀ : ℂ := poly.boundaryParam 0
  let γ : Path x₀ x₀ :=
    { toFun := fun t ↦ poly.boundaryParam ((n : ℝ) * (t : ℝ))
      continuous_toFun := poly.continuous_boundaryParam.comp
        (continuous_const.mul continuous_subtype_val)
      source' := by simp [x₀]
      target' := by dsimp [x₀]; simpa using poly.periodic_boundaryParam 0 }
  have hγ_pw : TauCeti.IsPiecewiseC1On γ.extend 0 1 := by
    let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
    have h0 : pts 0 = 0 := by simp [pts]
    have h1 : pts n = 1 := div_self hn_ne
    rw [← h0, ← h1]
    refine TauCeti.IsPiecewiseC1On.trans_iterate fun k hk ↦ ?_
    have hk_le : pts k ≤ pts (k + 1) := by
      dsimp [pts]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
    let aff : ℝ → ℂ := fun s ↦
      poly.edgePath ℝ ((ZMod.finEquiv n).symm (k : ℤ)) ((n : ℝ) * s - (k : ℝ))
    have haff_cd : ContDiffOn ℝ 1 aff (uIcc (pts k) (pts (k + 1))) := by
      have h1 : ContDiff ℝ 1 (fun s : ℝ ↦ (n : ℝ) * s - (k : ℝ)) :=
        (contDiff_const.mul contDiff_id).sub contDiff_const
      have h2 : ContDiff ℝ 1 (poly.edgePath ℝ ((ZMod.finEquiv n).symm (k : ℤ))) := by
        have heq : (poly.edgePath ℝ ((ZMod.finEquiv n).symm (k : ℤ)) : ℝ → ℂ) =
            fun u ↦ (1 - u) • poly ((ZMod.finEquiv n).symm (k : ℤ)) +
              u • poly (finRotate n ((ZMod.finEquiv n).symm (k : ℤ))) := by
          ext u; simp [Polygon.edgePath, AffineMap.lineMap_apply_module]
        rw [heq]
        exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
          (contDiff_id.smul contDiff_const)
      exact (h2.comp h1).contDiffOn
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn haff_cd).congr fun s hs ↦ ?_
    rw [uIcc_of_le hk_le] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hs.1,
        le_trans hs.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hk))⟩
    rw [Path.extend_apply γ hs01]
    have hns : (n : ℝ) * s ∈ Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ) + 1) := by
      have hL : (k : ℝ) ≤ (n : ℝ) * s := by
        have h := (div_le_iff₀ hn_pos).mp hs.1; linarith
      have hR : (n : ℝ) * s ≤ (k : ℝ) + 1 := by
        have h := (le_div_iff₀ hn_pos).mp hs.2; push_cast at h; linarith
      exact ⟨by exact_mod_cast hL, by simpa using hR⟩
    change poly.boundaryParam ((n : ℝ) * s) = aff s
    exact poly.boundaryParam_eq_edgePath (k : ℤ) hns
  have havoid : ∀ t : I, γ t ≠ p := by
    intro t ht
    exact (Polygon.mem_interiorRegion_iff.mp hp).2 (ht ▸ poly.boundaryParam_mem_boundary _)
  let dirMap := dirCircleMap (frontierLoop (polygonBoundaryHomeomorph hS)) p
    (frontierLoop_ne_of_mem (isJordanDomain_interiorRegion hS) hp _)
  let loopP : Path (dirMap 1) (dirMap 1) := Circle.expLoop.map dirMap.continuous
  have hdeg_wind :
      TauCeti.Contour.windingNumber γ.extend 0 1 p = (Circle.degree loopP : ℂ) := by
    refine TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm γ loopP hγ_pw havoid fun t ↦ ?_
    change (dirMap (Circle.expLoop t) : ℂ) = (γ t - p) / (‖γ t - p‖ : ℂ)
    rw [coe_dirCircleMap_apply, frontierLoop_apply, coe_polygonBoundaryHomeomorph_expLoop]
    rfl
  have hwind_congr :
      TauCeti.Contour.windingNumber γ.extend 0 1 p =
        TauCeti.Contour.windingNumber (poly.boundaryParam ∘ AffineMap.lineMap 0 (n : ℝ)) 0 1 p := by
    refine TauCeti.Contour.windingNumber_congr_curve fun s hs ↦ ?_
    rw [uIoo_of_lt zero_lt_one] at hs
    rw [Path.extend_apply γ (Ioo_subset_Icc_self hs)]
    simp [γ, AffineMap.lineMap_apply_module, mul_comm]
  have hac : AbsolutelyContinuousOnInterval poly.boundaryParam 0 n :=
    poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hp_not_img : p ∉ poly.boundaryParam '' uIcc 0 n := by
    rw [poly.image_boundaryParam]
    exact (Polygon.mem_interiorRegion_iff.mp hp).2
  have hwind_reparam :
      TauCeti.Contour.windingNumber (poly.boundaryParam ∘ AffineMap.lineMap 0 (n : ℝ)) 0 1 p =
        TauCeti.Contour.windingNumber poly.boundaryParam 0 n p :=
    hac.windingNumber_comp_lineMap hp_not_img
  have hwind_js :
      TauCeti.Contour.windingNumber poly.boundaryParam 0 n p =
        (TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℂ) := by
    refine hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hn_pos
      (by simpa using (poly.periodic_boundaryParam 0).symm) hS.injOn_boundaryParam ?_
    rwa [poly.image_boundaryParam, ← Polygon.interiorRegion_def]
  have hcast : (dirMap.circleDegree : ℂ) =
      (TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℂ) := by
    rw [ContinuousMap.circleDegree_def]
    calc (Circle.degree loopP : ℂ)
        = TauCeti.Contour.windingNumber γ.extend 0 1 p := hdeg_wind.symm
      _ = TauCeti.Contour.windingNumber poly.boundaryParam 0 n p :=
            hwind_congr.trans hwind_reparam
      _ = (TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℂ) := hwind_js
  exact Int.cast_inj.mp hcast

/-- **Boundary orientation preservation for GBC maps**: if `Vpoly` and `Wpoly` are positively
oriented planar polygons with `n` vertices and `ϕ` is a harmonic GBC family on `Vpoly`, then
`gbcMap Wpoly ϕ` is an orientation-preserving boundary homeomorphism from `Vpoly.interiorRegion`
to `Wpoly.interiorRegion`. -/
theorem isOrientationPreservingOnBoundary_gbcMap {n : ℕ} {Vpoly Wpoly : Polygon ℂ n}
    {ϕ : Fin n → ℂ → ℝ} (hV : Vpoly.IsPositivelyOriented) (hW : Wpoly.IsPositivelyOriented)
    (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    IsOrientationPreservingOnBoundary Vpoly.interiorRegion Wpoly.interiorRegion
      (gbcMap Wpoly ϕ) := by
  have : NeZero n := ⟨by have := hV.three_le; omega⟩
  have hVJ : IsJordanDomain Vpoly.interiorRegion := isJordanDomain_interiorRegion hV.isSimple
  have hWJ : IsJordanDomain Wpoly.interiorRegion := isJordanDomain_interiorRegion hW.isSimple
  have hFc : ContinuousOn (gbcMap Wpoly ϕ) (closure Vpoly.interiorRegion) := by
    rw [closure_interiorRegion_eq_closedRegion hV.isSimple]
    exact continuousOn_gbcMap Wpoly hϕ
  have hFbij : BijOn (gbcMap Wpoly ϕ) (frontier Vpoly.interiorRegion)
      (frontier Wpoly.interiorRegion) := by
    rw [frontier_interiorRegion_eq_boundary hV.isSimple,
      frontier_interiorRegion_eq_boundary hW.isSimple]
    exact bijOn_boundary_gbcMap hW.isSimple hϕ.isGBCFamily
  obtain ⟨p, hp⟩ := hVJ.nonempty
  obtain ⟨q, hq⟩ := hWJ.nonempty
  let γV := polygonBoundaryHomeomorph hV.isSimple
  let γW := polygonBoundaryHomeomorph hW.isSimple
  have htrans : γV.trans (frontierHomeomorphOfBijOn hVJ hFc hFbij) = γW := by
    ext u
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ((AddCircle.homeomorphCircle hn).symm u)
    have hu : u = AddCircle.toCircle (t : AddCircle (n : ℝ)) := by
      rw [← AddCircle.homeomorphCircle_apply hn, ht, Homeomorph.apply_symm_apply]
    rw [Homeomorph.trans_apply, coe_frontierHomeomorphOfBijOn_apply, hu,
      coe_polygonBoundaryHomeomorph_toCircle, coe_polygonBoundaryHomeomorph_toCircle,
      gbcMap_boundaryParam Wpoly hϕ.isGBCFamily t]
  refine isOrientationPreservingOnBoundary_of_circleHomeomorph hVJ hWJ hFc hFbij γV hp hq ?_
  have hloop_eq :
      dirCircleMap (frontierLoop (γV.trans (frontierHomeomorphOfBijOn hVJ hFc hFbij))) q
        (frontierLoop_ne_of_mem hWJ hq _) =
      dirCircleMap (frontierLoop γW) q (frontierLoop_ne_of_mem hWJ hq γW) := by
    ext u; simp [htrans]
  rw [hloop_eq, circleDegree_dirLoop_polygonBoundaryHomeomorph hW.isSimple hq,
    circleDegree_dirLoop_polygonBoundaryHomeomorph hV.isSimple hp,
    hW.isSimple.isPositivelyOriented_iff_jordanSign_eq_one.mp hW,
    hV.isSimple.isPositivelyOriented_iff_jordanSign_eq_one.mp hV]

end GBCMapAndOrientation

section TriangleInjectivity

/-- **Global injectivity of any GBC map into a triangle**: if `ϕ` is a GBC family on a `3`-vertex
polygon `Vpoly` and `tW : Affine.Triangle ℝ ℂ` is a nondegenerate triangle, then `gbcMap
tW.toPolygon ϕ` is injective on all of `Vpoly.closedRegion`. -/
theorem injOn_gbcMap_of_triangle {Vpoly : Polygon ℂ 3} {ϕ : Fin 3 → ℂ → ℝ}
    (hϕ : IsGBCFamily Vpoly ϕ) (tW : Affine.Triangle ℝ ℂ) :
    InjOn (gbcMap tW.toPolygon ϕ) Vpoly.closedRegion := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let w : Fin 3 → ℝ := fun i ↦ ϕ i z₁ - ϕ i z₂
  have hw_sum : ∑ i : Fin 3, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, hϕ.sum_eq_one hz₁, hϕ.sum_eq_one hz₂, sub_self]
  have hw_comb : ∑ i : Fin 3, w i • tW.points i = 0 := by
    have hpts (i : Fin 3) : tW.toPolygon i = tW.points i := congrFun tW.toPolygon_vertices i
    calc ∑ i : Fin 3, w i • tW.points i
        = ∑ i : Fin 3, ϕ i z₁ • tW.toPolygon i - ∑ i : Fin 3, ϕ i z₂ • tW.toPolygon i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hpts i, sub_smul]
      _ = gbcMap tW.toPolygon ϕ z₁ - gbcMap tW.toPolygon ϕ z₂ := rfl
      _ = 0 := sub_eq_zero.mpr hEq
  have hw_zero : ∀ i : Fin 3, ϕ i z₁ = ϕ i z₂ := fun i ↦
    sub_eq_zero.mp (affineIndependent_iff.mp tW.independent Finset.univ w hw_sum hw_comb i
      (Finset.mem_univ i))
  calc z₁ = ∑ i : Fin 3, ϕ i z₁ • Vpoly i := (hϕ.sum_smul_eq hz₁).symm
    _ = ∑ i : Fin 3, ϕ i z₂ • Vpoly i := by simp_rw [hw_zero]
    _ = z₂ := hϕ.sum_smul_eq hz₂

end TriangleInjectivity

end Papers.arxiv_2204_09769

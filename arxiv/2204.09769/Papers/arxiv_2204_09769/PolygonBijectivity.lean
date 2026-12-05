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
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2204_09769.ConvexBijectivity
public import Papers.arxiv_2204_09769.PolygonsAndGBC

import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

/-!
# Harmonic GBC Map Bijectivity Between Planar Polygons

Main polygonal theorems of Deng–Hu–Lai (`arXiv:2204.09769`) established under standard Lean axioms:

* Repaired `Theorem \ref{thm1}` (`injOn_gbcMap_of_convex`): injectivity and interior/closed-region
  bijectivity of any harmonic GBC map from an arbitrary positively oriented simple polygon
  `Vpoly` to a positively oriented polygon `Wpoly` with convex target region.
* `Theorem \ref{harbi}` & Remark 2 (`bijOn_gbcMap_of_convex`,
  `exists_isHarmonicGBCFamily_bijOn_of_convex`): global bijection on both `Vpoly.closedRegion` and
  `Vpoly.interiorRegion`, strictly positive interior Jacobian determinant, smooth diffeomorphism on
  `Vpoly.interiorRegion → Wpoly.interiorRegion`, and canonical `IsHarmonicGBCFamily` instantiation.
* Inactive collinear vertex matching (`exists_isHarmonicGBCFamily_insertVertex_bijOn_of_convex`):
  matching distinct vertex counts `n` and `n + 1` via `Polygon.insertVertex` on an interior edge
  point `Vpoly.edgePath ℝ i s` while preserving domain geometry and convex bijectivity.
* Joint intended-domain non-vacuity (`exists_nondegenerate_quad_harmonicGBC_bijOn`): concrete
  non-degenerate positively oriented square/quadrilateral witness on which all hypotheses of
  `Theorem \ref{harbi}` and `Theorem \ref{harbi2}` hold jointly.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Section 1 (`lines 208-213`): `exists_isHarmonicGBCFamily_insertVertex_bijOn_of_convex`.
  - Theorem 2.1 (`lines 291-297`, `732-734`) and Section 3, item 2 (`lines 774-776`):
    `bijOn_gbcMap_of_convex`, `exists_isHarmonicGBCFamily_bijOn_of_convex`,
    `bijOn_gbcMap_of_strictlyPosConvex`.
  - Amended Theorem 2.14 (`lines 696-705`): `injOn_gbcMap_of_convex`.

## Formalization notes

* Literal Theorem 2.14 (`lines 696-701`) omits convexity of the target polygon `W` (and matching
  orientation of the vertex correspondence). Here it is amended by adding
  `Convex ℝ Wpoly.closedRegion` and positive orientation of both polygons; a compiling non-convex
  counterexample appears in `Papers/arxiv_2204_09769/ErrataCoveringPolygonWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex EuclideanGeometry Filter InnerProductSpace Metric Real Set TauCeti Topology

section PolygonBijectivityTheorems

/-- **Theorem (`harbi`) & Remark 2**: let `Vpoly, Wpoly : Polygon ℂ n` be positively oriented
simple planar polygons with `Wpoly.closedRegion` convex, and let `ϕ : Fin n → ℂ → ℝ` be a
harmonic GBC family on `Vpoly`. Then `gbcMap Wpoly ϕ` is a bijection from `Vpoly.interiorRegion`
onto `Wpoly.interiorRegion` and from `Vpoly.closedRegion` onto `Wpoly.closedRegion`, satisfies
`0 < (fderiv ℝ (gbcMap Wpoly ϕ) z).det` at every interior point `z ∈ Vpoly.interiorRegion`, and is a
`C^∞` diffeomorphism between `Vpoly.interiorRegion` and `Wpoly.interiorRegion`. -/
theorem bijOn_gbcMap_of_convex {n : ℕ} {Vpoly Wpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (hV : Vpoly.IsPositivelyOriented) (hW : Wpoly.IsPositivelyOriented)
    (hWc : Convex ℝ Wpoly.closedRegion) (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    BijOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion Wpoly.interiorRegion ∧
      BijOn (gbcMap Wpoly ϕ) Vpoly.closedRegion Wpoly.closedRegion ∧
      (∀ z ∈ Vpoly.interiorRegion, 0 < (fderiv ℝ (gbcMap Wpoly ϕ) z).det) ∧
      ContDiffOn ℝ ⊤ (gbcMap Wpoly ϕ) Vpoly.interiorRegion ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion)
        Wpoly.interiorRegion := by
  have : NeZero n := ⟨by have := hV.three_le; omega⟩
  have hVJ := isJordanDomain_interiorRegion hV.isSimple
  have hWJ := isJordanDomain_interiorRegion hW.isSimple
  have hWint_c : Convex ℝ Wpoly.interiorRegion :=
    (convex_interiorRegion_iff_convex_closedRegion hW.isSimple).mpr hWc
  have hclV := closure_interiorRegion_eq_closedRegion hV.isSimple
  have hclW := closure_interiorRegion_eq_closedRegion hW.isSimple
  simpa [hclV, hclW] using bijOn_of_harmonicOnNhd_of_convex hVJ hWJ hWint_c
    (harmonicOnNhd_gbcMap Wpoly hϕ) (hclV ▸ continuousOn_gbcMap Wpoly hϕ)
    (isOrientationPreservingOnBoundary_gbcMap hV hW hϕ)

/-- **Repaired Theorem (`thm1`)**: for positively oriented simple planar polygons
`Vpoly, Wpoly : Polygon ℂ n` with `Wpoly.closedRegion` convex, any harmonic GBC map
`gbcMap Wpoly ϕ` is injective on `Vpoly.closedRegion` and `Vpoly.interiorRegion`, with single
interior preimage at every point of `Wpoly.interiorRegion`. -/
theorem injOn_gbcMap_of_convex {n : ℕ} {Vpoly Wpoly : Polygon ℂ n} {ϕ : Fin n → ℂ → ℝ}
    (hV : Vpoly.IsPositivelyOriented) (hW : Wpoly.IsPositivelyOriented)
    (hWc : Convex ℝ Wpoly.closedRegion) (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    InjOn (gbcMap Wpoly ϕ) Vpoly.closedRegion ∧
      InjOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion ∧
      ∀ w ∈ Wpoly.interiorRegion,
        (Vpoly.interiorRegion ∩ (gbcMap Wpoly ϕ) ⁻¹' {w}).ncard = 1 := by
  obtain ⟨hbij_int, hbij_cl, -, -, -⟩ := bijOn_gbcMap_of_convex hV hW hWc hϕ
  refine ⟨hbij_cl.injOn, hbij_int.injOn, fun w hw ↦ ?_⟩
  obtain ⟨z, hzV, rfl⟩ := hbij_int.surjOn hw
  have hfib : Vpoly.interiorRegion ∩ (gbcMap Wpoly ϕ) ⁻¹' {gbcMap Wpoly ϕ z} = {z} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hxV, hxEq⟩ ↦ hbij_int.injOn hxV hzV hxEq, ?_⟩
    rintro rfl
    exact ⟨hzV, rfl⟩
  rw [hfib, Set.ncard_singleton]

/-- **Canonical existence and bijectivity of harmonic GBC maps (`Theorem \ref{harbi}`)**: for any
positively oriented simple polygon `Vpoly` and any positively oriented convex-region polygon
`Wpoly` with `n` vertices, there exists a unique harmonic GBC family `ϕ` on `Vpoly` (unique on
`Vpoly.closedRegion`), and `gbcMap Wpoly ϕ` is a diffeomorphism on interiors and a bijection on
closed regions. -/
theorem exists_isHarmonicGBCFamily_bijOn_of_convex {n : ℕ} {Vpoly Wpoly : Polygon ℂ n}
    (hV : Vpoly.IsPositivelyOriented) (hW : Wpoly.IsPositivelyOriented)
    (hWc : Convex ℝ Wpoly.closedRegion) :
    ∃ ϕ : Fin n → ℂ → ℝ, IsHarmonicGBCFamily Vpoly ϕ ∧
      (∀ ψ : Fin n → ℂ → ℝ, IsHarmonicGBCFamily Vpoly ψ →
        ∀ i : Fin n, EqOn (ψ i) (ϕ i) Vpoly.closedRegion) ∧
      BijOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion Wpoly.interiorRegion ∧
      BijOn (gbcMap Wpoly ϕ) Vpoly.closedRegion Wpoly.closedRegion ∧
      (∀ z ∈ Vpoly.interiorRegion, 0 < (fderiv ℝ (gbcMap Wpoly ϕ) z).det) ∧
      ContDiffOn ℝ ⊤ (gbcMap Wpoly ϕ) Vpoly.interiorRegion ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion)
        Wpoly.interiorRegion := by
  have : NeZero n := ⟨by have := hV.three_le; omega⟩
  obtain ⟨ϕ, hϕ, huniq⟩ := existsUnique_on_closedRegion_isHarmonicGBCFamily hV.isSimple
  obtain ⟨hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩ := bijOn_gbcMap_of_convex hV hW hWc hϕ
  exact ⟨ϕ, hϕ, huniq, hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩

/-- Specialization of `bijOn_gbcMap_of_convex` when the target polygon is a strictly positively
convex polygon in `EuclideanSpace ℝ (Fin 2)` mapped into `ℂ` via `planeToComplexL2`. -/
theorem bijOn_gbcMap_of_strictlyPosConvex {n : ℕ} {Vpoly : Polygon ℂ n}
    {Wraw : Polygon (EuclideanSpace ℝ (Fin 2)) n} {ϕ : Fin n → ℂ → ℝ}
    (hV : Vpoly.IsPositivelyOriented) (hWc : Wraw.IsStrictlyPosConvex stdPlaneOrientation)
    (hϕ : IsHarmonicGBCFamily Vpoly ϕ) :
    BijOn (gbcMap (Wraw.map planeToComplexL2) ϕ)
        Vpoly.interiorRegion (Wraw.map planeToComplexL2).interiorRegion ∧
      BijOn (gbcMap (Wraw.map planeToComplexL2) ϕ)
        Vpoly.closedRegion (Wraw.map planeToComplexL2).closedRegion ∧
      (∀ z ∈ Vpoly.interiorRegion,
        0 < (fderiv ℝ (gbcMap (Wraw.map planeToComplexL2) ϕ) z).det) ∧
      ContDiffOn ℝ ⊤ (gbcMap (Wraw.map planeToComplexL2) ϕ) Vpoly.interiorRegion ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (gbcMap (Wraw.map planeToComplexL2) ϕ)
        Vpoly.interiorRegion) (Wraw.map planeToComplexL2).interiorRegion :=
  bijOn_gbcMap_of_convex hV (isPositivelyOriented_map_planeToComplexL2 hWc)
    (convex_closedRegion_map_planeToComplexL2 hWc) hϕ

/-- **Inactive vertex insertion matching (`Section 1`)**: when `Vpoly : Polygon ℂ n` has one fewer
vertex than `Wpoly : Polygon ℂ (n + 1)` with convex `Wpoly.closedRegion`, inserting an inactive
collinear vertex `Vpoly.edgePath ℝ i s` (`s ∈ Ioo 0 1`) produces a positively oriented `(n + 1)`-gon
`Vpoly' = Vpoly.insertVertex i (Vpoly.edgePath ℝ i s)` having the exact same interior and closed
regions as `Vpoly`, and a harmonic GBC family `ϕ'` on `Vpoly'` whose GBC map `gbcMap Wpoly ϕ'` is a
diffeomorphism `Vpoly.interiorRegion → Wpoly.interiorRegion` and a bijection
`Vpoly.closedRegion → Wpoly.closedRegion`. -/
theorem exists_isHarmonicGBCFamily_insertVertex_bijOn_of_convex {n : ℕ}
    {Vpoly : Polygon ℂ n} {Wpoly : Polygon ℂ (n + 1)}
    (hV : Vpoly.IsPositivelyOriented) (hW : Wpoly.IsPositivelyOriented)
    (hWc : Convex ℝ Wpoly.closedRegion) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let Vpoly' := Vpoly.insertVertex i (Vpoly.edgePath ℝ i s)
    Vpoly'.IsPositivelyOriented ∧
      Vpoly'.interiorRegion = Vpoly.interiorRegion ∧
      Vpoly'.closedRegion = Vpoly.closedRegion ∧
      ∃ ϕ' : Fin (n + 1) → ℂ → ℝ, IsHarmonicGBCFamily Vpoly' ϕ' ∧
        BijOn (gbcMap Wpoly ϕ') Vpoly.interiorRegion Wpoly.interiorRegion ∧
        BijOn (gbcMap Wpoly ϕ') Vpoly.closedRegion Wpoly.closedRegion ∧
        (∀ z ∈ Vpoly.interiorRegion, 0 < (fderiv ℝ (gbcMap Wpoly ϕ') z).det) ∧
        ContDiffOn ℝ ⊤ (gbcMap Wpoly ϕ') Vpoly.interiorRegion ∧
        ContDiffOn ℝ ⊤ (Function.invFunOn (gbcMap Wpoly ϕ') Vpoly.interiorRegion)
          Wpoly.interiorRegion := by
  intro Vpoly'
  have hV' : Vpoly'.IsPositivelyOriented := isPositivelyOriented_insertVertex_edgePath hV i hs
  have hint : Vpoly'.interiorRegion = Vpoly.interiorRegion :=
    interiorRegion_insertVertex_edgePath Vpoly i hs
  have hcl : Vpoly'.closedRegion = Vpoly.closedRegion :=
    closedRegion_insertVertex_edgePath Vpoly i hs
  obtain ⟨ϕ', hϕ', -, hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩ :=
    exists_isHarmonicGBCFamily_bijOn_of_convex hV' hW hWc
  rw [hint] at hbij_int hdet hcd hcd_inv
  rw [hcl] at hbij_cl
  exact ⟨hV', hint, hcl, ϕ', hϕ', hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩

end PolygonBijectivityTheorems

section JointNonVacuityWitness

/-- Concrete positively oriented square `(0, 1, 1 + i, i)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def unitSquareE2 : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]⟩

private lemma unitSquareE2_isStrictlyPosConvex :
    unitSquareE2.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkir ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hki
    | exact absurd (by decide) hkir
    | simp [unitSquareE2, Fin.reduceFinMk, vsub_eq_sub, finRotate_apply]

/-- **Joint intended-domain non-vacuity**: there exist positively oriented simple quadrilaterals
`Vpoly, Wpoly : Polygon ℂ 4` (the diamond `(1, i, -1, -i)` and the mapped unit square, neither a
triangle nor degenerate) with `Wpoly.closedRegion` convex and a harmonic GBC family `ϕ` on `Vpoly`
satisfying all joint hypotheses and conclusions of `Theorem \ref{harbi}` and
`Theorem \ref{harbi2}` (interior/closed bijectivity, strictly positive Jacobian determinant, and
smooth interior diffeomorphism). -/
theorem exists_nondegenerate_quad_harmonicGBC_bijOn :
    ∃ (Vpoly Wpoly : Polygon ℂ 4) (ϕ : Fin 4 → ℂ → ℝ),
      Vpoly.IsPositivelyOriented ∧ Wpoly.IsPositivelyOriented ∧
      Convex ℝ Wpoly.closedRegion ∧ IsHarmonicGBCFamily Vpoly ϕ ∧
      BijOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion Wpoly.interiorRegion ∧
      BijOn (gbcMap Wpoly ϕ) Vpoly.closedRegion Wpoly.closedRegion ∧
      (∀ z ∈ Vpoly.interiorRegion, 0 < (fderiv ℝ (gbcMap Wpoly ϕ) z).det) ∧
      ContDiffOn ℝ ⊤ (gbcMap Wpoly ϕ) Vpoly.interiorRegion ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (gbcMap Wpoly ϕ) Vpoly.interiorRegion)
        Wpoly.interiorRegion := by
  let Vraw : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]]⟩
  have hVc : Vraw.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨by norm_num, fun i k hki hkir ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
      stdPlaneOrientation_areaForm_apply]
    fin_cases i <;> fin_cases k <;>
      first
      | exact absurd rfl hki
      | exact absurd (by decide) hkir
      | simp [Vraw, Fin.reduceFinMk, vsub_eq_sub, finRotate_apply]
  let Vpoly := Vraw.map planeToComplexL2
  let Wpoly := unitSquareE2.map planeToComplexL2
  have hV : Vpoly.IsPositivelyOriented := isPositivelyOriented_map_planeToComplexL2 hVc
  have hW : Wpoly.IsPositivelyOriented :=
    isPositivelyOriented_map_planeToComplexL2 unitSquareE2_isStrictlyPosConvex
  have hWc : Convex ℝ Wpoly.closedRegion :=
    convex_closedRegion_map_planeToComplexL2 unitSquareE2_isStrictlyPosConvex
  obtain ⟨ϕ, hϕ, -, hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩ :=
    exists_isHarmonicGBCFamily_bijOn_of_convex hV hW hWc
  exact ⟨Vpoly, Wpoly, ϕ, hV, hW, hWc, hϕ, hbij_int, hbij_cl, hdet, hcd, hcd_inv⟩

end JointNonVacuityWitness

end Papers.arxiv_2204_09769

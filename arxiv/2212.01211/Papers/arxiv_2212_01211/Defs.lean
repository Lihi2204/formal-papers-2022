module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Meijer, Tillmann Miltzow, "Sometimes
   Two Irrational Guards are Needed", arXiv:2212.01211, https://arxiv.org/abs/2212.01211, DOI:
   https://doi.org/10.46298/dmtcs.11563. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Art Gallery Problem Definitions, Jordan Filled-Hull Bridge, Scaling, and Rational Lines

Core geometric definitions for the formalization of *Sometimes Two Irrational Guards are Needed*
by Lucas Meijer and Tillmann Miltzow (`arXiv:2212.01211`, Sections 1, 2, and 4) on the Euclidean
plane `EuclideanSpace ℝ (Fin 2)` using Mathlib's `Polygon` and TauCeti's `TauCeti.SimplePolygon`
and `TauCeti.filledHull`.

## Main definitions

* `pt`: constructs a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`.
* `HasRationalCoords`, `HasIntegerCoords`, `HasRationalVertices`, `HasIntegerVertices`:
  rationality and integrality predicates for planar points and simple polygons.
* `polygonRegion`: the closed polygonal region `TauCeti.filledHull (P.toPolygon.boundary ℝ)`
  bounded by a planar simple polygon `P`.
* `Sees`, `visibilityPolygon`, `IsGuardSet`: standard art gallery visibility and guarding.
* `IsMonotonePolygon`: monotonicity of a simple polygon (existence of a nonzero direction whose
  orthogonal lines intersect `polygonRegion P` in connected sets).
* `scalePolygon`: positive dilation of a planar simple polygon (Section 1.1, integer coordinates).
* `IsRationalLine`, `OnLine`: non-vertical lines `y = m x + n` and rationality (Section 4).

## Main results

* `lineMap_zero`, `lineMap_one`: coordinatewise `AffineMap.lineMap` formulas in
  `EuclideanSpace ℝ (Fin 2)`.
* `isJordanCurve_boundary`: the boundary of a planar simple polygon is a Jordan curve.
* `polygonRegion_eq_of_frontier_and_ray`: any bounded set `D ⊆ ℝ²` whose frontier lies in
  `P.toPolygon.boundary ℝ` and whose complement admits escaping rays disjoint from the boundary
  coincides with `polygonRegion P`.
* `isGuardSet_scale_iff`, `isMonotonePolygon_scalePolygon`: invariance of guarding and
  monotonicity under positive scaling.
* `exists_unique_rationalLine_of_two_points`, `inter_rationalLines_rational`,
  `irrationalPoint_at_most_one_rationalLine`, `irrationalLine_at_most_one_rationalPoint`:
  incidence properties of rational and irrational lines (Section 4).
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Planar point constructors and coordinates -/

/-- Construct the point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
theorem pt_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

@[simp]
theorem pt_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

/-- Every point of `EuclideanSpace ℝ (Fin 2)` equals `pt (p 0) (p 1)`. -/
@[simp]
theorem pt_eta (p : EuclideanSpace ℝ (Fin 2)) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

/-- Coordinate extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem plane_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i <;> assumption

/-- Coordinatewise addition for `pt`. -/
@[simp]
theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) := by
  apply plane_ext <;> simp

/-- Coordinatewise scalar multiplication for `pt`. -/
@[simp]
theorem smul_pt (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  apply plane_ext <;> simp

/-- Coordinatewise `AffineMap.lineMap` formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem lineMap_zero (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    AffineMap.lineMap p q t 0 = (1 - t) * p 0 + t * q 0 := by
  simp [AffineMap.lineMap_apply_module]

/-- Second coordinate of `AffineMap.lineMap` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem lineMap_one (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    AffineMap.lineMap p q t 1 = (1 - t) * p 1 + t * q 1 := by
  simp [AffineMap.lineMap_apply_module]

/-- Coordinatewise `inner` product in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_plane (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### Rational and integer coordinates -/

/-- A point in `ℝ²` has rational coordinates when both coordinates lie in `ℚ`. -/
def HasRationalCoords (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ q : ℚ, p 0 = q) ∧ (∃ q : ℚ, p 1 = q)

/-- A point in `ℝ²` has integer coordinates when both coordinates lie in `ℤ`. -/
def HasIntegerCoords (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ z : ℤ, p 0 = z) ∧ (∃ z : ℤ, p 1 = z)

/-- A simple polygon has rational vertices when every vertex has rational coordinates. -/
def HasRationalVertices (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin P.numVertices, HasRationalCoords (P.toPolygon i)

/-- A simple polygon has integer vertices when every vertex has integer coordinates. -/
def HasIntegerVertices (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin P.numVertices, HasIntegerCoords (P.toPolygon i)

/-- Characterization of `HasRationalCoords`. -/
theorem hasRationalCoords_iff {p : EuclideanSpace ℝ (Fin 2)} :
    HasRationalCoords p ↔ (∃ q : ℚ, p 0 = q) ∧ (∃ q : ℚ, p 1 = q) := Iff.rfl

/-- Characterization of `HasIntegerCoords`. -/
theorem hasIntegerCoords_iff {p : EuclideanSpace ℝ (Fin 2)} :
    HasIntegerCoords p ↔ (∃ z : ℤ, p 0 = z) ∧ (∃ z : ℤ, p 1 = z) := Iff.rfl

/-- Characterization of `HasRationalVertices`. -/
theorem hasRationalVertices_iff {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} :
    HasRationalVertices P ↔ ∀ i : Fin P.numVertices, HasRationalCoords (P.toPolygon i) := Iff.rfl

/-- Characterization of `HasIntegerVertices`. -/
theorem hasIntegerVertices_iff {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} :
    HasIntegerVertices P ↔ ∀ i : Fin P.numVertices, HasIntegerCoords (P.toPolygon i) := Iff.rfl

/-- A point with rational coordinates cannot have an irrational first coordinate. -/
theorem HasRationalCoords.not_irrational_zero {p : EuclideanSpace ℝ (Fin 2)}
    (h : HasRationalCoords p) : ¬ Irrational (p 0) := by
  rcases h.1 with ⟨q, hq⟩
  intro hirr
  exact hirr ⟨q, hq.symm⟩

/-- A point with rational coordinates cannot have an irrational second coordinate. -/
theorem HasRationalCoords.not_irrational_one {p : EuclideanSpace ℝ (Fin 2)}
    (h : HasRationalCoords p) : ¬ Irrational (p 1) := by
  rcases h.2 with ⟨q, hq⟩
  intro hirr
  exact hirr ⟨q, hq.symm⟩

/-- Every point with integer coordinates has rational coordinates. -/
theorem HasIntegerCoords.hasRationalCoords {p : EuclideanSpace ℝ (Fin 2)}
    (h : HasIntegerCoords p) : HasRationalCoords p := by
  rcases h with ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩
  exact ⟨⟨z₀, by simpa using hz₀⟩, ⟨z₁, by simpa using hz₁⟩⟩

/-- Scaling by a rational preserves `HasRationalCoords`. -/
theorem HasRationalCoords.smul_rat {p : EuclideanSpace ℝ (Fin 2)} (h : HasRationalCoords p)
    (c : ℚ) : HasRationalCoords ((c : ℝ) • p) := by
  rcases h with ⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩
  exact ⟨⟨c * q₀, by simp [hq₀]⟩, ⟨c * q₁, by simp [hq₁]⟩⟩

/-! ### Art Gallery Problem definitions -/

/-- The closed polygonal region bounded by a planar simple polygon `P`: its boundary together with
its bounded complementary component (`TauCeti.filledHull`). -/
noncomputable def polygonRegion (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull (P.toPolygon.boundary ℝ)

/-- Two points `p` and `q` see each other in `S` if the closed line segment `pq` is contained in
`S`. -/
def Sees (S : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  segment ℝ p q ⊆ S

/-- The visibility polygon `vis(g)` of a guard `g` in `S`: all points of `S` seen by `g`. -/
def visibilityPolygon (S : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ S | Sees S g p}

/-- A set `G` guards a region `S` if `G ⊆ S` and every point `p ∈ S` is seen by some guard
`g ∈ G`. -/
def IsGuardSet (S G : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  G ⊆ S ∧ ∀ p ∈ S, ∃ g ∈ G, Sees S g p

/-- Characterization of `Sees`. -/
theorem sees_iff_subset {S : Set (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)} :
    Sees S p q ↔ segment ℝ p q ⊆ S := Iff.rfl

/-- Membership characterization for `visibilityPolygon`. -/
theorem mem_visibilityPolygon_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ visibilityPolygon S g ↔ p ∈ S ∧ Sees S g p := Iff.rfl

/-- Characterization of `IsGuardSet`. -/
theorem isGuardSet_iff {S G : Set (EuclideanSpace ℝ (Fin 2))} :
    IsGuardSet S G ↔ G ⊆ S ∧ ∀ p ∈ S, ∃ g ∈ G, Sees S g p := Iff.rfl

/-- Visibility is symmetric. -/
theorem Sees.symm {S : Set (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (h : Sees S p q) : Sees S q p := by
  rwa [Sees, segment_symm]

/-- If `g` sees `p` in `S`, then `g ∈ S`. -/
theorem Sees.left_mem {S : Set (EuclideanSpace ℝ (Fin 2))} {g p : EuclideanSpace ℝ (Fin 2)}
    (h : Sees S g p) : g ∈ S :=
  h (left_mem_segment ℝ g p)

/-- If `g` sees `p` in `S`, then `p ∈ S`. -/
theorem Sees.right_mem {S : Set (EuclideanSpace ℝ (Fin 2))} {g p : EuclideanSpace ℝ (Fin 2)}
    (h : Sees S g p) : p ∈ S :=
  h (right_mem_segment ℝ g p)

/-- Characterization of `Sees` via `AffineMap.lineMap` on `[0, 1]`. -/
theorem sees_iff_lineMap {S : Set (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)} :
    Sees S p q ↔ ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ S := by
  rw [Sees, segment_eq_image_lineMap, image_subset_iff]
  rfl

/-- A simple polygon `P` is monotone if there exists a nonzero direction `u` such that every line
orthogonal to `u` intersects `polygonRegion P` in a preconnected (equivalently convex) set. -/
def IsMonotonePolygon (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 2),
    u ≠ 0 ∧ ∀ c : ℝ, IsPreconnected (polygonRegion P ∩ {p | inner ℝ p u = c})

/-- Characterization of `IsMonotonePolygon`. -/
theorem isMonotonePolygon_iff {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsMonotonePolygon P ↔ ∃ u : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ ∀ c : ℝ, IsPreconnected (polygonRegion P ∩ {p | inner ℝ p u = c}) := Iff.rfl

/-- Constructor lemma for `IsMonotonePolygon`. -/
theorem isMonotonePolygon_of_direction {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h : ∀ c : ℝ, IsPreconnected (polygonRegion P ∩ {p | inner ℝ p u = c})) :
    IsMonotonePolygon P :=
  ⟨u, hu, h⟩

/-! ### Jordan curve boundary and filled-hull characterization -/

/-- The boundary of any planar simple polygon is a Jordan curve. -/
theorem isJordanCurve_boundary (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.IsJordanCurve (P.toPolygon.boundary ℝ) := by
  rw [TauCeti.isJordanCurve_iff]
  have hemb : Topology.IsEmbedding P.realize := P.isClosedEmbedding_realize.isEmbedding
  have hrange : range P.realize = P.toPolygon.boundary ℝ := P.range_realize
  let e : Circle ≃ₜ P.toPolygon.boundary ℝ :=
    (hemb.toHomeomorph).trans (Homeomorph.setCongr hrange)
  exact ⟨e.symm⟩

/-- **Ray-escape characterization of `polygonRegion`**: if `D ⊆ ℝ²` is bounded, its frontier is
contained in `P.toPolygon.boundary ℝ`, and every point outside `D` admits an unbounded ray disjoint
from `P.toPolygon.boundary ℝ`, then `polygonRegion P = D`. -/
theorem polygonRegion_eq_of_frontier_and_ray
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : Bornology.IsBounded D)
    (hfr : frontier D ⊆ P.toPolygon.boundary ℝ)
    (hray : ∀ x ∉ D, ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → x + t • v ∉ P.toPolygon.boundary ℝ) :
    polygonRegion P = D := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (TauCeti.subset_filledHull_of_frontier_subset hD hfr)
  by_contra hxD
  obtain ⟨v, hv, hdisj⟩ := hray x hxD
  let ray : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ x + t • v) '' Ici 0
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : IsPreconnected ray := isPreconnected_Ici.image _ hcont.continuousOn
  have hxray : x ∈ ray := ⟨0, le_rfl, by simp⟩
  have hsub : ray ⊆ (P.toPolygon.boundary ℝ)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hdisj t ht
  have hcomp : ray ⊆ connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ x :=
    hpre.subset_connectedComponentIn hxray hsub
  have hbdd : Bornology.IsBounded ray := (TauCeti.mem_filledHull_iff.mp hx).subset hcomp
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall x |>.mp hbdd
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hvpos.le
  have hmem : x + t • v ∈ Metric.closedBall x R := hR ⟨t, ht0, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht0] at hmem
  have heq : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith [le_max_left R 0]

/-! ### Positive scaling invariance (Section 1.1, integer coordinates) -/

/-- Positive scaling of a planar simple polygon by `c > 0`. -/
@[expose] noncomputable def scalePolygon (c : ℝ) (hc : 0 < c)
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) where
  numVertices := P.numVertices
  neZero := P.neZero
  toPolygon := P.toPolygon.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) c)
  isSimple := by
    refine P.isSimple.map ?_
    intro x y hxy
    have hsmul : c • x = c • y := by simpa [AffineMap.homothety_apply] using hxy
    exact smul_right_injective _ hc.ne' hsmul

@[simp]
theorem scalePolygon_numVertices (c : ℝ) (hc : 0 < c)
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    (scalePolygon c hc P).numVertices = P.numVertices := rfl

@[simp]
theorem scalePolygon_vertex (c : ℝ) (hc : 0 < c)
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin P.numVertices) :
    (scalePolygon c hc P).toPolygon i = c • P.toPolygon i := by
  simp [scalePolygon, AffineMap.homothety_apply]

/-- Positive scaling maps `polygonRegion P` to `c • polygonRegion P`. -/
theorem polygonRegion_scalePolygon (c : ℝ) (hc : 0 < c)
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    polygonRegion (scalePolygon c hc P) = (fun p ↦ c • p) '' polygonRegion P := by
  have hbd : (scalePolygon c hc P).toPolygon.boundary ℝ =
      (fun p ↦ c • p) '' P.toPolygon.boundary ℝ := by
    have hmap := P.toPolygon.boundary_map (R := ℝ)
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) c)
    change (P.toPolygon.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) c)).boundary ℝ = _
    rw [hmap]
    ext z
    simp [AffineMap.homothety_apply]
  let h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have hsmul_eq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ c • p) = h := rfl
  have hbd' : (scalePolygon c hc P).toPolygon.boundary ℝ = h '' P.toPolygon.boundary ℝ := by
    simpa [hsmul_eq] using hbd
  rw [polygonRegion, polygonRegion, hbd', hsmul_eq]
  have hbdd_smul : ∀ {d : ℝ} (_ : 0 < d) {S : Set (EuclideanSpace ℝ (Fin 2))},
      Bornology.IsBounded S → Bornology.IsBounded ((fun p ↦ d • p) '' S) := by
    intro d hd S hS
    rw [Metric.isBounded_iff_subset_closedBall 0] at hS ⊢
    obtain ⟨R, hR⟩ := hS
    refine ⟨d * max R 0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hpR := hR hp
    rw [Metric.mem_closedBall, dist_zero_right] at hpR ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (le_trans hpR (le_max_left R 0)) hd.le
  ext z
  obtain ⟨x, rfl⟩ := h.surjective z
  simp only [Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
    TauCeti.mem_filledHull_iff]
  by_cases hx : x ∈ P.toPolygon.boundary ℝ
  · have hhx : h x ∈ h '' P.toPolygon.boundary ℝ := ⟨x, hx, rfl⟩
    have hx' : x ∉ (P.toPolygon.boundary ℝ)ᶜ := not_not.mpr hx
    have hhx' : h x ∉ (h '' P.toPolygon.boundary ℝ)ᶜ := not_not.mpr hhx
    simp [connectedComponentIn_eq_empty hx', connectedComponentIn_eq_empty hhx']
  · have hcomp : h '' connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ x =
        connectedComponentIn (h '' P.toPolygon.boundary ℝ)ᶜ (h x) := by
      rw [← h.image_compl]
      exact Homeomorph.image_connectedComponentIn h hx
    rw [← hcomp]
    constructor
    · intro hb
      have hinv : (fun p : EuclideanSpace ℝ (Fin 2) ↦ c⁻¹ • p) ''
          (h '' connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ x) =
          connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ x := by
        ext y
        simp only [Set.mem_image, h, Homeomorph.smulOfNeZero_apply]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa [inv_smul_smul₀ hc.ne'] using hw
        · intro hy
          exact ⟨c • y, ⟨y, hy, rfl⟩, inv_smul_smul₀ hc.ne' y⟩
      rw [← hinv]
      exact hbdd_smul (inv_pos.mpr hc) hb
    · intro hb
      exact hbdd_smul hc hb

/-- Positive scaling preserves visibility. -/
theorem sees_scale_iff (c : ℝ) (hc : 0 < c) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    Sees ((fun x ↦ c • x) '' S) (c • p) (c • q) ↔ Sees S p q := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    smul_right_injective _ hc.ne'
  simp only [sees_iff_lineMap, Set.mem_image]
  constructor
  · intro h t ht
    obtain ⟨w, hw, hweq⟩ := h t ht
    have hlm : AffineMap.lineMap (c • p) (c • q) t = c • AffineMap.lineMap p q t := by
      simp [AffineMap.lineMap_apply_module, smul_add, smul_smul, mul_comm]
    rw [hlm] at hweq
    rwa [← hinj hweq]
  · intro h t ht
    refine ⟨AffineMap.lineMap p q t, h t ht, ?_⟩
    simp [AffineMap.lineMap_apply_module, smul_add, smul_smul, mul_comm]

/-- Positive scaling preserves guard sets. -/
theorem isGuardSet_scale_iff (c : ℝ) (hc : 0 < c) {S G : Set (EuclideanSpace ℝ (Fin 2))} :
    IsGuardSet ((fun x ↦ c • x) '' S) ((fun x ↦ c • x) '' G) ↔ IsGuardSet S G := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    smul_right_injective _ hc.ne'
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨fun g hg ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hsub ⟨g, hg, rfl⟩
      rwa [← hinj hweq]
    · obtain ⟨_, ⟨g, hg, rfl⟩, hsee⟩ := hcov (c • p) ⟨p, hp, rfl⟩
      exact ⟨g, hg, (sees_scale_iff c hc).mp hsee⟩
  · rintro ⟨hsub, hcov⟩
    refine ⟨image_mono hsub, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨g, hg, hsee⟩ := hcov p hp
    exact ⟨c • g, ⟨g, hg, rfl⟩, (sees_scale_iff c hc).mpr hsee⟩

/-- Positive scaling preserves monotonicity of a simple polygon. -/
theorem isMonotonePolygon_scalePolygon (c : ℝ) (hc : 0 < c)
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsMonotonePolygon P) :
    IsMonotonePolygon (scalePolygon c hc P) := by
  rcases hM with ⟨u, hu, hconn⟩
  refine ⟨u, hu, fun d ↦ ?_⟩
  rw [polygonRegion_scalePolygon c hc P]
  have hset : ((fun p ↦ c • p) '' polygonRegion P) ∩ {p | inner ℝ p u = d} =
      (fun p ↦ c • p) '' (polygonRegion P ∩ {p | inner ℝ p u = d / c}) := by
    ext z
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hinner⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [real_inner_smul_left] at hinner
      exact (eq_div_iff hc.ne').mpr (by linarith)
    · rintro ⟨p, ⟨hp, hinner⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rw [real_inner_smul_left, hinner]
      exact mul_div_cancel₀ d hc.ne'
  rw [hset]
  exact (hconn (d / c)).image _ (continuous_const_smul c).continuousOn

/-! ### Rational and irrational lines (Section 4) -/

/-- A non-vertical line `y = m * x + b` in `ℝ²` is rational if both slope `m` and intercept `b`
are rational numbers (Section 4, `main.tex:693`). -/
def IsRationalLine (m b : ℝ) : Prop :=
  (∃ q : ℚ, m = q) ∧ (∃ q : ℚ, b = q)

/-- Point `p` lies on the non-vertical line `y = m * x + b`. -/
def OnLine (m b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 1 = m * p 0 + b

/-- Characterization of `IsRationalLine`. -/
theorem isRationalLine_iff {m b : ℝ} :
    IsRationalLine m b ↔ (∃ q : ℚ, m = q) ∧ (∃ q : ℚ, b = q) := Iff.rfl

/-- Characterization of `OnLine`. -/
theorem onLine_iff {m b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    OnLine m b p ↔ p 1 = m * p 0 + b := Iff.rfl

/-- Two distinct rational points with different first coordinates determine a unique rational line
(Section 4, `main.tex:695`). -/
theorem exists_unique_rationalLine_of_two_points {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : HasRationalCoords p) (hq : HasRationalCoords q) (hx : p 0 ≠ q 0) :
    ∃! mb : ℝ × ℝ, OnLine mb.1 mb.2 p ∧ OnLine mb.1 mb.2 q ∧ IsRationalLine mb.1 mb.2 := by
  rcases hp with ⟨⟨px, hpx⟩, ⟨py, hpy⟩⟩
  rcases hq with ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩
  have hqne : px ≠ qx := fun h ↦ hx (by rw [hpx, hqx, h])
  have hdne : (px : ℝ) - (qx : ℝ) ≠ 0 := by
    intro h
    exact hx (by linarith)
  let mq : ℚ := (py - qy) / (px - qx)
  let bq : ℚ := py - mq * px
  refine ⟨((mq : ℝ), (bq : ℝ)), ⟨?_, ?_, ⟨⟨mq, rfl⟩, ⟨bq, rfl⟩⟩⟩, ?_⟩
  · simp only [OnLine, hpx, hpy, bq, Rat.cast_sub, Rat.cast_mul]
    ring
  · simp only [OnLine, hqx, hqy, mq, bq]
    push_cast
    field_simp [hdne]
    ring
  · rintro ⟨m, b⟩ ⟨hmp, hmq, -⟩
    have hm : m = mq := by
      have hsub : p 1 - q 1 = m * (p 0 - q 0) := by
        simp only [OnLine] at hmp hmq
        linarith
      rw [hpx, hpy, hqx, hqy] at hsub
      have hmq' : (mq : ℝ) = ((py : ℝ) - (qy : ℝ)) / ((px : ℝ) - (qx : ℝ)) := by
        simp [mq]
      rw [hmq', eq_div_iff hdne]
      linarith
    have hb : b = bq := by
      simp only [OnLine, hpx, hpy, hm] at hmp
      simp only [bq, Rat.cast_sub, Rat.cast_mul]
      linarith
    exact Prod.ext hm hb

/-- Two rational lines with distinct slopes intersect at a point with rational coordinates
(Section 4, `main.tex:696`). -/
theorem inter_rationalLines_rational {m₁ b₁ m₂ b₂ : ℝ}
    (h₁ : IsRationalLine m₁ b₁) (h₂ : IsRationalLine m₂ b₂) (hm : m₁ ≠ m₂)
    {p : EuclideanSpace ℝ (Fin 2)} (hp₁ : OnLine m₁ b₁ p) (hp₂ : OnLine m₂ b₂ p) :
    HasRationalCoords p := by
  rcases h₁ with ⟨⟨qm₁, hm₁⟩, ⟨qb₁, hb₁⟩⟩
  rcases h₂ with ⟨⟨qm₂, hm₂⟩, ⟨qb₂, hb₂⟩⟩
  have hne : (qm₁ : ℝ) - (qm₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (by rwa [← hm₁, ← hm₂])
  have hx : p 0 = (((qb₂ - qb₁) / (qm₁ - qm₂) : ℚ) : ℝ) := by
    simp only [OnLine] at hp₁ hp₂
    push_cast
    rw [eq_div_iff hne]
    rw [hm₁, hb₁] at hp₁
    rw [hm₂, hb₂] at hp₂
    linarith
  have hy : p 1 = ((qm₁ * ((qb₂ - qb₁) / (qm₁ - qm₂)) + qb₁ : ℚ) : ℝ) := by
    simp only [OnLine] at hp₁
    rw [hp₁, hm₁, hb₁, hx]
    push_cast
    ring
  exact ⟨⟨(qb₂ - qb₁) / (qm₁ - qm₂), hx⟩, ⟨qm₁ * ((qb₂ - qb₁) / (qm₁ - qm₂)) + qb₁, hy⟩⟩

/-- Any point without rational coordinates lies on at most one rational line
(Section 4, `main.tex:697`). -/
theorem irrationalPoint_at_most_one_rationalLine {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ¬ HasRationalCoords p) {m₁ b₁ m₂ b₂ : ℝ}
    (h₁ : IsRationalLine m₁ b₁) (h₂ : IsRationalLine m₂ b₂)
    (hp₁ : OnLine m₁ b₁ p) (hp₂ : OnLine m₂ b₂ p) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    exact hp (inter_rationalLines_rational h₁ h₂ hne hp₁ hp₂)
  refine ⟨hm, ?_⟩
  simp only [OnLine, hm] at hp₁ hp₂
  linarith

/-- Any irrational line contains at most one point with rational coordinates
(Section 4, `main.tex:698`). -/
theorem irrationalLine_at_most_one_rationalPoint {m b : ℝ} (h : ¬ IsRationalLine m b)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : HasRationalCoords p) (hq : HasRationalCoords q)
    (hpL : OnLine m b p) (hqL : OnLine m b q) :
    p = q := by
  by_cases hx : p 0 = q 0
  · apply plane_ext hx
    simp only [OnLine] at hpL hqL
    rw [hpL, hqL, hx]
  · exfalso
    obtain ⟨mb, ⟨hmbp, hmbq, hmbrat⟩, huniq⟩ :=
      exists_unique_rationalLine_of_two_points hp hq hx
    have hm_eq : m = mb.1 := by
      simp only [OnLine] at hpL hqL hmbp hmbq
      have h1 : (m - mb.1) * (p 0 - q 0) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hsub | hpx
      · linarith
      · exact absurd (sub_eq_zero.mp hpx) hx
    have hb_eq : b = mb.2 := by
      simp only [OnLine, hm_eq] at hpL hmbp
      linarith
    rw [hm_eq, hb_eq] at h
    exact h hmbrat

end Papers.arxiv_2212_01211

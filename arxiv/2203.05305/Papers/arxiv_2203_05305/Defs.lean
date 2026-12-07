module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "How to decide whether
   two convex octahedra are affinely equivalent using their natural developments only",
   arXiv:2203.05305, https://arxiv.org/abs/2203.05305. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.MetricSpace.Congruence

/-!
# Core Definitions for Combinatorial Octahedra, Natural Developments, and Equivalence

This module collects the foundational definitions for Victor Alexandrov's paper *How to decide
whether two convex octahedra are affinely equivalent using their natural developments only*
(`arXiv:2203.05305v1`), built on `SimpleGraph.octahedronGraph` and Euclidean 3-space `ℝ³`.

## Main declarations

* `opp`, `isOctEdge`, `isOctDiagonal`, `isOctFace`, `octEdges`, `octFaces`: the combinatorial
  structure of the octahedron on `Fin 6` under the special vertex enumeration
  (`0 ↔ 5`, `1 ↔ 4`, `2 ↔ 3`), directly aligned with `SimpleGraph.octahedronGraph`.
* `Vec3`, `det3`, `IsOctahedron`, `IsConvexOctahedron`, `octahedronSurface`: geometric and convex
  octahedra in `ℝ³` and their polyhedral boundary surface.
* `NaturalDevelopment`, `NaturalDevelopment.edgeLength`, `SameNaturalDevelopment`,
  `IsNaturalDevelopmentOf`: planar face triangles with edge gluing compatibility and natural
  developments of geometric octahedra.
* `AffinelyEquivalentOctahedra`, `AffinelyEquivalentOctahedraSurface`: labeled and unlabeled
  affine equivalence of octahedra in `ℝ³`.

## Source correspondence

* `alex_hs80.tex` (Section 2, lines 66–96): definitions of octahedron, diagonal, convex
  octahedron, and natural development.
* `alex_hs80.tex` (Section 3, Fig. 1, lines 164–180, 193–195): special vertex
  enumeration and affine equivalence of octahedra.

## Formalization Notes

None for the definitions in this module.
-/

public section

open scoped Congruent RealInnerProductSpace

namespace Papers.arxiv_2203_05305

/-! ### Combinatorial octahedron and special vertex enumeration -/

/-- Opposite vertex involution on the 6 vertices of an octahedron (`0 ↔ 5`, `1 ↔ 4`, `2 ↔ 3`). -/
@[expose] def opp (i : Fin 6) : Fin 6 := Fin.rev i

/-- Equational unfolding of `opp`. -/
theorem opp_def : opp = Fin.rev := rfl

/-- Definitional application of `opp`. -/
theorem opp_apply (i : Fin 6) : opp i = Fin.rev i := rfl

@[simp]
theorem opp_opp (i : Fin 6) : opp (opp i) = i := Fin.rev_rev i

theorem opp_injective : Function.Injective opp := Fin.rev_injective

@[simp]
theorem opp_inj {i j : Fin 6} : opp i = opp j ↔ i = j := opp_injective.eq_iff

@[simp]
theorem opp_ne_self (i : Fin 6) : opp i ≠ i := by fin_cases i <;> decide

@[simp]
theorem self_ne_opp (i : Fin 6) : i ≠ opp i := (opp_ne_self i).symm

/-- Combinatorial edge relation on the 6 vertices of an octahedron, defined as adjacency in
`SimpleGraph.octahedronGraph` (`PaperLib.Combinatorics.ElectricalNetwork.Platonic`). -/
@[expose] def isOctEdge (i j : Fin 6) : Prop := SimpleGraph.octahedronGraph.Adj i j

/-- Equational unfolding of `isOctEdge`. -/
theorem isOctEdge_def : isOctEdge = SimpleGraph.octahedronGraph.Adj := rfl

/-- Characterization of `isOctEdge` via distinctness and non-opposition. -/
theorem isOctEdge_iff (i j : Fin 6) : isOctEdge i j ↔ i ≠ j ∧ j ≠ opp i := by
  rw [isOctEdge_def, SimpleGraph.octahedronGraph_adj]
  have hsum : i.val + j.val ≠ 5 ↔ j ≠ opp i := by
    fin_cases i <;> fin_cases j <;> decide
  exact and_congr_right fun _ ↦ hsum

instance instDecidableRelIsOctEdge : DecidableRel isOctEdge :=
  SimpleGraph.instDecidableRelOctahedronGraphAdj

theorem isOctEdge.symm {i j : Fin 6} (h : isOctEdge i j) : isOctEdge j i := by
  revert i j h; decide

/-- Combinatorial diagonal relation on the 6 vertices of an octahedron: `i` and `j` form a
diagonal if and only if `j = opp i`. -/
@[expose] def isOctDiagonal (i j : Fin 6) : Prop := j = opp i

/-- Equational unfolding of `isOctDiagonal`. -/
theorem isOctDiagonal_def (i j : Fin 6) : isOctDiagonal i j = (j = opp i) := rfl

@[simp]
theorem isOctDiagonal_iff (i j : Fin 6) : isOctDiagonal i j ↔ j = opp i := Iff.rfl

instance instDecidableRelIsOctDiagonal : DecidableRel isOctDiagonal :=
  fun i j ↦ inferInstanceAs (Decidable (j = opp i))

/-- Combinatorial face relation on triples `(i, j, k)` of vertices of an octahedron:
`(i, j, k)` spans a triangular face if and only if all three pairs are combinatorial edges. -/
@[expose] def isOctFace (i j k : Fin 6) : Prop :=
  isOctEdge i j ∧ isOctEdge j k ∧ isOctEdge i k

/-- Equational unfolding of `isOctFace`. -/
theorem isOctFace_def (i j k : Fin 6) :
    isOctFace i j k = (isOctEdge i j ∧ isOctEdge j k ∧ isOctEdge i k) := rfl

theorem isOctFace_iff (i j k : Fin 6) :
    isOctFace i j k ↔ isOctEdge i j ∧ isOctEdge j k ∧ isOctEdge i k := Iff.rfl

instance instDecidableIsOctFace (i j k : Fin 6) : Decidable (isOctFace i j k) :=
  inferInstanceAs (Decidable (isOctEdge i j ∧ isOctEdge j k ∧ isOctEdge i k))

theorem isOctFace.perm12 {i j k : Fin 6} (h : isOctFace i j k) : isOctFace j i k := by
  revert i j k h; decide

theorem isOctFace.perm23 {i j k : Fin 6} (h : isOctFace i j k) : isOctFace i k j := by
  revert i j k h; decide

theorem isOctFace.perm123 {i j k : Fin 6} (h : isOctFace i j k) : isOctFace j k i := by
  revert i j k h; decide

theorem isOctFace.opp_third {i j k : Fin 6} (h : isOctFace i j k) : isOctFace i j (opp k) := by
  revert i j k h; decide

/-- The 12 canonical undirected edges `(i, j)` of the octahedron with `i < j`. -/
@[expose] def octEdges : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ isOctEdge p.1 p.2

/-- Equational unfolding of `octEdges`. -/
theorem octEdges_def :
    octEdges = Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ isOctEdge p.1 p.2 := rfl

/-- The 8 canonical faces `(i, j, k)` of the octahedron with `i < j < k`. -/
@[expose] def octFaces : Finset (Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ isOctFace t.1 t.2.1 t.2.2

/-- Equational unfolding of `octFaces`. -/
theorem octFaces_def :
    octFaces = Finset.univ.filter fun t : Fin 6 × Fin 6 × Fin 6 ↦
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ isOctFace t.1 t.2.1 t.2.2 := rfl

/-! ### Geometric octahedron, convexity, and polyhedral surface -/

/-- Euclidean 3-space `ℝ³` carrying vertex realizations of an octahedron. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Oriented 3-dimensional determinant `det [u, v, w]` of three vectors in `ℝ³`. -/
def det3 (u v w : Vec3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Equational unfolding of `det3`. -/
theorem det3_def (u v w : Vec3) :
    det3 u v w =
      u 0 * (v 1 * w 2 - v 2 * w 1) -
      u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by rfl

/-- A vertex configuration `x : Fin 6 → Vec3` defines a geometric octahedron in `ℝ³` if every
combinatorial face is non-collinear and no two adjacent faces lie in the same plane. -/
def IsOctahedron (x : Fin 6 → Vec3) : Prop :=
  (∀ i j k, isOctFace i j k → AffineIndependent ℝ ![x i, x j, x k]) ∧
  (∀ i j k, isOctFace i j k → det3 (x j - x i) (x k - x i) (x (opp k) - x i) ≠ 0)

/-- Equational unfolding of `IsOctahedron`. -/
theorem isOctahedron_def (x : Fin 6 → Vec3) :
    IsOctahedron x =
      ((∀ i j k, isOctFace i j k → AffineIndependent ℝ ![x i, x j, x k]) ∧
      (∀ i j k, isOctFace i j k → det3 (x j - x i) (x k - x i) (x (opp k) - x i) ≠ 0)) := by rfl

/-- Logical characterization of `IsOctahedron`. -/
@[simp]
theorem isOctahedron_iff {x : Fin 6 → Vec3} :
    IsOctahedron x ↔
      (∀ i j k, isOctFace i j k → AffineIndependent ℝ ![x i, x j, x k]) ∧
      (∀ i j k, isOctFace i j k → det3 (x j - x i) (x k - x i) (x (opp k) - x i) ≠ 0) := by
  rfl

/-- A vertex configuration `x : Fin 6 → Vec3` defines a convex octahedron in `ℝ³` if for every
face `(i, j, k)`, the three non-incident vertices `opp i`, `opp j`, `opp k` lie strictly in a
single open halfspace bounded by the plane through `x i`, `x j`, `x k`. -/
def IsConvexOctahedron (x : Fin 6 → Vec3) : Prop :=
  ∀ i j k, isOctFace i j k →
    let d_i := det3 (x j - x i) (x k - x i) (x (opp i) - x i)
    let d_j := det3 (x j - x i) (x k - x i) (x (opp j) - x i)
    let d_k := det3 (x j - x i) (x k - x i) (x (opp k) - x i)
    (0 < d_i ∧ 0 < d_j ∧ 0 < d_k) ∨ (d_i < 0 ∧ d_j < 0 ∧ d_k < 0)

/-- Equational unfolding of `IsConvexOctahedron`. -/
theorem isConvexOctahedron_def (x : Fin 6 → Vec3) :
    IsConvexOctahedron x =
      (∀ i j k, isOctFace i j k →
        let d_i := det3 (x j - x i) (x k - x i) (x (opp i) - x i)
        let d_j := det3 (x j - x i) (x k - x i) (x (opp j) - x i)
        let d_k := det3 (x j - x i) (x k - x i) (x (opp k) - x i)
        (0 < d_i ∧ 0 < d_j ∧ 0 < d_k) ∨ (d_i < 0 ∧ d_j < 0 ∧ d_k < 0)) := by rfl

/-- Logical characterization of `IsConvexOctahedron`. -/
@[simp]
theorem isConvexOctahedron_iff {x : Fin 6 → Vec3} :
    IsConvexOctahedron x ↔
      ∀ i j k, isOctFace i j k →
        let d_i := det3 (x j - x i) (x k - x i) (x (opp i) - x i)
        let d_j := det3 (x j - x i) (x k - x i) (x (opp j) - x i)
        let d_k := det3 (x j - x i) (x k - x i) (x (opp k) - x i)
        (0 < d_i ∧ 0 < d_j ∧ 0 < d_k) ∨ (d_i < 0 ∧ d_j < 0 ∧ d_k < 0) := by rfl

/-- The polyhedral surface in `ℝ³` formed by the union of the 8 closed triangular faces of an
octahedron with vertex map `x : Fin 6 → Vec3`. -/
def octahedronSurface (x : Fin 6 → Vec3) : Set Vec3 :=
  ⋃ f ∈ octFaces, convexHull ℝ ({x f.1, x f.2.1, x f.2.2} : Set Vec3)

/-- Equational unfolding of `octahedronSurface`. -/
theorem octahedronSurface_def (x : Fin 6 → Vec3) :
    octahedronSurface x =
      ⋃ f ∈ octFaces, convexHull ℝ ({x f.1, x f.2.1, x f.2.2} : Set Vec3) := by rfl

/-! ### Natural development -/

/-- A natural development of an octahedron: an assignment of a non-degenerate planar triangle
in `ℝ²` to each combinatorial face `(i, j, k)` such that reordering the vertices of a face
yields a congruent triangle and adjacent faces glue isometrically along shared edges. -/
structure NaturalDevelopment where
  /-- Planar triangle in `ℝ²` corresponding to the combinatorial face `(i, j, k)`. -/
  faceTriangle : (i j k : Fin 6) → isOctFace i j k → Fin 3 → EuclideanSpace ℝ (Fin 2)
  /-- Each face triangle in the development is non-degenerate (affinely independent). -/
  nondegenerate : ∀ i j k (h : isOctFace i j k), AffineIndependent ℝ (faceTriangle i j k h)
  /-- Swapping the first two vertices of a face yields a congruent planar triangle. -/
  perm12_congruent : ∀ i j k (h : isOctFace i j k),
    ![faceTriangle i j k h 1, faceTriangle i j k h 0, faceTriangle i j k h 2] ≅
      faceTriangle j i k h.perm12
  /-- Swapping the last two vertices of a face yields a congruent planar triangle. -/
  perm23_congruent : ∀ i j k (h : isOctFace i j k),
    ![faceTriangle i j k h 0, faceTriangle i j k h 2, faceTriangle i j k h 1] ≅
      faceTriangle i k j h.perm23
  /-- Gluing compatibility across the shared edge `(i, j)` between the two adjacent faces
  `(i, j, k)` and `(i, j, opp k)`. -/
  gluing_edge : ∀ i j k (h : isOctFace i j k),
    dist (faceTriangle i j k h 0) (faceTriangle i j k h 1) =
      dist (faceTriangle i j (opp k) h.opp_third 0)
        (faceTriangle i j (opp k) h.opp_third 1)

theorem isOctEdge.exists_face {i j : Fin 6} (h : isOctEdge i j) :
    ∃ k : Fin 6, isOctFace i j k := by
  revert i j h; decide

/-- Euclidean length of the combinatorial edge `(i, j)` in a natural development `R`
(defined as `0` when `(i, j)` is not an octahedron edge). -/
noncomputable def NaturalDevelopment.edgeLength (R : NaturalDevelopment) (i j : Fin 6) : ℝ :=
  if h : isOctEdge i j then
    let k := Classical.choose h.exists_face
    let hk := Classical.choose_spec h.exists_face
    dist (R.faceTriangle i j k hk 0) (R.faceTriangle i j k hk 1)
  else 0

/-- Equational unfolding of `NaturalDevelopment.edgeLength`. -/
theorem NaturalDevelopment.edgeLength_def (R : NaturalDevelopment) (i j : Fin 6) :
    R.edgeLength i j =
      if h : isOctEdge i j then
        let k := Classical.choose h.exists_face
        let hk := Classical.choose_spec h.exists_face
        dist (R.faceTriangle i j k hk 0) (R.faceTriangle i j k hk 1)
      else 0 := by rfl

/-- Two natural developments `R` and `R'` are isometric if every pair of corresponding face
triangles is congruent in `ℝ²`. -/
def SameNaturalDevelopment (R R' : NaturalDevelopment) : Prop :=
  ∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ R'.faceTriangle i j k h

/-- Equational unfolding of `SameNaturalDevelopment`. -/
theorem sameNaturalDevelopment_def (R R' : NaturalDevelopment) :
    SameNaturalDevelopment R R' =
      (∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ R'.faceTriangle i j k h) := by
  rfl

/-- Logical characterization of `SameNaturalDevelopment`. -/
@[simp]
theorem sameNaturalDevelopment_iff {R R' : NaturalDevelopment} :
    SameNaturalDevelopment R R' ↔
      ∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ R'.faceTriangle i j k h := by
  rfl

/-- `R` is a natural development of a geometric octahedron `x` if every face triangle of `R`
is congruent to the corresponding face of `x` in `ℝ³`. -/
def IsNaturalDevelopmentOf (R : NaturalDevelopment) (x : Fin 6 → Vec3) : Prop :=
  ∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ ![x i, x j, x k]

/-- Equational unfolding of `IsNaturalDevelopmentOf`. -/
theorem isNaturalDevelopmentOf_def (R : NaturalDevelopment) (x : Fin 6 → Vec3) :
    IsNaturalDevelopmentOf R x =
      (∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ ![x i, x j, x k]) := by rfl

/-- Logical characterization of `IsNaturalDevelopmentOf`. -/
@[simp]
theorem isNaturalDevelopmentOf_iff {R : NaturalDevelopment} {x : Fin 6 → Vec3} :
    IsNaturalDevelopmentOf R x ↔
      ∀ i j k (h : isOctFace i j k), R.faceTriangle i j k h ≅ ![x i, x j, x k] := by rfl

/-! ### Affine equivalence of octahedra -/

/-- Two labeled octahedra `x` and `x'` in `ℝ³` are affinely equivalent if there exists an
invertible affine transformation `A : ℝ³ ≃ᵃ[ℝ] ℝ³` mapping each vertex `x i` to `x' i`. -/
def AffinelyEquivalentOctahedra (x x' : Fin 6 → Vec3) : Prop :=
  ∃ A : Vec3 ≃ᵃ[ℝ] Vec3, ∀ i : Fin 6, A (x i) = x' i

/-- Equational unfolding of `AffinelyEquivalentOctahedra`. -/
theorem affinelyEquivalentOctahedra_def (x x' : Fin 6 → Vec3) :
    AffinelyEquivalentOctahedra x x' =
      (∃ A : Vec3 ≃ᵃ[ℝ] Vec3, ∀ i : Fin 6, A (x i) = x' i) := by rfl

/-- Logical characterization of `AffinelyEquivalentOctahedra`. -/
@[simp]
theorem affinelyEquivalentOctahedra_iff {x x' : Fin 6 → Vec3} :
    AffinelyEquivalentOctahedra x x' ↔ ∃ A : Vec3 ≃ᵃ[ℝ] Vec3, ∀ i : Fin 6, A (x i) = x' i := by
  rfl

/-- Two octahedra `x` and `x'` in `ℝ³` are geometrically affinely equivalent (allowing vertex
relabeling) if some invertible affine transformation `A : ℝ³ ≃ᵃ[ℝ] ℝ³` maps `octahedronSurface x`
onto `octahedronSurface x'`. -/
def AffinelyEquivalentOctahedraSurface (x x' : Fin 6 → Vec3) : Prop :=
  ∃ A : Vec3 ≃ᵃ[ℝ] Vec3, A '' octahedronSurface x = octahedronSurface x'

/-- Equational unfolding of `AffinelyEquivalentOctahedraSurface`. -/
theorem affinelyEquivalentOctahedraSurface_def (x x' : Fin 6 → Vec3) :
    AffinelyEquivalentOctahedraSurface x x' =
      (∃ A : Vec3 ≃ᵃ[ℝ] Vec3, A '' octahedronSurface x = octahedronSurface x') := by rfl

end Papers.arxiv_2203_05305

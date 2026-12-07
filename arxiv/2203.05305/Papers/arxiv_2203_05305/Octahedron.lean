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

public import Papers.arxiv_2203_05305.Defs
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Congruence

/-!
# Combinatorial and Convex Octahedra, Natural Developments, and Affine Equivalence

This module develops the combinatorial API, convexity and convex-body properties, canonical
planar natural developments, and affine equivalence invariances for octahedra in Euclidean 3-space
from Victor Alexandrov's paper (*J. Geom. Graph.* 26(1), 29–38, 2022, `arXiv:2203.05305v1`).

## Main declarations

* `isOctEdge_comm`, `isOctFace.univ_eq_union_opp`, `isOctFace.third_eq_or_opp`, `octEdges_card`,
  `octFaces_card`: basic combinatorics of the 12 edges and 8 faces of an octahedron.
* `det3_map`, `det3_ne_zero_iff_linearIndependent`, `det3_ne_zero_iff_affineIndependent`,
  `IsConvexOctahedron.toIsOctahedron`, `isCompact_convexHull_range`,
  `diagonal_segment_subset_convexHull`, `IsOctahedron.interior_convexHull_nonempty`: determinant
  and convex-body geometry of octahedra in `ℝ³`.
* `regularOctahedron`, `regularOctahedron_isConvexOctahedron`: concrete regular convex octahedron.
* `NaturalDevelopment.edgeLength_eq_dist_01`, `planarTriangle`, `planarTriangle_congruent`,
  `naturalDevelopmentOf`, `sameNaturalDevelopment_iff_edgeLength_eq`,
  `IsNaturalDevelopmentOf.sameNaturalDevelopment`: edge-length extraction and SSS congruence of
  natural developments.
* `AffinelyEquivalentOctahedra.convexHull_image`,
  `AffinelyEquivalentOctahedra.isConvexOctahedron_iff`,
  `AffinelyEquivalentOctahedra.toSurface`: preservation of convexity, hulls, and surfaces under
  affine equivalence.

## Source correspondence

* `alex_hs80.tex` (Section 2, lines 66–96): octahedron geometry, convex body remarks, and
  natural developments.
* `alex_hs80.tex` (Section 3, Fig. 1, lines 164–195): special vertex enumeration and
  affine equivalence invariance.

## Formalization Notes

None for the geometric definitions and properties formalized in this module.
-/

public section

namespace Papers.arxiv_2203_05305

open scoped Congruent RealInnerProductSpace

/-! ### 1. Combinatorial octahedron lemmas -/

theorem isOctEdge_comm (i j : Fin 6) : isOctEdge i j ↔ isOctEdge j i :=
  ⟨isOctEdge.symm, isOctEdge.symm⟩

@[simp] theorem isOctEdge_self (i : Fin 6) : ¬isOctEdge i i := fun h ↦ by
  rw [isOctEdge_iff] at h; exact h.1 rfl

@[simp] theorem isOctEdge_opp (i : Fin 6) : ¬isOctEdge i (opp i) := fun h ↦ by
  rw [isOctEdge_iff] at h; exact h.2 rfl

@[simp] theorem isOctEdge_opp_iff (i j : Fin 6) : isOctEdge (opp i) (opp j) ↔ isOctEdge i j := by
  revert i j; decide

theorem isOctDiagonal_symm {i j : Fin 6} (h : isOctDiagonal i j) : isOctDiagonal j i := by
  rw [isOctDiagonal_iff] at h ⊢; subst h; exact (opp_opp i).symm

theorem isOctDiagonal_iff_ne_and_not_edge (i j : Fin 6) :
    isOctDiagonal i j ↔ i ≠ j ∧ ¬isOctEdge i j := by
  revert i j; decide

/-- Verification that `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` are combinatorial edges and
`{1, 4}`, `{0, 5}`, `{2, 3}` are diagonals on `Fin 6`. -/
theorem special_enumeration_edges_and_diagonals :
    isOctEdge 0 1 ∧ isOctEdge 0 2 ∧ isOctEdge 0 3 ∧ isOctEdge 1 2 ∧ isOctEdge 1 3 ∧
      isOctDiagonal 1 4 ∧ isOctDiagonal 0 5 ∧ isOctDiagonal 2 3 := by
  decide

/-- A triple `(i, j, k)` is an octahedron face if and only if `{i, j, k}` meets each of the
three opposite vertex pairs `{0, 5}`, `{1, 4}`, and `{2, 3}`. -/
theorem isOctFace_iff_mem_pairs (i j k : Fin 6) :
    isOctFace i j k ↔
      (0 ∈ ({i, j, k} : Finset (Fin 6)) ∨ 5 ∈ ({i, j, k} : Finset (Fin 6))) ∧
      (1 ∈ ({i, j, k} : Finset (Fin 6)) ∨ 4 ∈ ({i, j, k} : Finset (Fin 6))) ∧
      (2 ∈ ({i, j, k} : Finset (Fin 6)) ∨ 3 ∈ ({i, j, k} : Finset (Fin 6))) := by
  revert i j k; decide

/-- For any face `(i, j, k)`, the six vertices partition into `{i, j, k}` and
`{opp i, opp j, opp k}`. -/
theorem isOctFace.univ_eq_union_opp {i j k : Fin 6} (h : isOctFace i j k) :
    (Finset.univ : Finset (Fin 6)) = {i, j, k} ∪ {opp i, opp j, opp k} ∧
      Disjoint ({i, j, k} : Finset (Fin 6)) {opp i, opp j, opp k} := by
  revert i j k h; decide

/-- A vertex `m` is non-incident to a face `(i, j, k)` if and only if
`m ∈ {opp i, opp j, opp k}`. -/
theorem isOctFace.not_mem_iff_mem_opp {i j k m : Fin 6} (h : isOctFace i j k) :
    m ∉ ({i, j, k} : Finset (Fin 6)) ↔ m ∈ ({opp i, opp j, opp k} : Finset (Fin 6)) := by
  obtain ⟨huniv, hdisj⟩ := h.univ_eq_union_opp
  refine ⟨fun hm ↦ ?_, fun hm hmem ↦ Finset.disjoint_left.mp hdisj hmem hm⟩
  have hmem : m ∈ ({i, j, k} : Finset (Fin 6)) ∪ {opp i, opp j, opp k} := by
    rw [← huniv]; exact Finset.mem_univ m
  exact (Finset.mem_union.mp hmem).resolve_left hm

private lemma card_faces_on_edge {i j : Fin 6} (h : isOctEdge i j) :
    (Finset.univ.filter fun m : Fin 6 ↦ isOctFace i j m).card = 2 := by
  revert i j h; decide

/-- Any two faces `(i, j, k)` and `(i, j, k')` sharing the edge `(i, j)` satisfy either
`k' = k` or `k' = opp k`. -/
theorem isOctFace.third_eq_or_opp {i j k k' : Fin 6}
    (h : isOctFace i j k) (h' : isOctFace i j k') : k' = k ∨ k' = opp k := by
  let S := Finset.univ.filter fun m : Fin 6 ↦ isOctFace i j m
  have hsub : ({k, opp k} : Finset (Fin 6)) ⊆ S := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with rfl | rfl
    · exact h
    · exact h.opp_third
  have hcard : S.card ≤ ({k, opp k} : Finset (Fin 6)).card := by
    rw [card_faces_on_edge h.1, Finset.card_pair (self_ne_opp k)]
  have hk' : k' ∈ ({k, opp k} : Finset (Fin 6)) := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact h'
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hk'

/-- There are exactly 12 edges in an octahedron. -/
theorem octEdges_card : octEdges.card = 12 := by decide

/-- There are exactly 8 triangular faces in an octahedron. -/
theorem octFaces_card : octFaces.card = 8 := by decide

/-! ### 2. Determinant, geometric octahedron, convex hull, and regular octahedron -/

@[simp] theorem det3_self_left (u w : Vec3) : det3 u u w = 0 := by simp only [det3_def]; ring
@[simp] theorem det3_self_mid (u v : Vec3) : det3 u v u = 0 := by simp only [det3_def]; ring
@[simp] theorem det3_self_right (u v : Vec3) : det3 u v v = 0 := by simp only [det3_def]; ring
theorem det3_swap₁₂ (u v w : Vec3) : det3 v u w = -det3 u v w := by simp only [det3_def]; ring
theorem det3_swap₂₃ (u v w : Vec3) : det3 u w v = -det3 u v w := by simp only [det3_def]; ring
theorem det3_cycle (u v w : Vec3) : det3 u v w = det3 v w u := by simp only [det3_def]; ring

private noncomputable def basisVec3 : Module.Basis (Fin 3) ℝ Vec3 := PiLp.basisFun 2 ℝ (Fin 3)

private def finSuccEquivNeZero (n : ℕ) : Fin n ≃ {x : Fin (n + 1) // x ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun x := x.1.pred x.2
  left_inv i := Fin.pred_succ i
  right_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)

private lemma det3_eq_basis_det (u v w : Vec3) : det3 u v w = basisVec3.det ![u, v, w] := by
  rw [Module.Basis.det_apply]
  have hmat : basisVec3.toMatrix ![u, v, w] = Matrix.of fun i j ↦ (![u, v, w] j) i := by
    ext i j; simp [basisVec3, Module.Basis.toMatrix_apply]
  rw [hmat, Matrix.det_fin_three]
  simp only [det3_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `det3` transforms by `LinearMap.det f` under any linear endomorphism `f` of `ℝ³`. -/
theorem det3_map (f : Vec3 →ₗ[ℝ] Vec3) (u v w : Vec3) :
    det3 (f u) (f v) (f w) = LinearMap.det f * det3 u v w := by
  rw [det3_eq_basis_det, det3_eq_basis_det,
    show ![f u, f v, f w] = f ∘ ![u, v, w] by ext i; fin_cases i <;> rfl]
  exact basisVec3.det_comp f ![u, v, w]

/-- `det3` transforms by `LinearMap.det A.linear.toLinearMap` under any invertible affine
transformation `A` of `ℝ³`. -/
theorem det3_affineEquiv_linear (A : Vec3 ≃ᵃ[ℝ] Vec3) (u v w : Vec3) :
    det3 (A.linear u) (A.linear v) (A.linear w) =
      LinearMap.det A.linear.toLinearMap * det3 u v w :=
  det3_map A.linear.toLinearMap u v w

/-- Three vectors in `ℝ³` have nonzero `det3` if and only if they are linearly independent. -/
theorem det3_ne_zero_iff_linearIndependent (u v w : Vec3) :
    det3 u v w ≠ 0 ↔ LinearIndependent ℝ ![u, v, w] := by
  rw [det3_eq_basis_det, ← isUnit_iff_ne_zero, ← basisVec3.is_basis_iff_det]
  exact ⟨fun h ↦ h.1, fun hli ↦ ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩⟩

/-- Four points in `ℝ³` form a non-degenerate tetrahedron (`AffineIndependent`) if and only if
`det3 (b - a) (c - a) (d - a) ≠ 0`. -/
theorem det3_ne_zero_iff_affineIndependent (a b c d : Vec3) :
    det3 (b - a) (c - a) (d - a) ≠ 0 ↔ AffineIndependent ℝ ![a, b, c, d] := by
  rw [det3_ne_zero_iff_linearIndependent,
    affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c, d] 0,
    ← linearIndependent_equiv (finSuccEquivNeZero 3)]
  have hcomp : ((fun x : {x : Fin 4 // x ≠ 0} ↦ ![a, b, c, d] x.1 -ᵥ ![a, b, c, d] 0) ∘
      finSuccEquivNeZero 3) = ![b - a, c - a, d - a] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

/-- If `det3 (b - a) (c - a) w ≠ 0`, then the base triangle `(a, b, c)` is affinely
independent. -/
theorem det3_ne_zero_affineIndependent_base {a b c w : Vec3}
    (h : det3 (b - a) (c - a) w ≠ 0) : AffineIndependent ℝ ![a, b, c] := by
  have hli3 : LinearIndependent ℝ ![b - a, c - a, w] :=
    (det3_ne_zero_iff_linearIndependent _ _ _).mp h
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0,
    ← linearIndependent_equiv (finSuccEquivNeZero 2)]
  have hcomp : ((fun x : {x : Fin 3 // x ≠ 0} ↦ ![a, b, c] x.1 -ᵥ ![a, b, c] 0) ∘
      finSuccEquivNeZero 2) = ![b - a, c - a] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  convert hli3.comp ![0, 1] (by decide : Function.Injective (![0, 1] : Fin 2 → Fin 3)) using 1
  ext i; fin_cases i <;> rfl

/-- Every face of a geometric octahedron is affinely independent. -/
theorem IsOctahedron.face_affineIndependent {x : Fin 6 → Vec3} (hx : IsOctahedron x)
    {i j k : Fin 6} (hf : isOctFace i j k) : AffineIndependent ℝ ![x i, x j, x k] :=
  (isOctahedron_iff.mp hx).1 i j k hf

/-- Adjacent faces of a geometric octahedron do not lie in the same plane. -/
theorem IsOctahedron.adj_det3_ne_zero {x : Fin 6 → Vec3} (hx : IsOctahedron x)
    {i j k : Fin 6} (hf : isOctFace i j k) :
    det3 (x j - x i) (x k - x i) (x (opp k) - x i) ≠ 0 :=
  (isOctahedron_iff.mp hx).2 i j k hf

/-- Every convex octahedron in `ℝ³` is a geometric octahedron. -/
theorem IsConvexOctahedron.toIsOctahedron {x : Fin 6 → Vec3} (hx : IsConvexOctahedron x) :
    IsOctahedron x := by
  rw [isConvexOctahedron_iff] at hx
  have hadj : ∀ i j k, isOctFace i j k → det3 (x j - x i) (x k - x i) (x (opp k) - x i) ≠ 0 := by
    intro i j k hf
    rcases hx i j k hf with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · exact hpos.ne'
    · exact hneg.ne
  rw [isOctahedron_iff]
  exact ⟨fun i j k hf ↦ det3_ne_zero_affineIndependent_base (hadj i j k hf), hadj⟩

/-- The convex hull of the six vertices of an octahedron is compact. -/
theorem isCompact_convexHull_range (x : Fin 6 → Vec3) :
    IsCompact (convexHull ℝ (Set.range x)) :=
  (Set.finite_range x).isCompact_convexHull ℝ

/-- The convex hull of the six vertices of an octahedron is convex. -/
theorem convex_convexHull_range (x : Fin 6 → Vec3) :
    Convex ℝ (convexHull ℝ (Set.range x)) :=
  convex_convexHull ℝ (Set.range x)

/-- Every diagonal segment `x i — x (opp i)` is contained in the convex hull of the vertices. -/
theorem diagonal_segment_subset_convexHull (x : Fin 6 → Vec3) (i : Fin 6) :
    segment ℝ (x i) (x (opp i)) ⊆ convexHull ℝ (Set.range x) :=
  segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self (opp i))

/-- The convex hull of the vertices of any geometric octahedron has nonempty interior in `ℝ³`. -/
theorem IsOctahedron.interior_convexHull_nonempty {x : Fin 6 → Vec3} (hx : IsOctahedron x) :
    (interior (convexHull ℝ (Set.range x))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have haff : AffineIndependent ℝ ![x 0, x 1, x 2, x 3] :=
    (det3_ne_zero_iff_affineIndependent _ _ _ _).mp (hx.adj_det3_ne_zero (by decide))
  refine top_unique ?_
  rw [← haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)]
  refine affineSpan_mono ℝ ?_
  rintro y ⟨m, rfl⟩; fin_cases m <;> exact Set.mem_range_self _

/-- The convex hull of the vertices of any convex octahedron has nonempty interior in `ℝ³`. -/
theorem IsConvexOctahedron.interior_convexHull_nonempty {x : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) : (interior (convexHull ℝ (Set.range x))).Nonempty :=
  hx.toIsOctahedron.interior_convexHull_nonempty

/-- Standard regular convex octahedron in `ℝ³` with vertices `±e_0, ±e_1, ±e_2` ordered
according to the special enumeration (`0 ↔ 5`, `1 ↔ 4`, `2 ↔ 3`). -/
noncomputable def regularOctahedron : Fin 6 → Vec3
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 2 1
  | 3 => -EuclideanSpace.single 2 1
  | 4 => -EuclideanSpace.single 1 1
  | 5 => -EuclideanSpace.single 0 1

/-- Equational specification of `regularOctahedron`. -/
theorem regularOctahedron_eq :
    regularOctahedron 0 = EuclideanSpace.single 0 1 ∧
    regularOctahedron 1 = EuclideanSpace.single 1 1 ∧
    regularOctahedron 2 = EuclideanSpace.single 2 1 ∧
    regularOctahedron 3 = -EuclideanSpace.single 2 1 ∧
    regularOctahedron 4 = -EuclideanSpace.single 1 1 ∧
    regularOctahedron 5 = -EuclideanSpace.single 0 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma regularOctahedron_opp (m : Fin 6) :
    regularOctahedron (opp m) = -regularOctahedron m := by
  fin_cases m <;> simp [regularOctahedron, opp_apply]

private lemma regularOctahedron_det3_opp_eq (i j k : Fin 6) :
    det3 (regularOctahedron j - regularOctahedron i) (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp i) - regularOctahedron i) =
    det3 (regularOctahedron j - regularOctahedron i) (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp j) - regularOctahedron i) ∧
    det3 (regularOctahedron j - regularOctahedron i) (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp i) - regularOctahedron i) =
    det3 (regularOctahedron j - regularOctahedron i) (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp k) - regularOctahedron i) := by
  simp only [det3_def, regularOctahedron_opp, PiLp.sub_apply, PiLp.neg_apply]
  constructor <;> ring

private def octAxis : Fin 6 → Fin 3
  | 0 | 5 => 0
  | 1 | 4 => 1
  | 2 | 3 => 2

private def octSign : Fin 6 → ℝ
  | 0 | 1 | 2 => 1
  | 3 | 4 | 5 => -1

private lemma regularOctahedron_eq_smul (m : Fin 6) :
    regularOctahedron m = octSign m • EuclideanSpace.single (octAxis m) (1 : ℝ) := by
  fin_cases m <;> simp [regularOctahedron, octSign, octAxis]

private lemma isOctFace_octAxis_ne {i j k : Fin 6} (hf : isOctFace i j k) :
    octAxis i ≠ octAxis j ∧ octAxis j ≠ octAxis k ∧ octAxis i ≠ octAxis k := by
  revert i j k hf; decide

private lemma det3_single_sq (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    det3 (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
      (EuclideanSpace.single c (1 : ℝ)) ^ 2 = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ne_eq, not_true_eq_false] at hab hbc hac <;>
    simp [det3_def]

private lemma regularOctahedron_det3_ne_zero {i j k : Fin 6} (hf : isOctFace i j k) :
    det3 (regularOctahedron j - regularOctahedron i) (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp i) - regularOctahedron i) ≠ 0 := by
  have hdet : det3 (regularOctahedron j - regularOctahedron i)
      (regularOctahedron k - regularOctahedron i)
      (regularOctahedron (opp i) - regularOctahedron i) =
      -2 * (octSign i * octSign j * octSign k *
        det3 (EuclideanSpace.single (octAxis i) (1 : ℝ))
          (EuclideanSpace.single (octAxis j) (1 : ℝ))
          (EuclideanSpace.single (octAxis k) (1 : ℝ))) := by
    rw [regularOctahedron_opp]
    simp only [regularOctahedron_eq_smul, det3_def, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hij, hjk, hik⟩ := isOctFace_octAxis_ne hf
  have hsq : det3 (EuclideanSpace.single (octAxis i) (1 : ℝ))
      (EuclideanSpace.single (octAxis j) (1 : ℝ))
      (EuclideanSpace.single (octAxis k) (1 : ℝ)) ^ 2 = 1 :=
    det3_single_sq _ _ _ hij hjk hik
  have hs1 : octSign i ≠ 0 := by fin_cases i <;> simp [octSign]
  have hs2 : octSign j ≠ 0 := by fin_cases j <;> simp [octSign]
  have hs3 : octSign k ≠ 0 := by fin_cases k <;> simp [octSign]
  have hdet_e : det3 (EuclideanSpace.single (octAxis i) (1 : ℝ))
      (EuclideanSpace.single (octAxis j) (1 : ℝ))
      (EuclideanSpace.single (octAxis k) (1 : ℝ)) ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq
  rw [hdet]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hdet_e)

/-- The standard regular octahedron is a convex octahedron in `ℝ³`. -/
theorem regularOctahedron_isConvexOctahedron : IsConvexOctahedron regularOctahedron := by
  rw [isConvexOctahedron_iff]
  intro i j k hf
  obtain ⟨hij, hik⟩ := regularOctahedron_det3_opp_eq i j k
  have hne := regularOctahedron_det3_ne_zero hf
  dsimp only; rw [← hij, ← hik]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr ⟨hneg, hneg, hneg⟩
  · exact Or.inl ⟨hpos, hpos, hpos⟩

/-- The standard regular octahedron is a geometric octahedron in `ℝ³`. -/
theorem regularOctahedron_isOctahedron : IsOctahedron regularOctahedron :=
  regularOctahedron_isConvexOctahedron.toIsOctahedron

/-! ### 3. Natural development edge lengths and SSS congruence -/

/-- On any face `(i, j, k)`, the edge length of `(i, j)` equals the distance between vertices
`0` and `1` of the corresponding face triangle. -/
theorem NaturalDevelopment.edgeLength_eq_dist_01 (R : NaturalDevelopment) {i j k : Fin 6}
    (hf : isOctFace i j k) :
    R.edgeLength i j = dist (R.faceTriangle i j k hf 0) (R.faceTriangle i j k hf 1) := by
  rw [NaturalDevelopment.edgeLength_def]
  simp only [hf.1, ↓reduceDIte]
  let k₀ := Classical.choose hf.1.exists_face
  have hk₀ : isOctFace i j k₀ := Classical.choose_spec hf.1.exists_face
  rcases hk₀.third_eq_or_opp hf with hsame | hopp
  · simp only [hsame, k₀]
  · simp only [hopp]; exact R.gluing_edge i j k₀ hk₀

/-- On any face `(i, j, k)`, the edge length of `(j, k)` equals the distance between vertices
`1` and `2` of the corresponding face triangle. -/
theorem NaturalDevelopment.edgeLength_eq_dist_12 (R : NaturalDevelopment) {i j k : Fin 6}
    (hf : isOctFace i j k) :
    R.edgeLength j k = dist (R.faceTriangle i j k hf 1) (R.faceTriangle i j k hf 2) := by
  rw [R.edgeLength_eq_dist_01 hf.perm123]
  have h1 := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp (R.perm12_congruent i j k hf) 0 2
  have h2 := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp
    (R.perm23_congruent j i k hf.perm12) 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h1 h2
  exact (h1.trans h2).symm

/-- On any face `(i, j, k)`, the edge length of `(i, k)` equals the distance between vertices
`0` and `2` of the corresponding face triangle. -/
theorem NaturalDevelopment.edgeLength_eq_dist_02 (R : NaturalDevelopment) {i j k : Fin 6}
    (hf : isOctFace i j k) :
    R.edgeLength i k = dist (R.faceTriangle i j k hf 0) (R.faceTriangle i j k hf 2) := by
  rw [R.edgeLength_eq_dist_01 hf.perm23]
  have h := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp (R.perm23_congruent i j k hf) 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h.symm

/-- Edge lengths in a natural development are symmetric in their endpoints. -/
theorem NaturalDevelopment.edgeLength_symm (R : NaturalDevelopment) (i j : Fin 6) :
    R.edgeLength i j = R.edgeLength j i := by
  by_cases h : isOctEdge i j
  · obtain ⟨k, hf⟩ := h.exists_face
    rw [R.edgeLength_eq_dist_01 hf, R.edgeLength_eq_dist_01 hf.perm12]
    have h12 := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp
      (R.perm12_congruent i j k hf) 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h12
    rw [dist_comm] at h12; exact h12
  · have h' : ¬isOctEdge j i := fun hij ↦ h (isOctEdge.symm hij)
    rw [NaturalDevelopment.edgeLength_def, NaturalDevelopment.edgeLength_def]
    simp [h, h']

/-- Every combinatorial edge of a natural development has strictly positive length. -/
theorem NaturalDevelopment.edgeLength_pos (R : NaturalDevelopment) {i j : Fin 6}
    (h : isOctEdge i j) : 0 < R.edgeLength i j := by
  obtain ⟨k, hf⟩ := h.exists_face
  rw [R.edgeLength_eq_dist_01 hf, dist_pos]
  exact (R.nondegenerate i j k hf).injective.ne (by decide : (0 : Fin 3) ≠ 1)

/-- Canonical planar embedding in `ℝ²` of a triangle `(p₀, p₁, p₂)` in `ℝ³`, placing `p₀` at the
origin and `p₁` along the positive first coordinate axis. -/
noncomputable def planarTriangle (p₀ p₁ p₂ : Vec3) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![‖p₁ - p₀‖, 0]
  | 2 =>
    let x := ⟪p₁ - p₀, p₂ - p₀⟫ / ‖p₁ - p₀‖
    WithLp.toLp 2 ![x, √(‖p₂ - p₀‖ ^ 2 - x ^ 2)]

private lemma planarTriangle_height_sq_pos {p₀ p₁ p₂ : Vec3}
    (ha : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    0 < ‖p₂ - p₀‖ ^ 2 - (⟪p₁ - p₀, p₂ - p₀⟫ / ‖p₁ - p₀‖) ^ 2 := by
  set u := p₁ - p₀
  set v := p₂ - p₀
  have hu : u ≠ 0 := sub_ne_zero.mpr (ha.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0,
      ← linearIndependent_equiv (finSuccEquivNeZero 2)] at ha
    convert ha using 1; ext i; fin_cases i <;> rfl
  have hcs_strict : |⟪u, v⟫| < ‖u‖ * ‖v‖ := by
    refine lt_of_le_of_ne (abs_real_inner_le_norm u v) fun heq ↦ ?_
    have hdep := Fintype.linearIndependent_iff.mp hli
    rcases abs_cases ⟪u, v⟫ with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rw [hpos, inner_eq_norm_mul_iff_real] at heq
      have h0 : ∑ i : Fin 2, (![‖v‖, -‖u‖] i) • (![u, v] i) = 0 := by
        simp [Fin.sum_univ_two, heq, neg_smul]
      exact hunorm.ne' (neg_eq_zero.mp (hdep ![‖v‖, -‖u‖] h0 1))
    · have heq' : ⟪u, -v⟫ = ‖u‖ * ‖-v‖ := by rw [inner_neg_right, norm_neg]; linarith
      rw [inner_eq_norm_mul_iff_real, norm_neg] at heq'
      have h0 : ∑ i : Fin 2, (![‖v‖, ‖u‖] i) • (![u, v] i) = 0 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg] at heq' ⊢
        rw [heq', neg_add_cancel]
      exact hunorm.ne' (hdep ![‖v‖, ‖u‖] h0 1)
  have hsq : (⟪u, v⟫ / ‖u‖) ^ 2 < ‖v‖ ^ 2 := by
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hunorm), ← sq_abs]
    have hpos : 0 ≤ |⟪u, v⟫| := abs_nonneg _
    nlinarith
  linarith

/-- Any non-degenerate triangle `(p₀, p₁, p₂)` in `ℝ³` is congruent to `planarTriangle p₀ p₁ p₂`
in `ℝ²`. -/
theorem planarTriangle_congruent {p₀ p₁ p₂ : Vec3}
    (ha : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    planarTriangle p₀ p₁ p₂ ≅ ![p₀, p₁, p₂] := by
  have hh := (planarTriangle_height_sq_pos ha).le
  set u := p₁ - p₀
  set v := p₂ - p₀
  set x := ⟪u, v⟫ / ‖u‖
  set y := √(‖v‖ ^ 2 - x ^ 2)
  have hy2 : y ^ 2 = ‖v‖ ^ 2 - x ^ 2 := Real.sq_sqrt hh
  have hd01 : dist (planarTriangle p₀ p₁ p₂ 0) (planarTriangle p₀ p₁ p₂ 1) = dist p₀ p₁ := by
    rw [dist_comm p₀ p₁, dist_eq_norm (planarTriangle p₀ p₁ p₂ 0), dist_eq_norm p₁ p₀]
    simp only [planarTriangle, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
    simp
  have hd02 : dist (planarTriangle p₀ p₁ p₂ 0) (planarTriangle p₀ p₁ p₂ 2) = dist p₀ p₂ := by
    rw [dist_comm p₀ p₂, dist_eq_norm (planarTriangle p₀ p₁ p₂ 0), dist_eq_norm p₂ p₀,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [planarTriangle, zero_sub, PiLp.neg_apply, Real.norm_eq_abs, sq_abs, neg_sq]
    change √(x ^ 2 + y ^ 2) = ‖v‖
    have hxy : x ^ 2 + y ^ 2 = ‖v‖ ^ 2 := by rw [hy2]; ring
    rw [hxy, Real.sqrt_sq (norm_nonneg v)]
  have hd12 : dist (planarTriangle p₀ p₁ p₂ 1) (planarTriangle p₀ p₁ p₂ 2) = dist p₁ p₂ := by
    rw [dist_eq_norm (planarTriangle p₀ p₁ p₂ 1), dist_eq_norm p₁ p₂,
      show p₁ - p₂ = u - v by simp only [u, v, sub_sub_sub_cancel_right]]
    have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (ha.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [planarTriangle, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change √((‖u‖ - x) ^ 2 + (0 - y) ^ 2) = ‖u - v‖
    have hx_mul : x * ‖u‖ = ⟪u, v⟫ := div_mul_cancel₀ _ hunorm
    have huv_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hsum : (‖u‖ - x) ^ 2 + (0 - y) ^ 2 = ‖u - v‖ ^ 2 := by
      calc (‖u‖ - x) ^ 2 + (0 - y) ^ 2
          = ‖u‖ ^ 2 - 2 * (x * ‖u‖) + x ^ 2 + y ^ 2 := by ring
        _ = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by rw [hx_mul, hy2]; ring
        _ = ‖u - v‖ ^ 2 := huv_sq.symm
    rw [hsum, Real.sqrt_sq (norm_nonneg _)]
  have hsss := EuclideanGeometry.side_side_side hd01 hd12 (by simpa only [dist_comm] using hd02)
  convert hsss using 1; ext m; fin_cases m <;> rfl

/-- `planarTriangle p₀ p₁ p₂` is affinely independent whenever `(p₀, p₁, p₂)` is. -/
theorem planarTriangle_affineIndependent {p₀ p₁ p₂ : Vec3}
    (ha : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    AffineIndependent ℝ (planarTriangle p₀ p₁ p₂) := by
  have hunorm : ‖p₁ - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (ha.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
  have hypos : 0 < √(‖p₂ - p₀‖ ^ 2 - (⟪p₁ - p₀, p₂ - p₀⟫ / ‖p₁ - p₀‖) ^ 2) :=
    Real.sqrt_pos.mpr (planarTriangle_height_sq_pos ha)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (planarTriangle p₀ p₁ p₂) 0,
    ← linearIndependent_equiv (finSuccEquivNeZero 2), Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * ‖p₁ - p₀‖ + g 1 * (⟪p₁ - p₀, p₂ - p₀⟫ / ‖p₁ - p₀‖) = 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
    simpa [Fin.sum_univ_two, planarTriangle, finSuccEquivNeZero] using this
  have h1 : g 1 * √(‖p₂ - p₀‖ ^ 2 - (⟪p₁ - p₀, p₂ - p₀⟫ / ‖p₁ - p₀‖) ^ 2) = 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
    simpa [Fin.sum_univ_two, planarTriangle, finSuccEquivNeZero] using this
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hypos.ne'
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_mul, add_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hunorm
  intro i; fin_cases i <;> assumption

/-- Canonical natural development in `ℝ²` associated to any geometric octahedron `x` in `ℝ³`. -/
noncomputable def naturalDevelopmentOf (x : Fin 6 → Vec3) (hx : IsOctahedron x) :
    NaturalDevelopment where
  faceTriangle i j k _ := planarTriangle (x i) (x j) (x k)
  nondegenerate i j k h := planarTriangle_affineIndependent (hx.face_affineIndependent h)
  perm12_congruent i j k h := by
    have hc1 := planarTriangle_congruent (hx.face_affineIndependent h)
    have hperm : ![planarTriangle (x i) (x j) (x k) 1, planarTriangle (x i) (x j) (x k) 0,
        planarTriangle (x i) (x j) (x k) 2] ≅ ![x j, x i, x k] := by
      rw [EuclideanGeometry.triangle_congruent_iff_dist_eq] at hc1 ⊢
      intro a b; fin_cases a <;> fin_cases b <;> simp_all
    exact hperm.trans (planarTriangle_congruent (hx.face_affineIndependent h.perm12)).symm
  perm23_congruent i j k h := by
    have hc1 := planarTriangle_congruent (hx.face_affineIndependent h)
    have hperm : ![planarTriangle (x i) (x j) (x k) 0, planarTriangle (x i) (x j) (x k) 2,
        planarTriangle (x i) (x j) (x k) 1] ≅ ![x i, x k, x j] := by
      rw [EuclideanGeometry.triangle_congruent_iff_dist_eq] at hc1 ⊢
      intro a b; fin_cases a <;> fin_cases b <;> simp_all
    exact hperm.trans (planarTriangle_congruent (hx.face_affineIndependent h.perm23)).symm
  gluing_edge i j k h := by
    have hc1 := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp
      (planarTriangle_congruent (hx.face_affineIndependent h)) 0 1
    have hc2 := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp
      (planarTriangle_congruent (hx.face_affineIndependent h.opp_third)) 0 1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hc1.trans hc2.symm

/-- Every face triangle of `naturalDevelopmentOf x hx` is congruent to the corresponding face
of `x` in `ℝ³`. -/
theorem naturalDevelopmentOf_faceTriangle_congruent (x : Fin 6 → Vec3) (hx : IsOctahedron x)
    (i j k : Fin 6) (hf : isOctFace i j k) :
    (naturalDevelopmentOf x hx).faceTriangle i j k hf ≅ ![x i, x j, x k] :=
  planarTriangle_congruent (hx.face_affineIndependent hf)

/-- `naturalDevelopmentOf x hx` satisfies `IsNaturalDevelopmentOf _ x`. -/
theorem naturalDevelopmentOf_isNaturalDevelopmentOf (x : Fin 6 → Vec3) (hx : IsOctahedron x) :
    IsNaturalDevelopmentOf (naturalDevelopmentOf x hx) x := by
  rw [isNaturalDevelopmentOf_iff]
  exact naturalDevelopmentOf_faceTriangle_congruent x hx

/-- Every edge length in `naturalDevelopmentOf x hx` equals the Euclidean distance
`dist (x i) (x j)` between the corresponding vertices of `x`. -/
theorem naturalDevelopmentOf_edgeLength (x : Fin 6 → Vec3) (hx : IsOctahedron x)
    {i j : Fin 6} (hij : isOctEdge i j) :
    (naturalDevelopmentOf x hx).edgeLength i j = dist (x i) (x j) := by
  obtain ⟨k, hf⟩ := hij.exists_face
  rw [(naturalDevelopmentOf x hx).edgeLength_eq_dist_01 hf]
  have hc := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp
    (naturalDevelopmentOf_faceTriangle_congruent x hx i j k hf) 0 1
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hc

/-- Every edge length of a natural development `R` of `x` equals `dist (x i) (x j)`. -/
theorem IsNaturalDevelopmentOf.edgeLength_eq {R : NaturalDevelopment} {x : Fin 6 → Vec3}
    (hR : IsNaturalDevelopmentOf R x) {i j : Fin 6} (hij : isOctEdge i j) :
    R.edgeLength i j = dist (x i) (x j) := by
  rw [isNaturalDevelopmentOf_iff] at hR
  obtain ⟨k, hf⟩ := hij.exists_face
  rw [R.edgeLength_eq_dist_01 hf]
  have hc := EuclideanGeometry.triangle_congruent_iff_dist_eq.mp (hR i j k hf) 0 1
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hc

/-- Reflexivity of `SameNaturalDevelopment`. -/
theorem SameNaturalDevelopment.refl (R : NaturalDevelopment) : SameNaturalDevelopment R R := by
  rw [sameNaturalDevelopment_iff]
  exact fun i j k hf ↦ Congruent.refl (R.faceTriangle i j k hf)

/-- Symmetry of `SameNaturalDevelopment`. -/
theorem SameNaturalDevelopment.symm {R R' : NaturalDevelopment}
    (h : SameNaturalDevelopment R R') : SameNaturalDevelopment R' R := by
  rw [sameNaturalDevelopment_iff] at h ⊢
  exact fun i j k hf ↦ (h i j k hf).symm

/-- Transitivity of `SameNaturalDevelopment`. -/
theorem SameNaturalDevelopment.trans {R₁ R₂ R₃ : NaturalDevelopment}
    (h₁₂ : SameNaturalDevelopment R₁ R₂) (h₂₃ : SameNaturalDevelopment R₂ R₃) :
    SameNaturalDevelopment R₁ R₃ := by
  rw [sameNaturalDevelopment_iff] at h₁₂ h₂₃ ⊢
  exact fun i j k hf ↦ (h₁₂ i j k hf).trans (h₂₃ i j k hf)

/-- Two natural developments have congruent face triangles if and only if all 12 corresponding
edge lengths are equal. -/
theorem sameNaturalDevelopment_iff_edgeLength_eq (R R' : NaturalDevelopment) :
    SameNaturalDevelopment R R' ↔ ∀ i j, isOctEdge i j → R.edgeLength i j = R'.edgeLength i j := by
  rw [sameNaturalDevelopment_iff]
  constructor
  · intro h i j hij
    obtain ⟨k, hf⟩ := hij.exists_face
    rw [R.edgeLength_eq_dist_01 hf, R'.edgeLength_eq_dist_01 hf]
    exact (EuclideanGeometry.triangle_congruent_iff_dist_eq.mp (h i j k hf)) 0 1
  · intro h i j k hf
    have h01 : dist (R.faceTriangle i j k hf 0) (R.faceTriangle i j k hf 1) =
        dist (R'.faceTriangle i j k hf 0) (R'.faceTriangle i j k hf 1) := by
      rw [← R.edgeLength_eq_dist_01 hf, ← R'.edgeLength_eq_dist_01 hf]; exact h i j hf.1
    have h12 : dist (R.faceTriangle i j k hf 1) (R.faceTriangle i j k hf 2) =
        dist (R'.faceTriangle i j k hf 1) (R'.faceTriangle i j k hf 2) := by
      rw [← R.edgeLength_eq_dist_12 hf, ← R'.edgeLength_eq_dist_12 hf]; exact h j k hf.2.1
    have h20 : dist (R.faceTriangle i j k hf 2) (R.faceTriangle i j k hf 0) =
        dist (R'.faceTriangle i j k hf 2) (R'.faceTriangle i j k hf 0) := by
      rw [dist_comm, dist_comm (R'.faceTriangle i j k hf 2),
        ← R.edgeLength_eq_dist_02 hf, ← R'.edgeLength_eq_dist_02 hf]; exact h i k hf.2.2
    have hsss := EuclideanGeometry.side_side_side h01 h12 h20
    convert hsss using 1
    · ext m; fin_cases m <;> rfl
    · ext m; fin_cases m <;> rfl

/-- Any natural development of `x` is isometric to `naturalDevelopmentOf x hx`. -/
theorem IsNaturalDevelopmentOf.sameNaturalDevelopment {R : NaturalDevelopment}
    {x : Fin 6 → Vec3} (hx : IsOctahedron x) (hR : IsNaturalDevelopmentOf R x) :
    SameNaturalDevelopment R (naturalDevelopmentOf x hx) := by
  rw [sameNaturalDevelopment_iff_edgeLength_eq]
  intro i j hij
  rw [hR.edgeLength_eq hij, naturalDevelopmentOf_edgeLength x hx hij]

/-! ### 4. Affine equivalence of octahedra -/

/-- Reflexivity of `AffinelyEquivalentOctahedra`. -/
theorem AffinelyEquivalentOctahedra.refl (x : Fin 6 → Vec3) :
    AffinelyEquivalentOctahedra x x := by
  rw [affinelyEquivalentOctahedra_iff]
  exact ⟨AffineEquiv.refl ℝ Vec3, fun _ ↦ rfl⟩

/-- Symmetry of `AffinelyEquivalentOctahedra`. -/
theorem AffinelyEquivalentOctahedra.symm {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') : AffinelyEquivalentOctahedra x' x := by
  rw [affinelyEquivalentOctahedra_iff] at h ⊢
  obtain ⟨A, hA⟩ := h
  exact ⟨A.symm, fun i ↦ by rw [← hA i, AffineEquiv.symm_apply_apply]⟩

/-- Transitivity of `AffinelyEquivalentOctahedra`. -/
theorem AffinelyEquivalentOctahedra.trans {x₁ x₂ x₃ : Fin 6 → Vec3}
    (h₁₂ : AffinelyEquivalentOctahedra x₁ x₂) (h₂₃ : AffinelyEquivalentOctahedra x₂ x₃) :
    AffinelyEquivalentOctahedra x₁ x₃ := by
  rw [affinelyEquivalentOctahedra_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨A₁, hA₁⟩ := h₁₂
  obtain ⟨A₂, hA₂⟩ := h₂₃
  exact ⟨A₁.trans A₂, fun i ↦ by simp [hA₁ i, hA₂ i]⟩

/-- An affine equivalence `A` carrying `x` to `x'` maps `convexHull ℝ (Set.range x)` onto
`convexHull ℝ (Set.range x')`. -/
theorem AffinelyEquivalentOctahedra.convexHull_image {x x' : Fin 6 → Vec3}
    {A : Vec3 ≃ᵃ[ℝ] Vec3} (hA : ∀ i : Fin 6, A (x i) = x' i) :
    A '' convexHull ℝ (Set.range x) = convexHull ℝ (Set.range x') := by
  have hrange : (A : Vec3 →ᵃ[ℝ] Vec3) '' Set.range x = Set.range x' := by
    ext y
    simp only [AffineEquiv.coe_toAffineMap, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hA i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hA i).trans hi⟩⟩
  have himg := AffineMap.image_convexHull (A : Vec3 →ᵃ[ℝ] Vec3) (Set.range x)
  simp only [AffineEquiv.coe_toAffineMap] at himg
  rw [himg, ← hrange]
  rfl

/-- An affine equivalence carrying `x` to `x'` maps `octahedronSurface x` onto
`octahedronSurface x'`. -/
theorem AffinelyEquivalentOctahedra.surface_image {x x' : Fin 6 → Vec3}
    {A : Vec3 ≃ᵃ[ℝ] Vec3} (hA : ∀ i : Fin 6, A (x i) = x' i) :
    A '' octahedronSurface x = octahedronSurface x' := by
  simp only [octahedronSurface_def, Set.image_iUnion]
  refine Set.iUnion₂_congr fun f _ ↦ ?_
  have himg :=
    AffineMap.image_convexHull (A : Vec3 →ᵃ[ℝ] Vec3) ({x f.1, x f.2.1, x f.2.2} : Set Vec3)
  simp only [AffineEquiv.coe_toAffineMap, Set.image_insert_eq, Set.image_singleton] at himg
  rw [hA f.1, hA f.2.1, hA f.2.2] at himg
  exact himg

/-- Labeled affine equivalence implies surface-level affine equivalence. -/
theorem AffinelyEquivalentOctahedra.toSurface {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') : AffinelyEquivalentOctahedraSurface x x' := by
  rw [affinelyEquivalentOctahedra_iff] at h
  rw [affinelyEquivalentOctahedraSurface_def]
  obtain ⟨A, hA⟩ := h
  exact ⟨A, AffinelyEquivalentOctahedra.surface_image hA⟩

private lemma affineEquiv_det3_vsub (A : Vec3 ≃ᵃ[ℝ] Vec3) (a b c d : Vec3) :
    det3 (A b - A a) (A c - A a) (A d - A a) =
      LinearMap.det A.linear.toLinearMap * det3 (b - a) (c - a) (d - a) := by
  have hsub (p q : Vec3) : A p - A q = A.linear (p - q) := by
    have hp : A p = A ((p - q) +ᵥ q) := by simp
    rw [hp, AffineEquiv.map_vadd, vadd_eq_add, add_sub_cancel_right]
  rw [hsub b a, hsub c a, hsub d a]
  exact det3_affineEquiv_linear A (b - a) (c - a) (d - a)

private lemma linearEquiv_det_ne_zero (A : Vec3 ≃ᵃ[ℝ] Vec3) :
    LinearMap.det A.linear.toLinearMap ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.det_toMatrix basisVec3]
  exact LinearEquiv.isUnit_det A.linear basisVec3 basisVec3

private lemma AffinelyEquivalentOctahedra.isConvexOctahedron_mp {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') (hx : IsConvexOctahedron x) :
    IsConvexOctahedron x' := by
  rw [affinelyEquivalentOctahedra_iff] at h
  rw [isConvexOctahedron_iff] at hx ⊢
  obtain ⟨A, hA⟩ := h
  have hdet_ne := linearEquiv_det_ne_zero A
  intro i j k hf
  dsimp only
  rw [← hA i, ← hA j, ← hA k, ← hA (opp i), ← hA (opp j), ← hA (opp k),
    affineEquiv_det3_vsub, affineEquiv_det3_vsub, affineEquiv_det3_vsub]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rcases hx i j k hf with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hneg hi, mul_neg_of_neg_of_pos hneg hj,
        mul_neg_of_neg_of_pos hneg hk⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hneg hi, mul_pos_of_neg_of_neg hneg hj,
        mul_pos_of_neg_of_neg hneg hk⟩
  · rcases hx i j k hf with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · exact Or.inl ⟨mul_pos hpos hi, mul_pos hpos hj, mul_pos hpos hk⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hpos hi, mul_neg_of_pos_of_neg hpos hj,
        mul_neg_of_pos_of_neg hpos hk⟩

/-- Invertible affine transformations preserve convexity of octahedra. -/
theorem AffinelyEquivalentOctahedra.isConvexOctahedron_iff {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') :
    IsConvexOctahedron x ↔ IsConvexOctahedron x' :=
  ⟨h.isConvexOctahedron_mp, h.symm.isConvexOctahedron_mp⟩

private lemma AffinelyEquivalentOctahedra.isOctahedron_mp {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') (hx : IsOctahedron x) :
    IsOctahedron x' := by
  rw [affinelyEquivalentOctahedra_iff] at h
  rw [isOctahedron_iff]
  obtain ⟨A, hA⟩ := h
  have hdet_ne := linearEquiv_det_ne_zero A
  have hadj : ∀ i j k, isOctFace i j k →
      det3 (x' j - x' i) (x' k - x' i) (x' (opp k) - x' i) ≠ 0 := by
    intro i j k hf
    rw [← hA i, ← hA j, ← hA k, ← hA (opp k), affineEquiv_det3_vsub]
    exact mul_ne_zero hdet_ne (hx.adj_det3_ne_zero hf)
  exact ⟨fun i j k hf ↦ det3_ne_zero_affineIndependent_base (hadj i j k hf), hadj⟩

/-- Invertible affine transformations preserve the geometric octahedron condition. -/
theorem AffinelyEquivalentOctahedra.isOctahedron_iff {x x' : Fin 6 → Vec3}
    (h : AffinelyEquivalentOctahedra x x') :
    IsOctahedron x ↔ IsOctahedron x' :=
  ⟨h.isOctahedron_mp, h.symm.isOctahedron_mp⟩

end Papers.arxiv_2203_05305

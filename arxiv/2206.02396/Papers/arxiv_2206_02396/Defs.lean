module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Polygon.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Core Geometric Definitions for 1.5D Terrains and Inscribed Polygons

This module defines the planar Euclidean geometry carriers used throughout the formalization of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):

## Main definitions

* `Papers.arxiv_2206_02396.Point`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with
  constructor `mkPt` and signed orientation `cross2`.
* `Papers.arxiv_2206_02396.Terrain`: a 1.5D terrain bounded below by a horizontal base segment
  and above by a continuous piecewise-linear $x$-monotone polygonal chain, together with
  `Terrain.upperEnv`, `Terrain.region`, `Terrain.base`, `Terrain.upperBoundary`,
  `Terrain.vertexList`, `Terrain.vertices`, `Terrain.Visible`, `Terrain.IsConvexVertex`, and
  `Terrain.IsReflexVertex`.
* `Papers.arxiv_2206_02396.terrainDiameter`, `Papers.arxiv_2206_02396.trianglePerimeter`,
  `Papers.arxiv_2206_02396.triangleArea`, `Papers.arxiv_2206_02396.TriangleInTerrain`,
  `Papers.arxiv_2206_02396.maxTrianglePerimeter`,
  `Papers.arxiv_2206_02396.IsConvexPolygonInTerrain`, `Papers.arxiv_2206_02396.polyPerimeter`,
  `Papers.arxiv_2206_02396.polyArea`, `Papers.arxiv_2206_02396.maxKGonPerimeter`, and
  `Papers.arxiv_2206_02396.maxKGonArea` (Problems 1 and 2, `main.tex:100-105`).

## Main results

* `Papers.arxiv_2206_02396.Terrain.upperEnv_eq_edgeLinear` and
  `Papers.arxiv_2206_02396.Terrain.continuousOn_upperEnv`: exact affine formula and continuity
  of the upper chain.
* `Papers.arxiv_2206_02396.Terrain.isCompact_region` and
  `Papers.arxiv_2206_02396.Terrain.downward_closed`: compactness and downward closure of
  `Terrain.region`.
* `Papers.arxiv_2206_02396.Terrain.visible_iff_knots`: finite vertex-level characterization of
  segment visibility inside a 1.5D terrain.
* `Papers.arxiv_2206_02396.triangleInTerrain_iff_visible`: a triangle lies inside a 1.5D terrain
  iff its three vertices are pairwise visible (`main.tex:560-561`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Planar Euclidean Points and Orientation -/

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def mkPt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl

@[simp] theorem mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

/-- Eta expansion of a planar point in coordinates. -/
theorem mkPt_eta (p : Point) : mkPt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Extensionality for planar points in terms of coordinates `0` and `1`. -/
theorem point_ext {p q : Point} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Squared Euclidean distance between planar points in coordinates. -/
theorem dist_sq_eq (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Explicit coordinate formula for Euclidean distance in `ℝ²`. -/
theorem dist_eq_sqrt (p q : Point) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

/-- Euclidean distance between two `mkPt` points. -/
theorem dist_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_sqrt]
  simp

/-- Vertical translation of a planar point by `dy`. -/
@[expose] def shiftY (p : Point) (dy : ℝ) : Point := mkPt (p 0) (p 1 + dy)

@[simp] theorem shiftY_zero (p : Point) (dy : ℝ) : (shiftY p dy) 0 = p 0 := rfl

@[simp] theorem shiftY_one (p : Point) (dy : ℝ) : (shiftY p dy) 1 = p 1 + dy := rfl

/-- Vertical translation preserves Euclidean distances. -/
theorem dist_shiftY (p q : Point) (dy : ℝ) : dist (shiftY p dy) (shiftY q dy) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  simp only [shiftY_zero, shiftY_one]
  ring_nf

/-- Horizontal reflection across `x = 0`. -/
@[expose] def reflectX (p : Point) : Point := mkPt (-p 0) (p 1)

@[simp] theorem reflectX_zero (p : Point) : (reflectX p) 0 = -p 0 := rfl

@[simp] theorem reflectX_one (p : Point) : (reflectX p) 1 = p 1 := rfl

/-- Horizontal reflection preserves Euclidean distances. -/
theorem dist_reflectX (p q : Point) : dist (reflectX p) (reflectX q) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  simp only [reflectX_zero, reflectX_one]
  ring_nf

/-- Twice the signed area (2D cross product) of `(b - a) × (c - a)`. Positive for CCW turns. -/
@[expose] def cross2 (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Coordinate determinant formula for `cross2`. -/
theorem cross2_eq_det (a b c : Point) :
    cross2 a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := rfl

/-- Signed orientation is antisymmetric in the last two arguments. -/
theorem cross2_swap_bc (a b c : Point) : cross2 a c b = -cross2 a b c := by
  simp only [cross2]
  ring

/-- Signed orientation is invariant under cyclic permutation of its three points. -/
theorem cross2_cycle (a b c : Point) : cross2 b c a = cross2 a b c := by
  simp only [cross2]
  ring

/-- Signed orientation vanishes when the last two points coincide. -/
theorem cross2_self_right (a b : Point) : cross2 a b b = 0 := by
  simp only [cross2]; ring

/-- Signed orientation vanishes when the first and third points coincide. -/
theorem cross2_self_ends (a b : Point) : cross2 a b a = 0 := by
  simp only [cross2]; ring

/-- Signed orientation is invariant under vertical translation. -/
theorem cross2_shiftY (a b c : Point) (dy : ℝ) :
    cross2 (shiftY a dy) (shiftY b dy) (shiftY c dy) = cross2 a b c := by
  simp only [cross2, shiftY_zero, shiftY_one]
  ring

/-- Coordinate formula for an affine combination on a closed segment. -/
theorem mem_segment_iff_exists_t {p q r : Point} :
    r ∈ segment ℝ p q ↔
      ∃ t ∈ Icc (0 : ℝ) 1, r 0 = (1 - t) * p 0 + t * q 0 ∧ r 1 = (1 - t) * p 1 + t * q 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp, by simp⟩
  · rintro ⟨t, ht, hx, hy⟩
    refine ⟨t, ht, ?_⟩
    apply point_ext
    · simpa using hx.symm
    · simpa using hy.symm

/-- Linear interpolation height along the line through `p` and `q` at coordinate `x`. -/
@[expose] noncomputable def lineY (p q : Point) (x : ℝ) : ℝ :=
  p 1 + (q 1 - p 1) * ((x - p 0) / (q 0 - p 0))

/-- Two-point linear interpolation formula for `lineY`. -/
theorem lineY_eq_formula (p q : Point) (x : ℝ) :
    lineY p q x = p 1 + (q 1 - p 1) * ((x - p 0) / (q 0 - p 0)) := rfl

/-- Evaluation of `lineY` at the first endpoint. -/
theorem lineY_left {p q : Point} : lineY p q (p 0) = p 1 := by
  simp [lineY]

/-- Evaluation of `lineY` at the second endpoint when `p 0 ≠ q 0`. -/
theorem lineY_right {p q : Point} (h : p 0 ≠ q 0) : lineY p q (q 0) = q 1 := by
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [lineY, div_self hne, mul_one]
  ring

/-- Symmetry of `lineY` under swapping endpoints. -/
theorem lineY_comm {p q : Point} (h : p 0 ≠ q 0) (x : ℝ) : lineY q p x = lineY p q x := by
  have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h.symm
  have h2 : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h
  simp only [lineY]
  field_simp [h1, h2]
  ring

/-- A point on `segment ℝ p q` with `p 0 ≠ q 0` has `r 1 = lineY p q (r 0)`. -/
theorem mem_segment_eq_lineY {p q r : Point} (h : p 0 ≠ q 0) (hr : r ∈ segment ℝ p q) :
    r 1 = lineY p q (r 0) := by
  obtain ⟨t, _, hx, hy⟩ := mem_segment_iff_exists_t.mp hr
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h.symm
  have ht : (r 0 - p 0) / (q 0 - p 0) = t := by
    rw [hx]
    field_simp [hne]
    ring
  rw [lineY, ht, hy]
  ring

/-- A point with `p 0 ≤ x ≤ q 0` and `y = lineY p q x` lies on `segment ℝ p q`. -/
theorem mkPt_lineY_mem_segment {p q : Point} (hlt : p 0 < q 0) {x : ℝ}
    (hx1 : p 0 ≤ x) (hx2 : x ≤ q 0) :
    mkPt x (lineY p q x) ∈ segment ℝ p q := by
  rw [mem_segment_iff_exists_t]
  have hpos : 0 < q 0 - p 0 := sub_pos.mpr hlt
  refine ⟨(x - p 0) / (q 0 - p 0), ⟨div_nonneg (sub_nonneg.mpr hx1) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hx2 (p 0))⟩, ?_, ?_⟩
  · simp only [mkPt_zero]
    field_simp [hpos.ne']
    ring
  · simp only [mkPt_one, lineY]
    field_simp [hpos.ne']
    ring

/-! ## 1.5D Terrain Definition and Basic Properties -/

/-- A 1.5D terrain `T` in `ℝ²` with horizontal base `[xs 0, xs m] × {0}` and continuous
piecewise-linear `x`-monotone upper chain through `(xs i, ys i)` for `i : Fin (m + 1)`.
Vertical boundary walls are permitted at the left and right ends when `ys 0 > 0` or `ys m > 0`,
while all strictly interior knots have strictly positive height so the terrain is a connected
simple polygon with nonempty interior. -/
@[ext] structure Terrain where
  /-- Number of upper-chain segments (at least 1). -/
  m : ℕ
  /-- At least one upper-chain segment. -/
  hm : 1 ≤ m
  /-- Strictly increasing `x`-coordinates of the upper-chain knots. -/
  xs : Fin (m + 1) → ℝ
  /-- Nonnegative `y`-coordinates of the upper-chain knots. -/
  ys : Fin (m + 1) → ℝ
  /-- Strict `x`-monotonicity of the upper-chain knots. -/
  hxs : StrictMono xs
  /-- Nonnegativity of all knot heights. -/
  hys_nonneg : ∀ i, 0 ≤ ys i
  /-- Strictly positive height at all strictly interior knots. -/
  hys_interior_pos : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → 0 < ys i
  /-- At least one knot has strictly positive height (nonempty interior). -/
  hnondeg : ∃ i, 0 < ys i

namespace Terrain

/-- Leftmost `x`-coordinate of the terrain. -/
@[expose] def leftX (T : Terrain) : ℝ := T.xs 0

/-- `T.leftX` equals the first knot coordinate `T.xs 0`. -/
theorem leftX_eq_xs_zero (T : Terrain) : T.leftX = T.xs 0 := rfl

/-- Rightmost `x`-coordinate of the terrain. -/
@[expose] def rightX (T : Terrain) : ℝ := T.xs (Fin.last T.m)

/-- `T.rightX` equals the last knot coordinate `T.xs (Fin.last T.m)`. -/
theorem rightX_eq_xs_last (T : Terrain) : T.rightX = T.xs (Fin.last T.m) := rfl

/-- The leftmost base endpoint `(leftX, 0)`. -/
@[expose] def leftBase (T : Terrain) : Point := mkPt T.leftX 0

@[simp] theorem leftBase_zero (T : Terrain) : T.leftBase 0 = T.leftX := rfl
@[simp] theorem leftBase_one (T : Terrain) : T.leftBase 1 = 0 := rfl

/-- The rightmost base endpoint `(rightX, 0)`. -/
@[expose] def rightBase (T : Terrain) : Point := mkPt T.rightX 0

@[simp] theorem rightBase_zero (T : Terrain) : T.rightBase 0 = T.rightX := rfl
@[simp] theorem rightBase_one (T : Terrain) : T.rightBase 1 = 0 := rfl

/-- The `i`-th knot `(xs i, ys i)` on the upper polygonal chain. -/
@[expose] def upperVertex (T : Terrain) (i : Fin (T.m + 1)) : Point :=
  mkPt (T.xs i) (T.ys i)

@[simp] theorem upperVertex_zero (T : Terrain) (i : Fin (T.m + 1)) :
    T.upperVertex i 0 = T.xs i := rfl
@[simp] theorem upperVertex_one (T : Terrain) (i : Fin (T.m + 1)) :
    T.upperVertex i 1 = T.ys i := rfl

/-- The terrain has strictly positive horizontal width. -/
theorem leftX_lt_rightX (T : Terrain) : T.leftX < T.rightX := by
  apply T.hxs
  change (0 : ℕ) < T.m
  have := T.hm
  omega

/-- Complete ordered list of polygon vertices of `T` (including base corners when end walls
are vertical). -/
@[expose] noncomputable def vertexList (T : Terrain) : List Point :=
  (if 0 < T.ys 0 then [T.leftBase] else []) ++
    List.ofFn T.upperVertex ++
    (if 0 < T.ys (Fin.last T.m) then [T.rightBase] else [])

/-- Total number of vertices `n` of the 1.5D terrain polygon. -/
@[expose] noncomputable def vertexCount (T : Terrain) : ℕ := T.vertexList.length

/-- Set of vertices of the 1.5D terrain polygon. -/
@[expose] def vertices (T : Terrain) : Set Point := {p | p ∈ T.vertexList}

/-- Exact formula for `T.vertexCount` in terms of `T.m` and vertical end walls. -/
theorem vertexCount_eq_sum (T : Terrain) :
    T.vertexCount =
      (if 0 < T.ys 0 then 1 else 0) + (T.m + 1) + (if 0 < T.ys (Fin.last T.m) then 1 else 0) := by
  classical
  simp only [vertexCount, vertexList, List.length_append, List.length_ofFn]
  split_ifs <;> simp

/-- Every terrain polygon has at least 3 vertices. -/
theorem three_le_vertexCount (T : Terrain) : 3 ≤ T.vertexCount := by
  classical
  simp only [vertexCount, vertexList, List.length_append, List.length_ofFn]
  by_cases hm2 : 2 ≤ T.m
  · omega
  · have hm1 : T.m = 1 := by have := T.hm; omega
    obtain ⟨i, hi⟩ := T.hnondeg
    have hi01 : i = 0 ∨ i = Fin.last T.m := by
      have hlt : i.val < T.m + 1 := i.isLt
      have hcases : i.val = 0 ∨ i.val = T.m := by omega
      rcases hcases with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    rcases hi01 with rfl | rfl
    · simp only [hi, ↓reduceIte, List.length_cons, List.length_nil]
      omega
    · simp only [hi, ↓reduceIte, List.length_cons, List.length_nil]
      omega

/-- Linear relation between `m` and `vertexCount`. -/
theorem vertexCount_bounds (T : Terrain) : T.m + 1 ≤ T.vertexCount ∧ T.vertexCount ≤ T.m + 3 := by
  classical
  simp only [vertexCount, vertexList, List.length_append, List.length_ofFn]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Every upper-chain knot is a vertex of `T`. -/
theorem upperVertex_mem_vertices (T : Terrain) (i : Fin (T.m + 1)) :
    T.upperVertex i ∈ T.vertices := by
  simp only [vertices, Set.mem_ofPred_eq, vertexList, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

/-- The left base endpoint is always a vertex of `T`. -/
theorem leftBase_mem_vertices (T : Terrain) : T.leftBase ∈ T.vertices := by
  classical
  simp only [vertices, Set.mem_ofPred_eq, vertexList, List.mem_append, List.mem_ofFn]
  by_cases h : 0 < T.ys 0
  · simp [h]
  · have hy0 : T.ys 0 = 0 := le_antisymm (not_lt.mp h) (T.hys_nonneg 0)
    refine Or.inl (Or.inr ⟨0, ?_⟩)
    simp [upperVertex, leftBase, leftX, hy0]

/-- The right base endpoint is always a vertex of `T`. -/
theorem rightBase_mem_vertices (T : Terrain) : T.rightBase ∈ T.vertices := by
  classical
  simp only [vertices, Set.mem_ofPred_eq, vertexList, List.mem_append, List.mem_ofFn]
  by_cases h : 0 < T.ys (Fin.last T.m)
  · simp [h]
  · have hym : T.ys (Fin.last T.m) = 0 :=
      le_antisymm (not_lt.mp h) (T.hys_nonneg (Fin.last T.m))
    refine Or.inl (Or.inr ⟨Fin.last T.m, ?_⟩)
    simp [upperVertex, rightBase, rightX, hym]

/-- Every vertex of `T` is `leftBase`, `rightBase`, or an `upperVertex i`. -/
theorem mem_vertices_iff (T : Terrain) (v : Point) :
    v ∈ T.vertices ↔ v = T.leftBase ∨ v = T.rightBase ∨ ∃ i, v = T.upperVertex i := by
  classical
  refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (· ▸ T.leftBase_mem_vertices)
    (fun h ↦ h.elim (· ▸ T.rightBase_mem_vertices)
      (fun ⟨i, hi⟩ ↦ hi ▸ T.upperVertex_mem_vertices i))⟩
  simp only [vertices, Set.mem_ofPred_eq, vertexList, List.mem_append, List.mem_ofFn] at hv
  rcases hv with (hL | ⟨i, rfl⟩) | hR
  · split_ifs at hL with hy0
    · exact Or.inl (List.mem_singleton.mp hL)
    · cases hL
  · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · split_ifs at hR with hym
    · exact Or.inr (Or.inl (List.mem_singleton.mp hR))
    · cases hR

/-- Affine function extending the `i`-th upper-chain edge. -/
@[expose] noncomputable def edgeLinear (T : Terrain) (i : Fin T.m) (x : ℝ) : ℝ :=
  T.ys i.castSucc +
    (T.ys i.succ - T.ys i.castSucc) * ((x - T.xs i.castSucc) / (T.xs i.succ - T.xs i.castSucc))

/-- Coordinate formula for `T.edgeLinear i x`. -/
theorem edgeLinear_eq_formula (T : Terrain) (i : Fin T.m) (x : ℝ) :
    T.edgeLinear i x =
      T.ys i.castSucc +
        (T.ys i.succ - T.ys i.castSucc) *
          ((x - T.xs i.castSucc) / (T.xs i.succ - T.xs i.castSucc)) := rfl

/-- `edgeLinear` equals `lineY` of the edge's two endpoints. -/
theorem edgeLinear_eq_lineY (T : Terrain) (i : Fin T.m) (x : ℝ) :
    T.edgeLinear i x = lineY (T.upperVertex i.castSucc) (T.upperVertex i.succ) x := by
  simp [edgeLinear, lineY, upperVertex]

/-- Value of `edgeLinear i` at its left knot. -/
theorem edgeLinear_left (T : Terrain) (i : Fin T.m) :
    T.edgeLinear i (T.xs i.castSucc) = T.ys i.castSucc := by
  simp [edgeLinear]

/-- Value of `edgeLinear i` at its right knot. -/
theorem edgeLinear_right (T : Terrain) (i : Fin T.m) :
    T.edgeLinear i (T.xs i.succ) = T.ys i.succ := by
  have hlt : T.xs i.castSucc < T.xs i.succ := T.hxs i.castSucc_lt_succ
  have hne : T.xs i.succ - T.xs i.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  simp only [edgeLinear, div_self hne, mul_one]
  ring

private noncomputable def upperEnvAux (T : Terrain) : (k : ℕ) → k ≤ T.m → ℝ → ℝ
  | 0, _, _ => T.ys 0
  | k + 1, hk, x =>
    if x ≤ T.xs ⟨k, by omega⟩ then T.upperEnvAux k (by omega) x
    else T.edgeLinear ⟨k, by omega⟩ x

/-- Continuous piecewise-linear upper envelope `f : ℝ → ℝ` of the terrain (clamped to `ys 0` left
of `leftX` and affine on each knot interval `[xs i, xs (i+1)]`). -/
noncomputable def upperEnv (T : Terrain) (x : ℝ) : ℝ :=
  T.upperEnvAux T.m (le_refl T.m) x

private theorem upperEnvAux_eq_of_le (T : Terrain) :
    ∀ (k : ℕ) (hk : k ≤ T.m) (i : Fin T.m), i.val < k → ∀ {x : ℝ},
      T.xs i.castSucc ≤ x → x ≤ T.xs i.succ →
      T.upperEnvAux k hk x = T.edgeLinear i x
  | 0, _, i, hik, _, _, _ => by omega
  | k + 1, hk, i, hik, x, hx1, hx2 => by
    simp only [upperEnvAux]
    by_cases hi : i.val = k
    · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [hi_eq] at hx1 ⊢
      split_ifs with hle
      · have hxeq : x = T.xs ⟨k, by omega⟩ := le_antisymm hle hx1
        subst hxeq
        have hcast : (⟨k, by omega⟩ : Fin (T.m + 1)) = (⟨k, by omega⟩ : Fin T.m).castSucc := rfl
        rw [hcast, edgeLinear_left]
        cases k with
        | zero => rfl
        | succ k' =>
          let j : Fin T.m := ⟨k', by omega⟩
          have hj_succ : j.succ = (⟨k' + 1, by omega⟩ : Fin T.m).castSucc := Fin.ext rfl
          have ih := T.upperEnvAux_eq_of_le (k' + 1) (by omega) j (Nat.lt_succ_self k')
            (T.hxs j.castSucc_lt_succ).le (le_refl _)
          rw [← hj_succ]
          exact ih.trans (T.edgeLinear_right j)
      · rfl
    · have hlt : i.val < k := by omega
      have hle_k : T.xs i.succ ≤ T.xs ⟨k, by omega⟩ :=
        T.hxs.monotone (show i.succ ≤ ⟨k, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [hx2.trans hle_k, ↓reduceIte]
      exact T.upperEnvAux_eq_of_le k (by omega) i hlt hx1 hx2

/-- On each knot interval `[xs i, xs (i+1)]`, `upperEnv` equals `edgeLinear i`. -/
theorem upperEnv_eq_edgeLinear (T : Terrain) (i : Fin T.m) {x : ℝ}
    (hx1 : T.xs i.castSucc ≤ x) (hx2 : x ≤ T.xs i.succ) :
    T.upperEnv x = T.edgeLinear i x :=
  T.upperEnvAux_eq_of_le T.m (le_refl T.m) i i.isLt hx1 hx2

/-- At every knot `xs i`, `upperEnv (xs i) = ys i`. -/
@[simp] theorem upperEnv_knot (T : Terrain) (i : Fin (T.m + 1)) :
    T.upperEnv (T.xs i) = T.ys i := by
  by_cases hi : i.val < T.m
  · let j : Fin T.m := ⟨i.val, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rw [← hj, T.upperEnv_eq_edgeLinear j (le_refl _) (T.hxs j.castSucc_lt_succ).le,
      T.edgeLinear_left]
  · have him : i.val = T.m := by have := i.isLt; omega
    let j : Fin T.m := ⟨T.m - 1, by have := T.hm; omega⟩
    have hj : j.succ = i := Fin.ext (by simp [j]; have := T.hm; omega)
    rw [← hj, T.upperEnv_eq_edgeLinear j (T.hxs j.castSucc_lt_succ).le (le_refl _),
      T.edgeLinear_right]

/-- Every `x ∈ [leftX, rightX]` lies in some knot interval `[xs i, xs (i+1)]`. -/
theorem exists_edge_containing (T : Terrain) {x : ℝ} (hx1 : T.leftX ≤ x) (hx2 : x ≤ T.rightX) :
    ∃ i : Fin T.m, T.xs i.castSucc ≤ x ∧ x ≤ T.xs i.succ := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ T.m), 1 ≤ k → x ≤ T.xs ⟨k, by omega⟩ →
      ∃ i : Fin T.m, T.xs i.castSucc ≤ x ∧ x ≤ T.xs i.succ from
    h T.m (le_refl T.m) T.hm hx2
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro hk _ hxk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨⟨0, by omega⟩, hx1, hxk⟩
    · by_cases hle : x ≤ T.xs ⟨k, by omega⟩
      · exact ih (by omega) (by omega) hle
      · exact ⟨⟨k, by omega⟩, le_of_not_ge hle, hxk⟩

/-- `edgeLinear i` is nonnegative on `[xs i, xs (i+1)]`. -/
theorem edgeLinear_nonneg (T : Terrain) (i : Fin T.m) {x : ℝ}
    (hx1 : T.xs i.castSucc ≤ x) (hx2 : x ≤ T.xs i.succ) :
    0 ≤ T.edgeLinear i x := by
  have hpos : 0 < T.xs i.succ - T.xs i.castSucc := sub_pos.mpr (T.hxs i.castSucc_lt_succ)
  set t := (x - T.xs i.castSucc) / (T.xs i.succ - T.xs i.castSucc)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx2 _)
  have hrew : T.edgeLinear i x = (1 - t) * T.ys i.castSucc + t * T.ys i.succ := by
    simp only [edgeLinear, t]; ring
  rw [hrew]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (T.hys_nonneg _))
    (mul_nonneg ht0 (T.hys_nonneg _))

/-- `upperEnv` is nonnegative on `[leftX, rightX]`. -/
theorem upperEnv_nonneg (T : Terrain) {x : ℝ} (hx1 : T.leftX ≤ x) (hx2 : x ≤ T.rightX) :
    0 ≤ T.upperEnv x := by
  obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hx1 hx2
  rw [T.upperEnv_eq_edgeLinear i hi1 hi2]
  exact T.edgeLinear_nonneg i hi1 hi2

/-- `upperEnv` is strictly positive on the open interval `(leftX, rightX)`. -/
theorem upperEnv_pos_of_mem_Ioo (T : Terrain) {x : ℝ} (hx1 : T.leftX < x) (hx2 : x < T.rightX) :
    0 < T.upperEnv x := by
  obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hx1.le hx2.le
  rw [T.upperEnv_eq_edgeLinear i hi1 hi2]
  have hpos : 0 < T.xs i.succ - T.xs i.castSucc := sub_pos.mpr (T.hxs i.castSucc_lt_succ)
  set t := (x - T.xs i.castSucc) / (T.xs i.succ - T.xs i.castSucc)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi1) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hi2 _)
  have hrew : T.edgeLinear i x = (1 - t) * T.ys i.castSucc + t * T.ys i.succ := by
    simp only [edgeLinear, t]; ring
  rw [hrew]
  by_cases hm1 : T.m = 1
  · have hi0 : i.val = 0 := by omega
    have hlt0 : T.xs i.castSucc < x := by
      have : i.castSucc = 0 := Fin.ext hi0
      rwa [this]
    have hlt1 : x < T.xs i.succ := by
      have : i.succ = Fin.last T.m := Fin.ext (by simp [Fin.succ, hi0, hm1])
      rwa [this]
    have ht0' : 0 < t := div_pos (sub_pos.mpr hlt0) hpos
    have ht1' : 0 < 1 - t := sub_pos.mpr ((div_lt_one hpos).mpr (sub_lt_sub_right hlt1 _))
    obtain ⟨j, hj⟩ := T.hnondeg
    have hj01 : j = i.castSucc ∨ j = i.succ := by
      have hlt : j.val < T.m + 1 := j.isLt
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
      · left; exact Fin.ext (by simp [hi0, h0])
      · right; exact Fin.ext (by simp [Fin.succ, hi0, h1])
    rcases hj01 with rfl | rfl
    · linarith [mul_pos ht1' hj, mul_nonneg ht0 (T.hys_nonneg i.succ)]
    · linarith [mul_nonneg ht1'.le (T.hys_nonneg i.castSucc), mul_pos ht0' hj]
  · by_cases hi0 : i.val = 0
    · have hlt0 : T.xs i.castSucc < x := by
        have : i.castSucc = 0 := Fin.ext hi0
        rwa [this]
      have ht0' : 0 < t := div_pos (sub_pos.mpr hlt0) hpos
      have hy_succ : 0 < T.ys i.succ :=
        T.hys_interior_pos i.succ (by simp [Fin.succ]) (by simp [Fin.succ]; omega)
      linarith [mul_nonneg (sub_nonneg.mpr ht1) (T.hys_nonneg i.castSucc), mul_pos ht0' hy_succ]
    · have hy_cast : 0 < T.ys i.castSucc :=
        T.hys_interior_pos i.castSucc (by simp; omega) (by exact i.isLt)
      by_cases him : i.val + 1 = T.m
      · have hlt1 : x < T.xs i.succ := by
          have : i.succ = Fin.last T.m := Fin.ext (by simp [Fin.succ, him])
          rwa [this]
        have ht1' : 0 < 1 - t := sub_pos.mpr ((div_lt_one hpos).mpr (sub_lt_sub_right hlt1 _))
        linarith [mul_pos ht1' hy_cast, mul_nonneg ht0 (T.hys_nonneg i.succ)]
      · have hy_succ : 0 < T.ys i.succ :=
          T.hys_interior_pos i.succ (by simp [Fin.succ]) (by simp [Fin.succ]; omega)
        have hpos_sum : 0 < 1 - t ∨ 0 < t := by by_contra h; push Not at h; linarith
        rcases hpos_sum with h1 | h2
        · linarith [mul_pos h1 hy_cast, mul_nonneg ht0 hy_succ.le]
        · linarith [mul_nonneg (sub_nonneg.mpr ht1) hy_cast.le, mul_pos h2 hy_succ]

private theorem continuousOn_upperEnvAux (T : Terrain) :
    ∀ (k : ℕ) (hk : k ≤ T.m),
      ContinuousOn (T.upperEnvAux k hk) (Icc T.leftX (T.xs ⟨k, by omega⟩))
  | 0, _ => continuousOn_const
  | k + 1, hk => by
    have hsplit :
        Icc T.leftX (T.xs ⟨k + 1, by omega⟩) =
          Icc T.leftX (T.xs ⟨k, by omega⟩) ∪
            Icc (T.xs ⟨k, by omega⟩) (T.xs ⟨k + 1, by omega⟩) := by
      have h0k : T.leftX ≤ T.xs ⟨k, by omega⟩ :=
        T.hxs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
      have hk1 : T.xs ⟨k, by omega⟩ ≤ T.xs ⟨k + 1, by omega⟩ :=
        T.hxs.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      exact (Icc_union_Icc_eq_Icc h0k hk1).symm
    rw [hsplit]
    have hleft : ContinuousOn (T.upperEnvAux (k + 1) hk) (Icc T.leftX (T.xs ⟨k, by omega⟩)) := by
      apply (T.continuousOn_upperEnvAux k (by omega)).congr
      intro x hx
      simp [upperEnvAux, hx.2]
    have hright :
        ContinuousOn (T.upperEnvAux (k + 1) hk)
          (Icc (T.xs ⟨k, by omega⟩) (T.xs ⟨k + 1, by omega⟩)) := by
      have hcont_lin : Continuous (T.edgeLinear ⟨k, by omega⟩) := by
        unfold edgeLinear
        fun_prop
      apply hcont_lin.continuousOn.congr
      intro x hx
      exact T.upperEnvAux_eq_of_le (k + 1) hk ⟨k, by omega⟩ (Nat.lt_succ_self k) hx.1 hx.2
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- `upperEnv` is continuous on the terrain's base interval `[leftX, rightX]`. -/
theorem continuousOn_upperEnv (T : Terrain) :
    ContinuousOn T.upperEnv (Icc T.leftX T.rightX) :=
  T.continuousOn_upperEnvAux T.m (le_refl T.m)

/-- The closed planar region `𝒯` of the 1.5D terrain. -/
@[expose] def region (T : Terrain) : Set Point :=
  {p | T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ 0 ≤ p 1 ∧ p 1 ≤ T.upperEnv (p 0)}

/-- Membership characterization of `Terrain.region`. -/
theorem mem_region_iff (T : Terrain) {p : Point} :
    p ∈ T.region ↔ T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ 0 ≤ p 1 ∧ p 1 ≤ T.upperEnv (p 0) :=
  Iff.rfl

/-- The horizontal base `ℬ` of the terrain. -/
@[expose] def base (T : Terrain) : Set Point :=
  {p | T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ p 1 = 0}

/-- Membership characterization of `Terrain.base`. -/
theorem mem_base_iff (T : Terrain) {p : Point} :
    p ∈ T.base ↔ T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ p 1 = 0 := Iff.rfl

/-- The base `ℬ` equals the closed line segment from `leftBase` to `rightBase`. -/
theorem base_eq_segment (T : Terrain) : T.base = segment ℝ T.leftBase T.rightBase := by
  ext p
  rw [base, Set.mem_ofPred_eq, mem_segment_iff_exists_t]
  have hpos : 0 < T.rightX - T.leftX := sub_pos.mpr T.leftX_lt_rightX
  constructor
  · rintro ⟨hx1, hx2, hy⟩
    refine ⟨(p 0 - T.leftX) / (T.rightX - T.leftX),
      ⟨div_nonneg (sub_nonneg.mpr hx1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hx2 _)⟩, ?_, ?_⟩
    · simp only [leftBase, rightBase, mkPt_zero]
      field_simp [hpos.ne']
      ring
    · simp [leftBase, rightBase, hy]
  · rintro ⟨t, ⟨ht0, ht1⟩, hx, hy⟩
    simp only [leftBase, rightBase, mkPt_zero, mkPt_one, mul_zero, add_zero] at hx hy
    refine ⟨?_, ?_, hy⟩
    · nlinarith [T.leftX_lt_rightX]
    · nlinarith [T.leftX_lt_rightX]

/-- The upper polygonal chain boundary of `T`. -/
@[expose] def upperBoundary (T : Terrain) : Set Point :=
  {p | T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ p 1 = T.upperEnv (p 0)}

/-- Membership characterization of `Terrain.upperBoundary`. -/
theorem mem_upperBoundary_iff (T : Terrain) {p : Point} :
    p ∈ T.upperBoundary ↔ T.leftX ≤ p 0 ∧ p 0 ≤ T.rightX ∧ p 1 = T.upperEnv (p 0) := Iff.rfl

/-- Every point of the base lies in the terrain region. -/
theorem base_subset_region (T : Terrain) : T.base ⊆ T.region := by
  intro p ⟨hx1, hx2, hy⟩
  exact ⟨hx1, hx2, hy.ge, hy.le.trans (T.upperEnv_nonneg hx1 hx2)⟩

/-- Every point of the upper boundary lies in the terrain region. -/
theorem upperBoundary_subset_region (T : Terrain) : T.upperBoundary ⊆ T.region := by
  intro p ⟨hx1, hx2, hy⟩
  exact ⟨hx1, hx2, hy.symm ▸ T.upperEnv_nonneg hx1 hx2, hy.le⟩

/-- Every vertex of `T` lies in `T.region`. -/
theorem vertices_subset_region (T : Terrain) : T.vertices ⊆ T.region := by
  intro p hp
  simp only [vertices, Set.mem_ofPred_eq, vertexList, List.mem_append, List.mem_ofFn] at hp
  rcases hp with (hL | ⟨i, rfl⟩) | hR
  · split_ifs at hL with h0
    · simp only [List.mem_singleton] at hL
      subst hL
      exact T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
    · simp at hL
  · refine ⟨T.hxs.monotone (Fin.zero_le i), T.hxs.monotone (Fin.le_last i), T.hys_nonneg i, ?_⟩
    simp [upperVertex]
  · split_ifs at hR with hm
    · simp only [List.mem_singleton] at hR
      subst hR
      exact T.base_subset_region ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩
    · simp at hR

/-- A 1.5D terrain is downward closed down to `y = 0`. -/
theorem downward_closed (T : Terrain) {p : Point} (hp : p ∈ T.region) {y : ℝ}
    (hy0 : 0 ≤ y) (hyle : y ≤ p 1) : mkPt (p 0) y ∈ T.region :=
  ⟨hp.1, hp.2.1, hy0, hyle.trans hp.2.2.2⟩

/-- `T.region` is nonempty. -/
theorem region_nonempty (T : Terrain) : T.region.Nonempty :=
  ⟨T.leftBase, T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩⟩

/-- Maximum height `max_x upperEnv x` of the terrain. -/
noncomputable def maxHeight (T : Terrain) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty T.ys

/-- Every knot height is at most `T.maxHeight`. -/
theorem ys_le_maxHeight (T : Terrain) (i : Fin (T.m + 1)) : T.ys i ≤ T.maxHeight :=
  Finset.le_sup' T.ys (Finset.mem_univ i)

/-- `T.maxHeight` is strictly positive. -/
theorem maxHeight_pos (T : Terrain) : 0 < T.maxHeight := by
  obtain ⟨i, hi⟩ := T.hnondeg
  exact hi.trans_le (T.ys_le_maxHeight i)

/-- `upperEnv x ≤ T.maxHeight` for all `x ∈ [leftX, rightX]`. -/
theorem upperEnv_le_maxHeight (T : Terrain) {x : ℝ} (hx1 : T.leftX ≤ x) (hx2 : x ≤ T.rightX) :
    T.upperEnv x ≤ T.maxHeight := by
  obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hx1 hx2
  rw [T.upperEnv_eq_edgeLinear i hi1 hi2]
  have hpos : 0 < T.xs i.succ - T.xs i.castSucc := sub_pos.mpr (T.hxs i.castSucc_lt_succ)
  set t := (x - T.xs i.castSucc) / (T.xs i.succ - T.xs i.castSucc)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi1) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hi2 _)
  have hrew : T.edgeLinear i x = (1 - t) * T.ys i.castSucc + t * T.ys i.succ := by
    simp only [edgeLinear, t]; ring
  rw [hrew]
  have h1 := T.ys_le_maxHeight i.castSucc
  have h2 := T.ys_le_maxHeight i.succ
  nlinarith

/-- The terrain region `T.region` is compact in `ℝ²`. -/
theorem isCompact_region (T : Terrain) : IsCompact T.region := by
  let B : Set Point :=
    {p | p 0 ∈ Icc T.leftX T.rightX ∧ p 1 ∈ Icc 0 T.maxHeight}
  have hB : IsCompact B := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
    have hpre : B = e ⁻¹' (Set.pi Set.univ (fun i : Fin 2 ↦
        if i = 0 then Icc T.leftX T.rightX else Icc 0 T.maxHeight)) := by
      ext p
      simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · simpa [e] using h0
        · simpa [e] using h1
      · intro h
        exact ⟨by simpa [e] using h 0, by simpa [e] using h 1⟩
    rw [hpre]
    refine e.isClosedEmbedding.isCompact_preimage ?_
    refine isCompact_univ_pi fun i ↦ ?_
    fin_cases i <;> exact isCompact_Icc
  have hsub : T.region ⊆ B := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.trans (T.upperEnv_le_maxHeight hp.1 hp.2.1)⟩⟩
  have hclosed : IsClosed T.region := by
    have hcont0 : Continuous (fun p : Point ↦ p 0) := PiLp.continuous_apply 2 _ 0
    have hcont1 : Continuous (fun p : Point ↦ p 1) := PiLp.continuous_apply 2 _ 1
    let S : Set Point := {p | p 0 ∈ Icc T.leftX T.rightX ∧ 0 ≤ p 1}
    have hS : IsClosed S :=
      (isClosed_Icc.preimage hcont0).inter (isClosed_le continuous_const hcont1)
    have hcontEnv : ContinuousOn (fun p : Point ↦ T.upperEnv (p 0)) S :=
      T.continuousOn_upperEnv.comp hcont0.continuousOn (fun _ hp ↦ hp.1)
    have hEq : T.region = {p ∈ S | p 1 ≤ T.upperEnv (p 0)} := by
      ext p; simp [region, S, and_assoc]
    rw [hEq]
    exact hS.isClosed_le hcont1.continuousOn hcontEnv
  exact hB.of_isClosed_subset hclosed hsub

/-! ## Visibility Inside a 1.5D Terrain -/

/-- Two points `p, q` are mutually visible in `T` when the closed segment `[p, q]` lies in `T`. -/
@[expose] def Visible (T : Terrain) (p q : Point) : Prop :=
  segment ℝ p q ⊆ T.region

/-- Segment-inclusion characterization of `Terrain.Visible`. -/
theorem visible_iff_segment_subset (T : Terrain) {p q : Point} :
    T.Visible p q ↔ segment ℝ p q ⊆ T.region := Iff.rfl

/-- Visibility is symmetric. -/
theorem Visible.symm {T : Terrain} {p q : Point} (h : T.Visible p q) : T.Visible q p := by
  rwa [Visible, segment_symm]

/-- Any point in `T.region` sees itself. -/
theorem visible_self (T : Terrain) {p : Point} (hp : p ∈ T.region) : T.Visible p p := by
  intro r hr
  rw [segment_same] at hr
  rwa [hr]

/-- Vertical segments inside `T.region` are always visible. -/
theorem visible_of_same_x (T : Terrain) {p q : Point} (hp : p ∈ T.region) (hq : q ∈ T.region)
    (hx : p 0 = q 0) : T.Visible p q := by
  intro r hr
  obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
  have hrx' : r 0 = p 0 := by rw [hrx, ← hx]; ring
  refine ⟨hrx'.symm ▸ hp.1, hrx'.symm ▸ hp.2.1, ?_, ?_⟩
  · nlinarith [hp.2.2.1, hq.2.2.1]
  · rw [hrx']
    have hqy : q 1 ≤ T.upperEnv (p 0) := hx ▸ hq.2.2.2
    nlinarith [hp.2.2.2, hqy]

/-- **Finite knot criterion for visibility**: for `p, q ∈ T.region` with `p 0 < q 0`, the closed
segment `[p, q]` lies in `T.region` iff every terrain knot strictly between `p 0` and `q 0` lies
on or above the line through `p` and `q`. -/
theorem visible_iff_knots (T : Terrain) {p q : Point} (hp : p ∈ T.region) (hq : q ∈ T.region)
    (hlt : p 0 < q 0) :
    T.Visible p q ↔
      ∀ i : Fin (T.m + 1), p 0 < T.xs i → T.xs i < q 0 → lineY p q (T.xs i) ≤ T.ys i := by
  constructor
  · intro hvis i h1 h2
    have hmem := hvis (mkPt_lineY_mem_segment hlt h1.le h2.le)
    simpa [mem_region_iff, upperEnv_knot] using hmem.2.2.2
  · intro hknots r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    have hrx_lo : p 0 ≤ r 0 := by nlinarith
    have hrx_hi : r 0 ≤ q 0 := by nlinarith
    have hx_left : T.leftX ≤ r 0 := hp.1.trans hrx_lo
    have hx_right : r 0 ≤ T.rightX := hrx_hi.trans hq.2.1
    have hry_nonneg : 0 ≤ r 1 := by nlinarith [hp.2.2.1, hq.2.2.1]
    refine ⟨hx_left, hx_right, hry_nonneg, ?_⟩
    have hry_eq : r 1 = lineY p q (r 0) := mem_segment_eq_lineY hlt.ne hr
    rw [hry_eq]
    obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hx_left hx_right
    rw [T.upperEnv_eq_edgeLinear i hi1 hi2]
    let a := max (p 0) (T.xs i.castSucc)
    let b := min (q 0) (T.xs i.succ)
    have har : a ≤ r 0 := max_le hrx_lo hi1
    have hrb : r 0 ≤ b := le_min hrx_hi hi2
    have ha_le : lineY p q a ≤ T.edgeLinear i a := by
      rcases le_total (p 0) (T.xs i.castSucc) with h | h
      · have ha : a = T.xs i.castSucc := max_eq_right h
        rw [ha, T.edgeLinear_left]
        rcases eq_or_lt_of_le h with heq | hlt_i
        · rw [← heq, lineY_left]
          have h1 := hp.2.2.2
          rwa [heq, T.upperEnv_knot] at h1
        · by_cases hq_eq : T.xs i.castSucc = q 0
          · rw [hq_eq, lineY_right hlt.ne]
            have h1 := hq.2.2.2
            rwa [← hq_eq, T.upperEnv_knot] at h1
          · exact hknots i.castSucc hlt_i (lt_of_le_of_ne (hi1.trans hrx_hi) hq_eq)
      · have ha : a = p 0 := max_eq_left h
        rw [ha, lineY_left, ← T.upperEnv_eq_edgeLinear i h (hrx_lo.trans hi2)]
        exact hp.2.2.2
    have hb_le : lineY p q b ≤ T.edgeLinear i b := by
      rcases le_total (T.xs i.succ) (q 0) with h | h
      · have hb : b = T.xs i.succ := min_eq_right h
        rw [hb, T.edgeLinear_right]
        rcases eq_or_lt_of_le h with heq | hlt_i
        · rw [heq, lineY_right hlt.ne]
          have h1 := hq.2.2.2
          rwa [← heq, T.upperEnv_knot] at h1
        · by_cases hp_eq : p 0 = T.xs i.succ
          · rw [← hp_eq, lineY_left]
            have h1 := hp.2.2.2
            rwa [hp_eq, T.upperEnv_knot] at h1
          · exact hknots i.succ (lt_of_le_of_ne (hrx_lo.trans hi2) hp_eq) hlt_i
      · have hb : b = q 0 := min_eq_left h
        rw [hb, lineY_right hlt.ne, ← T.upperEnv_eq_edgeLinear i (hi1.trans hrx_hi) h]
        exact hq.2.2.2
    by_cases hab : a = b
    · have hreq : r 0 = a := le_antisymm (hrb.trans_eq hab.symm) har
      rwa [hreq]
    · have hab_lt : a < b := lt_of_le_of_ne (har.trans hrb) hab
      have hpos : 0 < b - a := sub_pos.mpr hab_lt
      set s := (r 0 - a) / (b - a)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr har) hpos.le
      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hrb a)
      have hlin_p : lineY p q (r 0) = (1 - s) * lineY p q a + s * lineY p q b := by
        simp only [lineY, s]
        have hqp : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hpos.ne', hqp]
        ring
      have hlin_e : T.edgeLinear i (r 0) = (1 - s) * T.edgeLinear i a + s * T.edgeLinear i b := by
        simp only [edgeLinear, s]
        have hxi : T.xs i.succ - T.xs i.castSucc ≠ 0 :=
          sub_ne_zero.mpr (T.hxs i.castSucc_lt_succ).ne'
        field_simp [hpos.ne', hxi]
        ring
      rw [hlin_p, hlin_e]
      nlinarith

/-- Convex vs. reflex classification of terrain vertices: a vertex `v ∈ T.vertices` is reflex if it
is a strictly interior upper-chain knot whose two incident upper-chain edges turn upward
(`cross2 v_{i-1} v_i v_{i+1} > 0`, i.e., interior angle `> π`). -/
@[expose] def IsReflexVertex (T : Terrain) (v : Point) : Prop :=
  ∃ i : Fin (T.m + 1), ∃ (h0 : 0 < i.val) (hm : i.val < T.m),
    v = T.upperVertex i ∧
      0 < cross2 (T.upperVertex ⟨i.val - 1, by omega⟩) (T.upperVertex i)
        (T.upperVertex ⟨i.val + 1, by omega⟩)

/-- A terrain vertex is convex if it belongs to `T.vertices` and is not reflex. -/
@[expose] def IsConvexVertex (T : Terrain) (v : Point) : Prop :=
  v ∈ T.vertices ∧ ¬ T.IsReflexVertex v

/-- Every terrain vertex is either convex or reflex. -/
theorem isConvexVertex_or_isReflexVertex (T : Terrain) {v : Point} (hv : v ∈ T.vertices) :
    T.IsConvexVertex v ∨ T.IsReflexVertex v := by
  by_cases h : T.IsReflexVertex v
  · exact Or.inr h
  · exact Or.inl ⟨hv, h⟩

/-- Upper bound on distances inside `T.region` via bounding box. -/
theorem dist_le_width_add_height (T : Terrain) {p q : Point}
    (hp : p ∈ T.region) (hq : q ∈ T.region) :
    dist p q ≤ (T.rightX - T.leftX) + T.maxHeight := by
  rw [dist_eq_sqrt]
  have hx : |p 0 - q 0| ≤ T.rightX - T.leftX :=
    abs_sub_le_iff.mpr ⟨by linarith [hp.2.1, hq.1], by linarith [hq.2.1, hp.1]⟩
  have hpy : p 1 ≤ T.maxHeight := hp.2.2.2.trans (T.upperEnv_le_maxHeight hp.1 hp.2.1)
  have hqy : q 1 ≤ T.maxHeight := hq.2.2.2.trans (T.upperEnv_le_maxHeight hq.1 hq.2.1)
  have hy : |p 1 - q 1| ≤ T.maxHeight :=
    abs_sub_le_iff.mpr ⟨by linarith [hp.2.2.1, hq.2.2.1], by linarith [hp.2.2.1, hq.2.2.1]⟩
  have hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ((T.rightX - T.leftX) + T.maxHeight) ^ 2 := by
    have h1 : (p 0 - q 0) ^ 2 ≤ (T.rightX - T.leftX) ^ 2 := by
      rw [← sq_abs (p 0 - q 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : (p 1 - q 1) ^ 2 ≤ T.maxHeight ^ 2 := by
      rw [← sq_abs (p 1 - q 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hW : 0 ≤ T.rightX - T.leftX := sub_nonneg.mpr T.leftX_lt_rightX.le
    have hH : 0 ≤ T.maxHeight := T.maxHeight_pos.le
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by linarith [T.leftX_lt_rightX, T.maxHeight_pos], hsq⟩

end Terrain

/-! ## Diameter, Triangles, and Convex At-Most-`k`-Gons -/

/-- The diameter `|l*|` of a 1.5D terrain `T`: supremum of lengths of line segments inside `T`. -/
noncomputable def terrainDiameter (T : Terrain) : ℝ :=
  sSup {d : ℝ | ∃ p q, T.Visible p q ∧ d = dist p q}

/-- Euclidean perimeter of a triangle `(a, b, c)` in `ℝ²`. -/
@[expose] noncomputable def trianglePerimeter (a b c : Point) : ℝ :=
  dist a b + dist b c + dist c a

/-- Sum-of-side-lengths formula for `trianglePerimeter`. -/
theorem trianglePerimeter_eq_sum (a b c : Point) :
    trianglePerimeter a b c = dist a b + dist b c + dist c a := rfl

/-- `trianglePerimeter` is nonnegative. -/
theorem trianglePerimeter_nonneg (a b c : Point) : 0 ≤ trianglePerimeter a b c := by
  unfold trianglePerimeter
  linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := b) (y := c),
    dist_nonneg (x := c) (y := a)]

/-- Vertical translation preserves triangle perimeter. -/
theorem trianglePerimeter_shiftY (a b c : Point) (dy : ℝ) :
    trianglePerimeter (shiftY a dy) (shiftY b dy) (shiftY c dy) = trianglePerimeter a b c := by
  simp only [trianglePerimeter, dist_shiftY]

/-- Horizontal reflection preserves triangle perimeter. -/
theorem trianglePerimeter_reflectX (a b c : Point) :
    trianglePerimeter (reflectX a) (reflectX b) (reflectX c) = trianglePerimeter a b c := by
  simp only [trianglePerimeter, dist_reflectX]

/-- Cyclic invariance of `trianglePerimeter`. -/
theorem trianglePerimeter_cycle (a b c : Point) :
    trianglePerimeter b c a = trianglePerimeter a b c := by
  simp only [trianglePerimeter]; ring

/-- Symmetry of `trianglePerimeter` under swapping the first two vertices. -/
theorem trianglePerimeter_swap_ab (a b c : Point) :
    trianglePerimeter b a c = trianglePerimeter a b c := by
  simp only [trianglePerimeter, dist_comm a b, dist_comm a c, dist_comm b c]; ring

/-- Euclidean area of a triangle `(a, b, c)` in `ℝ²`. -/
@[expose] noncomputable def triangleArea (a b c : Point) : ℝ :=
  |cross2 a b c| / 2

/-- Half-determinant formula for `triangleArea`. -/
theorem triangleArea_eq_half_abs_cross2 (a b c : Point) :
    triangleArea a b c = |cross2 a b c| / 2 := rfl

/-- `triangleArea` is nonnegative. -/
theorem triangleArea_nonneg (a b c : Point) : 0 ≤ triangleArea a b c :=
  div_nonneg (abs_nonneg _) (by norm_num)

/-- A triangle `(a, b, c)` lies inside terrain `T` when its convex hull lies in `T.region`. -/
@[expose] def TriangleInTerrain (T : Terrain) (a b c : Point) : Prop :=
  convexHull ℝ ({a, b, c} : Set Point) ⊆ T.region

/-- **Main geometric characterization of triangle containment (`main.tex:560-561`)**:
a triangle `(a, b, c)` lies entirely inside a 1.5D terrain `T` iff its three vertices are
pairwise visible in `T`. -/
theorem triangleInTerrain_iff_visible (T : Terrain) (a b c : Point) :
    TriangleInTerrain T a b c ↔ T.Visible a b ∧ T.Visible b c ∧ T.Visible c a := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact fun r hr ↦ h (convexHull_mono (s := ({a, b} : Set Point))
        (by intro x hx; simp at hx ⊢; tauto) (by rwa [convexHull_pair]))
    · exact fun r hr ↦ h (convexHull_mono (s := ({b, c} : Set Point))
        (by intro x hx; simp at hx ⊢; tauto) (by rwa [convexHull_pair]))
    · exact fun r hr ↦ h (convexHull_mono (s := ({c, a} : Set Point))
        (by intro x hx; simp at hx ⊢; tauto) (by rwa [convexHull_pair]))
  · rintro ⟨hab, hbc, hca⟩
    intro r hr
    have ha : a ∈ T.region := hab (left_mem_segment ℝ a b)
    have hb : b ∈ T.region := hab (right_mem_segment ℝ a b)
    have hc : c ∈ T.region := hbc (right_mem_segment ℝ b c)
    rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair,
      convexJoin_singleton_left, Set.mem_iUnion₂] at hr
    obtain ⟨q, hq, hrq⟩ := hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hrq
    obtain ⟨s, ⟨hs0, hs1⟩, hqx, hqy⟩ := mem_segment_iff_exists_t.mp hq
    have hq_reg : q ∈ T.region := hbc hq
    have hx_lo : T.leftX ≤ r 0 := by nlinarith [ha.1, hq_reg.1]
    have hx_hi : r 0 ≤ T.rightX := by nlinarith [ha.2.1, hq_reg.2.1]
    have hy_lo : 0 ≤ r 1 := by nlinarith [ha.2.2.1, hq_reg.2.2.1]
    refine ⟨hx_lo, hx_hi, hy_lo, ?_⟩
    suffices hup : ∃ p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a,
        p 0 = r 0 ∧ r 1 ≤ p 1 by
      obtain ⟨p, hp_seg, hpx, hpy⟩ := hup
      have hp_reg : p ∈ T.region := by
        rcases hp_seg with (h1 | h2) | h3
        · exact hab h1
        · exact hbc h2
        · exact hca h3
      exact hpy.trans (hpx ▸ hp_reg.2.2.2)
    let w1 := 1 - t
    let w2 := t * (1 - s)
    let w3 := t * s
    have hw1 : 0 ≤ w1 := sub_nonneg.mpr ht1
    have hw2 : 0 ≤ w2 := mul_nonneg ht0 (sub_nonneg.mpr hs1)
    have hw3 : 0 ≤ w3 := mul_nonneg ht0 hs0
    have hwsum : w1 + w2 + w3 = 1 := by simp only [w1, w2, w3]; ring
    have hrxw : r 0 = w1 * a 0 + w2 * b 0 + w3 * c 0 := by
      rw [hrx, hqx]; simp only [w1, w2, w3]; ring
    have hryw : r 1 = w1 * a 1 + w2 * b 1 + w3 * c 1 := by
      rw [hry, hqy]; simp only [w1, w2, w3]; ring
    have hhelper : ∀ u v z : Point, ∀ α β γ : ℝ,
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        u 0 ≤ v 0 → v 0 ≤ z 0 →
        r 0 = α * u 0 + β * v 0 + γ * z 0 →
        r 1 = α * u 1 + β * v 1 + γ * z 1 →
        ∃ p ∈ segment ℝ u v ∪ segment ℝ v z ∪ segment ℝ z u, p 0 = r 0 ∧ r 1 ≤ p 1 := by
      intro u v z α β γ hα hβ hγ hsum huv hvz hx hy
      by_cases hxz : u 0 = z 0
      · have huv_eq : u 0 = v 0 := le_antisymm huv (hvz.trans hxz.symm.le)
        have hrx_u : r 0 = u 0 := by
          calc r 0 = α * u 0 + β * v 0 + γ * z 0 := hx
            _ = (α + β + γ) * u 0 := by rw [← huv_eq, ← hxz]; ring
            _ = u 0 := by rw [hsum, one_mul]
        have hcomb : ∀ M : ℝ, u 1 ≤ M → v 1 ≤ M → z 1 ≤ M → r 1 ≤ M := by
          intro M huM hvM hzM
          calc r 1 = α * u 1 + β * v 1 + γ * z 1 := hy
            _ ≤ α * M + β * M + γ * M := by
              linarith [mul_le_mul_of_nonneg_left huM hα, mul_le_mul_of_nonneg_left hvM hβ,
                mul_le_mul_of_nonneg_left hzM hγ]
            _ = (α + β + γ) * M := by ring
            _ = M := by rw [hsum, one_mul]
        rcases le_total (u 1) (v 1) with h1 | h1
        · rcases le_total (v 1) (z 1) with h2 | h2
          · exact ⟨z, Or.inr (left_mem_segment ℝ z u), hxz.symm.trans hrx_u.symm,
              hcomb (z 1) (h1.trans h2) h2 (le_refl _)⟩
          · exact ⟨v, Or.inl (Or.inl (right_mem_segment ℝ u v)), huv_eq.symm.trans hrx_u.symm,
              hcomb (v 1) h1 (le_refl _) h2⟩
        · rcases le_total (u 1) (z 1) with h2 | h2
          · exact ⟨z, Or.inr (left_mem_segment ℝ z u), hxz.symm.trans hrx_u.symm,
              hcomb (z 1) h2 (h1.trans h2) (le_refl _)⟩
          · exact ⟨u, Or.inl (Or.inl (left_mem_segment ℝ u v)), hrx_u.symm,
              hcomb (u 1) (le_refl _) h1 h2⟩
      · have huz_lt : u 0 < z 0 := lt_of_le_of_ne (huv.trans hvz) hxz
        have hru : u 0 ≤ r 0 := by
          calc u 0 = (α + β + γ) * u 0 := by rw [hsum, one_mul]
            _ ≤ α * u 0 + β * v 0 + γ * z 0 := by
                linarith [mul_le_mul_of_nonneg_left huv hβ,
                  mul_le_mul_of_nonneg_left (huv.trans hvz) hγ]
            _ = r 0 := hx.symm
        have hrz : r 0 ≤ z 0 := by
          calc r 0 = α * u 0 + β * v 0 + γ * z 0 := hx
            _ ≤ α * z 0 + β * z 0 + γ * z 0 := by
                linarith [mul_le_mul_of_nonneg_left (huv.trans hvz) hα,
                  mul_le_mul_of_nonneg_left hvz hβ]
            _ = (α + β + γ) * z 0 := by ring
            _ = z 0 := by rw [hsum, one_mul]
        by_cases hcross : (v 1 - u 1) * (z 0 - u 0) ≤ (z 1 - u 1) * (v 0 - u 0)
        · refine ⟨mkPt (r 0) (lineY u z (r 0)),
            Or.inr (by rw [segment_symm]; exact mkPt_lineY_mem_segment huz_lt hru hrz), rfl, ?_⟩
          simp only [mkPt_one, lineY]
          have hpos : 0 < z 0 - u 0 := sub_pos.mpr huz_lt
          rw [← sub_nonneg, show u 1 + (z 1 - u 1) * ((r 0 - u 0) / (z 0 - u 0)) - r 1 =
              β * ((z 1 - u 1) * (v 0 - u 0) - (v 1 - u 1) * (z 0 - u 0)) / (z 0 - u 0) by
            rw [hx, hy, show α = 1 - β - γ by linarith]; field_simp [hpos.ne']; ring]
          exact div_nonneg (mul_nonneg hβ (sub_nonneg.mpr hcross)) hpos.le
        · push Not at hcross
          rcases le_total (r 0) (v 0) with hrv | hvr
          · by_cases huv_eq : u 0 = v 0
            · have hrx_v : r 0 = v 0 := le_antisymm hrv (huv_eq ▸ hru)
              refine ⟨v, Or.inl (Or.inl (right_mem_segment ℝ u v)), hrx_v.symm, ?_⟩
              have hγ0 : γ = 0 := by
                have h3 : γ * (z 0 - u 0) = 0 := by
                  have h1 : r 0 - u 0 = γ * (z 0 - u 0) := by
                    rw [hx, ← huv_eq]; linear_combination u 0 * hsum
                  linarith
                exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr huz_lt.ne')
              have hv_gt_u : u 1 < v 1 := by
                rw [← huv_eq, sub_self, mul_zero] at hcross
                by_contra hle; push Not at hle
                have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr huz_lt).le
                linarith
              have h1 := mul_le_mul_of_nonneg_left hv_gt_u.le hα
              have h2 : (α + β) * v 1 = v 1 := by rw [show α + β = 1 by linarith, one_mul]
              rw [hy, hγ0]; linarith
            · have huv_lt : u 0 < v 0 := lt_of_le_of_ne huv huv_eq
              refine ⟨mkPt (r 0) (lineY u v (r 0)),
                Or.inl (Or.inl (mkPt_lineY_mem_segment huv_lt hru hrv)), rfl, ?_⟩
              simp only [mkPt_one, lineY]
              have hpos : 0 < v 0 - u 0 := sub_pos.mpr huv_lt
              rw [← sub_nonneg, show u 1 + (v 1 - u 1) * ((r 0 - u 0) / (v 0 - u 0)) - r 1 =
                  γ * ((v 1 - u 1) * (z 0 - u 0) - (z 1 - u 1) * (v 0 - u 0)) / (v 0 - u 0) by
                rw [hx, hy, show α = 1 - β - γ by linarith]; field_simp [hpos.ne']; ring]
              exact div_nonneg (mul_nonneg hγ (sub_nonneg.mpr hcross.le)) hpos.le
          · by_cases hvz_eq : v 0 = z 0
            · have hrx_v : r 0 = v 0 := le_antisymm (hrz.trans hvz_eq.symm.le) hvr
              refine ⟨v, Or.inl (Or.inr (left_mem_segment ℝ v z)), hrx_v.symm, ?_⟩
              have hα0 : α = 0 := by
                have h3 : α * (z 0 - u 0) = 0 := by
                  have h1 : z 0 - r 0 = α * (z 0 - u 0) := by
                    rw [hx, hvz_eq]; linear_combination -z 0 * hsum
                  linarith
                exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr huz_lt.ne')
              have hv_gt_z : z 1 < v 1 := by
                rw [hvz_eq] at hcross
                by_contra hle; push Not at hle
                have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr huz_lt).le
                linarith
              have h1 := mul_le_mul_of_nonneg_left hv_gt_z.le hγ
              have h2 : (β + γ) * v 1 = v 1 := by rw [show β + γ = 1 by linarith, one_mul]
              rw [hy, hα0]; linarith
            · have hvz_lt : v 0 < z 0 := lt_of_le_of_ne hvz hvz_eq
              refine ⟨mkPt (r 0) (lineY v z (r 0)),
                Or.inl (Or.inr (mkPt_lineY_mem_segment hvz_lt hvr hrz)), rfl, ?_⟩
              simp only [mkPt_one, lineY]
              have hpos : 0 < z 0 - v 0 := sub_pos.mpr hvz_lt
              rw [← sub_nonneg, show v 1 + (z 1 - v 1) * ((r 0 - v 0) / (z 0 - v 0)) - r 1 =
                  α * ((v 1 - u 1) * (z 0 - u 0) - (z 1 - u 1) * (v 0 - u 0)) / (z 0 - v 0) by
                rw [hx, hy, show β = 1 - α - γ by linarith]; field_simp [hpos.ne']; ring]
              exact div_nonneg (mul_nonneg hα (sub_nonneg.mpr hcross.le)) hpos.le
    have hperm : ∀ (u v z : Point) (α β γ : ℝ),
        (segment ℝ u v ∪ segment ℝ v z ∪ segment ℝ z u ⊆
          segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) →
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → u 0 ≤ v 0 → v 0 ≤ z 0 →
        r 0 = α * u 0 + β * v 0 + γ * z 0 → r 1 = α * u 1 + β * v 1 + γ * z 1 →
        ∃ p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a, p 0 = r 0 ∧ r 1 ≤ p 1 :=
      fun u v z α β γ hsub hα hβ hγ hs huv hvz hx hy ↦
        let ⟨p, hp, hpx, hpy⟩ := hhelper u v z α β γ hα hβ hγ hs huv hvz hx hy
        ⟨p, hsub hp, hpx, hpy⟩
    have hsw := @segment_symm ℝ Point _ _ _ _
    rcases le_total (a 0) (b 0) with hab0 | hba0
    · rcases le_total (b 0) (c 0) with hbc0 | hcb0
      · exact hhelper a b c w1 w2 w3 hw1 hw2 hw3 hwsum hab0 hbc0 hrxw hryw
      · rcases le_total (a 0) (c 0) with hac0 | hca0
        · exact hperm a c b w1 w3 w2 (fun _ hp ↦ hp.elim (fun h ↦ h.elim
              (fun h ↦ Or.inr (hsw a c ▸ h)) (fun h ↦ Or.inl (Or.inr (hsw c b ▸ h))))
              (fun h ↦ Or.inl (Or.inl (hsw b a ▸ h))))
            hw1 hw3 hw2 (by linarith) hac0 hcb0 (by linarith) (by linarith)
        · exact hperm c a b w3 w1 w2 (fun _ hp ↦ hp.elim (fun h ↦ h.elim Or.inr (Or.inl ∘ Or.inl))
              (Or.inl ∘ Or.inr))
            hw3 hw1 hw2 (by linarith) hca0 hab0 (by linarith) (by linarith)
    · rcases le_total (a 0) (c 0) with hac0 | hca0
      · exact hperm b a c w2 w1 w3 (fun _ hp ↦ hp.elim (fun h ↦ h.elim
            (fun h ↦ Or.inl (Or.inl (hsw b a ▸ h))) (fun h ↦ Or.inr (hsw a c ▸ h)))
            (fun h ↦ Or.inl (Or.inr (hsw c b ▸ h))))
          hw2 hw1 hw3 (by linarith) hba0 hac0 (by linarith) (by linarith)
      · rcases le_total (b 0) (c 0) with hbc0 | hcb0
        · exact hperm b c a w2 w3 w1 (fun _ hp ↦ hp.elim (fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr)
              (Or.inl ∘ Or.inl))
            hw2 hw3 hw1 (by linarith) hbc0 hca0 (by linarith) (by linarith)
        · exact hperm c b a w3 w2 w1 (fun _ hp ↦ hp.elim (fun h ↦ h.elim
              (fun h ↦ Or.inl (Or.inr (hsw c b ▸ h))) (fun h ↦ Or.inl (Or.inl (hsw b a ▸ h))))
              (fun h ↦ Or.inr (hsw a c ▸ h)))
            hw3 hw2 hw1 (by linarith) hcb0 hba0 (by linarith) (by linarith)

/-- Maximum perimeter of a triangle contained in terrain `T` (Problem 1, `main.tex:100-102`). -/
noncomputable def maxTrianglePerimeter (T : Terrain) : ℝ :=
  sSup {P : ℝ | ∃ a b c, TriangleInTerrain T a b c ∧ P = trianglePerimeter a b c}

/-- Predicate that `(a, b, c)` is a largest-perimeter triangle in terrain `T`. -/
@[expose] def IsLargestPerimeterTriangle (T : Terrain) (a b c : Point) : Prop :=
  TriangleInTerrain T a b c ∧ trianglePerimeter a b c = maxTrianglePerimeter T

/-- Predicate that `(p, q)` is a longest line segment (diameter) inside terrain `T`. -/
@[expose] def IsDiameterSegment (T : Terrain) (p q : Point) : Prop :=
  T.Visible p q ∧ dist p q = terrainDiameter T

/-! ## Convex Polygons of at Most `k` Vertices -/

/-- Cyclic perimeter of a list of planar vertices. -/
@[expose] noncomputable def polyPerimeter (vs : List Point) : ℝ :=
  if h : 2 ≤ vs.length then
    ∑ i : Fin vs.length,
      dist (vs.get i) (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
  else 0

/-- Twice the signed Shoelace area of a cyclic list of planar vertices. -/
@[expose] noncomputable def polySignedArea2 (vs : List Point) : ℝ :=
  if h : 2 ≤ vs.length then
    ∑ i : Fin vs.length,
      let p := vs.get i
      let q := vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
      p 0 * q 1 - q 0 * p 1
  else 0

/-- Euclidean area of a cyclic polygon via the Shoelace formula. -/
@[expose] noncomputable def polyArea (vs : List Point) : ℝ :=
  |polySignedArea2 vs| / 2

@[simp] theorem polyPerimeter_nil : polyPerimeter [] = 0 := by simp [polyPerimeter]
@[simp] theorem polyPerimeter_singleton (p : Point) : polyPerimeter [p] = 0 := by
  simp [polyPerimeter]

/-- Cyclic edge-sum formula for `polyPerimeter` on a list of at least `2` vertices. -/
theorem polyPerimeter_of_two_le {vs : List Point} (h : 2 ≤ vs.length) :
    polyPerimeter vs =
      ∑ i : Fin vs.length,
        dist (vs.get i) (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) := by
  simp [polyPerimeter, h]

/-- `polyPerimeter` vanishes on lists with fewer than `2` vertices. -/
theorem polyPerimeter_of_length_lt_two {vs : List Point} (h : vs.length < 2) :
    polyPerimeter vs = 0 := by
  simp [polyPerimeter, not_le.mpr h]

@[simp] theorem polySignedArea2_nil : polySignedArea2 [] = 0 := by simp [polySignedArea2]
@[simp] theorem polySignedArea2_singleton (p : Point) : polySignedArea2 [p] = 0 := by
  simp [polySignedArea2]

/-- Shoelace sum formula for `polySignedArea2` on a list of at least `2` vertices. -/
theorem polySignedArea2_of_two_le {vs : List Point} (h : 2 ≤ vs.length) :
    polySignedArea2 vs =
      ∑ i : Fin vs.length,
        let p := vs.get i
        let q := vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
        p 0 * q 1 - q 0 * p 1 := by
  simp [polySignedArea2, h]

/-- `polySignedArea2` vanishes on lists with fewer than `2` vertices. -/
theorem polySignedArea2_of_length_lt_two {vs : List Point} (h : vs.length < 2) :
    polySignedArea2 vs = 0 := by
  simp [polySignedArea2, not_le.mpr h]

/-- Half-absolute-value relation between `polyArea` and `polySignedArea2`. -/
theorem polyArea_eq_half_abs (vs : List Point) : polyArea vs = |polySignedArea2 vs| / 2 := rfl

@[simp] theorem polyArea_nil : polyArea [] = 0 := by simp [polyArea]
@[simp] theorem polyArea_singleton (p : Point) : polyArea [p] = 0 := by simp [polyArea]

/-- `polyArea` vanishes on lists with fewer than `2` vertices. -/
theorem polyArea_of_length_lt_two {vs : List Point} (h : vs.length < 2) : polyArea vs = 0 := by
  simp [polyArea, polySignedArea2_of_length_lt_two h]

/-- `polyPerimeter` is nonnegative. -/
theorem polyPerimeter_nonneg (vs : List Point) : 0 ≤ polyPerimeter vs := by
  unfold polyPerimeter
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · exact le_refl 0

/-- `polyArea` is nonnegative. -/
theorem polyArea_nonneg (vs : List Point) : 0 ≤ polyArea vs :=
  div_nonneg (abs_nonneg _) (by norm_num)

/-- For a 3-vertex list `[a, b, c]`, `polyPerimeter` equals `trianglePerimeter`. -/
theorem polyPerimeter_three (a b c : Point) :
    polyPerimeter [a, b, c] = trianglePerimeter a b c := by
  unfold polyPerimeter trianglePerimeter
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceDIte,
    Fin.sum_univ_three]
  rfl

/-- For a 3-vertex list `[a, b, c]`, `polyArea` equals `triangleArea`. -/
theorem polyArea_three (a b c : Point) :
    polyArea [a, b, c] = triangleArea a b c := by
  unfold polyArea polySignedArea2 triangleArea cross2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceDIte,
    Fin.sum_univ_three]
  congr 1
  congr 1
  dsimp
  ring

/-- For a 2-vertex list `[a, b]`, `polyPerimeter` equals `2 * dist a b`. -/
theorem polyPerimeter_two (a b : Point) : polyPerimeter [a, b] = 2 * dist a b := by
  unfold polyPerimeter
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, ↓reduceDIte,
    Fin.sum_univ_two]
  change dist a b + dist b a = 2 * dist a b
  rw [dist_comm b a]; ring

/-- For a 2-vertex list `[a, b]`, `polyArea` equals `0`. -/
theorem polyArea_two (a b : Point) : polyArea [a, b] = 0 := by
  unfold polyArea polySignedArea2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, ↓reduceDIte,
    Fin.sum_univ_two]
  change |(a 0 * b 1 - b 0 * a 1) + (b 0 * a 1 - a 0 * b 1)| / 2 = 0
  have h0 : (a 0 * b 1 - b 0 * a 1) + (b 0 * a 1 - a 0 * b 1) = 0 := by ring
  rw [h0, abs_zero, zero_div]

/-- A list of planar points is in strict CCW convex cyclic order (or is a degenerate polygon of at
most two vertices). For `3 ≤ vs.length`, every strictly increasing triple `(i, j, l)` has strictly
positive orientation `0 < cross2 vs[i] vs[j] vs[l]`, guaranteeing `vs.Nodup`, no three collinear
vertices, winding number `1`, and exact perimeter/area agreement with `convexHull ℝ {p | p ∈ vs}`.
-/
@[expose] def IsCCWConvex (vs : List Point) : Prop :=
  vs.length ≤ 2 ∨
  (3 ≤ vs.length ∧ ∀ i j l : Fin vs.length, i < j → j < l →
    0 < cross2 (vs.get i) (vs.get j) (vs.get l))

/-- A convex polygon of at most `k` vertices inside terrain `T` (Problem 2, `main.tex:103-105`). -/
@[expose] def IsConvexPolygonInTerrain (T : Terrain) (k : ℕ) (vs : List Point) : Prop :=
  vs.length ≤ k ∧ IsCCWConvex vs ∧ convexHull ℝ {p | p ∈ vs} ⊆ T.region

/-- Maximum perimeter of a convex polygon of at most `k` vertices in `T`. -/
@[expose] noncomputable def maxKGonPerimeter (T : Terrain) (k : ℕ) : ℝ :=
  sSup {P : ℝ | ∃ vs, IsConvexPolygonInTerrain T k vs ∧ P = polyPerimeter vs}

/-- Maximum area of a convex polygon of at most `k` vertices in `T`. -/
@[expose] noncomputable def maxKGonArea (T : Terrain) (k : ℕ) : ℝ :=
  sSup {A : ℝ | ∃ vs, IsConvexPolygonInTerrain T k vs ∧ A = polyArea vs}

/-- Compactness existence of a diameter segment achieving `terrainDiameter T`. -/
theorem exists_isDiameterSegment (T : Terrain) : ∃ p q, IsDiameterSegment T p q := by
  let S : Set (Point × Point) := {pq | T.Visible pq.1 pq.2}
  have hS_ne : S.Nonempty := ⟨(T.leftBase, T.leftBase),
    T.visible_self (T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩)⟩
  have hS_sub : S ⊆ T.region ×ˢ T.region := fun pq h ↦
    ⟨h (left_mem_segment ℝ pq.1 pq.2), h (right_mem_segment ℝ pq.1 pq.2)⟩
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ t ∈ Icc (0 : ℝ) 1,
        (fun pq : Point × Point ↦ (1 - t) • pq.1 + t • pq.2) ⁻¹' T.region := by
      ext ⟨p, q⟩
      simp only [S, Terrain.Visible, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      rw [segment_eq_image]
      constructor
      · intro h t ht; exact h ⟨t, ht, rfl⟩
      · rintro h _ ⟨t, ht, rfl⟩; exact h t ht
    rw [hEq]
    refine isClosed_biInter fun t _ ↦ T.isCompact_region.isClosed.preimage ?_
    fun_prop
  have hS_comp : IsCompact S := (T.isCompact_region.prod T.isCompact_region).of_isClosed_subset
    hS_closed hS_sub
  have hcont : ContinuousOn (fun pq : Point × Point ↦ dist pq.1 pq.2) S :=
    (continuous_dist.comp (continuous_fst.prodMk continuous_snd)).continuousOn
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont
  refine ⟨p, q, hpq, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨p, q, hpq, rfl⟩
    refine ⟨(T.rightX - T.leftX) + T.maxHeight, ?_⟩
    rintro _ ⟨a, b, hab, rfl⟩
    exact T.dist_le_width_add_height (hab (left_mem_segment ℝ a b)) (hab (right_mem_segment ℝ a b))
  · refine csSup_le ⟨dist p q, p, q, hpq, rfl⟩ ?_
    rintro _ ⟨a, b, hab, rfl⟩
    exact @hmax (a, b) hab

/-- The diameter of any 1.5D terrain is strictly positive. -/
theorem terrainDiameter_pos (T : Terrain) : 0 < terrainDiameter T := by
  have hbase : T.Visible T.leftBase T.rightBase := by
    rw [Terrain.Visible, ← T.base_eq_segment]
    exact T.base_subset_region
  have hdist : dist T.leftBase T.rightBase = T.rightX - T.leftX := by
    rw [Terrain.leftBase, Terrain.rightBase, dist_mkPt]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr T.leftX_lt_rightX)]
  have hle : dist T.leftBase T.rightBase ≤ terrainDiameter T := by
    refine le_csSup ?_ ⟨T.leftBase, T.rightBase, hbase, rfl⟩
    refine ⟨(T.rightX - T.leftX) + T.maxHeight, ?_⟩
    rintro _ ⟨a, b, hab, rfl⟩
    exact T.dist_le_width_add_height (hab (left_mem_segment ℝ a b)) (hab (right_mem_segment ℝ a b))
  linarith [T.leftX_lt_rightX]

/-- Compactness existence of a largest-perimeter triangle in `T`. -/
theorem exists_isLargestPerimeterTriangle (T : Terrain) :
    ∃ a b c, IsLargestPerimeterTriangle T a b c := by
  let S : Set (Point × Point × Point) := {t | TriangleInTerrain T t.1 t.2.1 t.2.2}
  have hbase_mem : T.leftBase ∈ T.region :=
    T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
  have hS_ne : S.Nonempty := ⟨(T.leftBase, T.leftBase, T.leftBase), by
    rw [Set.mem_ofPred_eq, triangleInTerrain_iff_visible]
    exact ⟨T.visible_self hbase_mem, T.visible_self hbase_mem, T.visible_self hbase_mem⟩⟩
  have hS_sub : S ⊆ T.region ×ˢ (T.region ×ˢ T.region) := by
    rintro ⟨a, b, c⟩ h
    rw [Set.mem_ofPred_eq, triangleInTerrain_iff_visible] at h
    exact ⟨h.1 (left_mem_segment ℝ a b), h.1 (right_mem_segment ℝ a b),
      h.2.1 (right_mem_segment ℝ b c)⟩
  have hS_closed : IsClosed S := by
    have hvis_closed : ∀ (f g : Point × Point × Point → Point),
        Continuous f → Continuous g → IsClosed {t | T.Visible (f t) (g t)} := by
      intro f g hf hg
      have hEq : {t | T.Visible (f t) (g t)} =
          ⋂ s ∈ Icc (0 : ℝ) 1, (fun t ↦ (1 - s) • f t + s • g t) ⁻¹' T.region := by
        ext t
        simp only [Terrain.Visible, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
        rw [segment_eq_image]
        constructor
        · intro h s hs; exact h ⟨s, hs, rfl⟩
        · rintro h _ ⟨s, hs, rfl⟩; exact h s hs
      rw [hEq]
      refine isClosed_biInter fun s _ ↦ T.isCompact_region.isClosed.preimage ?_
      fun_prop
    have hEq : S = {t | T.Visible t.1 t.2.1} ∩ {t | T.Visible t.2.1 t.2.2} ∩
        {t | T.Visible t.2.2 t.1} := by
      ext ⟨a, b, c⟩
      simp [S, triangleInTerrain_iff_visible, and_assoc]
    rw [hEq]
    exact ((hvis_closed _ _ continuous_fst (continuous_fst.comp continuous_snd)).inter
      (hvis_closed _ _ (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd))).inter
      (hvis_closed _ _ (continuous_snd.comp continuous_snd) continuous_fst)
  have hS_comp : IsCompact S :=
    (T.isCompact_region.prod (T.isCompact_region.prod T.isCompact_region)).of_isClosed_subset
      hS_closed hS_sub
  have hcont :
      ContinuousOn (fun t : Point × Point × Point ↦ trianglePerimeter t.1 t.2.1 t.2.2) S := by
    unfold trianglePerimeter
    have h1 : Continuous fun t : Point × Point × Point ↦ dist t.1 t.2.1 :=
      continuous_dist.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun t : Point × Point × Point ↦ dist t.2.1 t.2.2 :=
      continuous_dist.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))
    have h3 : Continuous fun t : Point × Point × Point ↦ dist t.2.2 t.1 :=
      continuous_dist.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    exact ((h1.add h2).add h3).continuousOn
  obtain ⟨⟨a, b, c⟩, habc, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont
  refine ⟨a, b, c, habc, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨a, b, c, habc, rfl⟩
    refine ⟨3 * ((T.rightX - T.leftX) + T.maxHeight), ?_⟩
    rintro _ ⟨x, y, z, hxyz, rfl⟩
    have hmem := hS_sub (show (x, y, z) ∈ S from hxyz)
    unfold trianglePerimeter
    linarith [T.dist_le_width_add_height hmem.1 hmem.2.1,
      T.dist_le_width_add_height hmem.2.1 hmem.2.2,
      T.dist_le_width_add_height hmem.2.2 hmem.1]
  · refine csSup_le ⟨trianglePerimeter a b c, a, b, c, habc, rfl⟩ ?_
    rintro _ ⟨x, y, z, hxyz, rfl⟩
    exact @hmax (x, y, z) hxyz

/-- Any triangle in `T` has perimeter at most `maxTrianglePerimeter T`. -/
theorem trianglePerimeter_le_max {T : Terrain} {a b c : Point} (h : TriangleInTerrain T a b c) :
    trianglePerimeter a b c ≤ maxTrianglePerimeter T := by
  refine le_csSup ?_ ⟨a, b, c, h, rfl⟩
  refine ⟨3 * ((T.rightX - T.leftX) + T.maxHeight), ?_⟩
  rintro _ ⟨x, y, z, hxyz, rfl⟩
  rw [triangleInTerrain_iff_visible] at hxyz
  unfold trianglePerimeter
  linarith [T.dist_le_width_add_height (hxyz.1 (left_mem_segment ℝ x y))
      (hxyz.1 (right_mem_segment ℝ x y)),
    T.dist_le_width_add_height (hxyz.2.1 (left_mem_segment ℝ y z))
      (hxyz.2.1 (right_mem_segment ℝ y z)),
    T.dist_le_width_add_height (hxyz.2.2 (left_mem_segment ℝ z x))
      (hxyz.2.2 (right_mem_segment ℝ z x))]

/-- Any segment in `T` has length at most `terrainDiameter T`. -/
theorem dist_le_terrainDiameter {T : Terrain} {p q : Point} (h : T.Visible p q) :
    dist p q ≤ terrainDiameter T := by
  refine le_csSup ?_ ⟨p, q, h, rfl⟩
  refine ⟨(T.rightX - T.leftX) + T.maxHeight, ?_⟩
  rintro _ ⟨a, b, hab, rfl⟩
  exact T.dist_le_width_add_height (hab (left_mem_segment ℝ a b)) (hab (right_mem_segment ℝ a b))

/-- Width of `T` is at most `terrainDiameter T`. -/
theorem width_le_terrainDiameter (T : Terrain) : T.rightX - T.leftX ≤ terrainDiameter T := by
  have hbase : T.Visible T.leftBase T.rightBase := by
    rw [Terrain.Visible, ← T.base_eq_segment]
    exact T.base_subset_region
  have hdist : dist T.leftBase T.rightBase = T.rightX - T.leftX := by
    rw [Terrain.leftBase, Terrain.rightBase, dist_mkPt]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr T.leftX_lt_rightX)]
  exact hdist ▸ dist_le_terrainDiameter hbase

/-- Maximum height of `T` is at most `terrainDiameter T`. -/
theorem maxHeight_le_terrainDiameter (T : Terrain) : T.maxHeight ≤ terrainDiameter T := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty T.ys
  rw [Terrain.maxHeight, hi]
  let p := mkPt (T.xs i) 0
  let q := T.upperVertex i
  have hp : p ∈ T.region :=
    T.base_subset_region ⟨T.hxs.monotone (Fin.zero_le i), T.hxs.monotone (Fin.le_last i), rfl⟩
  have hq : q ∈ T.region := T.vertices_subset_region (T.upperVertex_mem_vertices i)
  have hvis : T.Visible p q := T.visible_of_same_x hp hq rfl
  have hdist : dist p q = T.ys i := by
    dsimp only [p, q, Terrain.upperVertex]
    rw [dist_mkPt]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      zero_sub, neg_sq]
    exact Real.sqrt_sq (T.hys_nonneg i)
  exact hdist ▸ dist_le_terrainDiameter hvis

/-- Twice the terrain diameter is at most `maxTrianglePerimeter T`. -/
theorem two_mul_terrainDiameter_le_maxTrianglePerimeter (T : Terrain) :
    2 * terrainDiameter T ≤ maxTrianglePerimeter T := by
  obtain ⟨p, q, hpq, hd⟩ := exists_isDiameterSegment T
  have htri : TriangleInTerrain T p q q := by
    rw [triangleInTerrain_iff_visible]
    exact ⟨hpq, T.visible_self (hpq (right_mem_segment ℝ p q)), hpq.symm⟩
  have hper : trianglePerimeter p q q = 2 * dist p q := by
    simp [trianglePerimeter, dist_comm q p]
    ring
  rw [← hd, ← hper]
  exact trianglePerimeter_le_max htri

end Papers.arxiv_2206_02396

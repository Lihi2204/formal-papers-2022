module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987v1, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for the Rectangle Delaunay Triangulation

This module defines the geometric primitives, general-position assumptions, the rectangle
Delaunay triangulation graph, shortest-path distances (via `SimpleGraph.vertexDist` from
`CslibFrontier`), geometric spanners and spanning ratios, clockwise boundary distance along
homothet rectangles, gentle/steep edges, and coordinate isometry invariances for
`arXiv:2211.11987v1` (Sections 2 and 3, `main.tex:101-140`).

## Main definitions

* `Point2D`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Homothet`: axis-aligned scaled translate `[xW, xW + width] × [yS, yS + L * width]` of the
  reference rectangle with vertical-to-horizontal ratio `L`.
* `Homothet.cwPos`, `Homothet.cwDist`: clockwise perimeter coordinate and clockwise Euclidean
  boundary distance `d_R(p, q)` along the sides of a homothet rectangle (`main.tex:139`).
* `InGeneralPosition`: no two points share an `x`- or `y`-coordinate, and no four points lie on
  the boundary of any homothet (`main.tex:104`).
* `rectDelaunayGraph`: the rectangle Delaunay triangulation as a `SimpleGraph P` (`main.tex:102`).
* `IsRectDelaunayTriangle`: empty-homothet triangle predicate (`main.tex:102`).
* `rectDelaunayDist`: shortest-path distance `d_t(u, v)` in `rectDelaunayGraph` using
  `SimpleGraph.vertexDist` (`main.tex:106`).
* `IsGeometricSpanner`, `spanningRatio`, `spanningRatioBound`, `aspectRatio` (`main.tex:85, 106,
  594`).
* `IsGentle`, `IsSteep`, `rectBetween`, `rectBetweenInterior`, `IsEmptyRectBetween`
  (`main.tex:124-130`).
-/

public section

namespace Papers.arxiv_2211_11987

/-! ### Plane Points, Coordinates, and Basic Metrics -/

/-- The Euclidean plane `ℝ²` equipped with its standard inner product and Euclidean distance. -/
public abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Point2D`. -/
@[expose] public noncomputable def mkPt (x y : ℝ) : Point2D :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

/-- Coordinate extensionality for `Point2D`. -/
theorem pt_ext {p q : Point2D} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Horizontal coordinate difference `d_x(u, v) = |x_u - x_v|` (`main.tex:106`). -/
@[expose] public def dx (u v : Point2D) : ℝ := |u 0 - v 0|

/-- Vertical coordinate difference `d_y(u, v) = |y_u - y_v|` (`main.tex:106`). -/
@[expose] public def dy (u v : Point2D) : ℝ := |u 1 - v 1|

/-- Two-dimensional determinant / cross product `u_0 v_1 - u_1 v_0`. -/
@[expose] public def cross2D (u v : Point2D) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Coordinate formula for `dx`. -/
theorem dx_eq_abs_sub (u v : Point2D) : dx u v = |u 0 - v 0| := rfl

/-- Coordinate formula for `dy`. -/
theorem dy_eq_abs_sub (u v : Point2D) : dy u v = |u 1 - v 1| := rfl

/-- Coordinate determinant formula for `cross2D`. -/
theorem cross2D_eq_det (u v : Point2D) : cross2D u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Nonnegativity of horizontal coordinate difference. -/
theorem dx_nonneg (u v : Point2D) : 0 ≤ dx u v := abs_nonneg _

/-- Nonnegativity of vertical coordinate difference. -/
theorem dy_nonneg (u v : Point2D) : 0 ≤ dy u v := abs_nonneg _

/-- Symmetry of horizontal coordinate difference. -/
theorem dx_comm (u v : Point2D) : dx u v = dx v u := abs_sub_comm _ _

/-- Symmetry of vertical coordinate difference. -/
theorem dy_comm (u v : Point2D) : dy u v = dy v u := abs_sub_comm _ _

@[simp] theorem dx_self (u : Point2D) : dx u u = 0 := by simp [dx]

@[simp] theorem dy_self (u : Point2D) : dy u u = 0 := by simp [dy]

/-- Squared Euclidean distance on `Point2D` in coordinates. -/
theorem dist_sq_eq (u v : Point2D) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Explicit square-root formula for Euclidean distance `d_2(u, v)` on `Point2D`. -/
theorem dist_eq_sqrt (u v : Point2D) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

/-- Euclidean distance is bounded by the `L¹` distance `d_x(u, v) + d_y(u, v)`. -/
theorem dist_le_dx_add_dy (u v : Point2D) : dist u v ≤ dx u v + dy u v := by
  rw [dist_eq_sqrt]
  have h1 : 0 ≤ dx u v := dx_nonneg u v
  have h2 : 0 ≤ dy u v := dy_nonneg u v
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  have hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = dx u v ^ 2 + dy u v ^ 2 := by
    simp [dx, dy, sq_abs]
  nlinarith

/-- Euclidean distance of a gentle edge is bounded by `√(1 + L²) * d_x(u, v)`. -/
theorem dist_le_sqrt_one_add_sq_mul_dx {L : ℝ} {u v : Point2D}
    (hg : dy u v ≤ L * dx u v) :
    dist u v ≤ Real.sqrt (1 + L ^ 2) * dx u v := by
  rw [dist_eq_sqrt]
  have hdx : 0 ≤ dx u v := dx_nonneg u v
  have hmul : 0 ≤ Real.sqrt (1 + L ^ 2) * dx u v := mul_nonneg (Real.sqrt_nonneg _) hdx
  refine Real.sqrt_le_iff.mpr ⟨hmul, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = dx u v ^ 2 + dy u v ^ 2 := by
    simp [dx, dy, sq_abs]
  have hdy : dy u v ^ 2 ≤ (L * dx u v) ^ 2 := by
    have := dy_nonneg u v
    nlinarith
  nlinarith

/-- Aspect ratio `A = max h v / min h v` of a rectangle with horizontal side `h` and vertical
side `v` (`main.tex:106`). -/
@[expose] public noncomputable def aspectRatio (h v : ℝ) : ℝ := max h v / min h v

/-- Formula for `aspectRatio` when `h ≤ v`. -/
theorem aspectRatio_of_le {h v : ℝ} (h_le : h ≤ v) : aspectRatio h v = v / h := by
  rw [aspectRatio, max_eq_right h_le, min_eq_left h_le]

/-- Formula for `aspectRatio` when `v ≤ h`. -/
theorem aspectRatio_of_ge {h v : ℝ} (h_ge : v ≤ h) : aspectRatio h v = h / v := by
  rw [aspectRatio, max_eq_left h_ge, min_eq_right h_ge]

/-- The aspect ratio of any rectangle with positive side lengths is at least `1`. -/
theorem one_le_aspectRatio {h v : ℝ} (hh : 0 < h) (hv : 0 < v) : 1 ≤ aspectRatio h v := by
  rw [aspectRatio, one_le_div (lt_min hh hv)]
  exact le_trans (min_le_left h v) (le_max_left h v)

/-- Tight spanning ratio upper bound `√2 · √(1 + A² + A · √(1 + A²))` (`main.tex:594`). -/
@[expose] public noncomputable def spanningRatioBound (A : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2))

/-- `spanningRatioBound A` is nonnegative for all `A`. -/
theorem spanningRatioBound_nonneg (A : ℝ) : 0 ≤ spanningRatioBound A := by
  unfold spanningRatioBound
  positivity

/-- Squared formula for `spanningRatioBound A` when `0 ≤ A`. -/
theorem spanningRatioBound_sq {A : ℝ} (hA : 0 ≤ A) :
    spanningRatioBound A ^ 2 = 2 * (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2)) := by
  rw [spanningRatioBound, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]

/-! ### Homothets (Scaled Translates of the Reference Rectangle) -/

/-- A positive-scale axis-aligned homothet `[xW, xW + width] × [yS, yS + L * width]` of the
reference rectangle with vertical-to-horizontal side ratio `L > 0` (`main.tex:102, 122`). -/
@[ext] public structure Homothet (L : ℝ) where
  /-- West (`x`-minimum) side coordinate. -/
  xW : ℝ
  /-- South (`y`-minimum) side coordinate. -/
  yS : ℝ
  /-- Horizontal side length (strictly positive). -/
  width : ℝ
  /-- Positivity of the horizontal side length. -/
  width_pos : 0 < width

namespace Homothet

variable {L : ℝ}

/-- East (`x`-maximum) side coordinate `xW + width`. -/
@[expose] public def xE (H : Homothet L) : ℝ := H.xW + H.width

/-- North (`y`-maximum) side coordinate `yS + L * width`. -/
@[expose] public def yN (H : Homothet L) : ℝ := H.yS + L * H.width

/-- Vertical side length `L * width`. -/
@[expose] public def height (H : Homothet L) : ℝ := L * H.width

/-- Perimeter `(2 + 2 * L) * width` of the homothet rectangle. -/
@[expose] public def perimeter (H : Homothet L) : ℝ := (2 + 2 * L) * H.width

/-- East coordinate formula `H.xE = H.xW + H.width`. -/
theorem xE_eq_add_width (H : Homothet L) : H.xE = H.xW + H.width := rfl

/-- North coordinate formula `H.yN = H.yS + L * H.width`. -/
theorem yN_eq_add_mul_width (H : Homothet L) : H.yN = H.yS + L * H.width := rfl

/-- Height formula `H.height = L * H.width`. -/
theorem height_eq_mul_width (H : Homothet L) : H.height = L * H.width := rfl

/-- Perimeter formula `H.perimeter = (2 + 2 * L) * H.width`. -/
theorem perimeter_eq_mul_width (H : Homothet L) : H.perimeter = (2 + 2 * L) * H.width := rfl

/-- The west coordinate is strictly smaller than the east coordinate. -/
theorem xW_lt_xE (H : Homothet L) : H.xW < H.xE := by
  simp [xE, H.width_pos]

/-- The south coordinate is strictly smaller than the north coordinate when `0 < L`. -/
theorem yS_lt_yN (H : Homothet L) (hL : 0 < L) : H.yS < H.yN := by
  simp only [yN, lt_add_iff_pos_right]
  exact mul_pos hL H.width_pos

/-- The closed rectangle `[xW, xE] × [yS, yN]`. -/
@[expose] public def closedSet (H : Homothet L) : Set Point2D :=
  { p | H.xW ≤ p 0 ∧ p 0 ≤ H.xE ∧ H.yS ≤ p 1 ∧ p 1 ≤ H.yN }

/-- The open interior `(xW, xE) × (yS, yN)`. -/
@[expose] public def interiorSet (H : Homothet L) : Set Point2D :=
  { p | H.xW < p 0 ∧ p 0 < H.xE ∧ H.yS < p 1 ∧ p 1 < H.yN }

/-- The boundary `closedSet \ interiorSet` of the homothet. -/
@[expose] public def boundarySet (H : Homothet L) : Set Point2D :=
  H.closedSet \ H.interiorSet

/-- West side `x = xW, y ∈ [yS, yN]`. -/
@[expose] public def sideW (H : Homothet L) : Set Point2D :=
  { p | p 0 = H.xW ∧ H.yS ≤ p 1 ∧ p 1 ≤ H.yN }

/-- East side `x = xE, y ∈ [yS, yN]`. -/
@[expose] public def sideE (H : Homothet L) : Set Point2D :=
  { p | p 0 = H.xE ∧ H.yS ≤ p 1 ∧ p 1 ≤ H.yN }

/-- South side `y = yS, x ∈ [xW, xE]`. -/
@[expose] public def sideS (H : Homothet L) : Set Point2D :=
  { p | H.xW ≤ p 0 ∧ p 0 ≤ H.xE ∧ p 1 = H.yS }

/-- North side `y = yN, x ∈ [xW, xE]`. -/
@[expose] public def sideN (H : Homothet L) : Set Point2D :=
  { p | H.xW ≤ p 0 ∧ p 0 ≤ H.xE ∧ p 1 = H.yN }

/-- Membership characterization for `Homothet.interiorSet`. -/
theorem mem_interiorSet_iff (H : Homothet L) (p : Point2D) :
    p ∈ H.interiorSet ↔ H.xW < p 0 ∧ p 0 < H.xE ∧ H.yS < p 1 ∧ p 1 < H.yN := by rfl

/-- Membership characterization for `Homothet.sideE`. -/
theorem mem_sideE_iff (H : Homothet L) (p : Point2D) :
    p ∈ H.sideE ↔ p 0 = H.xE ∧ H.yS ≤ p 1 ∧ p 1 ≤ H.yN := by rfl

/-- Membership characterization for `Homothet.sideS`. -/
theorem mem_sideS_iff (H : Homothet L) (p : Point2D) :
    p ∈ H.sideS ↔ H.xW ≤ p 0 ∧ p 0 ≤ H.xE ∧ p 1 = H.yS := by rfl

/-- Membership characterization for `Homothet.sideN`. -/
theorem mem_sideN_iff (H : Homothet L) (p : Point2D) :
    p ∈ H.sideN ↔ H.xW ≤ p 0 ∧ p 0 ≤ H.xE ∧ p 1 = H.yN := by rfl

/-- A homothet is empty of a finite point set `P` if no point of `P` lies in its open interior
(`main.tex:102`). -/
@[expose] public def IsEmpty (H : Homothet L) (P : Finset Point2D) : Prop :=
  ∀ p ∈ P, p ∉ H.interiorSet

/-- Characterization of `boundarySet` as the union of the four sides W, E, S, N. -/
theorem mem_boundarySet_iff (H : Homothet L) (hL : 0 < L) (p : Point2D) :
    p ∈ H.boundarySet ↔ p ∈ H.sideW ∨ p ∈ H.sideE ∨ p ∈ H.sideS ∨ p ∈ H.sideN := by
  have hxlt := H.xW_lt_xE
  have hylt := H.yS_lt_yN hL
  constructor
  · rintro ⟨⟨hx1, hx2, hy1, hy2⟩, hni⟩
    by_cases hw : p 0 = H.xW
    · exact Or.inl ⟨hw, hy1, hy2⟩
    by_cases he : p 0 = H.xE
    · exact Or.inr (Or.inl ⟨he, hy1, hy2⟩)
    by_cases hs : p 1 = H.yS
    · exact Or.inr (Or.inr (Or.inl ⟨hx1, hx2, hs⟩))
    by_cases hn : p 1 = H.yN
    · exact Or.inr (Or.inr (Or.inr ⟨hx1, hx2, hn⟩))
    exfalso
    exact hni ⟨lt_of_le_of_ne hx1 (Ne.symm hw), lt_of_le_of_ne hx2 he,
      lt_of_le_of_ne hy1 (Ne.symm hs), lt_of_le_of_ne hy2 hn⟩
  · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩ | ⟨hx1, hx2, hy⟩ | ⟨hx1, hx2, hy⟩)
    · exact ⟨⟨hx.ge, by linarith, hy1, hy2⟩, fun hi ↦ hi.1.ne' hx⟩
    · exact ⟨⟨by linarith, hx.le, hy1, hy2⟩, fun hi ↦ hi.2.1.ne hx⟩
    · exact ⟨⟨hx1, hx2, hy.ge, by linarith⟩, fun hi ↦ hi.2.2.1.ne' hy⟩
    · exact ⟨⟨hx1, hx2, by linarith, hy.le⟩, fun hi ↦ hi.2.2.2.ne hy⟩

/-- The topological interior of `H.closedSet` equals `H.interiorSet`. -/
theorem interior_closedSet_eq (H : Homothet L) :
    interior H.closedSet = H.interiorSet := by
  have hopen : IsOpen H.interiorSet := by
    have h0 : Continuous fun p : Point2D ↦ p 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun p : Point2D ↦ p 1 := PiLp.continuous_apply 2 _ 1
    have heq : H.interiorSet =
        (({ p : Point2D | H.xW < p 0 } ∩ { p : Point2D | p 0 < H.xE }) ∩
          ({ p : Point2D | H.yS < p 1 } ∩ { p : Point2D | p 1 < H.yN })) := by
      ext p; simp [interiorSet, and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))
  have hsub : H.interiorSet ⊆ H.closedSet := fun p ⟨hx1, hx2, hy1, hy2⟩ ↦
    ⟨hx1.le, hx2.le, hy1.le, hy2.le⟩
  refine Set.Subset.antisymm ?_ (interior_maximal hsub hopen)
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hmem : ∀ x y : ℝ, (x - p 0) ^ 2 + (y - p 1) ^ 2 < ε ^ 2 → mkPt x y ∈ H.closedSet := by
    intro x y hxy
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball]
    have hsq : dist (mkPt x y) p ^ 2 < ε ^ 2 := by
      rw [dist_sq_eq]; simpa using hxy
    nlinarith [dist_nonneg (x := mkPt x y) (y := p)]
  have hδ : 0 < ε / 2 := half_pos hε
  have hm1 := hmem (p 0 - ε / 2) (p 1) (by nlinarith)
  have hm2 := hmem (p 0 + ε / 2) (p 1) (by nlinarith)
  have hm3 := hmem (p 0) (p 1 - ε / 2) (by nlinarith)
  have hm4 := hmem (p 0) (p 1 + ε / 2) (by nlinarith)
  simp only [closedSet, Set.mem_ofPred_eq, mkPt_zero, mkPt_one] at hm1 hm2 hm3 hm4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `H.closedSet` is closed in `Point2D`. -/
theorem isClosed_closedSet (H : Homothet L) : IsClosed H.closedSet := by
  have h0 : Continuous fun p : Point2D ↦ p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : Point2D ↦ p 1 := PiLp.continuous_apply 2 _ 1
  have heq : H.closedSet =
      (({ p : Point2D | H.xW ≤ p 0 } ∩ { p : Point2D | p 0 ≤ H.xE }) ∩
        ({ p : Point2D | H.yS ≤ p 1 } ∩ { p : Point2D | p 1 ≤ H.yN })) := by
    ext p; simp [closedSet, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))

/-- The topological frontier of `H.closedSet` equals `H.boundarySet`. -/
theorem frontier_closedSet_eq (H : Homothet L) :
    frontier H.closedSet = H.boundarySet := by
  rw [frontier, H.isClosed_closedSet.closure_eq, H.interior_closedSet_eq, boundarySet]

/-- Clockwise perimeter coordinate along `∂H`, starting at the SW corner `(xW, yS)` and
traversing W → N → E → S (`[0, perimeter]`). -/
@[expose] public noncomputable def cwPos (H : Homothet L) (p : Point2D) : ℝ :=
  if p 0 = H.xW then p 1 - H.yS
  else if p 1 = H.yN then H.height + (p 0 - H.xW)
  else if p 0 = H.xE then H.height + H.width + (H.yN - p 1)
  else H.height + H.width + H.height + (H.xE - p 0)

/-- Clockwise Euclidean distance `d_R(p, q)` when moving clockwise from `p` to `q` along the
sides of `H` (`main.tex:139`). -/
@[expose] public noncomputable def cwDist (H : Homothet L) (p q : Point2D) : ℝ :=
  if H.cwPos p ≤ H.cwPos q then H.cwPos q - H.cwPos p
  else H.perimeter - (H.cwPos p - H.cwPos q)

/-- Exact `cwPos` formula on the West side. -/
theorem cwPos_of_sideW (H : Homothet L) {p : Point2D} (hp : p ∈ H.sideW) :
    H.cwPos p = p 1 - H.yS := by
  have hx : p 0 = H.xW := hp.1
  simp [cwPos, hx]

/-- Exact `cwPos` formula on the North side (agrees at corners). -/
theorem cwPos_of_sideN (H : Homothet L) {p : Point2D} (hp : p ∈ H.sideN) :
    H.cwPos p = H.height + (p 0 - H.xW) := by
  unfold cwPos
  by_cases hw : p 0 = H.xW
  · simp [hw, hp.2.2, height, yN]
  · simp [hw, hp.2.2]

/-- Exact `cwPos` formula on the East side (agrees at corners). -/
theorem cwPos_of_sideE (H : Homothet L) {p : Point2D} (hp : p ∈ H.sideE) :
    H.cwPos p = H.height + H.width + (H.yN - p 1) := by
  have hxlt := H.xW_lt_xE
  unfold cwPos
  split_ifs with hw hn he
  · linarith [hp.1]
  · rw [hp.1, hn]; simp [xE]
  · rfl
  · exact absurd hp.1 he

/-- Exact `cwPos` formula on the South side (agrees at SE corner; for SW corner, `cwPos = 0`). -/
theorem cwPos_of_sideS (H : Homothet L) (hL : 0 < L) {p : Point2D} (hp : p ∈ H.sideS)
    (hneW : p 0 ≠ H.xW) :
    H.cwPos p = H.height + H.width + H.height + (H.xE - p 0) := by
  have hylt := H.yS_lt_yN hL
  unfold cwPos
  split_ifs with hw hn he
  · exact absurd hw hneW
  · linarith [hp.2.2]
  · rw [he, hp.2.2]; simp [height, yN]
  · rfl

/-- `cwPos` lies in `[0, H.perimeter]` for every boundary point `p`. -/
theorem cwPos_mem_Icc (H : Homothet L) (hL : 0 < L) {p : Point2D} (hp : p ∈ H.boundarySet) :
    0 ≤ H.cwPos p ∧ H.cwPos p ≤ H.perimeter := by
  have hw := H.width_pos
  have hh : 0 < L * H.width := mul_pos hL hw
  rcases (H.mem_boundarySet_iff hL p).mp hp with hW | hE | hS | hN
  · rw [H.cwPos_of_sideW hW]
    rcases hW with ⟨_, hy1, hy2⟩
    simp only [perimeter, yN] at *
    constructor <;> linarith
  · rw [H.cwPos_of_sideE hE]
    rcases hE with ⟨_, hy1, hy2⟩
    simp only [perimeter, height, yN] at *
    constructor <;> linarith
  · by_cases hxw : p 0 = H.xW
    · have hW : p ∈ H.sideW := ⟨hxw, hS.2.2.ge, by linarith [H.yS_lt_yN hL, hS.2.2]⟩
      rw [H.cwPos_of_sideW hW]
      simp only [perimeter, hS.2.2, sub_self]
      constructor <;> linarith
    · rw [H.cwPos_of_sideS hL hS hxw]
      rcases hS with ⟨hx1, hx2, _⟩
      simp only [perimeter, height, xE] at *
      constructor <;> linarith
  · rw [H.cwPos_of_sideN hN]
    rcases hN with ⟨hx1, hx2, _⟩
    simp only [perimeter, height, xE] at *
    constructor <;> linarith

/-- `cwDist` is nonnegative for boundary points. -/
theorem cwDist_nonneg (H : Homothet L) (hL : 0 < L) {p q : Point2D}
    (hp : p ∈ H.boundarySet) (hq : q ∈ H.boundarySet) : 0 ≤ H.cwDist p q := by
  have ⟨hp0, hp1⟩ := H.cwPos_mem_Icc hL hp
  have ⟨hq0, hq1⟩ := H.cwPos_mem_Icc hL hq
  unfold cwDist
  split_ifs with hle <;> linarith

/-- Additivity of `cwDist` when `p, r, q` appear in clockwise order with
`cwPos p ≤ cwPos r ≤ cwPos q`. -/
theorem cwDist_add_of_cwPos_le (H : Homothet L) {p r q : Point2D}
    (h1 : H.cwPos p ≤ H.cwPos r) (h2 : H.cwPos r ≤ H.cwPos q) :
    H.cwDist p r + H.cwDist r q = H.cwDist p q := by
  have h12 : H.cwPos p ≤ H.cwPos q := h1.trans h2
  simp only [cwDist, h1, h2, h12, ↓reduceIte]
  ring

/-- Additivity of `cwDist` when `p, r, q` wrap around the SW corner
(`cwPos q < cwPos p ≤ cwPos r`). -/
theorem cwDist_add_of_wrap_right (H : Homothet L) {p r q : Point2D}
    (h1 : H.cwPos p ≤ H.cwPos r) (h2 : H.cwPos q < H.cwPos p) :
    H.cwDist p r + H.cwDist r q = H.cwDist p q := by
  have h3 : ¬ H.cwPos r ≤ H.cwPos q := by linarith
  have h4 : ¬ H.cwPos p ≤ H.cwPos q := by linarith
  simp only [cwDist, h1, h3, h4, ↓reduceIte]
  ring

/-- Additivity of `cwDist` when `p, r, q` wrap around (`cwPos r ≤ cwPos q < cwPos p`). -/
theorem cwDist_add_of_wrap_left (H : Homothet L) {p r q : Point2D}
    (h1 : H.cwPos r ≤ H.cwPos q) (h2 : H.cwPos q < H.cwPos p) :
    H.cwDist p r + H.cwDist r q = H.cwDist p q := by
  have h3 : ¬ H.cwPos p ≤ H.cwPos r := by linarith
  have h4 : ¬ H.cwPos p ≤ H.cwPos q := by linarith
  simp only [cwDist, h1, h3, h4, ↓reduceIte]
  ring

/-- The sum of the three clockwise arcs around `∂H` for `cwPos a ≤ cwPos b ≤ cwPos c` equals
the perimeter (when `cwPos a < cwPos c`). -/
theorem cwDist_three_sum_eq_perimeter (H : Homothet L) {a b c : Point2D}
    (h1 : H.cwPos a ≤ H.cwPos b) (h2 : H.cwPos b ≤ H.cwPos c) (h3 : H.cwPos a < H.cwPos c) :
    H.cwDist a b + H.cwDist b c + H.cwDist c a = H.perimeter := by
  have h4 : ¬ H.cwPos c ≤ H.cwPos a := not_le.mpr h3
  simp only [cwDist, h1, h2, h4, ↓reduceIte]
  ring

/-- Auxiliary `L¹`-Lipschitz bound along the clockwise perimeter parameterization:
`|x_p - x_q| + |y_p - y_q| ≤ cwPos q - cwPos p` when `cwPos p ≤ cwPos q`. -/
private theorem dx_add_dy_le_cwPos_sub (H : Homothet L) (hL : 0 < L) {p q : Point2D}
    (hp : p ∈ H.boundarySet) (hq : q ∈ H.boundarySet) (hle : H.cwPos p ≤ H.cwPos q) :
    dx p q + dy p q ≤ H.cwPos q - H.cwPos p := by
  have hw := H.width_pos
  have hh : 0 < L * H.width := mul_pos hL hw
  have hside : ∀ r ∈ H.boundarySet,
      (r ∈ H.sideW ∧ H.cwPos r = r 1 - H.yS) ∨
      (r ∈ H.sideN ∧ H.cwPos r = H.height + (r 0 - H.xW)) ∨
      (r ∈ H.sideE ∧ H.cwPos r = H.height + H.width + (H.yN - r 1)) ∨
      (r ∈ H.sideS ∧ H.cwPos r = H.height + H.width + H.height + (H.xE - r 0)) := by
    intro r hr
    rcases (H.mem_boundarySet_iff hL r).mp hr with hW | hE | hS | hN
    · exact Or.inl ⟨hW, H.cwPos_of_sideW hW⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hE, H.cwPos_of_sideE hE⟩))
    · by_cases hxw : r 0 = H.xW
      · have hW : r ∈ H.sideW := ⟨hxw, hS.2.2.ge, by linarith [H.yS_lt_yN hL, hS.2.2]⟩
        exact Or.inl ⟨hW, H.cwPos_of_sideW hW⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hS, H.cwPos_of_sideS hL hS hxw⟩))
    · exact Or.inr (Or.inl ⟨hN, H.cwPos_of_sideN hN⟩)
  unfold dx dy
  rcases hside p hp with ⟨hpW, hcp⟩ | ⟨hpN, hcp⟩ | ⟨hpE, hcp⟩ | ⟨hpS, hcp⟩ <;>
    rcases hside q hq with ⟨hqW, hcq⟩ | ⟨hqN, hcq⟩ | ⟨hqE, hcq⟩ | ⟨hqS, hcq⟩ <;>
    rw [hcp, hcq] at hle ⊢ <;>
    simp only [sideW, sideN, sideE, sideS, Set.mem_ofPred_eq, height, xE, yN] at * <;>
    rcases le_total (p 0) (q 0) with hx | hx <;>
    rcases le_total (p 1) (q 1) with hy | hy <;>
    simp only [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonpos (sub_nonpos.mpr hy)] <;>
    linarith

/-- Any clockwise arc along `∂H` has length at least the `L¹` distance `dx p q + dy p q`. -/
theorem dx_add_dy_le_cwDist (H : Homothet L) (hL : 0 < L) {p q : Point2D}
    (hp : p ∈ H.boundarySet) (hq : q ∈ H.boundarySet) :
    dx p q + dy p q ≤ H.cwDist p q := by
  unfold cwDist
  split_ifs with hle
  · exact H.dx_add_dy_le_cwPos_sub hL hp hq hle
  · push Not at hle
    let sw : Point2D := mkPt H.xW H.yS
    have hswW : sw ∈ H.sideW := ⟨rfl, le_rfl, (H.yS_lt_yN hL).le⟩
    have hswB : sw ∈ H.boundarySet := (H.mem_boundarySet_iff hL sw).mpr (Or.inl hswW)
    have hcw_sw : H.cwPos sw = 0 := by simp [H.cwPos_of_sideW hswW, sw]
    have htri_x : dx p q ≤ dx p sw + dx sw q := by
      simpa [dx, Real.dist_eq] using dist_triangle (p 0) (sw 0) (q 0)
    have htri_y : dy p q ≤ dy p sw + dy sw q := by
      simpa [dy, Real.dist_eq] using dist_triangle (p 1) (sw 1) (q 1)
    have h2 : dx sw q + dy sw q ≤ H.cwPos q := by
      have := H.dx_add_dy_le_cwPos_sub hL hswB hq (by rw [hcw_sw]; exact (H.cwPos_mem_Icc hL hq).1)
      linarith
    have h1 : dx p sw + dy p sw ≤ H.perimeter - H.cwPos p := by
      have hw := H.width_pos
      have hh : 0 < L * H.width := mul_pos hL hw
      rcases (H.mem_boundarySet_iff hL p).mp hp with hW | hE | hS | hN
      · have hcp := H.cwPos_of_sideW hW
        rcases hW with ⟨hx, hy1, hy2⟩
        simp only [dx, dy, sw, mkPt_zero, mkPt_one, hx, sub_self, abs_zero, zero_add,
          abs_of_nonneg (sub_nonneg.mpr hy1), hcp, perimeter, yN] at *
        linarith
      · have hcp := H.cwPos_of_sideE hE
        rcases hE with ⟨hx, hy1, hy2⟩
        have habx : |H.xE - H.xW| = H.width := by
          rw [abs_of_nonneg (sub_nonneg.mpr H.xW_lt_xE.le)]; simp [xE]
        simp only [dx, dy, sw, mkPt_zero, mkPt_one, hx, habx,
          abs_of_nonneg (sub_nonneg.mpr hy1), hcp, perimeter, height, yN] at *
        linarith
      · by_cases hxw : p 0 = H.xW
        · have hW : p ∈ H.sideW := ⟨hxw, hS.2.2.ge, by linarith [H.yS_lt_yN hL, hS.2.2]⟩
          have hcp := H.cwPos_of_sideW hW
          simp only [dx, dy, sw, mkPt_zero, mkPt_one, hxw, hS.2.2, sub_self, abs_zero, add_zero,
            hcp, perimeter] at *
          linarith
        · have hcp := H.cwPos_of_sideS hL hS hxw
          rcases hS with ⟨hx1, hx2, hy⟩
          simp only [dx, dy, sw, mkPt_zero, mkPt_one, hy, sub_self, abs_zero, add_zero,
            abs_of_nonneg (sub_nonneg.mpr hx1), hcp, perimeter, height, xE] at *
          linarith
      · have hcp := H.cwPos_of_sideN hN
        rcases hN with ⟨hx1, hx2, hy⟩
        have haby : |H.yN - H.yS| = L * H.width := by
          rw [abs_of_nonneg (sub_nonneg.mpr (H.yS_lt_yN hL).le)]; simp [yN]
        simp only [dx, dy, sw, mkPt_zero, mkPt_one, hy, haby,
          abs_of_nonneg (sub_nonneg.mpr hx1), hcp, perimeter, height, xE] at *
        linarith
    linarith

/-- Euclidean distance `d_2(p, q)` is bounded by the clockwise boundary distance `d_R(p, q)`. -/
theorem dist_le_cwDist (H : Homothet L) (hL : 0 < L) {p q : Point2D}
    (hp : p ∈ H.boundarySet) (hq : q ∈ H.boundarySet) :
    dist p q ≤ H.cwDist p q :=
  (dist_le_dx_add_dy p q).trans (H.dx_add_dy_le_cwDist hL hp hq)

/-- Exact clockwise boundary distance when `h` is on N and `l` is on S (with `l 0 ≠ xW`). -/
theorem cwDist_sideN_sideS (H : Homothet L) (hL : 0 < L) {h l : Point2D}
    (hh : h ∈ H.sideN) (hl : l ∈ H.sideS) (hlW : l 0 ≠ H.xW) :
    H.cwDist h l = (H.xE - h 0) + H.height + (H.xE - l 0) := by
  have h1 := H.cwPos_of_sideN hh
  have h2 := H.cwPos_of_sideS hL hl hlW
  have hle : H.cwPos h ≤ H.cwPos l := by
    rw [h1, h2]
    rcases hh with ⟨_, hh2, _⟩
    rcases hl with ⟨_, hl2, _⟩
    simp only [xE, height] at *
    linarith [H.width_pos, mul_pos hL H.width_pos]
  have hcw : H.cwDist h l = H.cwPos l - H.cwPos h := by simp [cwDist, hle]
  rw [hcw, h1, h2]
  simp only [xE, height]
  ring

/-- Exact clockwise boundary distance when `h` is on E and `l` is on S (with `l 0 ≠ xW`). -/
theorem cwDist_sideE_sideS (H : Homothet L) (hL : 0 < L) {h l : Point2D}
    (hh : h ∈ H.sideE) (hl : l ∈ H.sideS) (hlW : l 0 ≠ H.xW) :
    H.cwDist h l = (h 1 - H.yS) + (H.xE - l 0) := by
  have h1 := H.cwPos_of_sideE hh
  have h2 := H.cwPos_of_sideS hL hl hlW
  have hle : H.cwPos h ≤ H.cwPos l := by
    rw [h1, h2]
    rcases hh with ⟨_, hh1, _⟩
    rcases hl with ⟨_, hl2, _⟩
    simp only [xE, yN, height] at *
    linarith
  have hcw : H.cwDist h l = H.cwPos l - H.cwPos h := by simp [cwDist, hle]
  rw [hcw, h1, h2]
  simp only [xE, yN, height]
  ring

/-- Exact clockwise boundary distance when `h` is on N and `l` is on E. -/
theorem cwDist_sideN_sideE (H : Homothet L) {h l : Point2D}
    (hh : h ∈ H.sideN) (hl : l ∈ H.sideE) :
    H.cwDist h l = (H.xE - h 0) + (H.yN - l 1) := by
  have h1 := H.cwPos_of_sideN hh
  have h2 := H.cwPos_of_sideE hl
  have hle : H.cwPos h ≤ H.cwPos l := by
    rw [h1, h2]
    rcases hh with ⟨_, hh2, _⟩
    rcases hl with ⟨_, _, hl2⟩
    simp only [xE, yN] at *
    linarith
  have hcw : H.cwDist h l = H.cwPos l - H.cwPos h := by simp [cwDist, hle]
  rw [hcw, h1, h2]
  simp only [xE, yN]
  ring

/-- Exact clockwise boundary distance when `h` is on N and `l` is on W (with `l 1 < yN`). -/
theorem cwDist_sideN_sideW (H : Homothet L) {h l : Point2D}
    (hh : h ∈ H.sideN) (hl : l ∈ H.sideW) (h_lt : l 1 < H.yN) :
    H.cwDist h l = (H.xE - h 0) + H.height + H.width + (l 1 - H.yS) := by
  have h1 := H.cwPos_of_sideN hh
  have h2 := H.cwPos_of_sideW hl
  have hgt : ¬ H.cwPos h ≤ H.cwPos l := by
    rw [h1, h2]
    rcases hh with ⟨hh1, _, _⟩
    simp only [height, yN] at *
    linarith
  have hcw : H.cwDist h l = H.perimeter - (H.cwPos h - H.cwPos l) := by simp [cwDist, hgt]
  rw [hcw, h1, h2]
  simp only [perimeter, xE, height]
  ring

/-- Exact clockwise boundary distance when `h` is on W and `l` is on S (with `l 0 ≠ xW`). -/
theorem cwDist_sideW_sideS (H : Homothet L) (hL : 0 < L) {h l : Point2D}
    (hh : h ∈ H.sideW) (hl : l ∈ H.sideS) (hlW : l 0 ≠ H.xW) :
    H.cwDist h l = (H.yN - h 1) + H.width + H.height + (H.xE - l 0) := by
  have h1 := H.cwPos_of_sideW hh
  have h2 := H.cwPos_of_sideS hL hl hlW
  have hle : H.cwPos h ≤ H.cwPos l := by
    rw [h1, h2]
    rcases hh with ⟨_, _, hh2⟩
    rcases hl with ⟨_, hl2, _⟩
    simp only [height, yN, xE] at *
    linarith [H.width_pos, mul_pos hL H.width_pos]
  have hcw : H.cwDist h l = H.cwPos l - H.cwPos h := by simp [cwDist, hle]
  rw [hcw, h1, h2]
  simp only [xE, yN, height]
  ring

end Homothet

/-! ### General Position, Rectangle Delaunay Triangulation, and Spanning Ratio -/

/-- General position assumption for a finite planar point set `P` with respect to axis-aligned
rectangles of vertical-to-horizontal ratio `L` (`main.tex:104`): no two distinct points share
an `x`- or `y`-coordinate, and no four distinct points lie on the boundary of any homothet. -/
public structure InGeneralPosition (L : ℝ) (P : Finset Point2D) : Prop where
  /-- No two distinct vertices lie on a vertical line. -/
  distinct_x : ∀ ⦃p q : Point2D⦄, p ∈ P → q ∈ P → p ≠ q → p 0 ≠ q 0
  /-- No two distinct vertices lie on a horizontal line. -/
  distinct_y : ∀ ⦃p q : Point2D⦄, p ∈ P → q ∈ P → p ≠ q → p 1 ≠ q 1
  /-- No four distinct vertices lie on the boundary of any homothet. -/
  no_four_on_boundary : ∀ H : Homothet L,
    ∀ ⦃a b c d : Point2D⦄, a ∈ P → b ∈ P → c ∈ P → d ∈ P →
      a ∈ H.boundarySet → b ∈ H.boundarySet → c ∈ H.boundarySet → d ∈ H.boundarySet →
      a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

/-- The rectangle Delaunay triangulation graph on vertex set `P` (`main.tex:102`): two distinct
vertices `u, v ∈ P` are adjacent iff there exists a homothet with `u, v` on its boundary and no
vertex of `P` in its interior. -/
public def rectDelaunayGraph (L : ℝ) (P : Finset Point2D) : SimpleGraph P where
  Adj u v := u ≠ v ∧ ∃ H : Homothet L, H.IsEmpty P ∧ u.1 ∈ H.boundarySet ∧ v.1 ∈ H.boundarySet
  symm := ⟨fun _ _ ⟨hne, H, hempty, hu, hv⟩ ↦ ⟨hne.symm, H, hempty, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `rectDelaunayGraph`. -/
theorem rectDelaunayGraph_adj {L : ℝ} {P : Finset Point2D} {u v : P} :
    (rectDelaunayGraph L P).Adj u v ↔
      u ≠ v ∧ ∃ H : Homothet L, H.IsEmpty P ∧ u.1 ∈ H.boundarySet ∧ v.1 ∈ H.boundarySet :=
  Iff.rfl

/-- Three vertices form a triangle in the rectangle Delaunay triangulation iff there exists an
empty homothet with all three on its boundary (`main.tex:102`). -/
@[expose] public def IsRectDelaunayTriangle (L : ℝ) (P : Finset Point2D) (u v w : P) : Prop :=
  u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
    ∃ H : Homothet L, H.IsEmpty P ∧
      u.1 ∈ H.boundarySet ∧ v.1 ∈ H.boundarySet ∧ w.1 ∈ H.boundarySet

/-- Every pair of distinct vertices of a rectangle Delaunay triangle forms an edge in
`rectDelaunayGraph`. -/
theorem IsRectDelaunayTriangle.adj_uv {L : ℝ} {P : Finset Point2D} {u v w : P}
    (h : IsRectDelaunayTriangle L P u v w) : (rectDelaunayGraph L P).Adj u v :=
  let ⟨huv, _, _, H, he, hu, hv, _⟩ := h
  ⟨huv, H, he, hu, hv⟩

/-- Symmetric Euclidean edge weight on `Sym2 P` for `SimpleGraph.vertexDist`. -/
@[expose] public noncomputable def euclidEdgeWeight (P : Finset Point2D) : Sym2 P → ℝ :=
  Sym2.lift ⟨fun u v ↦ dist u.1 v.1, fun u v ↦ dist_comm u.1 v.1⟩

@[simp] theorem euclidEdgeWeight_mk {P : Finset Point2D} (u v : P) :
    euclidEdgeWeight P s(u, v) = dist u.1 v.1 := rfl

/-- Euclidean edge weights are everywhere nonnegative. -/
theorem euclidEdgeWeight_nonneg {P : Finset Point2D} {G : SimpleGraph P}
    ⦃a b : P⦄ (_ : G.Adj a b) : 0 ≤ euclidEdgeWeight P s(a, b) := by
  simp only [euclidEdgeWeight_mk]
  exact dist_nonneg

/-- Shortest-path distance `d_t(u, v)` in the rectangle Delaunay triangulation (`main.tex:106`),
defined via upstream `SimpleGraph.vertexDist` from `CslibFrontier`. -/
@[expose] public noncomputable def rectDelaunayDist (L : ℝ) (P : Finset Point2D) (u v : P) : ℝ :=
  SimpleGraph.vertexDist (rectDelaunayGraph L P) (euclidEdgeWeight P) u v

/-- Shortest-path distance `d_t(u, v)` is nonnegative. -/
theorem rectDelaunayDist_nonneg (L : ℝ) (P : Finset Point2D) (u v : P) :
    0 ≤ rectDelaunayDist L P u v :=
  SimpleGraph.vertexDist_nonneg euclidEdgeWeight_nonneg u v

@[simp] theorem rectDelaunayDist_self (L : ℝ) (P : Finset Point2D) (u : P) :
    rectDelaunayDist L P u u = 0 :=
  SimpleGraph.vertexDist_self euclidEdgeWeight_nonneg u

/-- Shortest-path distance `d_t(u, v)` is symmetric. -/
theorem rectDelaunayDist_comm (L : ℝ) (P : Finset Point2D) (u v : P) :
    rectDelaunayDist L P u v = rectDelaunayDist L P v u :=
  SimpleGraph.vertexDist_comm u v

/-- Triangle inequality for `rectDelaunayDist` along reachable pairs. -/
theorem rectDelaunayDist_triangle {L : ℝ} {P : Finset Point2D} {u v w : P}
    (h1 : (rectDelaunayGraph L P).Reachable u v)
    (h2 : (rectDelaunayGraph L P).Reachable v w) :
    rectDelaunayDist L P u w ≤ rectDelaunayDist L P u v + rectDelaunayDist L P v w :=
  SimpleGraph.vertexDist_triangle euclidEdgeWeight_nonneg h1 h2

/-- Direct-edge upper bound `d_t(u, v) ≤ d_2(u, v)` for adjacent vertices. -/
theorem rectDelaunayDist_le_dist_of_adj {L : ℝ} {P : Finset Point2D} {u v : P}
    (h : (rectDelaunayGraph L P).Adj u v) :
    rectDelaunayDist L P u v ≤ dist u.1 v.1 :=
  SimpleGraph.vertexDist_adj_le euclidEdgeWeight_nonneg h

/-- A subgraph `G` of the complete geometric graph on `P` is a geometric `t`-spanner if every
pair `u, v ∈ P` is reachable in `G` with shortest-path distance at most `t * dist u v`
(`main.tex:85`). -/
@[expose] public def IsGeometricSpanner (P : Finset Point2D) (G : SimpleGraph P) (t : ℝ) : Prop :=
  ∀ u v : P, G.Reachable u v ∧
    SimpleGraph.vertexDist G (euclidEdgeWeight P) u v ≤ t * dist u.1 v.1

/-- The spanning ratio (stretch factor) of a geometric graph `G` on `P`: the infimum of all
nonnegative `t` for which `G` is a geometric `t`-spanner (`main.tex:85`). -/
@[expose] public noncomputable def spanningRatio (P : Finset Point2D) (G : SimpleGraph P) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ IsGeometricSpanner P G t }

/-- If `G` is a geometric `t`-spanner for `0 ≤ t`, then its spanning ratio is at most `t`. -/
theorem spanningRatio_le_of_isGeometricSpanner {P : Finset Point2D} {G : SimpleGraph P} {t : ℝ}
    (ht : 0 ≤ t) (hsp : IsGeometricSpanner P G t) :
    spanningRatio P G ≤ t :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨ht, hsp⟩

/-! ### Gentle/Steep Edges and Axis-Aligned Bounding Rectangle `R(u, v)` -/

/-- Definition (`main.tex:124-126`): an edge `(p, q)` is gentle if its slope lies in `[-L, L]`,
formulated totalization-safely as `d_y(p, q) ≤ L * d_x(p, q)`. -/
@[expose] public def IsGentle (L : ℝ) (p q : Point2D) : Prop :=
  dy p q ≤ L * dx p q

/-- Definition (`main.tex:124-126`): an edge `(p, q)` is steep if it is not gentle. -/
@[expose] public def IsSteep (L : ℝ) (p q : Point2D) : Prop :=
  ¬ IsGentle L p q

/-- Characterization of gentle edges as `d_y(p, q) ≤ L * d_x(p, q)`. -/
theorem isGentle_iff (L : ℝ) (p q : Point2D) : IsGentle L p q ↔ dy p q ≤ L * dx p q := Iff.rfl

/-- Characterization of steep edges as `L * d_x(p, q) < d_y(p, q)`. -/
theorem isSteep_iff (L : ℝ) (p q : Point2D) : IsSteep L p q ↔ L * dx p q < dy p q :=
  not_le

/-- Gentleness is symmetric in its endpoints. -/
theorem isGentle_comm (L : ℝ) (p q : Point2D) : IsGentle L p q ↔ IsGentle L q p := by
  simp only [IsGentle, dx_comm, dy_comm]

/-- The closed axis-aligned rectangle `R(u, v)` with `u` and `v` in opposite corners
(`main.tex:130`). -/
@[expose] public def rectBetween (u v : Point2D) : Set Point2D :=
  { p | min (u 0) (v 0) ≤ p 0 ∧ p 0 ≤ max (u 0) (v 0) ∧
        min (u 1) (v 1) ≤ p 1 ∧ p 1 ≤ max (u 1) (v 1) }

/-- The open interior of `R(u, v)`. -/
@[expose] public def rectBetweenInterior (u v : Point2D) : Set Point2D :=
  { p | min (u 0) (v 0) < p 0 ∧ p 0 < max (u 0) (v 0) ∧
        min (u 1) (v 1) < p 1 ∧ p 1 < max (u 1) (v 1) }

/-- Membership characterization for `rectBetweenInterior`. -/
theorem mem_rectBetweenInterior_iff (u v p : Point2D) :
    p ∈ rectBetweenInterior u v ↔
      min (u 0) (v 0) < p 0 ∧ p 0 < max (u 0) (v 0) ∧
        min (u 1) (v 1) < p 1 ∧ p 1 < max (u 1) (v 1) := Iff.rfl

/-- `R(u, v)` contains no vertex of `P` in its interior (`main.tex:146, 240`). -/
@[expose] public def IsEmptyRectBetween (P : Finset Point2D) (u v : Point2D) : Prop :=
  ∀ p ∈ P, p ∉ rectBetweenInterior u v

/-- Under general position, a point of `P \ {u, v}` lies in `rectBetween u v` iff it lies in
`rectBetweenInterior u v`. -/
theorem mem_rectBetween_iff_mem_interior {L : ℝ} {P : Finset Point2D}
    (hgp : InGeneralPosition L P) {u v p : Point2D} (hu : u ∈ P) (hv : v ∈ P) (hp : p ∈ P)
    (hpu : p ≠ u) (hpv : p ≠ v) :
    p ∈ rectBetween u v ↔ p ∈ rectBetweenInterior u v := by
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hpxu := hgp.distinct_x hp hu hpu
    have hpxv := hgp.distinct_x hp hv hpv
    have hpyu := hgp.distinct_y hp hu hpu
    have hpyv := hgp.distinct_y hp hv hpv
    refine ⟨lt_of_le_of_ne hx1 ?_, lt_of_le_of_ne hx2 ?_,
            lt_of_le_of_ne hy1 ?_, lt_of_le_of_ne hy2 ?_⟩
    · intro heq
      rcases min_choice (u 0) (v 0) with hm | hm
      · exact hpxu (by linarith)
      · exact hpxv (by linarith)
    · intro heq
      rcases max_choice (u 0) (v 0) with hm | hm
      · exact hpxu (by linarith)
      · exact hpxv (by linarith)
    · intro heq
      rcases min_choice (u 1) (v 1) with hm | hm
      · exact hpyu (by linarith)
      · exact hpyv (by linarith)
    · intro heq
      rcases max_choice (u 1) (v 1) with hm | hm
      · exact hpyu (by linarith)
      · exact hpyv (by linarith)
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨hx1.le, hx2.le, hy1.le, hy2.le⟩

/-! ### Coordinate Isometries and Graph-Distance Invariance -/

private theorem walkLength_copy {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {a b a' b' : V} (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    SimpleGraph.walkLength w (p.copy ha hb) = SimpleGraph.walkLength w p := by
  subst ha; subst hb; rfl

/-- Graph-isomorphism invariance of `SimpleGraph.vertexDist` on finite graphs. -/
theorem vertexDist_map_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {wG : Sym2 V → ℝ} {wH : Sym2 W → ℝ}
    (hwG : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ wG s(a, b))
    (hwH : ∀ ⦃a b : W⦄, H.Adj a b → 0 ≤ wH s(a, b))
    (e : G ≃g H) (he : ∀ a b : V, wH s(e a, e b) = wG s(a, b))
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist H wH (e u) (e v) = SimpleGraph.vertexDist G wG u v := by
  have hlen : ∀ {a b : V} (p : G.Walk a b),
      SimpleGraph.walkLength wH (p.map e.toHom) = SimpleGraph.walkLength wG p := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y _ hadj q ih =>
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons, ih]
      exact congrArg (· + SimpleGraph.walkLength wG q) (he x y)
  have hlen_symm : ∀ {a b : W} (p : H.Walk a b),
      SimpleGraph.walkLength wG (p.map e.symm.toHom) = SimpleGraph.walkLength wH p := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y _ hadj q ih =>
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons, ih]
      have h1 := he (e.symm x) (e.symm y)
      simp only [RelIso.apply_symm_apply] at h1
      exact congrArg (· + SimpleGraph.walkLength wH q) h1.symm
  have hrH : H.Reachable (e u) (e v) := let ⟨p⟩ := hr; ⟨p.map e.toHom⟩
  apply le_antisymm
  · obtain ⟨p, _, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwG hr
    calc SimpleGraph.vertexDist H wH (e u) (e v)
        ≤ SimpleGraph.walkLength wH (p.map e.toHom) := SimpleGraph.vertexDist_le hwH _
      _ = SimpleGraph.walkLength wG p := hlen p
      _ = SimpleGraph.vertexDist G wG u v := hp
  · obtain ⟨q, _, hq⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwH hrH
    let hq' : G.Walk u v :=
      (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    calc SimpleGraph.vertexDist G wG u v
        ≤ SimpleGraph.walkLength wG hq' := SimpleGraph.vertexDist_le hwG hq'
      _ = SimpleGraph.walkLength wG (q.map e.symm.toHom) := walkLength_copy _ _ _ _
      _ = SimpleGraph.walkLength wH q := hlen_symm q
      _ = SimpleGraph.vertexDist H wH (e u) (e v) := hq

/-- A planar bijection preserving distances and mapping `L₁`-homothets bijectively to
`L₂`-homothets induces a graph isomorphism between rectangle Delaunay triangulations. -/
public structure RectTransform (L₁ L₂ : ℝ) where
  /-- Point bijection on `Point2D`. -/
  toEquiv : Point2D ≃ Point2D
  /-- Homothet bijection mapping `L₁`-homothets to `L₂`-homothets. -/
  homothetEquiv : Homothet L₁ ≃ Homothet L₂
  /-- Distance preservation. -/
  dist_eq : ∀ p q : Point2D, dist (toEquiv p) (toEquiv q) = dist p q
  /-- Closed-set compatibility. -/
  mem_closed_iff : ∀ (H : Homothet L₁) (p : Point2D),
    toEquiv p ∈ (homothetEquiv H).closedSet ↔ p ∈ H.closedSet
  /-- Interior compatibility. -/
  mem_interior_iff : ∀ (H : Homothet L₁) (p : Point2D),
    toEquiv p ∈ (homothetEquiv H).interiorSet ↔ p ∈ H.interiorSet
  /-- Distinct-coordinate preservation (axis lines map to axis lines). -/
  preserve_axes : ∀ p q : Point2D,
    (p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (toEquiv p 0 ≠ toEquiv q 0 ∧ toEquiv p 1 ≠ toEquiv q 1)

namespace RectTransform

variable {L₁ L₂ : ℝ} (T : RectTransform L₁ L₂)

/-- Boundary membership transfers across `RectTransform`. -/
theorem mem_boundary_iff (H : Homothet L₁) (p : Point2D) :
    T.toEquiv p ∈ (T.homothetEquiv H).boundarySet ↔ p ∈ H.boundarySet := by
  simp only [Homothet.boundarySet, Set.mem_sdiff, T.mem_closed_iff, T.mem_interior_iff]

/-- Map a finite point set `P` by `T`. -/
@[expose] public noncomputable def mapFinset (P : Finset Point2D) : Finset Point2D := by
  classical exact P.image T.toEquiv

/-- Image membership for `mapFinset`. -/
theorem mem_mapFinset {P : Finset Point2D} {p : Point2D} (hp : p ∈ P) :
    T.toEquiv p ∈ T.mapFinset P := by
  classical exact Finset.mem_image_of_mem T.toEquiv hp

/-- Membership characterization for `mapFinset`. -/
theorem mem_mapFinset_iff {P : Finset Point2D} {q : Point2D} :
    q ∈ T.mapFinset P ↔ T.toEquiv.symm q ∈ P := by
  classical
  simp only [mapFinset, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨T.toEquiv.symm q, h, T.toEquiv.apply_symm_apply q⟩

/-- Homothet emptiness transfers across `RectTransform`. -/
theorem isEmpty_iff (H : Homothet L₁) (P : Finset Point2D) :
    (T.homothetEquiv H).IsEmpty (T.mapFinset P) ↔ H.IsEmpty P := by
  constructor
  · intro h p hp hmem
    exact h (T.toEquiv p) (T.mem_mapFinset hp) ((T.mem_interior_iff H p).mpr hmem)
  · intro h q hq hmem
    have hq' := T.mem_mapFinset_iff.mp hq
    have hmem' : T.toEquiv.symm q ∈ H.interiorSet := by
      rw [← T.mem_interior_iff H (T.toEquiv.symm q), T.toEquiv.apply_symm_apply]
      exact hmem
    exact h _ hq' hmem'

/-- General position transfers across `RectTransform`. -/
theorem inGeneralPosition {P : Finset Point2D} (hgp : InGeneralPosition L₁ P) :
    InGeneralPosition L₂ (T.mapFinset P) where
  distinct_x a b ha hb hne := by
    have ha' := T.mem_mapFinset_iff.mp ha
    have hb' := T.mem_mapFinset_iff.mp hb
    have hne' : T.toEquiv.symm a ≠ T.toEquiv.symm b := fun h ↦ hne (T.toEquiv.symm.injective h)
    have hax := T.preserve_axes (T.toEquiv.symm a) (T.toEquiv.symm b)
      ⟨hgp.distinct_x ha' hb' hne', hgp.distinct_y ha' hb' hne'⟩
    simpa using hax.1
  distinct_y a b ha hb hne := by
    have ha' := T.mem_mapFinset_iff.mp ha
    have hb' := T.mem_mapFinset_iff.mp hb
    have hne' : T.toEquiv.symm a ≠ T.toEquiv.symm b := fun h ↦ hne (T.toEquiv.symm.injective h)
    have hax := T.preserve_axes (T.toEquiv.symm a) (T.toEquiv.symm b)
      ⟨hgp.distinct_x ha' hb' hne', hgp.distinct_y ha' hb' hne'⟩
    simpa using hax.2
  no_four_on_boundary H₂ a b c d ha hb hc hd haB hbB hcB hdB := by
    let H₁ := T.homothetEquiv.symm H₂
    have hB : ∀ {q : Point2D}, q ∈ H₂.boundarySet → T.toEquiv.symm q ∈ H₁.boundarySet := by
      intro q hq
      rw [← T.mem_boundary_iff H₁ (T.toEquiv.symm q), T.toEquiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hq
    have hres := hgp.no_four_on_boundary H₁
      (T.mem_mapFinset_iff.mp ha) (T.mem_mapFinset_iff.mp hb)
      (T.mem_mapFinset_iff.mp hc) (T.mem_mapFinset_iff.mp hd)
      (hB haB) (hB hbB) (hB hcB) (hB hdB)
    rcases hres with h | h | h | h | h | h
    · exact Or.inl (T.toEquiv.symm.injective h)
    · exact Or.inr (Or.inl (T.toEquiv.symm.injective h))
    · exact Or.inr (Or.inr (Or.inl (T.toEquiv.symm.injective h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (T.toEquiv.symm.injective h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (T.toEquiv.symm.injective h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (T.toEquiv.symm.injective h)))))

/-- Vertex bijection `P ≃ T.mapFinset P`. -/
@[expose] public noncomputable def vertexEquiv (P : Finset Point2D) : P ≃ T.mapFinset P where
  toFun u := ⟨T.toEquiv u.1, T.mem_mapFinset u.2⟩
  invFun v := ⟨T.toEquiv.symm v.1, T.mem_mapFinset_iff.mp v.2⟩
  left_inv u := Subtype.ext (T.toEquiv.symm_apply_apply u.1)
  right_inv v := Subtype.ext (T.toEquiv.apply_symm_apply v.1)

@[simp] theorem vertexEquiv_val (P : Finset Point2D) (u : P) :
    (T.vertexEquiv P u).1 = T.toEquiv u.1 := rfl

/-- Induced graph isomorphism between rectangle Delaunay triangulations. -/
public noncomputable def graphIso (P : Finset Point2D) :
    rectDelaunayGraph L₁ P ≃g rectDelaunayGraph L₂ (T.mapFinset P) where
  toEquiv := T.vertexEquiv P
  map_rel_iff' := by
    intro u v
    simp only [rectDelaunayGraph, Equiv.coe_fn_mk, vertexEquiv]
    constructor
    · rintro ⟨hne, H₂, he, hu, hv⟩
      refine ⟨fun h ↦ hne (congrArg (T.vertexEquiv P) h), T.homothetEquiv.symm H₂, ?_, ?_, ?_⟩
      · rw [← T.isEmpty_iff, Equiv.apply_symm_apply]; exact he
      · rw [← T.mem_boundary_iff, Equiv.apply_symm_apply]; exact hu
      · rw [← T.mem_boundary_iff, Equiv.apply_symm_apply]; exact hv
    · rintro ⟨hne, H₁, he, hu, hv⟩
      refine ⟨fun h ↦ hne (Subtype.ext (T.toEquiv.injective (congrArg Subtype.val h))),
        T.homothetEquiv H₁, (T.isEmpty_iff H₁ P).mpr he,
        (T.mem_boundary_iff H₁ u.1).mpr hu, (T.mem_boundary_iff H₁ v.1).mpr hv⟩

/-- Reachability transfers across `RectTransform`. -/
theorem reachable_iff (P : Finset Point2D) (u v : P) :
    (rectDelaunayGraph L₂ (T.mapFinset P)).Reachable (T.vertexEquiv P u) (T.vertexEquiv P v) ↔
      (rectDelaunayGraph L₁ P).Reachable u v := by
  let e := T.graphIso P
  constructor
  · intro ⟨q⟩
    exact ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
  · intro ⟨p⟩
    exact ⟨p.map e.toHom⟩

/-- Shortest-path distance transfers across `RectTransform` for reachable pairs. -/
theorem rectDelaunayDist_eq (P : Finset Point2D) {u v : P}
    (hr : (rectDelaunayGraph L₁ P).Reachable u v) :
    rectDelaunayDist L₂ (T.mapFinset P) (T.vertexEquiv P u) (T.vertexEquiv P v) =
      rectDelaunayDist L₁ P u v :=
  vertexDist_map_iso euclidEdgeWeight_nonneg euclidEdgeWeight_nonneg (T.graphIso P)
    (fun a b ↦ T.dist_eq a.1 b.1) hr

end RectTransform

/-- Translation by `-a` as a `RectTransform L L`. -/
public noncomputable def translateTransform (L : ℝ) (a : Point2D) : RectTransform L L where
  toEquiv := Equiv.subRight a
  homothetEquiv :=
    { toFun := fun H ↦ ⟨H.xW - a 0, H.yS - a 1, H.width, H.width_pos⟩
      invFun := fun H ↦ ⟨H.xW + a 0, H.yS + a 1, H.width, H.width_pos⟩
      left_inv := fun H ↦ by ext <;> simp
      right_inv := fun H ↦ by ext <;> simp }
  dist_eq p q := by simp [dist_eq_norm]
  mem_closed_iff H p := by
    simp only [Equiv.subRight_apply, Homothet.closedSet, Homothet.xE, Homothet.yN,
      Equiv.coe_fn_mk, Set.mem_ofPred_eq, PiLp.sub_apply]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  mem_interior_iff H p := by
    simp only [Equiv.subRight_apply, Homothet.interiorSet, Homothet.xE, Homothet.yN,
      Equiv.coe_fn_mk, Set.mem_ofPred_eq, PiLp.sub_apply]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  preserve_axes p q h := by
    simp only [Equiv.subRight_apply, PiLp.sub_apply, ne_eq, sub_left_inj]
    exact h

/-- Horizontal reflection `(x, y) ↦ (-x, y)` as a `RectTransform L L`. -/
public noncomputable def reflectXTransform (L : ℝ) : RectTransform L L where
  toEquiv :=
    { toFun := fun p ↦ mkPt (-p 0) (p 1)
      invFun := fun p ↦ mkPt (-p 0) (p 1)
      left_inv := fun p ↦ pt_ext (by simp) (by simp)
      right_inv := fun p ↦ pt_ext (by simp) (by simp) }
  homothetEquiv :=
    { toFun := fun H ↦ ⟨-H.xE, H.yS, H.width, H.width_pos⟩
      invFun := fun H ↦ ⟨-H.xE, H.yS, H.width, H.width_pos⟩
      left_inv := fun H ↦ by ext <;> simp [Homothet.xE]
      right_inv := fun H ↦ by ext <;> simp [Homothet.xE] }
  dist_eq p q := by
    rw [dist_eq_sqrt, dist_eq_sqrt]; congr 1; simp; ring
  mem_closed_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.closedSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  mem_interior_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.interiorSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  preserve_axes p q h := by
    simp only [Equiv.coe_fn_mk, mkPt_zero, mkPt_one, ne_eq, neg_inj]
    exact h

/-- Vertical reflection `(x, y) ↦ (x, -y)` as a `RectTransform L L`. -/
public noncomputable def reflectYTransform (L : ℝ) : RectTransform L L where
  toEquiv :=
    { toFun := fun p ↦ mkPt (p 0) (-p 1)
      invFun := fun p ↦ mkPt (p 0) (-p 1)
      left_inv := fun p ↦ pt_ext (by simp) (by simp)
      right_inv := fun p ↦ pt_ext (by simp) (by simp) }
  homothetEquiv :=
    { toFun := fun H ↦ ⟨H.xW, -H.yN, H.width, H.width_pos⟩
      invFun := fun H ↦ ⟨H.xW, -H.yN, H.width, H.width_pos⟩
      left_inv := fun H ↦ by ext <;> simp [Homothet.yN]
      right_inv := fun H ↦ by ext <;> simp [Homothet.yN] }
  dist_eq p q := by
    rw [dist_eq_sqrt, dist_eq_sqrt]; congr 1; simp; ring
  mem_closed_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.closedSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  mem_interior_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.interiorSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  preserve_axes p q h := by
    simp only [Equiv.coe_fn_mk, mkPt_zero, mkPt_one, ne_eq, neg_inj]
    exact h

/-- Axis swap `(x, y) ↦ (y, x)` as a `RectTransform L (1 / L)` for `0 < L`. -/
public noncomputable def swapXYTransform {L : ℝ} (hL : 0 < L) : RectTransform L (1 / L) where
  toEquiv :=
    { toFun := fun p ↦ mkPt (p 1) (p 0)
      invFun := fun p ↦ mkPt (p 1) (p 0)
      left_inv := fun p ↦ pt_ext (by simp) (by simp)
      right_inv := fun p ↦ pt_ext (by simp) (by simp) }
  homothetEquiv :=
    { toFun := fun H ↦ ⟨H.yS, H.xW, L * H.width, mul_pos hL H.width_pos⟩
      invFun := fun H ↦ ⟨H.yS, H.xW, (1 / L) * H.width, mul_pos (one_div_pos.mpr hL) H.width_pos⟩
      left_inv := fun H ↦ by
        ext
        · rfl
        · rfl
        · dsimp only
          rw [one_div, inv_mul_cancel_left₀ hL.ne']
      right_inv := fun H ↦ by
        ext
        · rfl
        · rfl
        · dsimp only
          have hmul : L * (1 / L) = 1 := mul_one_div_cancel hL.ne'
          rw [← mul_assoc, hmul, one_mul] }
  dist_eq p q := by
    rw [dist_eq_sqrt, dist_eq_sqrt]; congr 1; simp; ring
  mem_closed_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.closedSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    have hmul : 1 / L * (L * H.width) = H.width := by
      rw [one_div, inv_mul_cancel_left₀ hL.ne']
    rw [hmul]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩
  mem_interior_iff H p := by
    simp only [Equiv.coe_fn_mk, Homothet.interiorSet, Homothet.xE, Homothet.yN,
      Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    have hmul : 1 / L * (L * H.width) = H.width := by
      rw [one_div, inv_mul_cancel_left₀ hL.ne']
    rw [hmul]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩
  preserve_axes p q h := by
    simp only [Equiv.coe_fn_mk, mkPt_zero, mkPt_one]
    exact ⟨h.2, h.1⟩

@[simp] theorem translateTransform_apply (L : ℝ) (a p : Point2D) :
    (translateTransform L a).toEquiv p = p - a := by rfl

@[simp] theorem reflectXTransform_apply_zero (L : ℝ) (p : Point2D) :
    (reflectXTransform L).toEquiv p 0 = -p 0 := by rfl

@[simp] theorem reflectXTransform_apply_one (L : ℝ) (p : Point2D) :
    (reflectXTransform L).toEquiv p 1 = p 1 := by rfl

@[simp] theorem reflectYTransform_apply_zero (L : ℝ) (p : Point2D) :
    (reflectYTransform L).toEquiv p 0 = p 0 := by rfl

@[simp] theorem reflectYTransform_apply_one (L : ℝ) (p : Point2D) :
    (reflectYTransform L).toEquiv p 1 = -p 1 := by rfl

@[simp] theorem swapXYTransform_apply_zero {L : ℝ} (hL : 0 < L) (p : Point2D) :
    (swapXYTransform hL).toEquiv p 0 = p 1 := by rfl

@[simp] theorem swapXYTransform_apply_one {L : ℝ} (hL : 0 < L) (p : Point2D) :
    (swapXYTransform hL).toEquiv p 1 = p 0 := by rfl

end Papers.arxiv_2211_11987

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Witnesses
public import Papers.arxiv_2210_01499.WellBalanced

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses and Example 4.1 Instantiations

This module constructs concrete, conformal planar triangulations and verifies jointly all
hypotheses of the main theorems in `Papers/arxiv_2210_01499/WellBalanced.lean` and
`Papers/arxiv_2210_01499/PositivityCorrection.lean`, including:

1. **Conformal rectangular triangulation of `[0, 2.5] × [0, 0.2]`** (Example 4.1, ),
   obtained as an invertible affine scaling of `FiniteElement.unitSquareFourTriangulation`, with
   exact interface adjacency matching the paper's inflow/outflow (`x`-direction) and lateral wall
   (`y`-direction) boundary conditions, and proved non-collinearity (`centroidDet ≠ 0`) on every
   cell.
2. **Joint inhabitation of the Main Theorem (`nontrivialSteadyX_wellBalanced_iter`)** for both
   Example 4.1 parameter sets (`g = 9.81`, `B(x, y) = -0.015 * (x - 2.53)`):
   * **Supercritical flow**: `q₀ = 0.02`, `n_f = 0.01`, with proved Froude number `Fr > 1`
     (`2.0 < Fr < 2.1`, matching `Fr ≈ 2.058`).
   * **Subcritical flow**: `q₀ = 0.1`, `n_f = 0.05`, with proved Froude number `Fr < 1`
     (`0.5 < Fr < 0.6`, matching `Fr ≈ 0.568`).
3. **Joint inhabitation of the `y`-direction Main Theorem (`nontrivialSteadyY_wellBalanced_iter`)**
   and **lake-at-rest well-balanced property (`lakeAtRest_wellBalanced_iter`)** on
   `FiniteElement.unitSquareFourTriangulation` over non-affine piecewise-linear topography.
4. **Concrete witnesses for positivity-preserving depth correction** (Section 3.3, Case 1 with two
   negative vertices and Case 2 with one negative vertex), demonstrating non-vacuous conservation
   and pointwise nonnegativity on a genuine planar triangle.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2210_01499

public section

/-! ### 1. Conformal Cross-Triangulation of `[0, 2.5] × [0, 0.2]` (Example 4.1) -/

section ConcreteTriangulations

/-- Invertible diagonal affine scaling `(x, y) ↦ (Lx * x, Ly * y)` mapping `[0, 1]²` onto
`[0, Lx] × [0, Ly]`. -/
noncomputable def rectScaleEquiv {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toAffineEquiv
    { toFun := fun v ↦ WithLp.toLp 2 ![Lx * v 0, Ly * v 1]
      invFun := fun v ↦ WithLp.toLp 2 ![Lx⁻¹ * v 0, Ly⁻¹ * v 1]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hx, inv_mul_cancel_left₀ hy]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hx, mul_inv_cancel_left₀ hy]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }

/-- First-coordinate evaluation of `rectScaleEquiv`. -/
@[simp]
theorem rectScaleEquiv_apply_zero {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    rectScaleEquiv hx hy v 0 = Lx * v 0 := by rfl

/-- Second-coordinate evaluation of `rectScaleEquiv`. -/
@[simp]
theorem rectScaleEquiv_apply_one {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    rectScaleEquiv hx hy v 1 = Ly * v 1 := by rfl

/-- Four-triangle conformal cross-triangulation of the rectangular channel `[0, Lx] × [0, Ly]`.
Cell `0` is the bottom triangle, cell `1` the right triangle, cell `2` the top triangle, and
cell `3` the left triangle, meeting at the center `(Lx / 2, Ly / 2)`. -/
noncomputable def rectFourTriangulation {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) :
    Fin 4 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun t ↦
    (FiniteElement.unitSquareFourTriangulation t).map (rectScaleEquiv hx hy).toAffineMap
      (show Function.Injective (rectScaleEquiv hx hy).toAffineMap from
        (rectScaleEquiv hx hy).injective)

/-- Mapping a conformal triangulation by any invertible affine equivalence preserves conformality.
-/
theorem isConformalTriangulation_map_affineEquiv {ι : Type*}
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : SimplexSpline.IsConformalTriangulation T)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (he : Function.Injective e.toAffineMap) :
    SimplexSpline.IsConformalTriangulation
      (fun t ↦ (T t).map e.toAffineMap he) := by
  intro i j hij
  have hmem_v : ∀ t v, v ∈ SimplexSpline.triVertexSet (T t) →
      e v ∈ SimplexSpline.triVertexSet ((T t).map e.toAffineMap he) := by
    intro t v hv
    rw [SimplexSpline.mem_triVertexSet_iff_exists] at hv ⊢
    rcases hv with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  have hmem_e : ∀ t u v, s(u, v) ∈ SimplexSpline.triEdgeSet (T t) →
      s(e u, e v) ∈ SimplexSpline.triEdgeSet ((T t).map e.toAffineMap he) := by
    intro t u v huv
    rw [SimplexSpline.mem_triEdgeSet_iff_exists] at huv ⊢
    rcases huv with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpt : ∀ m : Fin 3,
        ((T t).map e.toAffineMap he).points m = e.toAffineMap ((T t).points m) :=
      fun _ ↦ rfl
    rw [hpt, hpt]
    exact congrArg (Sym2.map e.toAffineMap) hk
  have hinter : ((T i).map e.toAffineMap he).closedSimplex ∩
      ((T j).map e.toAffineMap he).closedSimplex =
      e.toAffineMap '' ((T i).closedSimplex ∩ (T j).closedSimplex) := by
    rw [Affine.Simplex.map_closedSimplex, Affine.Simplex.map_closedSimplex,
      Set.image_inter he]
  rcases hT i j hij with hempty | ⟨v, hvi, hvj, hvint⟩ | ⟨u, v, hui, huj, huvint⟩
  · left
    rw [hinter, hempty, Set.image_empty]
  · right; left
    refine ⟨e v, hmem_v i v hvi, hmem_v j v hvj, ?_⟩
    rw [hinter, hvint, Set.image_singleton]
    rfl
  · right; right
    refine ⟨e u, e v, hmem_e i u v hui, hmem_e j u v huj, ?_⟩
    rw [hinter, huvint, image_segment]
    rfl

/-- `rectFourTriangulation` is a conformal triangulation of `[0, Lx] × [0, Ly]`. -/
theorem isConformalTriangulation_rectFour {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) :
    SimplexSpline.IsConformalTriangulation (rectFourTriangulation hx hy) :=
  isConformalTriangulation_map_affineEquiv
    FiniteElement.isConformalTriangulation_unitSquareFour (rectScaleEquiv hx hy)
    (rectScaleEquiv hx hy).injective

/-- Interface adjacency for `rectFourTriangulation` matching `x`-direction steady-flow boundary
conditions:
* internal diagonal edges (`k = 0` and `k = 1`) connect adjacent cyclic cells `t + 1` and `t - 1`,
* bottom (`t = 0, k = 2`) and top (`t = 2, k = 2`) edges carry lateral `y`-wall conditions
  (`constDepthWallY`),
* right (`t = 1, k = 2`) and left (`t = 3, k = 2`) edges carry open inflow/outflow conditions
  (`constDepthOpen`). -/
def rectFourIfaceX : Fin 4 → Fin 3 → InterfaceKind (Fin 4)
  | 0, 0 => .interior 1
  | 0, 1 => .interior 3
  | 0, 2 => .constDepthWallY
  | 1, 0 => .interior 2
  | 1, 1 => .interior 0
  | 1, 2 => .constDepthOpen
  | 2, 0 => .interior 3
  | 2, 1 => .interior 1
  | 2, 2 => .constDepthWallY
  | 3, 0 => .interior 0
  | 3, 1 => .interior 2
  | 3, 2 => .constDepthOpen

/-- Interface adjacency for `rectFourTriangulation` matching the `y`-direction flow boundary
conditions (open inflow/outflow on bottom/top, lateral `x`-wall on left/right). -/
def rectFourIfaceY : Fin 4 → Fin 3 → InterfaceKind (Fin 4)
  | 0, 0 => .interior 1
  | 0, 1 => .interior 3
  | 0, 2 => .constDepthOpen
  | 1, 0 => .interior 2
  | 1, 1 => .interior 0
  | 1, 2 => .constDepthWallX
  | 2, 0 => .interior 3
  | 2, 1 => .interior 1
  | 2, 2 => .constDepthOpen
  | 3, 0 => .interior 0
  | 3, 1 => .interior 2
  | 3, 2 => .constDepthWallX

/-- Interface adjacency for `unitSquareFourTriangulation` with still-water wall boundaries on all
four exterior edges of the unit square. -/
def unitSquareFourIfaceWall : Fin 4 → Fin 3 → InterfaceKind (Fin 4)
  | 0, 0 => .interior 1
  | 0, 1 => .interior 3
  | 0, 2 => .constSurfaceWall
  | 1, 0 => .interior 2
  | 1, 1 => .interior 0
  | 1, 2 => .constSurfaceWall
  | 2, 0 => .interior 3
  | 2, 1 => .interior 1
  | 2, 2 => .constSurfaceWall
  | 3, 0 => .interior 0
  | 3, 1 => .interior 2
  | 3, 2 => .constSurfaceWall

/-- `rectFourIfaceX` satisfies the boundary-condition hypothesis of the `x`-direction Main
Theorem. -/
theorem rectFourIfaceX_valid (j : Fin 4) (k : Fin 3) :
    (∃ j', rectFourIfaceX j k = .interior j') ∨
      rectFourIfaceX j k = .constDepthOpen ∨ rectFourIfaceX j k = .constDepthWallY := by
  fin_cases j <;> fin_cases k <;> simp [rectFourIfaceX]

/-- `rectFourIfaceY` satisfies the boundary-condition hypothesis of the `y`-direction Main
Theorem. -/
theorem rectFourIfaceY_valid (j : Fin 4) (k : Fin 3) :
    (∃ j', rectFourIfaceY j k = .interior j') ∨
      rectFourIfaceY j k = .constDepthOpen ∨ rectFourIfaceY j k = .constDepthWallX := by
  fin_cases j <;> fin_cases k <;> simp [rectFourIfaceY]

/-- `unitSquareFourIfaceWall` satisfies the boundary-condition hypothesis of the lake-at-rest
well-balanced theorem. -/
theorem unitSquareFourIfaceWall_valid (j : Fin 4) (k : Fin 3) :
    (∃ j', unitSquareFourIfaceWall j k = .interior j') ∨
      unitSquareFourIfaceWall j k = .constSurfaceWall := by
  fin_cases j <;> fin_cases k <;> simp [unitSquareFourIfaceWall]

private lemma rectFour_point_coord_zero {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (t : Fin 4)
    (k : Fin 3) :
    ((rectFourTriangulation hx hy t).points k).ofLp 0 =
      Lx * (FiniteElement.unitSquareCrossPts t k).ofLp 0 := by
  change (rectScaleEquiv hx hy ((FiniteElement.unitSquareFourTriangulation t).points k)) 0 = _
  rw [rectScaleEquiv_apply_zero, FiniteElement.unitSquareFourTriangulation_points]

private lemma rectFour_point_coord_one {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (t : Fin 4)
    (k : Fin 3) :
    ((rectFourTriangulation hx hy t).points k).ofLp 1 =
      Ly * (FiniteElement.unitSquareCrossPts t k).ofLp 1 := by
  change (rectScaleEquiv hx hy ((FiniteElement.unitSquareFourTriangulation t).points k)) 1 = _
  rw [rectScaleEquiv_apply_one, FiniteElement.unitSquareFourTriangulation_points]

private lemma rectFour_centroid_coord {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (t : Fin 4) :
    (rectFourTriangulation hx hy t).centroid =
      match t with
      | 0 => WithLp.toLp 2 ![Lx / 2, Ly / 6]
      | 1 => WithLp.toLp 2 ![5 * Lx / 6, Ly / 2]
      | 2 => WithLp.toLp 2 ![Lx / 2, 5 * Ly / 6]
      | 3 => WithLp.toLp 2 ![Lx / 6, Ly / 2] := by
  have hcent : ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 2),
      T.centroid.ofLp i =
        ((T.points 0).ofLp i + (T.points 1).ofLp i + (T.points 2).ofLp i) / 3 := by
    intro T i
    simpa using affine_centroid_eq_avg_vertices T (EuclideanSpace.projₗ i).toAffineMap
  ext i
  fin_cases i
  · change (rectFourTriangulation hx hy t).centroid.ofLp 0 = _
    rw [hcent _ 0, rectFour_point_coord_zero hx hy t 0, rectFour_point_coord_zero hx hy t 1,
      rectFour_point_coord_zero hx hy t 2]
    fin_cases t <;>
      simp [FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] <;> ring
  · change (rectFourTriangulation hx hy t).centroid.ofLp 1 = _
    rw [hcent _ 1, rectFour_point_coord_one hx hy t 0, rectFour_point_coord_one hx hy t 1,
      rectFour_point_coord_one hx hy t 2]
    fin_cases t <;>
      simp [FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] <;> ring

private lemma rectFour_ghostCentroid_two {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (t : Fin 4) :
    ghostCentroid (rectFourTriangulation hx hy t) 2 =
      match t with
      | 0 => WithLp.toLp 2 ![Lx / 2, -Ly / 6]
      | 1 => WithLp.toLp 2 ![7 * Lx / 6, Ly / 2]
      | 2 => WithLp.toLp 2 ![Lx / 2, 7 * Ly / 6]
      | 3 => WithLp.toLp 2 ![-Lx / 6, Ly / 2] := by
  have hmid : ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 2),
      (edgeMidpoint T 2).ofLp i = ((T.points 0).ofLp i + (T.points 1).ofLp i) / 2 := by
    intro T i
    simpa [Fin.reduceAdd] using
      affine_edgeMidpoint_eq_avg T (EuclideanSpace.projₗ i).toAffineMap 2
  ext i
  rw [ghostCentroid_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rectFour_centroid_coord hx hy t]
  fin_cases i
  · change 2 * (edgeMidpoint (rectFourTriangulation hx hy t) 2).ofLp 0 - _ = _
    rw [hmid _ 0, rectFour_point_coord_zero hx hy t 0, rectFour_point_coord_zero hx hy t 1]
    fin_cases t <;>
      simp [FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] <;> ring
  · change 2 * (edgeMidpoint (rectFourTriangulation hx hy t) 2).ofLp 1 - _ = _
    rw [hmid _ 1, rectFour_point_coord_one hx hy t 0, rectFour_point_coord_one hx hy t 1]
    fin_cases t <;>
      simp [FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] <;> ring

/-- Non-collinearity of the three stencil centroids on every cell of `rectFourTriangulation` with
`rectFourIfaceX` (`centroidDet = (4 / 9) * (Lx * Ly) ≠ 0`). -/
theorem centroidDet_rectFourIfaceX_ne_zero {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (j : Fin 4) :
    centroidDet (meshStencilCentroids (rectFourTriangulation hx hy) rectFourIfaceX j) ≠ 0 := by
  have hxy : Lx * Ly ≠ 0 := mul_ne_zero hx hy
  rw [centroidDet_def]
  fin_cases j
  · simp only [meshStencilCentroids_def, rectFourIfaceX, rectFour_centroid_coord hx hy,
      rectFour_ghostCentroid_two hx hy]
    have hval : (Lx / 6 - 5 * Lx / 6) * (-Ly / 6 - Ly / 2) -
        (Lx / 2 - 5 * Lx / 6) * (Ly / 2 - Ly / 2) = 4 / 9 * (Lx * Ly) := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hval]
    exact mul_ne_zero (by norm_num) hxy
  · simp only [meshStencilCentroids_def, rectFourIfaceX, rectFour_centroid_coord hx hy,
      rectFour_ghostCentroid_two hx hy]
    have hval : (Lx / 2 - Lx / 2) * (Ly / 2 - 5 * Ly / 6) -
        (7 * Lx / 6 - Lx / 2) * (Ly / 6 - 5 * Ly / 6) = 4 / 9 * (Lx * Ly) := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hval]
    exact mul_ne_zero (by norm_num) hxy
  · simp only [meshStencilCentroids_def, rectFourIfaceX, rectFour_centroid_coord hx hy,
      rectFour_ghostCentroid_two hx hy]
    have hval : (5 * Lx / 6 - Lx / 6) * (7 * Ly / 6 - Ly / 2) -
        (Lx / 2 - Lx / 6) * (Ly / 2 - Ly / 2) = 4 / 9 * (Lx * Ly) := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hval]
    exact mul_ne_zero (by norm_num) hxy
  · simp only [meshStencilCentroids_def, rectFourIfaceX, rectFour_centroid_coord hx hy,
      rectFour_ghostCentroid_two hx hy]
    have hval : (Lx / 2 - Lx / 2) * (Ly / 2 - Ly / 6) -
        (-Lx / 6 - Lx / 2) * (5 * Ly / 6 - Ly / 6) = 4 / 9 * (Lx * Ly) := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hval]
    exact mul_ne_zero (by norm_num) hxy

/-- Non-collinearity of the three stencil centroids on every cell of `rectFourTriangulation` with
`rectFourIfaceY`. -/
theorem centroidDet_rectFourIfaceY_ne_zero {Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0) (j : Fin 4) :
    centroidDet (meshStencilCentroids (rectFourTriangulation hx hy) rectFourIfaceY j) ≠ 0 := by
  have heq : meshStencilCentroids (rectFourTriangulation hx hy) rectFourIfaceY j =
      meshStencilCentroids (rectFourTriangulation hx hy) rectFourIfaceX j := by
    funext k
    rw [meshStencilCentroids_def, meshStencilCentroids_def]
    fin_cases j <;> fin_cases k <;> rfl
  rw [heq]
  exact centroidDet_rectFourIfaceX_ne_zero hx hy j

/-- Non-collinearity of the three stencil centroids on every cell of `unitSquareFourTriangulation`
with `unitSquareFourIfaceWall`. -/
theorem centroidDet_unitSquareFourIfaceWall_ne_zero (j : Fin 4) :
    centroidDet (meshStencilCentroids FiniteElement.unitSquareFourTriangulation
      unitSquareFourIfaceWall j) ≠ 0 := by
  have htri : FiniteElement.unitSquareFourTriangulation =
      rectFourTriangulation (one_ne_zero : (1 : ℝ) ≠ 0) one_ne_zero := by
    funext t
    refine Affine.Simplex.ext (fun k ↦ ?_)
    ext i
    fin_cases i
    · change ((FiniteElement.unitSquareFourTriangulation t).points k).ofLp 0 = _
      have h0 := rectFour_point_coord_zero (one_ne_zero : (1 : ℝ) ≠ 0) one_ne_zero t k
      rw [one_mul, ← FiniteElement.unitSquareFourTriangulation_points] at h0
      exact h0.symm
    · change ((FiniteElement.unitSquareFourTriangulation t).points k).ofLp 1 = _
      have h1 := rectFour_point_coord_one (one_ne_zero : (1 : ℝ) ≠ 0) one_ne_zero t k
      rw [one_mul, ← FiniteElement.unitSquareFourTriangulation_points] at h1
      exact h1.symm
  have heq : meshStencilCentroids FiniteElement.unitSquareFourTriangulation
        unitSquareFourIfaceWall j =
      meshStencilCentroids (rectFourTriangulation (one_ne_zero : (1 : ℝ) ≠ 0) one_ne_zero)
        rectFourIfaceX j := by
    rw [htri]
    funext k
    rw [meshStencilCentroids_def, meshStencilCentroids_def]
    fin_cases j <;> fin_cases k <;> rfl
  rw [heq]
  exact centroidDet_rectFourIfaceX_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) one_ne_zero j

end ConcreteTriangulations

/-! ### 2. Example 4.1 Supercritical and Subcritical Witnesses -/

section Example41Witnesses

/-- Conformal four-triangle cross-triangulation of the rectangular channel `[0, 2.5] × [0, 0.2]`.
-/
noncomputable def example41Triangulation :
    Fin 4 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  rectFourTriangulation (by norm_num : (2.5 : ℝ) ≠ 0) (by norm_num : (0.2 : ℝ) ≠ 0)

/-- Definitional unfolding of `example41Triangulation`. -/
theorem example41Triangulation_def :
    example41Triangulation =
      rectFourTriangulation (by norm_num : (2.5 : ℝ) ≠ 0) (by norm_num : (0.2 : ℝ) ≠ 0) := by
  rfl

/-- Non-collinearity of the three stencil centroids on every cell of `example41Triangulation`
with `rectFourIfaceX`. -/
theorem centroidDet_example41_ne_zero (j : Fin 4) :
    centroidDet (meshStencilCentroids example41Triangulation rectFourIfaceX j) ≠ 0 := by
  rw [example41Triangulation_def]
  exact centroidDet_rectFourIfaceX_ne_zero (by norm_num) (by norm_num) j

/-- Inclined planar bottom topography `B(x, y) = -0.015 * (x - 2.53) = 0.03795 - 0.015 * x`. -/
noncomputable def example41Bed : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  slopingBedX (0.015 * 2.53) 0.015

/-- Definitional unfolding of `example41Bed`. -/
theorem example41Bed_def : example41Bed = slopingBedX (0.015 * 2.53) 0.015 := by rfl

/-- Verification that `example41Bed x = -0.015 * (x 0 - 2.53)`. -/
theorem example41Bed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example41Bed x = -0.015 * (x 0 - 2.53) := by
  rw [example41Bed_def, slopingBedX_apply]
  ring

/-- Froude number `Fr = |q₀| / (h₀ * √(g * h₀)) = |q₀| / √(g * h₀ ^ 3)` of a 1D steady flow. -/
noncomputable def froudeNumber (g h₀ q₀ : ℝ) : ℝ :=
  |q₀| / (h₀ * Real.sqrt (g * h₀))

/-- Exact supercritical regime proof for `g = 9.81`, `q₀ = 0.02`, `n_f = 0.01`, `B₀ = 0.015`: the
equilibrium flow is strictly supercritical with `2.0 < Fr < 2.1`. -/
theorem example41_supercritical_froude :
    let h₀ := nontrivialSteadyDepth 0.01 0.02 0.015
    2.0 < froudeNumber 9.81 h₀ 0.02 ∧ froudeNumber 9.81 h₀ 0.02 < 2.1 := by
  intro h₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos (by norm_num) (by norm_num) (by norm_num)
  have h10 : (0.015 : ℝ) * h₀ ^ ((10 : ℝ) / 3) = 0.01 ^ 2 * 0.02 ^ 2 :=
    nontrivialSteadyDepth_rpow_ten_thirds (by norm_num) (by norm_num) (by norm_num)
  have hr10 : h₀ ^ ((10 : ℝ) / 3) = 8 / 3 * (10 : ℝ)⁻¹ ^ 6 := by linarith
  have hpow10 : h₀ ^ (10 : ℕ) = (8 / 3 * (10 : ℝ)⁻¹ ^ 6) ^ (3 : ℕ) := by
    have hcube := congrArg (fun x : ℝ ↦ x ^ (3 : ℕ)) hr10
    have hlhs : (h₀ ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) = h₀ ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast (h₀ ^ ((10 : ℝ) / 3)) 3, ← Real.rpow_mul hh0.le]
      norm_num
    rw [hlhs] at hcube
    exact hcube
  -- Bound h₀ strictly between 0.021 and 0.0215 via 10th powers
  have hh_lo : (0.021 : ℝ) < h₀ := by
    by_contra hle; push Not at hle
    have hle10 : h₀ ^ (10 : ℕ) ≤ (0.021 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ hh0.le hle 10
    rw [hpow10] at hle10
    norm_num at hle10
  have hh_hi : h₀ < (0.0215 : ℝ) := by
    by_contra hle; push Not at hle
    have hle10 : (0.0215 : ℝ) ^ (10 : ℕ) ≤ h₀ ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hle 10
    rw [hpow10] at hle10
    norm_num at hle10
  have hden_pos : 0 < h₀ * Real.sqrt (9.81 * h₀) := by positivity
  have hsq_den : (h₀ * Real.sqrt (9.81 * h₀)) ^ 2 = 9.81 * h₀ ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hfr_sq : (froudeNumber 9.81 h₀ 0.02) ^ 2 = 0.02 ^ 2 / (9.81 * h₀ ^ 3) := by
    rw [froudeNumber, div_pow, hsq_den]
    norm_num
  have hfr_nonneg : 0 ≤ froudeNumber 9.81 h₀ 0.02 := by
    rw [froudeNumber]; positivity
  constructor
  · have h3 : h₀ ^ 3 < (0.0215 : ℝ) ^ 3 := pow_lt_pow_left₀ hh_hi hh0.le (by norm_num)
    have hgt : (2.0 : ℝ) ^ 2 < (froudeNumber 9.81 h₀ 0.02) ^ 2 := by
      rw [hfr_sq, lt_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · have h3 : (0.021 : ℝ) ^ 3 < h₀ ^ 3 := pow_lt_pow_left₀ hh_lo (by norm_num) (by norm_num)
    have hlt : (froudeNumber 9.81 h₀ 0.02) ^ 2 < (2.1 : ℝ) ^ 2 := by
      rw [hfr_sq, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith

/-- Exact subcritical regime proof for `g = 9.81`, `q₀ = 0.1`, `n_f = 0.05`, `B₀ = 0.015`: the
equilibrium flow is strictly subcritical with `0.5 < Fr < 0.6`. -/
theorem example41_subcritical_froude :
    let h₀ := nontrivialSteadyDepth 0.05 0.1 0.015
    0.5 < froudeNumber 9.81 h₀ 0.1 ∧ froudeNumber 9.81 h₀ 0.1 < 0.6 := by
  intro h₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos (by norm_num) (by norm_num) (by norm_num)
  have h10 : (0.015 : ℝ) * h₀ ^ ((10 : ℝ) / 3) = 0.05 ^ 2 * 0.1 ^ 2 :=
    nontrivialSteadyDepth_rpow_ten_thirds (by norm_num) (by norm_num) (by norm_num)
  have hr10 : h₀ ^ ((10 : ℝ) / 3) = 1 / 600 := by linarith
  have hpow10 : h₀ ^ (10 : ℕ) = (1 / 600 : ℝ) ^ (3 : ℕ) := by
    have hcube := congrArg (fun x : ℝ ↦ x ^ (3 : ℕ)) hr10
    have hlhs : (h₀ ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) = h₀ ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast (h₀ ^ ((10 : ℝ) / 3)) 3, ← Real.rpow_mul hh0.le]
      norm_num
    rw [hlhs] at hcube
    exact hcube
  -- Note: (1/600)^3 ≈ 4.63e-9, so h₀ ≈ 0.1469; bound 0.145 < h₀ < 0.15 via 10th powers
  -- 0.145^10 ≈ 4.07e-9 < 4.63e-9 < 5.77e-9 ≈ 0.15^10, so prove via explicit rational contradiction
  have hh_lo : (0.145 : ℝ) < h₀ := by
    by_contra hle; push Not at hle
    have hle10 : h₀ ^ (10 : ℕ) ≤ (0.145 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ hh0.le hle 10
    rw [hpow10] at hle10
    have hgt : (0.145 : ℝ) ^ (10 : ℕ) < (1 / 600 : ℝ) ^ (3 : ℕ) := by norm_num
    linarith
  have hh_hi : h₀ < (0.15 : ℝ) := by
    by_contra hle; push Not at hle
    have hle10 : (0.15 : ℝ) ^ (10 : ℕ) ≤ h₀ ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hle 10
    rw [hpow10] at hle10
    have hlt : (1 / 600 : ℝ) ^ (3 : ℕ) < (0.15 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  have hden_pos : 0 < h₀ * Real.sqrt (9.81 * h₀) := by positivity
  have hsq_den : (h₀ * Real.sqrt (9.81 * h₀)) ^ 2 = 9.81 * h₀ ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hfr_sq : (froudeNumber 9.81 h₀ 0.1) ^ 2 = 0.1 ^ 2 / (9.81 * h₀ ^ 3) := by
    rw [froudeNumber, div_pow, hsq_den]
    norm_num
  have hfr_nonneg : 0 ≤ froudeNumber 9.81 h₀ 0.1 := by
    rw [froudeNumber]; positivity
  constructor
  · have h3 : h₀ ^ 3 < (0.15 : ℝ) ^ 3 := pow_lt_pow_left₀ hh_hi hh0.le (by norm_num)
    have hgt : (0.5 : ℝ) ^ 2 < (froudeNumber 9.81 h₀ 0.1) ^ 2 := by
      rw [hfr_sq, lt_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · have h3 : (0.145 : ℝ) ^ 3 < h₀ ^ 3 := pow_lt_pow_left₀ hh_lo (by norm_num) (by norm_num)
    have hlt : (froudeNumber 9.81 h₀ 0.1) ^ 2 < (0.6 : ℝ) ^ 2 := by
      rw [hfr_sq, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith

/-- **Joint non-vacuity witness for `x`-direction nontrivial well-balancedness (supercritical
regime)**: on the conformal triangulation `example41Triangulation` of `[0, 2.5] × [0, 0.2]` with
`g = 9.81`, `n_f = 0.01`, `q₀ = 0.02`, `B₀ = 0.015`, `ξ = 10⁻⁷`, `η = 10⁻⁶`, any `dt ≥ 0`, and any
number of steps `m : ℕ`, the central-upwind scheme preserves the supercritical steady state
identically. -/
theorem example41_supercritical_wellBalanced (ε dt : ℝ) (hdt : 0 ≤ dt) (m : ℕ) :
    SimplexSpline.IsConformalTriangulation example41Triangulation ∧
      (meshEulerStep 9.81 0.01 (10⁻¹ ^ 7) (10⁻¹ ^ 6) ε dt
          example41Triangulation rectFourIfaceX example41Bed)^[m]
          (nontrivialSteadyXState 0.01 0.02 0.015 (0.015 * 2.53) example41Triangulation) =
        nontrivialSteadyXState 0.01 0.02 0.015 (0.015 * 2.53) example41Triangulation := by
  refine ⟨isConformalTriangulation_rectFour (by norm_num) (by norm_num), ?_⟩
  rw [example41Bed_def]
  exact nontrivialSteadyX_wellBalanced_iter
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdt _
    example41Triangulation rectFourIfaceX rectFourIfaceX_valid
    (centroidDet_rectFourIfaceX_ne_zero (by norm_num) (by norm_num)) m

/-- **Joint non-vacuity witness for `x`-direction nontrivial well-balancedness (subcritical
regime)**: on `example41Triangulation` with `g = 9.81`, `n_f = 0.05`, `q₀ = 0.1`, `B₀ = 0.015`,
the scheme preserves the subcritical steady state identically for any number of time steps `m : ℕ`.
-/
theorem example41_subcritical_wellBalanced (ε dt : ℝ) (hdt : 0 ≤ dt) (m : ℕ) :
    SimplexSpline.IsConformalTriangulation example41Triangulation ∧
      (meshEulerStep 9.81 0.05 (10⁻¹ ^ 7) (10⁻¹ ^ 6) ε dt
          example41Triangulation rectFourIfaceX example41Bed)^[m]
          (nontrivialSteadyXState 0.05 0.1 0.015 (0.015 * 2.53) example41Triangulation) =
        nontrivialSteadyXState 0.05 0.1 0.015 (0.015 * 2.53) example41Triangulation := by
  refine ⟨isConformalTriangulation_rectFour (by norm_num) (by norm_num), ?_⟩
  rw [example41Bed_def]
  exact nontrivialSteadyX_wellBalanced_iter
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdt _
    example41Triangulation rectFourIfaceX rectFourIfaceX_valid
    (centroidDet_rectFourIfaceX_ne_zero (by norm_num) (by norm_num)) m

/-- **Joint non-vacuity witness for the `y`-direction Main Theorem**: on `example41Triangulation`
with `rectFourIfaceY` and `slopingBedY 1 0.015`, the scheme preserves the `y`-direction nontrivial
steady state identically for all `m : ℕ`. -/
theorem nontrivialSteadyY_witness (ε dt : ℝ) (hdt : 0 ≤ dt) (m : ℕ) :
    (meshEulerStep 9.81 0.05 (10⁻¹ ^ 7) (10⁻¹ ^ 6) ε dt
        example41Triangulation rectFourIfaceY (slopingBedY 1 0.015))^[m]
        (nontrivialSteadyYState 0.05 0.1 0.015 1 example41Triangulation) =
      nontrivialSteadyYState 0.05 0.1 0.015 1 example41Triangulation :=
  nontrivialSteadyY_wellBalanced_iter
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdt 1
    example41Triangulation rectFourIfaceY rectFourIfaceY_valid
    (centroidDet_rectFourIfaceY_ne_zero (by norm_num) (by norm_num)) m

/-- **Joint non-vacuity witness for the lake-at-rest well-balanced property**: on the conformal
triangulation `FiniteElement.unitSquareFourTriangulation` over the non-affine submerged mound
topography `B(x, y) = 1 - ((x - 1/2)^2 + (y - 1/2)^2)` with `w₀ = 2`, the scheme preserves the
still-water state `![2, 0, 0]` identically for all `m : ℕ`. -/
theorem lakeAtRest_nonAffineMound_witness (ε dt : ℝ) (m : ℕ) :
    let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ 1 - ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)
    SimplexSpline.IsConformalTriangulation FiniteElement.unitSquareFourTriangulation ∧
      (meshEulerStep 9.81 0.01 (10⁻¹ ^ 7) (10⁻¹ ^ 6) ε dt
          FiniteElement.unitSquareFourTriangulation unitSquareFourIfaceWall B)^[m]
          (lakeAtRestState 2) = lakeAtRestState 2 := by
  intro B
  refine ⟨FiniteElement.isConformalTriangulation_unitSquareFour, ?_⟩
  refine lakeAtRest_wellBalanced_iter (by norm_num) (by norm_num)
    FiniteElement.unitSquareFourTriangulation unitSquareFourIfaceWall B 2
    unitSquareFourIfaceWall_valid centroidDet_unitSquareFourIfaceWall_ne_zero ?_ m
  intro j v
  have hsq : 0 ≤ (((FiniteElement.unitSquareFourTriangulation j).points v 0 - 1 / 2) ^ 2 +
      ((FiniteElement.unitSquareFourTriangulation j).points v 1 - 1 / 2) ^ 2) := by positivity
  simp only [B]
  linarith

end Example41Witnesses

/-! ### 3. Concrete Positivity-Correction Case 1 and Case 2 Witnesses (Section 3.3) -/

section PositivityWitnesses

/-- Case 1 positivity-correction witness (two negative vertices, `n⁻ = 2`, `n⁺ = 1`) on cell `0`
of `unitSquareFourTriangulation`: given an affine reconstruction with vertex depths `(-1, -1, 5)`
(cell average `hBar = 1 > 0`), the positivity correction sets the two negative vertices to depth
`0` and the single positive vertex to `3 * hBar = 3`, achieving pointwise nonnegativity on the
closed triangle while conserving exact Lebesgue cell average `1`. -/
theorem positivityCorrection_case1_witness :
    let T := FiniteElement.unitSquareFourTriangulation 0
    let bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := affineFromVertices T ![0, 0, 0]
    let wRec : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := affineFromVertices T ![-1, -1, 5]
    negVertexCount (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k)) = 2 ∧
      cellAverage T (positivityCorrectedH T wRec bAff) = 1 ∧
      (∀ x ∈ T.closedSimplex, 0 ≤ positivityCorrectedH T wRec bAff x) := by
  intro T bAff wRec
  have havg : cellAverage T (fun x ↦ wRec x - bAff x) = 1 := by
    have hfun : (fun x ↦ wRec x - bAff x) = ⇑(wRec - bAff) := rfl
    have h0 : (wRec - bAff) (T.points 0) = -1 := by
      change wRec (T.points 0) - bAff (T.points 0) = -1
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_zero]
      norm_num
    have h1 : (wRec - bAff) (T.points 1) = -1 := by
      change wRec (T.points 1) - bAff (T.points 1) = -1
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      norm_num
    have h2 : (wRec - bAff) (T.points 2) = 5 := by
      change wRec (T.points 2) - bAff (T.points 2) = 5
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
    rw [hfun, cellAverage_affine_eq_sum_vertices, Fin.sum_univ_three, h0, h1, h2]
    norm_num
  have hneg : negVertexCount (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k)) = 2 := by
    rw [negVertexCount_def, negVertexSet_def]
    have hset : (Finset.univ.filter fun k : Fin 3 ↦ wRec (T.points k) < bAff (T.points k)) =
        {0, 1} := by
      ext k
      fin_cases k <;> simp [wRec, bAff]
    rw [hset]
    decide
  refine ⟨hneg, ?_, ?_⟩
  · rw [cellAverage_positivityCorrectedH_eq (by linarith), havg]
  · intro x hx
    exact positivityCorrectedH_nonneg_of_mem_closedSimplex (by linarith) hx

/-- Case 2 positivity-correction witness (one negative vertex, `n⁻ = 1`, `n⁺ = 2`) on cell `0`
of `unitSquareFourTriangulation`: given an affine reconstruction with vertex depths `(-1, 2, 2)`
(cell average `hBar = 1 > 0`), the positivity correction sets the negative vertex to depth `0` and
the two positive vertices to `3 * hBar / 2 = 3 / 2`, conserving exact Lebesgue cell average `1`.
-/
theorem positivityCorrection_case2_witness :
    let T := FiniteElement.unitSquareFourTriangulation 0
    let bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := affineFromVertices T ![0, 0, 0]
    let wRec : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := affineFromVertices T ![-1, 2, 2]
    negVertexCount (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k)) = 1 ∧
      cellAverage T (positivityCorrectedH T wRec bAff) = 1 ∧
      (∀ x ∈ T.closedSimplex, 0 ≤ positivityCorrectedH T wRec bAff x) := by
  intro T bAff wRec
  have havg : cellAverage T (fun x ↦ wRec x - bAff x) = 1 := by
    have hfun : (fun x ↦ wRec x - bAff x) = ⇑(wRec - bAff) := rfl
    have h0 : (wRec - bAff) (T.points 0) = -1 := by
      change wRec (T.points 0) - bAff (T.points 0) = -1
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_zero]
      norm_num
    have h1 : (wRec - bAff) (T.points 1) = 2 := by
      change wRec (T.points 1) - bAff (T.points 1) = 2
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      norm_num
    have h2 : (wRec - bAff) (T.points 2) = 2 := by
      change wRec (T.points 2) - bAff (T.points 2) = 2
      simp only [wRec, bAff, affineFromVertices_apply_point, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
    rw [hfun, cellAverage_affine_eq_sum_vertices, Fin.sum_univ_three, h0, h1, h2]
    norm_num
  have hneg : negVertexCount (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k)) = 1 := by
    rw [negVertexCount_def, negVertexSet_def]
    have hset : (Finset.univ.filter fun k : Fin 3 ↦ wRec (T.points k) < bAff (T.points k)) =
        {0} := by
      ext k
      fin_cases k <;> simp [wRec, bAff]
    rw [hset]
    decide
  refine ⟨hneg, ?_, ?_⟩
  · rw [cellAverage_positivityCorrectedH_eq (by linarith), havg]
  · intro x hx
    exact positivityCorrectedH_nonneg_of_mem_closedSimplex (by linarith) hx

end PositivityWitnesses

end

end Papers.arxiv_2210_01499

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

public import Papers.arxiv_2210_01499.CentralUpwindScheme
public import Papers.arxiv_2210_01499.PositivityCorrection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-Balanced Properties of the Central-Upwind Shallow Water Scheme

This module assembles the full triangular-mesh central-upwind finite-volume scheme with
Jawahar–Kamath limited linear reconstruction, positivity-preserving water-depth correction,
well-balanced topography quadrature, and semi-implicit Manning bed friction, and establishes both:

1. **Lake-at-rest well-balanced property** over arbitrary continuous piecewise-linear bottom
   topography (for both the undesingularized and desingularized semi-implicit friction
   discretizations, and for arbitrarily many forward-Euler time steps).
2. **Nontrivial well-balanced property** (Main Theorem, Section 3.5) for steady flow with
   constant water depth `h₀ = (n_f ^ 2 * q₀ ^ 2 / B₀) ^ (3 / 10)` and non-vanishing discharge
   `q₀ > 0` over an inclined planar bed in either the `x`-direction or the `y`-direction,
   following the three-step proof structure (constant depth, constant aligned discharge, vanishing
   transverse discharge) and extending by induction to arbitrarily many forward-Euler steps.

## Source correspondence (`arXiv:2210.01499v1`, `paper.tex`)

* `meshEulerStep`: semi-implicit forward-Euler step `(\ref{Scheme})`–`(\ref{Fri})`,
  `(\ref{Steady})`.
* `meshEulerStepDesing`, `lakeAtRest_wellBalanced_desing_step`: desingularized friction
  `(\ref{Fric})`.
* `nontrivialSteadyXState`, `nontrivialSteadyYState`: steady-state ansatz `(\ref{Eqs6})`,
  `(\ref{Cnd})`.
* `nontrivialSteadyX_meshUnlimitedGrad`, `nontrivialSteadyX_meshLimitedGrad`:
  `(\ref{BB})`–`(\ref{Grdb})` and `(\ref{Grd1})`–`(\ref{Grd3})`.
* `nontrivialSteadyX_reconstruct_eq`: linear reconstruction `(\ref{Eq8})` and §3.3 positivity.
* `nontrivialSteadyX_step1_depth`, `nontrivialSteadyX_step2_qx`, `nontrivialSteadyX_step3_qy`:
  Steps 1–3 of §3.5 (–).
* `nontrivialSteadyX_wellBalanced_{step,iter}`, `nontrivialSteadyY_wellBalanced_{step,iter}`:
  §3.5 Main Theorem (`paper.tex:525–638`).

## Formalization Notes

Explicitly requires `0 < q₀` and `0 < B₀` for downhill steady-state balance (Discrepancy 2) and
uses the undesingularized friction discretization `(\ref{Fri})` in the nontrivial steady-state
theorems (Discrepancy 4); see `README.md#formalization-notes`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2210_01499

public section

/-! ### 1. Triangular Mesh Interface Topology and Piecewise-Linear Topography -/

section MeshSchemeDefs

/-- Classification of the `k`-th interface of a triangular cell in a planar finite-volume mesh:
* `interior nbr`: an internal interface shared with neighboring cell `nbr`.
* `constDepthOpen`: an open inflow/outflow boundary imposing `h_R = h_L`, `u_R = u_L`, `v_R = v_L`.
* `constDepthWallY`: a lateral `y`-boundary wall imposing `h_R = h_L`, `u_R = u_L`, `v_R = 0`.
* `constDepthWallX`: a lateral `x`-boundary wall imposing `h_R = h_L`, `u_R = 0`, `v_R = v_L`.
* `constSurfaceWall`: a still-water wall boundary imposing `w_R = w_L`, `q_x,R = 0`, `q_y,R = 0`. -/
inductive InterfaceKind (ι : Type*) where
  | interior (nbr : ι)
  | constDepthOpen
  | constDepthWallY
  | constDepthWallX
  | constSurfaceWall
  deriving DecidableEq

/-- Ghost cell centroid obtained by central reflection of `T.centroid` through `edgeMidpoint T k`.
-/
noncomputable def ghostCentroid (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • edgeMidpoint T k - T.centroid

/-- Definitional unfolding of `ghostCentroid`. -/
theorem ghostCentroid_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    ghostCentroid T k = (2 : ℝ) • edgeMidpoint T k - T.centroid := by rfl

/-- The three reflected ghost centroids of any non-degenerate planar triangle `T` are
non-collinear, with `centroidDet` equal to twice the signed area of `T`. -/
theorem centroidDet_ghostCentroid_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    centroidDet (ghostCentroid T) ≠ 0 := by
  have hdiff : ∀ k : Fin 3, ghostCentroid T k =
      (2 : ℝ) • T.centroid - T.points k := by
    intro k
    rw [ghostCentroid_def, edgeMidpoint_eq_midpoint, midpoint_eq_smul_add, invOf_eq_inv]
    have hc : T.centroid = (3 : ℝ)⁻¹ • (T.points 0 + T.points 1 + T.points 2) := by
      have hw : ∑ _i : Fin 3, (((2 : ℕ) : ℝ) + 1)⁻¹ = 1 := by
        rw [Fin.sum_univ_three]; norm_num
      rw [← FiniteElement.simplexBarycenter_def,
        FiniteElement.simplexBarycenter_eq_affineCombination,
        Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp only [Nat.cast_ofNat]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    ext i
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
    · rw [hc]
      simp only [Fin.reduceAdd, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hdet : centroidDet (ghostCentroid T) = T.orientationDet := by
    rw [centroidDet_def, FiniteElement.orientationDet_planarTriangle_eq,
      hdiff 0, hdiff 1, hdiff 2]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  exact T.orientationDet_ne_zero

/-- Vertex-interpolated affine bottom topography `B_j` on triangle `T j`. -/
noncomputable def cellTopoAffine {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  affineFromVertices (T j) (fun v ↦ B ((T j).points v))

/-- Definitional unfolding of `cellTopoAffine`. -/
theorem cellTopoAffine_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι) :
    cellTopoAffine T B j = affineFromVertices (T j) (fun v ↦ B ((T j).points v)) := by rfl

/-- Evaluating `cellTopoAffine` at vertex `v` recovers `B ((T j).points v)`. -/
@[simp]
theorem cellTopoAffine_apply_point {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι) (v : Fin 3) :
    cellTopoAffine T B j ((T j).points v) = B ((T j).points v) :=
  affineFromVertices_apply_point (T j) _ v

/-- Evaluating `cellTopoAffine` at edge midpoint `k` gives the average of the two endpoint bed
values `(B(v_{k+1}) + B(v_{k+2})) / 2`. -/
theorem cellTopoAffine_apply_edgeMidpoint {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι) (k : Fin 3) :
    cellTopoAffine T B j (edgeMidpoint (T j) k) =
      (B ((T j).points (k + 1)) + B ((T j).points (k + 2))) / 2 :=
  affineFromVertices_apply_edgeMidpoint (T j) _ k

/-- Evaluating `cellTopoAffine` at the cell centroid equals the exact Lebesgue cell average of
`cellTopoAffine` over `T j`. -/
theorem cellAverage_cellTopoAffine {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ι) :
    cellAverage (T j) (cellTopoAffine T B j) = cellTopoAffine T B j (T j).centroid :=
  cellAverage_affine_eq_centroid (T j) (cellTopoAffine T B j)

/-- Continuity of the piecewise-linear topography across any shared edge between two triangles:
if the `k`-th edge of `T j` and the `k'`-th edge of `T j'` have the same unordered pair of
endpoints, their midpoint bed elevations agree identically. -/
theorem cellTopoAffine_shared_edgeMidpoint {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) {j j' : ι} {k k' : Fin 3}
    (hshared : s((T j).points (k + 1), (T j).points (k + 2)) =
      s((T j').points (k' + 1), (T j').points (k' + 2))) :
    cellTopoAffine T B j (edgeMidpoint (T j) k) =
      cellTopoAffine T B j' (edgeMidpoint (T j') k') := by
  rw [cellTopoAffine_apply_edgeMidpoint, cellTopoAffine_apply_edgeMidpoint]
  rcases Sym2.eq_iff.mp hshared with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

/-- When `B` is globally affine, `cellTopoAffine T B j` coincides with `B` everywhere. -/
theorem cellTopoAffine_eq_of_affine {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (B : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (j : ι) :
    cellTopoAffine T B j = B :=
  affineFromVertices_eq_self (T j) B

/-- The three stencil centroids associated with cell `j`: neighboring cell centroids across
interior interfaces and reflected `ghostCentroid`s across boundary interfaces. -/
noncomputable def meshStencilCentroids {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι) (j : ι) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match iface j k with
  | .interior j' => (T j').centroid
  | .constDepthOpen => ghostCentroid (T j) k
  | .constDepthWallY => ghostCentroid (T j) k
  | .constDepthWallX => ghostCentroid (T j) k
  | .constSurfaceWall => ghostCentroid (T j) k

/-- Definitional unfolding of `meshStencilCentroids`. -/
theorem meshStencilCentroids_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι) (j : ι) (k : Fin 3) :
    meshStencilCentroids T iface j k =
      match iface j k with
      | .interior j' => (T j').centroid
      | .constDepthOpen => ghostCentroid (T j) k
      | .constDepthWallY => ghostCentroid (T j) k
      | .constDepthWallX => ghostCentroid (T j) k
      | .constSurfaceWall => ghostCentroid (T j) k := by rfl

/-- Stencil conservative cell-average state for the `k`-th neighbor of cell `j`, incorporating
boundary ghost states according to `iface j k`. -/
noncomputable def meshStencilState {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (k : Fin 3) : Fin 3 → ℝ :=
  match iface j k with
  | .interior j' => Ubar j'
  | .constDepthOpen =>
      let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
      ![hBar + B (ghostCentroid (T j) k), Ubar j 1, Ubar j 2]
  | .constDepthWallY =>
      let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
      ![hBar + B (ghostCentroid (T j) k), Ubar j 1, 0]
  | .constDepthWallX =>
      let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
      ![hBar + B (ghostCentroid (T j) k), 0, Ubar j 2]
  | .constSurfaceWall => ![Ubar j 0, 0, 0]

/-- Definitional unfolding of `meshStencilState`. -/
theorem meshStencilState_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (k : Fin 3) :
    meshStencilState T iface B Ubar j k =
      match iface j k with
      | .interior j' => Ubar j'
      | .constDepthOpen =>
          let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
          ![hBar + B (ghostCentroid (T j) k), Ubar j 1, Ubar j 2]
      | .constDepthWallY =>
          let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
          ![hBar + B (ghostCentroid (T j) k), Ubar j 1, 0]
      | .constDepthWallX =>
          let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
          ![hBar + B (ghostCentroid (T j) k), 0, Ubar j 2]
      | .constSurfaceWall => ![Ubar j 0, 0, 0] := by rfl

/-- Unlimited three-centroid gradient `(∂U_j^(i)_x, ∂U_j^(i)_y)` on cell `j` for component `i`. -/
noncomputable def meshUnlimitedGrad {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) : ℝ × ℝ :=
  unlimitedGrad (meshStencilCentroids T iface j) (fun k ↦ meshStencilState T iface B Ubar j k i)

/-- Definitional unfolding of `meshUnlimitedGrad`. -/
theorem meshUnlimitedGrad_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) :
    meshUnlimitedGrad T iface B Ubar j i =
      unlimitedGrad (meshStencilCentroids T iface j)
        (fun k ↦ meshStencilState T iface B Ubar j k i) := by rfl

/-- Neighbor unlimited gradients entering the Jawahar–Kamath limiter on cell `j` for component `i`.
-/
noncomputable def meshNeighborUnlimitedGrads {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) (k : Fin 3) : ℝ × ℝ :=
  match iface j k with
  | .interior j' => meshUnlimitedGrad T iface B Ubar j' i
  | .constDepthOpen => meshUnlimitedGrad T iface B Ubar j i
  | .constDepthWallY => if i = 2 then (0, 0) else meshUnlimitedGrad T iface B Ubar j i
  | .constDepthWallX => if i = 1 then (0, 0) else meshUnlimitedGrad T iface B Ubar j i
  | .constSurfaceWall => if i = 0 then meshUnlimitedGrad T iface B Ubar j 0 else (0, 0)

/-- Definitional unfolding of `meshNeighborUnlimitedGrads`. -/
theorem meshNeighborUnlimitedGrads_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) (k : Fin 3) :
    meshNeighborUnlimitedGrads T iface B Ubar j i k =
      match iface j k with
      | .interior j' => meshUnlimitedGrad T iface B Ubar j' i
      | .constDepthOpen => meshUnlimitedGrad T iface B Ubar j i
      | .constDepthWallY => if i = 2 then (0, 0) else meshUnlimitedGrad T iface B Ubar j i
      | .constDepthWallX => if i = 1 then (0, 0) else meshUnlimitedGrad T iface B Ubar j i
      | .constSurfaceWall => if i = 0 then meshUnlimitedGrad T iface B Ubar j 0 else (0, 0) := by
  rfl

/-- Jawahar–Kamath limited numerical gradient on cell `j` for component `i`. -/
noncomputable def meshLimitedGrad {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) : ℝ × ℝ :=
  limitedGrad ξ (meshNeighborUnlimitedGrads T iface B Ubar j i)

/-- Definitional unfolding of `meshLimitedGrad`. -/
theorem meshLimitedGrad_def {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (i : Fin 3) :
    meshLimitedGrad ξ T iface B Ubar j i =
      limitedGrad ξ (meshNeighborUnlimitedGrads T iface B Ubar j i) := by rfl

/-- Uncorrected affine free-surface reconstruction `w_j` on cell `j`. -/
noncomputable def meshRawReconstructW {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  let gw := meshLimitedGrad ξ T iface B Ubar j 0
  linearReconstructScalar (T j).centroid (Ubar j 0) gw.1 gw.2

/-- Positivity-corrected affine free-surface reconstruction `w_j^{corr}` on cell `j`. -/
noncomputable def meshReconstructW {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  positivityCorrectedW (T j) (meshRawReconstructW ξ T iface B Ubar j) (cellTopoAffine T B j)

/-- Reconstructed conservative state `U_j(x) = ![w_j^{corr}(x), q_{x,j}(x), q_{y,j}(x)]` on cell
`j`, combining the positivity-corrected free-surface elevation with the Jawahar–Kamath linear
reconstructions of the discharges. -/
noncomputable def meshReconstructState {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  let gqx := meshLimitedGrad ξ T iface B Ubar j 1
  let gqy := meshLimitedGrad ξ T iface B Ubar j 2
  ![meshReconstructW ξ T iface B Ubar j x,
    linearReconstructScalar (T j).centroid (Ubar j 1) gqx.1 gqx.2 x,
    linearReconstructScalar (T j).centroid (Ubar j 2) gqy.1 gqy.2 x]

/-- Right interface state `U_{jk}(N_{jk})` across the `k`-th edge of cell `j`, evaluated from the
adjacent cell on interior edges and from the boundary condition on boundary edges. -/
noncomputable def meshRightInterfaceState {ι : Type*} (ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) (k : Fin 3) : Fin 3 → ℝ :=
  let xMid := edgeMidpoint (T j) k
  let uL := meshReconstructState ξ T iface B Ubar j xMid
  match iface j k with
  | .interior j' => meshReconstructState ξ T iface B Ubar j' xMid
  | .constDepthOpen => uL
  | .constDepthWallY => ![uL 0, uL 1, 0]
  | .constDepthWallX => ![uL 0, 0, uL 2]
  | .constSurfaceWall => ![uL 0, 0, 0]

/-- Cell-averaged central-upwind numerical flux on cell `j` of the triangular mesh. -/
noncomputable def meshCellFlux {ι : Type*} (g ξ η ε : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) : Fin 3 → ℝ :=
  let uL : Fin 3 → Fin 3 → ℝ :=
    fun k ↦ meshReconstructState ξ T iface B Ubar j (edgeMidpoint (T j) k)
  let uR : Fin 3 → Fin 3 → ℝ := fun k ↦ meshRightInterfaceState ξ T iface B Ubar j k
  let bMid : Fin 3 → ℝ := fun k ↦ cellTopoAffine T B j (edgeMidpoint (T j) k)
  let bIn : Fin 3 → ℝ := fun k ↦ (edgeWaveSpeeds g η ε (T j) k (uL k) (uR k) (bMid k)).1
  let bOut : Fin 3 → ℝ := fun k ↦ (edgeWaveSpeeds g η ε (T j) k (uL k) (uR k) (bMid k)).2
  cuCellFlux g (T j) bIn bOut uL uR bMid

/-- Well-balanced cell-averaged bottom topography source term on cell `j`. -/
noncomputable def meshTopoSource {ι : Type*} (g ξ : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) : Fin 3 → ℝ :=
  let wRec := meshReconstructW ξ T iface B Ubar j
  let bAff := cellTopoAffine T B j
  let gw := meshLimitedGrad ξ T iface B Ubar j 0
  wbTopoSource g (T j)
    (fun k ↦ wRec (edgeMidpoint (T j) k))
    (fun k ↦ bAff (edgeMidpoint (T j) k))
    (Ubar j 0) (bAff (T j).centroid) gw.1 gw.2

/-- One semi-implicit forward-Euler step of the central-upwind scheme with undesingularized Manning
bed friction. -/
noncomputable def meshEulerStep {ι : Type*} (g n_f ξ η ε dt : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) : ι → Fin 3 → ℝ :=
  fun j ↦
    let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
    let Φ := frictionFactor g n_f hBar (Ubar j 1) (Ubar j 2)
    eulerStep dt Φ (Ubar j)
      (meshCellFlux g ξ η ε T iface B Ubar j)
      (meshTopoSource g ξ T iface B Ubar j)

/-- Pointwise evaluation of `meshEulerStep`. -/
theorem meshEulerStep_apply {ι : Type*} (g n_f ξ η ε dt : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) :
    meshEulerStep g n_f ξ η ε dt T iface B Ubar j =
      eulerStep dt
        (frictionFactor g n_f (Ubar j 0 - cellTopoAffine T B j (T j).centroid)
          (Ubar j 1) (Ubar j 2))
        (Ubar j)
        (meshCellFlux g ξ η ε T iface B Ubar j)
        (meshTopoSource g ξ T iface B Ubar j) := by rfl

/-- One semi-implicit forward-Euler step of the central-upwind scheme using the desingularized
Manning bed friction factor. -/
noncomputable def meshEulerStepDesing {ι : Type*} (g n_f ξ η ε dt : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) : ι → Fin 3 → ℝ :=
  fun j ↦
    let hBar := Ubar j 0 - cellTopoAffine T B j (T j).centroid
    let Φ := desingFrictionFactor g n_f ε hBar (Ubar j 1) (Ubar j 2)
    eulerStep dt Φ (Ubar j)
      (meshCellFlux g ξ η ε T iface B Ubar j)
      (meshTopoSource g ξ T iface B Ubar j)

/-- Pointwise evaluation of `meshEulerStepDesing`. -/
theorem meshEulerStepDesing_apply {ι : Type*} (g n_f ξ η ε dt : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ubar : ι → Fin 3 → ℝ) (j : ι) :
    meshEulerStepDesing g n_f ξ η ε dt T iface B Ubar j =
      eulerStep dt
        (desingFrictionFactor g n_f ε (Ubar j 0 - cellTopoAffine T B j (T j).centroid)
          (Ubar j 1) (Ubar j 2))
        (Ubar j)
        (meshCellFlux g ξ η ε T iface B Ubar j)
        (meshTopoSource g ξ T iface B Ubar j) := by rfl

end MeshSchemeDefs

/-! ### 2. Lake-at-Rest Well-Balanced Property over Arbitrary Piecewise-Linear Topography -/

section LakeAtRestWellBalanced

/-- Constant lake-at-rest cell-average state `![w₀, 0, 0]` across all mesh cells. -/
def lakeAtRestState {ι : Type*} (w₀ : ℝ) : ι → Fin 3 → ℝ :=
  fun _ ↦ ![w₀, 0, 0]

/-- Pointwise evaluation of `lakeAtRestState`. -/
@[simp]
theorem lakeAtRestState_apply {ι : Type*} (w₀ : ℝ) (j : ι) :
    lakeAtRestState w₀ j = ![w₀, 0, 0] := by rfl

private lemma lakeAtRest_meshStencilState {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (j : ι) (k : Fin 3) :
    meshStencilState T iface B (lakeAtRestState w₀) j k = ![w₀, 0, 0] := by
  rw [meshStencilState_def]
  rcases hbc j k with ⟨j', hj'⟩ | hwall
  · simp [hj']
  · simp [hwall]

private lemma lakeAtRest_meshUnlimitedGrad {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (j : ι) (i : Fin 3) :
    meshUnlimitedGrad T iface B (lakeAtRestState w₀) j i = (0, 0) := by
  rw [meshUnlimitedGrad_def]
  refine unlimitedGrad_of_const (a := (![w₀, 0, 0] : Fin 3 → ℝ) i) (hdet j) (fun k ↦ ?_)
  rw [lakeAtRest_meshStencilState T iface B w₀ hbc j k]

private lemma lakeAtRest_meshLimitedGrad {ι : Type*} {ξ : ℝ} (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (j : ι) (i : Fin 3) :
    meshLimitedGrad ξ T iface B (lakeAtRestState w₀) j i = (0, 0) := by
  rw [meshLimitedGrad_def]
  refine limitedGrad_of_eq hξ (g₀ := (0, 0)) (fun k ↦ ?_)
  rw [meshNeighborUnlimitedGrads_def]
  rcases hbc j k with ⟨j', hj'⟩ | hwall
  · simpa [hj'] using lakeAtRest_meshUnlimitedGrad T iface B w₀ hbc hdet j' i
  · rw [hwall]
    dsimp only
    split_ifs
    · exact lakeAtRest_meshUnlimitedGrad T iface B w₀ hbc hdet j 0
    · rfl

private lemma lakeAtRest_meshReconstructState {ι : Type*} {ξ : ℝ} (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (hwet : ∀ j v, B ((T j).points v) ≤ w₀)
    (j : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    meshReconstructState ξ T iface B (lakeAtRestState w₀) j x = ![w₀, 0, 0] := by
  have hg0 := lakeAtRest_meshLimitedGrad hξ T iface B w₀ hbc hdet j 0
  have hg1 := lakeAtRest_meshLimitedGrad hξ T iface B w₀ hbc hdet j 1
  have hg2 := lakeAtRest_meshLimitedGrad hξ T iface B w₀ hbc hdet j 2
  have hraw : ∀ y, meshRawReconstructW ξ T iface B (lakeAtRestState w₀) j y = w₀ := by
    intro y
    simp [meshRawReconstructW, hg0]
  have hwrec : meshReconstructW ξ T iface B (lakeAtRestState w₀) j x = w₀ := by
    unfold meshReconstructW
    rw [positivityCorrectedW_eq_self_of_nonneg (fun v ↦ by
      rw [cellTopoAffine_apply_point, hraw]; exact hwet j v)]
    exact hraw x
  simp [meshReconstructState, hwrec, hg1, hg2]

private lemma lakeAtRest_flux_add_topoSource {ι : Type*} {g ξ : ℝ} (η ε : ℝ)
    (hg : 0 < g) (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (hwet : ∀ j v, B ((T j).points v) < w₀) (j : ι) (i : Fin 3) :
    meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j i +
      meshTopoSource g ξ T iface B (lakeAtRestState w₀) j i = 0 := by
  have hwet_le : ∀ j' v, B ((T j').points v) ≤ w₀ := fun j' v ↦ (hwet j' v).le
  have hrec := lakeAtRest_meshReconstructState hξ T iface B w₀ hbc hdet hwet_le
  have huL : ∀ k, meshReconstructState ξ T iface B (lakeAtRestState w₀) j
      (edgeMidpoint (T j) k) = ![w₀, 0, 0] := fun k ↦ hrec j _
  have huR : ∀ k, meshRightInterfaceState ξ T iface B (lakeAtRestState w₀) j k =
      meshReconstructState ξ T iface B (lakeAtRestState w₀) j (edgeMidpoint (T j) k) := by
    intro k
    unfold meshRightInterfaceState
    rcases hbc j k with ⟨j', hj'⟩ | hwall
    · simp only [hj', hrec j', huL k]
    · simp only [hwall, huL k, Matrix.cons_val_zero]
  have hbMid_lt : ∀ k, cellTopoAffine T B j (edgeMidpoint (T j) k) < w₀ := by
    intro k
    rw [cellTopoAffine_apply_edgeMidpoint]
    linarith [hwet j (k + 1), hwet j (k + 2)]
  have hspeed : ∀ k,
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface B (lakeAtRestState w₀) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface B (lakeAtRestState w₀) j k)
        (cellTopoAffine T B j (edgeMidpoint (T j) k))).1 +
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface B (lakeAtRestState w₀) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface B (lakeAtRestState w₀) j k)
        (cellTopoAffine T B j (edgeMidpoint (T j) k))).2 ≠ 0 := by
    intro k
    refine (edgeWaveSpeeds_fst_add_snd_pos hg ?_).ne'
    rw [huL k]
    simp only [Matrix.cons_val_zero]
    linarith [hbMid_lt k]
  have hflux : meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j i =
      -(FiniteElement.triangleArea (T j))⁻¹ *
        ∑ k : Fin 3,
          FiniteElement.oppositeEdgeLength (T j) k *
            (FiniteElement.oppositeUnitOutwardNormal (T j) k 0 *
                swFluxF g ![w₀, 0, 0] (cellTopoAffine T B j (edgeMidpoint (T j) k)) i +
              FiniteElement.oppositeUnitOutwardNormal (T j) k 1 *
                swFluxG g ![w₀, 0, 0] (cellTopoAffine T B j (edgeMidpoint (T j) k)) i) := by
    unfold meshCellFlux
    rw [cuCellFlux_eq_neg_sum_of_eq huR hspeed i]
    simp_rw [huL]
  have hgw := lakeAtRest_meshLimitedGrad hξ T iface B w₀ hbc hdet j 0
  have hwMid : ∀ k, meshReconstructW ξ T iface B (lakeAtRestState w₀) j
      (edgeMidpoint (T j) k) = w₀ := by
    intro k
    have h0 := congr_fun (huL k) 0
    simpa [meshReconstructState] using h0
  rw [hflux]
  unfold meshTopoSource
  rw [hgw]
  match i with
  | 0 => simp
  | 1 =>
    simp only [swFluxF_one, swFluxG_one, wbTopoSource_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hwMid, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
      mul_zero, add_zero, mul_inv_rev]
    have hterm : ∀ k : Fin 3,
        FiniteElement.oppositeEdgeLength (T j) k *
            (FiniteElement.oppositeUnitOutwardNormal (T j) k 0 *
              (g / 2 * (w₀ - cellTopoAffine T B j (edgeMidpoint (T j) k)) ^ 2)) =
          (2 : ℝ)⁻¹ *
            (g * FiniteElement.oppositeEdgeLength (T j) k *
              (cellTopoAffine T B j (edgeMidpoint (T j) k) - w₀) ^ 2 *
              FiniteElement.oppositeUnitOutwardNormal (T j) k 0) := by
      intro k; ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  | 2 =>
    simp only [swFluxF_two, swFluxG_two, wbTopoSource_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hwMid, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
      mul_zero, zero_mul, add_zero, mul_inv_rev]
    have hterm : ∀ k : Fin 3,
        FiniteElement.oppositeEdgeLength (T j) k *
            (FiniteElement.oppositeUnitOutwardNormal (T j) k 1 *
              (g / 2 * (w₀ - cellTopoAffine T B j (edgeMidpoint (T j) k)) ^ 2)) =
          (2 : ℝ)⁻¹ *
            (g * FiniteElement.oppositeEdgeLength (T j) k *
              (cellTopoAffine T B j (edgeMidpoint (T j) k) - w₀) ^ 2 *
              FiniteElement.oppositeUnitOutwardNormal (T j) k 1) := by
      intro k; ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

/-- **Lake-at-rest well-balanced property (single step, undesingularized friction)**: for any
piecewise-linear bottom topography `B` submerged below a constant free-surface elevation `w₀`,
the central-upwind scheme preserves `![w₀, 0, 0]` exactly in one forward-Euler step. -/
theorem lakeAtRest_wellBalanced_step {ι : Type*} {g n_f ξ η ε dt : ℝ}
    (hg : 0 < g) (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (hwet : ∀ j v, B ((T j).points v) < w₀) :
    meshEulerStep g n_f ξ η ε dt T iface B (lakeAtRestState w₀) = lakeAtRestState w₀ := by
  funext j
  have hbal := lakeAtRest_flux_add_topoSource η ε hg hξ T iface B w₀ hbc hdet hwet j
  ext i
  rw [meshEulerStep_apply]
  simp only [lakeAtRestState_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, frictionFactor_zero_discharge]
  match i with
  | 0 =>
    rw [eulerStep_zero, hbal 0]
    simp only [Matrix.cons_val_zero]
    ring
  | 1 =>
    rw [eulerStep_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := hbal 1
    have hnum : 0 * (1 - dt * 0) + dt * meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j 1 +
        dt * meshTopoSource g ξ T iface B (lakeAtRestState w₀) j 1 = 0 := by
      linear_combination dt * h1
    rw [hnum, zero_div]
  | 2 =>
    rw [eulerStep_two]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h2 := hbal 2
    have hnum : 0 * (1 - dt * 0) + dt * meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j 2 +
        dt * meshTopoSource g ξ T iface B (lakeAtRestState w₀) j 2 = 0 := by
      linear_combination dt * h2
    rw [hnum, zero_div]

/-- **Lake-at-rest well-balanced property (multi-step)**: iterating `meshEulerStep` any number of
times `m : ℕ` preserves the lake-at-rest steady state over arbitrary piecewise-linear topography.
-/
theorem lakeAtRest_wellBalanced_iter {ι : Type*} {g n_f ξ η ε dt : ℝ}
    (hg : 0 < g) (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (hwet : ∀ j v, B ((T j).points v) < w₀) (m : ℕ) :
    (meshEulerStep g n_f ξ η ε dt T iface B)^[m] (lakeAtRestState w₀) = lakeAtRestState w₀ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact lakeAtRest_wellBalanced_step hg hξ T iface B w₀ hbc hdet hwet

/-- **Lake-at-rest well-balanced property (desingularized friction)**: the scheme with the
desingularized friction factor also preserves lake-at-rest states exactly. -/
theorem lakeAtRest_wellBalanced_desing_step {ι : Type*} {g n_f ξ η ε dt : ℝ}
    (hg : 0 < g) (hξ : ξ ≠ 0)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ) (w₀ : ℝ)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨ iface j k = .constSurfaceWall)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (hwet : ∀ j v, B ((T j).points v) < w₀) :
    meshEulerStepDesing g n_f ξ η ε dt T iface B (lakeAtRestState w₀) = lakeAtRestState w₀ := by
  funext j
  have hbal := lakeAtRest_flux_add_topoSource η ε hg hξ T iface B w₀ hbc hdet hwet j
  ext i
  rw [meshEulerStepDesing_apply]
  simp only [lakeAtRestState_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, desingFrictionFactor_zero_discharge]
  match i with
  | 0 =>
    rw [eulerStep_zero, hbal 0]
    simp only [Matrix.cons_val_zero]
    ring
  | 1 =>
    rw [eulerStep_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := hbal 1
    have hnum : 0 * (1 - dt * 0) + dt * meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j 1 +
        dt * meshTopoSource g ξ T iface B (lakeAtRestState w₀) j 1 = 0 := by
      linear_combination dt * h1
    rw [hnum, zero_div]
  | 2 =>
    rw [eulerStep_two]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h2 := hbal 2
    have hnum : 0 * (1 - dt * 0) + dt * meshCellFlux g ξ η ε T iface B (lakeAtRestState w₀) j 2 +
        dt * meshTopoSource g ξ T iface B (lakeAtRestState w₀) j 2 = 0 := by
      linear_combination dt * h2
    rw [hnum, zero_div]

end LakeAtRestWellBalanced

/-! ### 3. Main Theorem: Nontrivial Well-Balanced Property in the `x`-Direction -/

section NontrivialWellBalancedX

/-- Inclined planar bottom topography `B(x, y) = b_c - B₀ * x` sloping downward in the `+x`
direction (`∂_x B = -B₀`, `∂_y B = 0`). -/
noncomputable def slopingBedX (b_c B₀ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := b_c - B₀ * x 0
  linear :=
    { toFun := fun v ↦ -B₀ * v 0
      map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' x v := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/-- Pointwise evaluation formula for `slopingBedX`. -/
@[simp]
theorem slopingBedX_apply (b_c B₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slopingBedX b_c B₀ x = b_c - B₀ * x 0 := by rfl

/-- Nontrivial steady-state cell-average state in the `x`-direction: constant water depth
`h₀ = nontrivialSteadyDepth n_f q₀ B₀`, constant discharge `q_x = q₀`, and `q_y = 0`. -/
noncomputable def nontrivialSteadyXState {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ι → Fin 3 → ℝ :=
  fun j ↦ ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedX b_c B₀ (T j).centroid, q₀, 0]

/-- Pointwise evaluation of `nontrivialSteadyXState`. -/
@[simp]
theorem nontrivialSteadyXState_apply {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : ι) :
    nontrivialSteadyXState n_f q₀ B₀ b_c T j =
      ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedX b_c B₀ (T j).centroid, q₀, 0] := by rfl

private lemma nontrivialSteadyX_meshStencilState {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (j : ι) (k : Fin 3) :
    meshStencilState T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j k =
      ![nontrivialSteadyDepth n_f q₀ B₀ +
          slopingBedX b_c B₀ (meshStencilCentroids T iface j k), q₀, 0] := by
  rw [meshStencilState_def, meshStencilCentroids_def]
  rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
  · simp [hj']
  · rw [hopen]
    simp only [nontrivialSteadyXState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cellTopoAffine_eq_of_affine,
      add_sub_cancel_right]
  · rw [hwall]
    simp only [nontrivialSteadyXState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cellTopoAffine_eq_of_affine, add_sub_cancel_right]

/-- Exact recovery of the unlimited three-centroid gradients on the `x`-direction nontrivial steady
state: `∂W = (-B₀, 0)`, `∂Q_x = (0, 0)`, `∂Q_y = (0, 0)`. -/
theorem nontrivialSteadyX_meshUnlimitedGrad {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshUnlimitedGrad T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 0 = (-B₀, 0) ∧
      meshUnlimitedGrad T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 1 = (0, 0) ∧
      meshUnlimitedGrad T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 2 = (0, 0) := by
  have hst := nontrivialSteadyX_meshStencilState n_f q₀ B₀ b_c T iface hbc j
  refine ⟨?_, ?_, ?_⟩
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_affine
      (a := nontrivialSteadyDepth n_f q₀ B₀ + b_c) (α := -B₀) (β := 0) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    simp only [Matrix.cons_val_zero, slopingBedX_apply]
    ring
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_const (a := q₀) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    rfl
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_const (a := 0) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    rfl

/-- Exact recovery of the Jawahar–Kamath limited gradients on the `x`-direction nontrivial steady
state: `(∂w_j) = (-B₀, 0)`, `(∂q_{x,j}) = (0, 0)`, `(∂q_{y,j}) = (0, 0)`. -/
theorem nontrivialSteadyX_meshLimitedGrad {ι : Type*} {ξ : ℝ} (hξ : ξ ≠ 0)
    (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshLimitedGrad ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 0 = (-B₀, 0) ∧
      meshLimitedGrad ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 1 = (0, 0) ∧
      meshLimitedGrad ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 2 = (0, 0) := by
  have hunl := nontrivialSteadyX_meshUnlimitedGrad n_f q₀ B₀ b_c T iface hbc hdet
  refine ⟨?_, ?_, ?_⟩
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (-B₀, 0)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').1
    · simpa [hopen] using (hunl j).1
    · simpa [hwall] using (hunl j).1
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (0, 0)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').2.1
    · simpa [hopen] using (hunl j).2.1
    · simpa [hwall] using (hunl j).2.1
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (0, 0)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').2.2
    · simpa [hopen] using (hunl j).2.2
    · simp [hwall]

/-- Exactness of the positivity-corrected linear reconstruction on the `x`-direction nontrivial
steady state: `U_j(x) = ![h₀ + B(x), q₀, 0]` everywhere and `U_{jk}(N_{jk}) = U_j(N_{jk})` at
every interface midpoint. -/
theorem nontrivialSteadyX_reconstruct_eq {ι : Type*} {ξ n_f q₀ B₀ : ℝ}
    (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (j : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    meshReconstructState ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j x =
      ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedX b_c B₀ x, q₀, 0] := by
  have hlim := nontrivialSteadyX_meshLimitedGrad hξ n_f q₀ B₀ b_c T iface hbc hdet j
  have hh0 : 0 < nontrivialSteadyDepth n_f q₀ B₀ := nontrivialSteadyDepth_pos hn hq hB
  have hraw : ∀ y, meshRawReconstructW ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) j y =
      nontrivialSteadyDepth n_f q₀ B₀ + slopingBedX b_c B₀ y := by
    intro y
    unfold meshRawReconstructW
    rw [hlim.1]
    simp only [nontrivialSteadyXState_apply, Matrix.cons_val_zero, linearReconstructScalar_apply,
      slopingBedX_apply]
    ring
  have hwrec : meshReconstructW ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) j x =
      nontrivialSteadyDepth n_f q₀ B₀ + slopingBedX b_c B₀ x := by
    unfold meshReconstructW
    rw [positivityCorrectedW_eq_self_of_nonneg (fun v ↦ by
      rw [cellTopoAffine_apply_point, hraw]; linarith)]
    exact hraw x
  unfold meshReconstructState
  rw [hwrec, hlim.2.1, hlim.2.2]
  simp

/-- Vanishing of the central-upwind numerical flux divergence on the `x`-direction constant-depth
steady-state ansatz (`q₀ ≠ 0`, `B₀ > 0`). -/
theorem nontrivialSteadyX_cellFlux_eq_zero {ι : Type*} {g ξ n_f q₀ B₀ : ℝ} (η ε : ℝ)
    (hg : 0 < g) (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshCellFlux g ξ η ε T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) j = 0 := by
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq hB
  have hrec := nontrivialSteadyX_reconstruct_eq hξ hn hq hB b_c T iface hbc hdet
  have huL : ∀ k, meshReconstructState ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) =
      ![h₀ + slopingBedX b_c B₀ (edgeMidpoint (T j) k), q₀, 0] := fun k ↦ hrec j _
  have huR : ∀ k, meshRightInterfaceState ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) j k =
      meshReconstructState ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) := by
    intro k
    unfold meshRightInterfaceState
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simp only [hj', hrec j', huL k, h₀]
    · simp only [hopen]
    · simp only [hwall, huL k, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hbMid : ∀ k, cellTopoAffine T (slopingBedX b_c B₀) j (edgeMidpoint (T j) k) =
      slopingBedX b_c B₀ (edgeMidpoint (T j) k) := by
    intro k; rw [cellTopoAffine_eq_of_affine]
  have hspeed : ∀ k,
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface (slopingBedX b_c B₀)
          (nontrivialSteadyXState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface (slopingBedX b_c B₀)
          (nontrivialSteadyXState n_f q₀ B₀ b_c T) j k)
        (cellTopoAffine T (slopingBedX b_c B₀) j (edgeMidpoint (T j) k))).1 +
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface (slopingBedX b_c B₀)
          (nontrivialSteadyXState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface (slopingBedX b_c B₀)
          (nontrivialSteadyXState n_f q₀ B₀ b_c T) j k)
        (cellTopoAffine T (slopingBedX b_c B₀) j (edgeMidpoint (T j) k))).2 ≠ 0 := by
    intro k
    refine (edgeWaveSpeeds_fst_add_snd_pos hg ?_).ne'
    rw [huL k, hbMid k]
    simpa only [Matrix.cons_val_zero, add_sub_cancel_right] using hh0
  ext i
  unfold meshCellFlux
  refine cuCellFlux_eq_zero_of_const
    (cF := (![q₀, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2, 0] : Fin 3 → ℝ) i)
    (cG := (![0, 0, (g / 2) * h₀ ^ 2] : Fin 3 → ℝ) i) huR hspeed ?_ ?_
  · intro k
    rw [huL k, hbMid k]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  · intro k
    rw [huL k, hbMid k]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp

/-- Exact evaluation of the well-balanced bottom topography source on the `x`-direction
constant-depth steady-state ansatz (`![0, g * B₀ * h₀, 0]`). -/
theorem nontrivialSteadyX_topoSource_eq {ι : Type*} {g ξ n_f q₀ B₀ : ℝ}
    (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshTopoSource g ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j =
      ![0, g * B₀ * nontrivialSteadyDepth n_f q₀ B₀, 0] := by
  have hlim := nontrivialSteadyX_meshLimitedGrad hξ n_f q₀ B₀ b_c T iface hbc hdet j
  have hrec := nontrivialSteadyX_reconstruct_eq hξ hn hq hB b_c T iface hbc hdet j
  have hMid : ∀ k,
      meshReconstructW ξ T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) -
      cellTopoAffine T (slopingBedX b_c B₀) j (edgeMidpoint (T j) k) =
        nontrivialSteadyDepth n_f q₀ B₀ := by
    intro k
    have h0 := congr_fun (hrec (edgeMidpoint (T j) k)) 0
    simp only [meshReconstructState, Matrix.cons_val_zero] at h0
    rw [h0, cellTopoAffine_eq_of_affine]
    ring
  have hBar : nontrivialSteadyXState n_f q₀ B₀ b_c T j 0 -
      cellTopoAffine T (slopingBedX b_c B₀) j (T j).centroid =
      nontrivialSteadyDepth n_f q₀ B₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp
  unfold meshTopoSource
  rw [wbTopoSource_of_const_depth hMid hBar, hlim.1]
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp

/-- **Constant water depth (single step)**: the computed water depth remains constant
(`hBar^{n+1} = h₀`) after one forward-Euler step on the `x`-direction nontrivial steady state. -/
theorem nontrivialSteadyX_step1_depth {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshEulerStep g n_f ξ η ε dt T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 0 =
      nontrivialSteadyXState n_f q₀ B₀ b_c T j 0 := by
  have hflux := nontrivialSteadyX_cellFlux_eq_zero η ε hg hξ hn hq.ne' hB b_c T iface hbc hdet j
  have htopo := nontrivialSteadyX_topoSource_eq (g := g) hξ hn hq.ne' hB b_c T iface hbc hdet j
  rw [meshEulerStep_apply, eulerStep_zero, hflux, htopo]
  simp

/-- **Constant `x`-discharge (single step)**: the computed `x`-discharge remains constant
(`q_{x,j}^{n+1} = q₀`) after one semi-implicit forward-Euler step on the `x`-direction nontrivial
steady state. -/
theorem nontrivialSteadyX_step2_qx {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (hdt : 0 ≤ dt) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshEulerStep g n_f ξ η ε dt T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 1 = q₀ := by
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq.ne' hB
  have hflux := nontrivialSteadyX_cellFlux_eq_zero η ε hg hξ hn hq.ne' hB b_c T iface hbc hdet j
  have htopo := nontrivialSteadyX_topoSource_eq (g := g) hξ hn hq.ne' hB b_c T iface hbc hdet j
  have hBar : nontrivialSteadyXState n_f q₀ B₀ b_c T j 0 -
      cellTopoAffine T (slopingBedX b_c B₀) j (T j).centroid = h₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp [h₀]
  have hden : 1 + dt * frictionFactor g n_f h₀ q₀ 0 ≠ 0 :=
    (one_add_dt_mul_frictionFactor_pos hg.le hdt hh0.le).ne'
  have hbal : g * B₀ * h₀ = 2 * frictionFactor g n_f h₀ q₀ 0 * q₀ := by
    rw [frictionFactor_def]
    have hsqrt : Real.sqrt (q₀ ^ 2 + 0 ^ 2) = q₀ := by
      simp [Real.sqrt_sq hq.le]
    have hr7 : h₀ ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
    have hr10 : B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) = n_f ^ 2 * q₀ ^ 2 := by
      rw [rpow_seven_thirds_mul_self hh0]
      exact nontrivialSteadyDepth_rpow_ten_thirds hn hq.ne' hB
    rw [hsqrt]
    field_simp [hr7]
    calc
      B₀ * h₀ * h₀ ^ ((7 : ℝ) / 3) = B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) := by ring
      _ = n_f ^ 2 * q₀ ^ 2 := hr10
  rw [meshEulerStep_apply, eulerStep_one, hBar, hflux, htopo]
  simp only [nontrivialSteadyXState_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Pi.zero_apply]
  rw [div_eq_iff hden]
  linear_combination dt * hbal

/-- **Zero transverse discharge (single step)**: the transverse discharge remains zero
(`q_{y,j}^{n+1} = 0`) after one semi-implicit forward-Euler step on the `x`-direction nontrivial
steady state. -/
theorem nontrivialSteadyX_step3_qy {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshEulerStep g n_f ξ η ε dt T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) j 2 = 0 := by
  have hflux := nontrivialSteadyX_cellFlux_eq_zero η ε hg hξ hn hq.ne' hB b_c T iface hbc hdet j
  have htopo := nontrivialSteadyX_topoSource_eq (g := g) hξ hn hq.ne' hB b_c T iface hbc hdet j
  rw [meshEulerStep_apply, eulerStep_two, hflux, htopo]
  simp

/-- **Nontrivial well-balanced property (`x`-direction, single step)**: the central-upwind
finite-volume scheme with semi-implicit Manning bed friction and forward-Euler time discretization
preserves the `x`-direction nontrivial steady-state solution (`q₀ > 0`, `B₀ > 0`). -/
theorem nontrivialSteadyX_wellBalanced_step {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (hdt : 0 ≤ dt) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) :
    meshEulerStep g n_f ξ η ε dt T iface (slopingBedX b_c B₀)
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) =
      nontrivialSteadyXState n_f q₀ B₀ b_c T := by
  funext j
  ext i
  match i with
  | 0 => exact nontrivialSteadyX_step1_depth hg hn hξ hq hB b_c T iface hbc hdet j
  | 1 => exact nontrivialSteadyX_step2_qx hg hn hξ hq hB hdt b_c T iface hbc hdet j
  | 2 => exact nontrivialSteadyX_step3_qy hg hn hξ hq hB b_c T iface hbc hdet j

/-- **Nontrivial well-balanced property (`x`-direction, multi-step)**: iterating `meshEulerStep`
any number of times `m : ℕ` preserves the `x`-direction nontrivial steady-state solution exactly.
-/
theorem nontrivialSteadyX_wellBalanced_iter {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (hdt : 0 ≤ dt) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallY)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (m : ℕ) :
    (meshEulerStep g n_f ξ η ε dt T iface (slopingBedX b_c B₀))^[m]
        (nontrivialSteadyXState n_f q₀ B₀ b_c T) =
      nontrivialSteadyXState n_f q₀ B₀ b_c T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact nontrivialSteadyX_wellBalanced_step hg hn hξ hq hB hdt b_c T iface hbc hdet

end NontrivialWellBalancedX

/-! ### 4. Main Theorem: Nontrivial Well-Balanced Property in the `y`-Direction -/

section NontrivialWellBalancedY

/-- Inclined planar bottom topography `B(x, y) = b_c - B₀ * y` sloping downward in the `+y`
direction (`∂_x B = 0`, `∂_y B = -B₀`). -/
noncomputable def slopingBedY (b_c B₀ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := b_c - B₀ * x 1
  linear :=
    { toFun := fun v ↦ -B₀ * v 1
      map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' x v := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/-- Pointwise evaluation formula for `slopingBedY`. -/
@[simp]
theorem slopingBedY_apply (b_c B₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slopingBedY b_c B₀ x = b_c - B₀ * x 1 := by rfl

/-- Nontrivial steady-state cell-average state in the `y`-direction: constant water depth
`h₀ = nontrivialSteadyDepth n_f q₀ B₀`, `q_x = 0`, and constant discharge `q_y = q₀`. -/
noncomputable def nontrivialSteadyYState {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ι → Fin 3 → ℝ :=
  fun j ↦ ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedY b_c B₀ (T j).centroid, 0, q₀]

/-- Pointwise evaluation of `nontrivialSteadyYState`. -/
@[simp]
theorem nontrivialSteadyYState_apply {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : ι) :
    nontrivialSteadyYState n_f q₀ B₀ b_c T j =
      ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedY b_c B₀ (T j).centroid, 0, q₀] := by rfl

private lemma nontrivialSteadyY_meshStencilState {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (j : ι) (k : Fin 3) :
    meshStencilState T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j k =
      ![nontrivialSteadyDepth n_f q₀ B₀ +
          slopingBedY b_c B₀ (meshStencilCentroids T iface j k), 0, q₀] := by
  rw [meshStencilState_def, meshStencilCentroids_def]
  rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
  · simp [hj']
  · rw [hopen]
    simp only [nontrivialSteadyYState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cellTopoAffine_eq_of_affine,
      add_sub_cancel_right]
  · rw [hwall]
    simp only [nontrivialSteadyYState_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, cellTopoAffine_eq_of_affine, add_sub_cancel_right]

private lemma nontrivialSteadyY_meshUnlimitedGrad {ι : Type*} (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshUnlimitedGrad T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 0 = (0, -B₀) ∧
      meshUnlimitedGrad T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 1 = (0, 0) ∧
      meshUnlimitedGrad T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 2 = (0, 0) := by
  have hst := nontrivialSteadyY_meshStencilState n_f q₀ B₀ b_c T iface hbc j
  refine ⟨?_, ?_, ?_⟩
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_affine
      (a := nontrivialSteadyDepth n_f q₀ B₀ + b_c) (α := 0) (β := -B₀) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    simp only [Matrix.cons_val_zero, slopingBedY_apply]
    ring
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_const (a := 0) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    rfl
  · rw [meshUnlimitedGrad_def]
    refine unlimitedGrad_of_const (a := q₀) (hdet j) (fun k ↦ ?_)
    rw [hst k]
    rfl

private lemma nontrivialSteadyY_meshLimitedGrad {ι : Type*} {ξ : ℝ} (hξ : ξ ≠ 0)
    (n_f q₀ B₀ b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshLimitedGrad ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 0 = (0, -B₀) ∧
      meshLimitedGrad ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 1 = (0, 0) ∧
      meshLimitedGrad ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j 2 = (0, 0) := by
  have hunl := nontrivialSteadyY_meshUnlimitedGrad n_f q₀ B₀ b_c T iface hbc hdet
  refine ⟨?_, ?_, ?_⟩
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (0, -B₀)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').1
    · simpa [hopen] using (hunl j).1
    · simpa [hwall] using (hunl j).1
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (0, 0)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').2.1
    · simpa [hopen] using (hunl j).2.1
    · simp [hwall]
  · rw [meshLimitedGrad_def]
    refine limitedGrad_of_eq hξ (g₀ := (0, 0)) (fun k ↦ ?_)
    rw [meshNeighborUnlimitedGrads_def]
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simpa [hj'] using (hunl j').2.2
    · simpa [hopen] using (hunl j).2.2
    · simpa [hwall] using (hunl j).2.2

private lemma nontrivialSteadyY_reconstruct_eq {ι : Type*} {ξ n_f q₀ B₀ : ℝ}
    (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0)
    (j : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    meshReconstructState ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j x =
      ![nontrivialSteadyDepth n_f q₀ B₀ + slopingBedY b_c B₀ x, 0, q₀] := by
  have hlim := nontrivialSteadyY_meshLimitedGrad hξ n_f q₀ B₀ b_c T iface hbc hdet j
  have hh0 : 0 < nontrivialSteadyDepth n_f q₀ B₀ := nontrivialSteadyDepth_pos hn hq hB
  have hraw : ∀ y, meshRawReconstructW ξ T iface (slopingBedY b_c B₀)
      (nontrivialSteadyYState n_f q₀ B₀ b_c T) j y =
      nontrivialSteadyDepth n_f q₀ B₀ + slopingBedY b_c B₀ y := by
    intro y
    unfold meshRawReconstructW
    rw [hlim.1]
    simp only [nontrivialSteadyYState_apply, Matrix.cons_val_zero, linearReconstructScalar_apply,
      slopingBedY_apply]
    ring
  have hwrec : meshReconstructW ξ T iface (slopingBedY b_c B₀)
      (nontrivialSteadyYState n_f q₀ B₀ b_c T) j x =
      nontrivialSteadyDepth n_f q₀ B₀ + slopingBedY b_c B₀ x := by
    unfold meshReconstructW
    rw [positivityCorrectedW_eq_self_of_nonneg (fun v ↦ by
      rw [cellTopoAffine_apply_point, hraw]; linarith)]
    exact hraw x
  unfold meshReconstructState
  rw [hwrec, hlim.2.1, hlim.2.2]
  simp

private lemma nontrivialSteadyY_cellFlux_eq_zero {ι : Type*} {g ξ n_f q₀ B₀ : ℝ} (η ε : ℝ)
    (hg : 0 < g) (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshCellFlux g ξ η ε T iface (slopingBedY b_c B₀)
      (nontrivialSteadyYState n_f q₀ B₀ b_c T) j = 0 := by
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq hB
  have hrec := nontrivialSteadyY_reconstruct_eq hξ hn hq hB b_c T iface hbc hdet
  have huL : ∀ k, meshReconstructState ξ T iface (slopingBedY b_c B₀)
      (nontrivialSteadyYState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) =
      ![h₀ + slopingBedY b_c B₀ (edgeMidpoint (T j) k), 0, q₀] := fun k ↦ hrec j _
  have huR : ∀ k, meshRightInterfaceState ξ T iface (slopingBedY b_c B₀)
      (nontrivialSteadyYState n_f q₀ B₀ b_c T) j k =
      meshReconstructState ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) := by
    intro k
    unfold meshRightInterfaceState
    rcases hbc j k with ⟨j', hj'⟩ | hopen | hwall
    · simp only [hj', hrec j', huL k, h₀]
    · simp only [hopen]
    · simp only [hwall, huL k, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
  have hbMid : ∀ k, cellTopoAffine T (slopingBedY b_c B₀) j (edgeMidpoint (T j) k) =
      slopingBedY b_c B₀ (edgeMidpoint (T j) k) := by
    intro k; rw [cellTopoAffine_eq_of_affine]
  have hspeed : ∀ k,
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface (slopingBedY b_c B₀)
          (nontrivialSteadyYState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface (slopingBedY b_c B₀)
          (nontrivialSteadyYState n_f q₀ B₀ b_c T) j k)
        (cellTopoAffine T (slopingBedY b_c B₀) j (edgeMidpoint (T j) k))).1 +
      (edgeWaveSpeeds g η ε (T j) k
        (meshReconstructState ξ T iface (slopingBedY b_c B₀)
          (nontrivialSteadyYState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k))
        (meshRightInterfaceState ξ T iface (slopingBedY b_c B₀)
          (nontrivialSteadyYState n_f q₀ B₀ b_c T) j k)
        (cellTopoAffine T (slopingBedY b_c B₀) j (edgeMidpoint (T j) k))).2 ≠ 0 := by
    intro k
    refine (edgeWaveSpeeds_fst_add_snd_pos hg ?_).ne'
    rw [huL k, hbMid k]
    simpa only [Matrix.cons_val_zero, add_sub_cancel_right] using hh0
  ext i
  unfold meshCellFlux
  refine cuCellFlux_eq_zero_of_const
    (cF := (![0, (g / 2) * h₀ ^ 2, 0] : Fin 3 → ℝ) i)
    (cG := (![q₀, 0, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2] : Fin 3 → ℝ) i) huR hspeed ?_ ?_
  · intro k
    rw [huL k, hbMid k]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  · intro k
    rw [huL k, hbMid k]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp

private lemma nontrivialSteadyY_topoSource_eq {ι : Type*} {g ξ n_f q₀ B₀ : ℝ}
    (hξ : ξ ≠ 0) (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (j : ι) :
    meshTopoSource g ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j =
      ![0, 0, g * B₀ * nontrivialSteadyDepth n_f q₀ B₀] := by
  have hlim := nontrivialSteadyY_meshLimitedGrad hξ n_f q₀ B₀ b_c T iface hbc hdet j
  have hrec := nontrivialSteadyY_reconstruct_eq hξ hn hq hB b_c T iface hbc hdet j
  have hMid : ∀ k,
      meshReconstructW ξ T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) j (edgeMidpoint (T j) k) -
      cellTopoAffine T (slopingBedY b_c B₀) j (edgeMidpoint (T j) k) =
        nontrivialSteadyDepth n_f q₀ B₀ := by
    intro k
    have h0 := congr_fun (hrec (edgeMidpoint (T j) k)) 0
    simp only [meshReconstructState, Matrix.cons_val_zero] at h0
    rw [h0, cellTopoAffine_eq_of_affine]
    ring
  have hBar : nontrivialSteadyYState n_f q₀ B₀ b_c T j 0 -
      cellTopoAffine T (slopingBedY b_c B₀) j (T j).centroid =
      nontrivialSteadyDepth n_f q₀ B₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp
  unfold meshTopoSource
  rw [wbTopoSource_of_const_depth hMid hBar, hlim.1]
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp

/-- **Nontrivial well-balanced property (`y`-direction, single step)**: the central-upwind
finite-volume scheme with semi-implicit Manning bed friction and forward-Euler time discretization
preserves the `y`-direction nontrivial steady-state solution (`q₀ > 0`, `B₀ > 0`). -/
theorem nontrivialSteadyY_wellBalanced_step {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (hdt : 0 ≤ dt) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) :
    meshEulerStep g n_f ξ η ε dt T iface (slopingBedY b_c B₀)
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) =
      nontrivialSteadyYState n_f q₀ B₀ b_c T := by
  funext j
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq.ne' hB
  have hflux := nontrivialSteadyY_cellFlux_eq_zero η ε hg hξ hn hq.ne' hB b_c T iface hbc hdet j
  have htopo := nontrivialSteadyY_topoSource_eq (g := g) hξ hn hq.ne' hB b_c T iface hbc hdet j
  have hBar : nontrivialSteadyYState n_f q₀ B₀ b_c T j 0 -
      cellTopoAffine T (slopingBedY b_c B₀) j (T j).centroid = h₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp [h₀]
  have hden : 1 + dt * frictionFactor g n_f h₀ 0 q₀ ≠ 0 :=
    (one_add_dt_mul_frictionFactor_pos hg.le hdt hh0.le).ne'
  have hbal : g * B₀ * h₀ = 2 * frictionFactor g n_f h₀ 0 q₀ * q₀ := by
    rw [frictionFactor_def]
    have hsqrt : Real.sqrt (0 ^ 2 + q₀ ^ 2) = q₀ := by
      simp [Real.sqrt_sq hq.le]
    have hr7 : h₀ ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
    have hr10 : B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) = n_f ^ 2 * q₀ ^ 2 := by
      rw [rpow_seven_thirds_mul_self hh0]
      exact nontrivialSteadyDepth_rpow_ten_thirds hn hq.ne' hB
    rw [hsqrt, mul_comm (g * B₀) h₀]
    field_simp [hr7]
    calc
      h₀ * B₀ * h₀ ^ ((7 : ℝ) / 3) = B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) := by ring
      _ = n_f ^ 2 * q₀ ^ 2 := hr10
  ext i
  rw [meshEulerStep_apply]
  match i with
  | 0 =>
    rw [eulerStep_zero, hflux, htopo]
    simp
  | 1 =>
    rw [eulerStep_one, hflux, htopo]
    simp
  | 2 =>
    rw [eulerStep_two, hBar, hflux, htopo]
    simp only [nontrivialSteadyYState_apply, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Pi.zero_apply]
    rw [div_eq_iff hden]
    linear_combination dt * hbal

/-- **Nontrivial well-balanced property (`y`-direction, multi-step)**: iterating `meshEulerStep`
any number of times `m : ℕ` preserves the `y`-direction nontrivial steady-state solution exactly.
-/
theorem nontrivialSteadyY_wellBalanced_iter {ι : Type*} {g n_f ξ η ε dt q₀ B₀ : ℝ}
    (hg : 0 < g) (hn : n_f ≠ 0) (hξ : ξ ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) (hdt : 0 ≤ dt) (b_c : ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (iface : ι → Fin 3 → InterfaceKind ι)
    (hbc : ∀ j k, (∃ j', iface j k = .interior j') ∨
      iface j k = .constDepthOpen ∨ iface j k = .constDepthWallX)
    (hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0) (m : ℕ) :
    (meshEulerStep g n_f ξ η ε dt T iface (slopingBedY b_c B₀))^[m]
        (nontrivialSteadyYState n_f q₀ B₀ b_c T) =
      nontrivialSteadyYState n_f q₀ B₀ b_c T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact nontrivialSteadyY_wellBalanced_step hg hn hξ hq hB hdt b_c T iface hbc hdet

end NontrivialWellBalancedY

end

end Papers.arxiv_2210_01499

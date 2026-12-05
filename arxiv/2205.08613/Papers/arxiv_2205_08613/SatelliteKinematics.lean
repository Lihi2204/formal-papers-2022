module

/- Source paper attribution (adapted work):
   Adapted from: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
   Yuanbo Nie, Ian McInerney, and Paola Falugi, "Fast and accurate method for computing
   non-smooth solutions to constrained control problems", arXiv:2205.08613 (v1),
   https://arxiv.org/abs/2205.08613 (DOI: 10.23919/ECC55457.2022.9838569).
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_08613.LagrangeDiscretization
public import Papers.arxiv_2205_08613.MeshGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mixed-Degree Support Interpolation, Attitude DAE Enforcement, and Mesh Switch Alignment

This module formalizes the mixed-degree state/control Lagrange support interpolation rule from
Section II-B (`Problem/numsol.tex`, line 94) and the three-dimensional rigid-body spacecraft
reorientation kinematics, differential-algebraic unit-quaternion enforcement, and fixed-versus-
flexible mesh switch-alignment analysis from Section IV (`Results/solution1.tex`, lines 1–13, and
`Results/performance2.tex`, line 8) of Nita et al., `arXiv:2205.08613v1`. All results are proved in
standard Lean axioms.

1. **Mixed-degree support interpolation**: for $b \le a$, evaluating `localLagrangePoly τu c i` at
   injective $(a + 1)$-point supports $\tau_x$ and re-interpolating recovers `localLagrangePoly`
   identically on $\mathbb{R}$ (and similarly for `localLagrangeDeriv` when $a \le b + 1$).
2. **Rigid-body inertia ordering, unit quaternions, and torque saturation**: principal inertia
   ordering $0 < I_{zz} < I_{yy} < I_{xx}$ and Euler gyroscopic coupling signs, unit quaternions on
   `EuclideanSpace ℝ (Fin 4)` including single-axis rotations and the $150^\circ = 5\pi/6$ maneuver,
   and convexity/compactness of the $\ell^\infty$ torque box $\|u\|_\infty \le 50$.
3. **ODE versus DAE quaternion norm enforcement**: unit-norm invariance along continuous
   skew-symmetric attitude ODEs $\dot{q} = \frac{1}{2}\Omega(t)q$ (`quaternionOmega`), strict
   interior sub-unit drift $\|\tilde{q}(\xi)\|_2 < 1$ of linear Lagrange interpolants between
   distinct unit quaternions, and horizon-wide unit-norm enforcement whenever an algebraic DAE
   unit-norm residual component vanishes in `integratedResidual`.
4. **Satellite horizon $t_f = 28.630408\,\mathrm{s}$ and switch alignment**: while the $15$-panel
   uniform mesh misses $t_f / 2$ at every node and incurs positive $L^2$ error across a midpoint
   jump, an explicit $15$-panel flexible mesh ($\phi = 1/2$) places $t_7 = t_f / 2$ with strict
   monotonicity and exact panelwise step capture.

## Main declarations

* `Papers.arxiv_2205_08613.localLagrangePoly_eval_poly`,
  `Papers.arxiv_2205_08613.localLagrangePoly_reinterpolate_higher_degree`,
  `Papers.arxiv_2205_08613.localLagrangeDeriv_reinterpolate_higher_degree`.
* `Papers.arxiv_2205_08613.IsOrderedInertia`, `Papers.arxiv_2205_08613.IsUnitQuaternion`,
  `Papers.arxiv_2205_08613.axisAngleQuaternion`,
  `Papers.arxiv_2205_08613.satelliteReorientationAngle`,
  `Papers.arxiv_2205_08613.satelliteTorqueLimit`, `Papers.arxiv_2205_08613.IsTorqueSaturated`.
* `Papers.arxiv_2205_08613.quaternionOmega`,
  `Papers.arxiv_2205_08613.isUnitQuaternion_of_skewSymmetric_ode`,
  `Papers.arxiv_2205_08613.norm_nodalReconstruct_lt_one_of_isUnitQuaternion`,
  `Papers.arxiv_2205_08613.norm_localLagrangePoly_lt_one_on_Ioo`,
  `Papers.arxiv_2205_08613.isUnitQuaternion_of_dae_sq_integratedResidual_eq_zero`,
  `Papers.arxiv_2205_08613.isUnitQuaternion_of_dae_norm_integratedResidual_eq_zero`,
  `Papers.arxiv_2205_08613.satellite_ode_and_dae_unitQuaternion_witness`.
* `Papers.arxiv_2205_08613.satelliteOptimumHorizon`,
  `Papers.arxiv_2205_08613.uniformMesh_satellite_ne_half`,
  `Papers.arxiv_2205_08613.not_exists_uniformMesh_satellite_eq_half`,
  `Papers.arxiv_2205_08613.midpointAlignedMesh`,
  `Papers.arxiv_2205_08613.isFlexibleMesh_midpointAlignedMesh`,
  `Papers.arxiv_2205_08613.isFlexibleMesh_satellite_midpointAlignedMesh`,
  `Papers.arxiv_2205_08613.uniformMesh_satellite_midpoint_panel_error_pos`,
  `Papers.arxiv_2205_08613.piecewiseLagrange_satellite_midpointAlignedMesh_exact_on_Ioo`.

## Source correspondence

* `Problem/numsol.tex`, line 94: `localLagrangePoly_eval_poly`,
  `localLagrangePoly_reinterpolate_higher_degree`,
  `localLagrangeDeriv_reinterpolate_higher_degree`.
* `Results/solution1.tex`, lines 2 and 11: `IsOrderedInertia`,
  `IsOrderedInertia.coupled_roll_accel_gt_single_axis`, `IsUnitQuaternion`, `axisAngleQuaternion`,
  `satelliteReorientationAngle`, `satelliteTorqueLimit`, `IsTorqueSaturated`, `quaternionOmega`,
  `isUnitQuaternion_of_skewSymmetric_ode`, `norm_nodalReconstruct_lt_one_of_isUnitQuaternion`,
  `isUnitQuaternion_of_dae_sq_integratedResidual_eq_zero`,
  `isUnitQuaternion_of_dae_norm_integratedResidual_eq_zero`,
  `satellite_ode_and_dae_unitQuaternion_witness`.
* `Results/solution1.tex`, lines 4, 8, and 13, and `Results/performance2.tex`, line 8:
  `satelliteOptimumHorizon`, `uniformMesh_satellite_ne_half`,
  `not_exists_uniformMesh_satellite_eq_half`, `midpointAlignedMesh`,
  `isFlexibleMesh_midpointAlignedMesh`, `isFlexibleMesh_satellite_midpointAlignedMesh`,
  `uniformMesh_satellite_midpoint_panel_error_pos`,
  `piecewiseLagrange_satellite_midpointAlignedMesh_exact_on_Ioo`.

## Formalization Notes

As established in `MeshGeometry.lean`, `Results/solution1.tex`, line 13 states that for $N = 15$ on
$[0, t_f]$ ($t_f = 28.630408\,\mathrm{s}$), the uniform mesh has a node at $t = t_f / 2$. Since
$15$ is odd, `uniformMesh` misses $t_f / 2$ (`uniformMesh_satellite_ne_half`,
`not_exists_uniformMesh_satellite_eq_half`) and incurs positive $L^2$ jump error on $[t_7, t_8]$
(`uniformMesh_satellite_midpoint_panel_error_pos`), whereas the $\phi = 0.5$ flexible mesh aligns
$t_7 = t_f / 2$ (`isFlexibleMesh_satellite_midpointAlignedMesh`).
-/

@[expose] public section

namespace Papers.arxiv_2205_08613

open scoped Polynomial InnerProductSpace

/-! ### Mixed-Degree State and Control Support Interpolation -/

private lemma natDegree_lagrange_basis_le {b : ℕ} (ξ : Fin (b + 1) → ℝ) (j : Fin (b + 1)) :
    (Lagrange.basis Finset.univ ξ j).natDegree ≤ b := by
  rw [Lagrange.basis]
  calc (∏ k ∈ Finset.univ.erase j, Lagrange.basisDivisor (ξ j) (ξ k)).natDegree
      ≤ ∑ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (ξ j) (ξ k)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
        gcongr with k; rw [Lagrange.basisDivisor]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    _ = b := by simp

/-- Evaluating `localLagrangePoly τu c i` from nodal samples of `p : ℝ[X]` (`p.degree ≤ b`) on
injective supports `τu i` reproduces `p.eval r` everywhere (including at higher-degree supports). -/
theorem localLagrangePoly_eval_poly {N b : ℕ} {τu : Fin N → Fin (b + 1) → ℝ}
    {c : Fin N → Fin (b + 1) → ℝ} {i : Fin N} (hτu : Function.Injective (τu i))
    {p : ℝ[X]} (hp : p.degree ≤ b) (hc : ∀ j : Fin (b + 1), c i j = p.eval (τu i j)) (r : ℝ) :
    localLagrangePoly τu c i r = p.eval r := by
  rw [localLagrangePoly_eq_nodalReconstruct, show c i = fun j ↦ p.eval (τu i j) from funext hc]
  exact Lagrange.nodalReconstruct_eval_poly hτu (Polynomial.natDegree_le_iff_degree_le.mpr hp) r

/-- **Mixed-degree support re-interpolation**: for `b ≤ a` and injective higher-degree supports
`τx i`, evaluating `localLagrangePoly τu c i` at `τx i k` and re-interpolating on `τx i` recovers
`localLagrangePoly τu c i` identically across `ℝ`. -/
theorem localLagrangePoly_reinterpolate_higher_degree {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N a b : ℕ} (hb : b ≤ a) (τx : Fin N → Fin (a + 1) → ℝ) (τu : Fin N → Fin (b + 1) → ℝ)
    (c : Fin N → Fin (b + 1) → E) {i : Fin N} (hτx : Function.Injective (τx i)) (r : ℝ) :
    localLagrangePoly τx (fun i' k ↦ localLagrangePoly τu c i' (τx i' k)) i r =
      localLagrangePoly τu c i r := by
  rw [localLagrangePoly_apply, localLagrangePoly_apply]
  simp_rw [localLagrangePoly_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  have hrec := Lagrange.nodalReconstruct_eval_poly hτx
    ((natDegree_lagrange_basis_le (τu i) j).trans hb) r
  rw [Lagrange.nodalReconstruct_apply] at hrec; simpa only [smul_eq_mul] using hrec

/-- When `a ≤ b + 1`, evaluating the differentiated state polynomial `localLagrangeDeriv τx s i` at
injective supports `τu i` and re-interpolating recovers `localLagrangeDeriv τx s i` on `ℝ`. -/
theorem localLagrangeDeriv_reinterpolate_higher_degree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N a b : ℕ} (ha : a ≤ b + 1)
    (τx : Fin N → Fin (a + 1) → ℝ) (τu : Fin N → Fin (b + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → E) {i : Fin N} (hτu : Function.Injective (τu i)) (r : ℝ) :
    localLagrangePoly τu (fun i' k ↦ localLagrangeDeriv τx s i' (τu i' k)) i r =
      localLagrangeDeriv τx s i r := by
  rw [localLagrangePoly_apply, localLagrangeDeriv_apply]
  simp_rw [localLagrangeDeriv_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  have hdeg : (Lagrange.basis Finset.univ (τx i) j).derivative.natDegree ≤ b := by
    have h1 := Polynomial.natDegree_derivative_le (Lagrange.basis Finset.univ (τx i) j)
    have h2 := natDegree_lagrange_basis_le (τx i) j; omega
  have hrec := Lagrange.nodalReconstruct_eval_poly hτu hdeg r
  rw [Lagrange.nodalReconstruct_apply] at hrec; simpa only [smul_eq_mul] using hrec

/-! ### Rigid-Body Principal Inertia Ordering, Unit Quaternions, and Torque Saturation -/

/-- Strict ordering $0 < I_{zz} < I_{yy} < I_{xx}$ of 3D rigid-body principal moments of inertia. -/
def IsOrderedInertia (Ixx Iyy Izz : ℝ) : Prop := 0 < Izz ∧ Izz < Iyy ∧ Iyy < Ixx

/-- Definitional unfolding of `IsOrderedInertia`. -/
theorem isOrderedInertia_def (Ixx Iyy Izz : ℝ) :
    IsOrderedInertia Ixx Iyy Izz = (0 < Izz ∧ Izz < Iyy ∧ Iyy < Ixx) := rfl

@[simp, grind =]
theorem isOrderedInertia_iff {Ixx Iyy Izz : ℝ} :
    IsOrderedInertia Ixx Iyy Izz ↔ 0 < Izz ∧ Izz < Iyy ∧ Iyy < Ixx := Iff.rfl

/-- Positivity of $I_{zz}$ under `IsOrderedInertia`. -/
theorem IsOrderedInertia.Izz_pos {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) : 0 < Izz :=
  h.1

/-- Positivity of $I_{yy}$ under `IsOrderedInertia`. -/
theorem IsOrderedInertia.Iyy_pos {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) : 0 < Iyy :=
  h.1.trans h.2.1

/-- Positivity of $I_{xx}$ under `IsOrderedInertia`. -/
theorem IsOrderedInertia.Ixx_pos {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) : 0 < Ixx :=
  h.Iyy_pos.trans h.2.2

/-- Negative roll-coupling inertia difference $I_{zz} - I_{yy} < 0$. -/
theorem IsOrderedInertia.Izz_sub_Iyy_neg {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) :
    Izz - Iyy < 0 := sub_neg.mpr h.2.1

/-- Positive pitch-coupling inertia difference $0 < I_{xx} - I_{zz}$. -/
theorem IsOrderedInertia.Ixx_sub_Izz_pos {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) :
    0 < Ixx - Izz := sub_pos.mpr (h.2.1.trans h.2.2)

/-- Negative yaw-coupling inertia difference $I_{yy} - I_{xx} < 0$. -/
theorem IsOrderedInertia.Iyy_sub_Ixx_neg {Ixx Iyy Izz : ℝ} (h : IsOrderedInertia Ixx Iyy Izz) :
    Iyy - Ixx < 0 := sub_neg.mpr h.2.2

/-- **Gyroscopic roll-acceleration synergy**: under `IsOrderedInertia`, coupled rates with
$\omega_2\omega_3 > 0$ strictly increase Euler roll angular acceleration
$(u_1 + (I_{yy} - I_{zz})\omega_2\omega_3)/I_{xx}$ above $u_1 / I_{xx}$. -/
theorem IsOrderedInertia.coupled_roll_accel_gt_single_axis {Ixx Iyy Izz : ℝ}
    (h : IsOrderedInertia Ixx Iyy Izz) (u₁ : ℝ) {ω₂ ω₃ : ℝ} (hω : 0 < ω₂ * ω₃) :
    u₁ / Ixx < (u₁ + (Iyy - Izz) * (ω₂ * ω₃)) / Ixx :=
  div_lt_div_of_pos_right (lt_add_of_pos_right u₁ (mul_pos (sub_pos.mpr h.2.1) hω)) h.Ixx_pos

/-- Concrete non-degenerate ordered principal inertia triple $(3, 2, 1)$. -/
theorem isOrderedInertia_three_two_one : IsOrderedInertia 3 2 1 := by
  rw [isOrderedInertia_iff]; norm_num

/-- Euclidean unit-magnitude attitude quaternion constraint $\|q\|_2 = 1$ on $\mathbb{R}^4$. -/
def IsUnitQuaternion (q : EuclideanSpace ℝ (Fin 4)) : Prop := ‖q‖ = 1

/-- Definitional unfolding of `IsUnitQuaternion`. -/
theorem isUnitQuaternion_def (q : EuclideanSpace ℝ (Fin 4)) : IsUnitQuaternion q = (‖q‖ = 1) := rfl

@[simp, grind =]
theorem isUnitQuaternion_iff {q : EuclideanSpace ℝ (Fin 4)} : IsUnitQuaternion q ↔ ‖q‖ = 1 :=
  Iff.rfl

/-- Coordinate sum-of-squares characterization $\sum_{k=0}^3 q_k^2 = 1$ of `IsUnitQuaternion`. -/
theorem isUnitQuaternion_iff_sum_sq {q : EuclideanSpace ℝ (Fin 4)} :
    IsUnitQuaternion q ↔ ∑ k : Fin 4, (q k) ^ 2 = 1 := by
  have hsq : ‖q‖ ^ 2 = ∑ k : Fin 4, (q k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [isUnitQuaternion_iff, ← hsq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact h1
  · linarith [norm_nonneg q]

/-- Equivalence between `IsUnitQuaternion` and membership in `Metric.sphere 0 1`. -/
theorem isUnitQuaternion_iff_mem_sphere {q : EuclideanSpace ℝ (Fin 4)} :
    IsUnitQuaternion q ↔ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  simp [isUnitQuaternion_iff]

/-- Compactness of the unit-quaternion manifold $\{q \in \mathbb{R}^4 \mid \|q\|_2 = 1\}$. -/
theorem isCompact_setOf_isUnitQuaternion :
    IsCompact {q : EuclideanSpace ℝ (Fin 4) | IsUnitQuaternion q} := by
  rw [show {q : EuclideanSpace ℝ (Fin 4) | IsUnitQuaternion q} =
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 from
    Set.ext fun _ ↦ isUnitQuaternion_iff_mem_sphere]
  exact isCompact_sphere 0 1

/-- Single-axis rotation quaternion $[\sin(\theta/2), 0, 0, \cos(\theta/2)] \in \mathbb{R}^4$. -/
noncomputable def axisAngleQuaternion (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![Real.sin (θ / 2), 0, 0, Real.cos (θ / 2)]

/-- Definitional unfolding of `axisAngleQuaternion`. -/
theorem axisAngleQuaternion_def (θ : ℝ) : axisAngleQuaternion θ =
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![Real.sin (θ / 2), 0, 0, Real.cos (θ / 2)] := rfl

@[simp, grind =]
theorem axisAngleQuaternion_apply (θ : ℝ) (k : Fin 4) :
    axisAngleQuaternion θ k = (![Real.sin (θ / 2), 0, 0, Real.cos (θ / 2)] : Fin 4 → ℝ) k := rfl

/-- For every angle $\theta \in \mathbb{R}$, `axisAngleQuaternion θ` is a unit quaternion. -/
theorem isUnitQuaternion_axisAngleQuaternion (θ : ℝ) :
    IsUnitQuaternion (axisAngleQuaternion θ) := by
  rw [isUnitQuaternion_iff_sum_sq, Fin.sum_univ_four]
  simp [axisAngleQuaternion_apply, Real.sin_sq_add_cos_sq]

/-- At $\theta = 0$, `axisAngleQuaternion 0` is the identity quaternion $[0, 0, 0, 1]$. -/
theorem axisAngleQuaternion_zero :
    axisAngleQuaternion 0 = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, 0, 1] := by
  ext k; fin_cases k <;> simp [axisAngleQuaternion_apply]

/-- Target $150^\circ = 5\pi / 6$ spacecraft rest-to-rest reorientation angle. -/
noncomputable def satelliteReorientationAngle : ℝ := 5 * Real.pi / 6

/-- Definitional unfolding of `satelliteReorientationAngle`. -/
theorem satelliteReorientationAngle_def : satelliteReorientationAngle = 5 * Real.pi / 6 := rfl

/-- Unit-norm property of the $150^\circ = 5\pi / 6$ reorientation quaternion. -/
theorem isUnitQuaternion_satelliteReorientation :
    IsUnitQuaternion (axisAngleQuaternion satelliteReorientationAngle) :=
  isUnitQuaternion_axisAngleQuaternion satelliteReorientationAngle

/-- The $150^\circ = 5\pi / 6$ reorientation quaternion differs from `axisAngleQuaternion 0`. -/
theorem axisAngleQuaternion_five_pi_div_six_ne_zero :
    axisAngleQuaternion (5 * Real.pi / 6) ≠ axisAngleQuaternion 0 := fun hEq ↦ by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) hEq
  simp only [axisAngleQuaternion_apply, Matrix.cons_val_zero, zero_div, Real.sin_zero] at h0
  linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < 5 * Real.pi / 6 / 2)
    (by linarith [Real.pi_pos] : 5 * Real.pi / 6 / 2 < Real.pi)]

/-- Maximum control torque bound $u_{\max} = 50\,\mathrm{N\,m}$. -/
def satelliteTorqueLimit : ℝ := 50

/-- Definitional unfolding of `satelliteTorqueLimit`. -/
theorem satelliteTorqueLimit_def : satelliteTorqueLimit = 50 := rfl

/-- Strict positivity of `satelliteTorqueLimit`. -/
theorem satelliteTorqueLimit_pos : 0 < satelliteTorqueLimit := by
  rw [satelliteTorqueLimit_def]; norm_num

/-- Minimum-time satellite reorientation horizon $t_f = 28.630408\,\mathrm{s}$. -/
noncomputable def satelliteOptimumHorizon : ℝ := 28630408 / 1000000

/-- Definitional unfolding of `satelliteOptimumHorizon`. -/
theorem satelliteOptimumHorizon_def : satelliteOptimumHorizon = 28630408 / 1000000 := rfl

/-- Strict positivity of `satelliteOptimumHorizon`. -/
theorem satelliteOptimumHorizon_pos : 0 < satelliteOptimumHorizon := by
  rw [satelliteOptimumHorizon_def]; norm_num

/-- Three-axis $\ell^\infty$ torque saturation $\|u\|_\infty \le u_{\max}$ on `u : Fin 3 → ℝ`. -/
def IsTorqueSaturated (uMax : ℝ) (u : Fin 3 → ℝ) : Prop := ‖u‖ ≤ uMax

/-- Definitional unfolding of `IsTorqueSaturated`. -/
theorem isTorqueSaturated_def (uMax : ℝ) (u : Fin 3 → ℝ) :
    IsTorqueSaturated uMax u = (‖u‖ ≤ uMax) := rfl

@[simp, grind =]
theorem isTorqueSaturated_iff {uMax : ℝ} {u : Fin 3 → ℝ} :
    IsTorqueSaturated uMax u ↔ ‖u‖ ≤ uMax := Iff.rfl

/-- Coordinatewise equivalence $\|u\|_\infty \le u_{\max} \iff \forall k, |u_k| \le u_{\max}$ for
$u_{\max} \ge 0$. -/
theorem isTorqueSaturated_iff_forall_abs_le {uMax : ℝ} (hu : 0 ≤ uMax) (u : Fin 3 → ℝ) :
    IsTorqueSaturated uMax u ↔ ∀ k : Fin 3, |u k| ≤ uMax := by
  rw [isTorqueSaturated_iff, pi_norm_le_iff_of_nonneg hu]; simp only [Real.norm_eq_abs]

/-- Specialization of `IsTorqueSaturated` at `satelliteTorqueLimit = 50`. -/
theorem isTorqueSaturated_satellite_iff (u : Fin 3 → ℝ) :
    IsTorqueSaturated satelliteTorqueLimit u ↔ ∀ k : Fin 3, |u k| ≤ 50 := by
  rw [isTorqueSaturated_iff_forall_abs_le satelliteTorqueLimit_pos.le, satelliteTorqueLimit_def]

/-- Convexity of the torque box $\{u \in \mathbb{R}^3 \mid \|u\|_\infty \le u_{\max}\}$. -/
theorem convex_setOf_isTorqueSaturated (uMax : ℝ) :
    Convex ℝ {u : Fin 3 → ℝ | IsTorqueSaturated uMax u} := by
  rw [show {u : Fin 3 → ℝ | IsTorqueSaturated uMax u} = Metric.closedBall 0 uMax by
    ext u; simp [isTorqueSaturated_iff]]
  exact convex_closedBall 0 uMax

/-- Compactness of the torque box $\{u \in \mathbb{R}^3 \mid \|u\|_\infty \le u_{\max}\}$. -/
theorem isCompact_setOf_isTorqueSaturated (uMax : ℝ) :
    IsCompact {u : Fin 3 → ℝ | IsTorqueSaturated uMax u} := by
  rw [show {u : Fin 3 → ℝ | IsTorqueSaturated uMax u} = Metric.closedBall 0 uMax by
    ext u; simp [isTorqueSaturated_iff]]
  exact isCompact_closedBall 0 uMax

/-! ### ODE vs. DAE Quaternion Magnitude Enforcement -/

/-- Three-dimensional rigid-body skew-symmetric quaternion rate operator $\Omega(\omega)q$ on
`EuclideanSpace ℝ (Fin 4)` for body angular velocity $\omega : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
noncomputable def quaternionOmega (ω : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![ω 2 * q 1 - ω 1 * q 2 + ω 0 * q 3, -ω 2 * q 0 + ω 0 * q 2 + ω 1 * q 3,
      ω 1 * q 0 - ω 0 * q 1 + ω 2 * q 3, -ω 0 * q 0 - ω 1 * q 1 - ω 2 * q 2]

/-- Definitional unfolding of `quaternionOmega`. -/
theorem quaternionOmega_def (ω : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    quaternionOmega ω q = (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![ω 2 * q 1 - ω 1 * q 2 + ω 0 * q 3, -ω 2 * q 0 + ω 0 * q 2 + ω 1 * q 3,
        ω 1 * q 0 - ω 0 * q 1 + ω 2 * q 3, -ω 0 * q 0 - ω 1 * q 1 - ω 2 * q 2] := rfl

@[simp, grind =]
theorem quaternionOmega_apply (ω : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    quaternionOmega ω q k =
      (![ω 2 * q 1 - ω 1 * q 2 + ω 0 * q 3, -ω 2 * q 0 + ω 0 * q 2 + ω 1 * q 3,
        ω 1 * q 0 - ω 0 * q 1 + ω 2 * q 3, -ω 0 * q 0 - ω 1 * q 1 - ω 2 * q 2] : Fin 4 → ℝ) k :=
  rfl

/-- Pointwise orthogonality $\langle \Omega(\omega)q, q\rangle = 0$ for all $\omega$ and $q$. -/
theorem inner_quaternionOmega_self (ω : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    ⟪quaternionOmega ω q, q⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [quaternionOmega_apply]; ring

/-- **Continuous-time skew-symmetric ODE norm invariance**: any differentiable trajectory `q` on
`[t₀, tf]` (`t₀ ≤ tf`) solving $\dot{q}(t) = \frac{1}{2}\Omega_t q$ with
$\langle \Omega_t v, v\rangle = 0$ and `IsUnitQuaternion (q t₀)` satisfies `IsUnitQuaternion (q t)`
for all `t ∈ [t₀, tf]`. -/
theorem isUnitQuaternion_of_skewSymmetric_ode {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {Ω : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hskew : ∀ t ∈ Set.Icc t₀ tf, ∀ v, ⟪Ω t v, v⟫_ℝ = 0)
    {q : ℝ → EuclideanSpace ℝ (Fin 4)} (hq_diff : DifferentiableOn ℝ q (Set.Icc t₀ tf))
    (hq_ode : ∀ t ∈ Set.Icc t₀ tf, derivWithin q (Set.Icc t₀ tf) t = (1 / 2 : ℝ) • Ω t (q t))
    (hq₀ : IsUnitQuaternion (q t₀)) :
    ∀ t ∈ Set.Icc t₀ tf, IsUnitQuaternion (q t) := by
  have hg_deriv : ∀ x ∈ Set.Icc t₀ tf,
      HasDerivWithinAt (fun s ↦ ⟪q s, q s⟫_ℝ) 0 (Set.Icc t₀ tf) x := fun x hx ↦ by
    have hdq : HasDerivWithinAt q ((1 / 2 : ℝ) • Ω x (q x)) (Set.Icc t₀ tf) x :=
      hq_ode x hx ▸ (hq_diff x hx).hasDerivWithinAt
    have hzero : ⟪q x, (1 / 2 : ℝ) • Ω x (q x)⟫_ℝ + ⟪(1 / 2 : ℝ) • Ω x (q x), q x⟫_ℝ = 0 := by
      rw [real_inner_comm _ (q x), real_inner_smul_left, hskew x hx (q x)]; ring
    simpa only [hzero] using hdq.inner ℝ hdq
  intro t ht_mem
  have hle := (convex_Icc t₀ tf).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    (fun _ _ ↦ le_rfl) (Set.left_mem_Icc.mpr ht) ht_mem
  rw [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hsq : ‖q t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hle, real_inner_self_eq_norm_sq, hq₀, one_pow]
  rw [isUnitQuaternion_iff]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (q t)]

/-- Specialization of `isUnitQuaternion_of_skewSymmetric_ode` to $\Omega(\omega(t))$. -/
theorem isUnitQuaternion_of_quaternionOmega_ode {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (ω : ℝ → Fin 3 → ℝ) {q : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hq_diff : DifferentiableOn ℝ q (Set.Icc t₀ tf))
    (hq_ode : ∀ t ∈ Set.Icc t₀ tf,
      derivWithin q (Set.Icc t₀ tf) t = (1 / 2 : ℝ) • quaternionOmega (ω t) (q t))
    (hq₀ : IsUnitQuaternion (q t₀)) :
    ∀ t ∈ Set.Icc t₀ tf, IsUnitQuaternion (q t) :=
  isUnitQuaternion_of_skewSymmetric_ode ht (fun t _ v ↦ inner_quaternionOmega_self (ω t) v)
    hq_diff hq_ode hq₀

/-- Linear Lagrange reconstruction on `![0, 1]` equals `(1 - ξ) • v₀ + ξ • v₁`. -/
theorem nodalReconstruct_pair_zero_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v₀ v₁ : E) (ξ : ℝ) :
    Lagrange.nodalReconstruct ![0, 1] ![v₀, v₁] ξ = (1 - ξ) • v₀ + ξ • v₁ := by
  rw [Lagrange.nodalReconstruct_apply, Fin.sum_univ_two]
  have hb0 : (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 0).eval ξ = 1 - ξ := by
    have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor]; simp
  have hb1 : (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 1).eval ξ = ξ := by
    have herase : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor]; simp
  rw [hb0, hb1]; simp

/-- Exact norm-deficit identity $\|(1 - \xi)q_0 + \xi q_1\|_2^2 = 1 - \xi(1 - \xi)\|q_0 - q_1\|_2^2$
for unit quaternions $q_0, q_1$. -/
theorem norm_sq_affine_comb_unitQuaternion {q₀ q₁ : EuclideanSpace ℝ (Fin 4)}
    (hq₀ : IsUnitQuaternion q₀) (hq₁ : IsUnitQuaternion q₁) (ξ : ℝ) :
    ‖(1 - ξ) • q₀ + ξ • q₁‖ ^ 2 = 1 - ξ * (1 - ξ) * ‖q₀ - q₁‖ ^ 2 := by
  have h0 : ⟪q₀, q₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq₀, one_pow]
  have h1 : ⟪q₁, q₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq₁, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (q₀ - q₁)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm q₁ q₀, h0, h1]; ring

/-- **Polynomial interpolation unit-norm drift**: between distinct unit quaternions $q_0 \ne q_1$,
the linear Lagrange interpolant on `![0, 1]` has strictly sub-unit norm $\|\tilde{q}(\xi)\|_2 < 1$
at every interior point $\xi \in (0, 1)$. -/
theorem norm_nodalReconstruct_lt_one_of_isUnitQuaternion {q₀ q₁ : EuclideanSpace ℝ (Fin 4)}
    (hq₀ : IsUnitQuaternion q₀) (hq₁ : IsUnitQuaternion q₁) (hne : q₀ ≠ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖Lagrange.nodalReconstruct ![0, 1] ![q₀, q₁] ξ‖ < 1 := by
  rw [nodalReconstruct_pair_zero_one]
  have hprod_pos : 0 < ξ * (1 - ξ) * ‖q₀ - q₁‖ ^ 2 :=
    mul_pos (mul_pos hξ.1 (sub_pos.mpr hξ.2)) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  have hsq_lt : ‖(1 - ξ) • q₀ + ξ • q₁‖ ^ 2 < 1 := by
    rw [norm_sq_affine_comb_unitQuaternion hq₀ hq₁ ξ]; linarith
  nlinarith [norm_nonneg ((1 - ξ) • q₀ + ξ • q₁)]

/-- Panel-scaled unit-norm drift: on $[t_i, t_{i+1}]$ ($t_i < t_{i+1}$) with boundary supports,
linear `localLagrangePoly` between distinct unit quaternions satisfies $\|\tilde{q}_i(r)\|_2 < 1$
for all $r \in (t_i, t_{i+1})$. -/
theorem norm_localLagrangePoly_lt_one_on_Ioo {N : ℕ} {t : Fin (N + 1) → ℝ}
    {τ : Fin N → Fin 2 → ℝ} {coeff : Fin N → Fin 2 → EuclideanSpace ℝ (Fin 4)}
    {i : Fin N} (hti : t i.castSucc < t i.succ) (hb : HasBoundarySupports t τ)
    (hq₀ : IsUnitQuaternion (coeff i 0)) (hq₁ : IsUnitQuaternion (coeff i 1))
    (hne : coeff i 0 ≠ coeff i 1) {r : ℝ} (hr : r ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    ‖localLagrangePoly τ coeff i r‖ < 1 := by
  set dt : ℝ := t i.succ - t i.castSucc
  have hdt_pos : 0 < dt := sub_pos.mpr hti
  set ξ : ℝ := (r - t i.castSucc) / dt
  have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hr.1) hdt_pos, (div_lt_one hdt_pos).mpr (by linarith [hr.2])⟩
  have hτ_eq : τ i = fun k : Fin 2 ↦ t i.castSucc + dt * (![0, 1] : Fin 2 → ℝ) k := by
    ext k; fin_cases k
    · simpa [dt] using (hb i).1
    · simpa [Fin.last, dt] using (hb i).2
  have hr_eq : r = t i.castSucc + dt * ξ := by dsimp [ξ]; rw [mul_div_cancel₀ _ hdt_pos.ne']; ring
  have hcoeff_eq : coeff i = ![coeff i 0, coeff i 1] := by ext k; fin_cases k <;> rfl
  rw [localLagrangePoly_eq_nodalReconstruct, hτ_eq, hr_eq,
    Lagrange.nodalReconstruct_affine hdt_pos.ne', hcoeff_eq]
  exact norm_nodalReconstruct_lt_one_of_isUnitQuaternion hq₀ hq₁ hne hξ_mem

private theorem eq_zero_on_Icc_of_continuousOn_ae_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b))
    (hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), g t = 0) :
    ∀ t ∈ Set.Icc a b, g t = 0 := by
  intro t₀ ht₀; by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) (|g t₀| / 2)
    (half_pos (abs_pos.mpr hne))
  set L : ℝ := max a (t₀ - δ / 2); set R : ℝ := min b (t₀ + δ / 2)
  have hLR : L < R := by
    simp only [L, R, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Set.Ioc L R ⊆ Set.Icc a b :=
    fun t ht ↦ ⟨(le_max_left _ _).trans ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have hfalse : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc L R), False := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hae,
      MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht_zero ht_mem
    have hL : t₀ - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht_mem.1
    have hR : t ≤ t₀ + δ / 2 := ht_mem.2.trans (min_le_right _ _)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    have hclose := hδ (hsub ht_mem) hdist
    rw [Real.dist_eq, ht_zero, zero_sub, abs_neg] at hclose; linarith [abs_nonneg (g t₀)]
  rw [MeasureTheory.ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hfalse; linarith

/-- **Direct DAE quadratic residual enforcement**: if component `k` of `F` equals
`‖qProj x‖ ^ 2 - 1` for continuous `qProj`, then `integratedResidual = 0` on `[t₀, tf]`
(`t₀ < tf`, `0 < NF`) forces `IsUnitQuaternion (qProj (xtilde t))` across all of `[t₀, tf]`. -/
theorem isUnitQuaternion_of_dae_sq_integratedResidual_eq_zero {Nx Nu NF : ℕ} {t₀ tf : ℝ}
    (ht : t₀ < tf) (hNF : 0 < NF)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {qProj : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin 4)} (hqProj : Continuous qProj)
    (k : Fin NF) (hdae : ∀ xdot x u t, F xdot x u t k = ‖qProj x‖ ^ 2 - 1)
    {xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)} {utilde : ℝ → Fin Nu → ℝ}
    (hx : ContinuousOn xtilde (Set.Icc t₀ tf))
    (hint : IntervalIntegrable
      (fun t ↦ ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2)
      MeasureTheory.volume t₀ tf)
    (hres : integratedResidual t₀ tf F xtilde utilde = 0) :
    ∀ t ∈ Set.Icc t₀ tf, IsUnitQuaternion (qProj (xtilde t)) := by
  have hae_k : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ tf),
      ‖qProj (xtilde t)‖ ^ 2 - 1 = 0 := by
    filter_upwards [(integratedResidual_eq_zero_iff_ae ht hNF hint).mp hres] with t ht_zero
    simpa [hdae] using congrArg (fun v : EuclideanSpace ℝ (Fin NF) ↦ v k) ht_zero
  have hg_cont : ContinuousOn (fun t ↦ ‖qProj (xtilde t)‖ ^ 2 - 1) (Set.Icc t₀ tf) :=
    ((continuous_norm.comp hqProj).comp_continuousOn hx).pow 2 |>.sub continuousOn_const
  intro t ht_mem
  have hsq : ‖qProj (xtilde t)‖ ^ 2 = 1 :=
    sub_eq_zero.mp (eq_zero_on_Icc_of_continuousOn_ae_zero ht hg_cont hae_k t ht_mem)
  rw [isUnitQuaternion_iff]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (qProj (xtilde t))]

/-- **Direct DAE norm-defect residual enforcement**: if component `k` of `F` equals
`‖qProj x‖ - 1` for continuous `qProj`, then `integratedResidual = 0` on `[t₀, tf]`
(`t₀ < tf`, `0 < NF`) forces `IsUnitQuaternion (qProj (xtilde t))` across all of `[t₀, tf]`. -/
theorem isUnitQuaternion_of_dae_norm_integratedResidual_eq_zero {Nx Nu NF : ℕ} {t₀ tf : ℝ}
    (ht : t₀ < tf) (hNF : 0 < NF)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {qProj : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin 4)} (hqProj : Continuous qProj)
    (k : Fin NF) (hdae : ∀ xdot x u t, F xdot x u t k = ‖qProj x‖ - 1)
    {xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)} {utilde : ℝ → Fin Nu → ℝ}
    (hx : ContinuousOn xtilde (Set.Icc t₀ tf))
    (hint : IntervalIntegrable
      (fun t ↦ ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2)
      MeasureTheory.volume t₀ tf)
    (hres : integratedResidual t₀ tf F xtilde utilde = 0) :
    ∀ t ∈ Set.Icc t₀ tf, IsUnitQuaternion (qProj (xtilde t)) := by
  have hae_k : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ tf), ‖qProj (xtilde t)‖ - 1 = 0 := by
    filter_upwards [(integratedResidual_eq_zero_iff_ae ht hNF hint).mp hres] with t ht_zero
    simpa [hdae] using congrArg (fun v : EuclideanSpace ℝ (Fin NF) ↦ v k) ht_zero
  have hg_cont : ContinuousOn (fun t ↦ ‖qProj (xtilde t)‖ - 1) (Set.Icc t₀ tf) :=
    ((continuous_norm.comp hqProj).comp_continuousOn hx).sub continuousOn_const
  intro t ht_mem; rw [isUnitQuaternion_iff]
  exact sub_eq_zero.mp (eq_zero_on_Icc_of_continuousOn_ae_zero ht hg_cont hae_k t ht_mem)

private theorem hasDerivAt_axisAngleQuaternion (t : ℝ) :
    HasDerivAt axisAngleQuaternion
      ((1 / 2 : ℝ) • quaternionOmega ![1, 0, 0] (axisAngleQuaternion t)) t := by
  let b0 : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 0, 0, 0]
  let b3 : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, 0, 1]
  have heq : axisAngleQuaternion =
      fun s : ℝ ↦ Real.sin (s / 2) • b0 + Real.cos (s / 2) • b3 := by
    ext s k; fin_cases k <;> simp [axisAngleQuaternion_apply, b0, b3]
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) ((1 / 2 : ℝ) * Real.cos (t / 2)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).div_const (2 : ℝ)).sin
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-((1 / 2 : ℝ) * Real.sin (t / 2))) t := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).div_const (2 : ℝ)).cos
  have hcomb : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2) • b0 + Real.cos (s / 2) • b3)
      (((1 / 2 : ℝ) * Real.cos (t / 2)) • b0 + (-((1 / 2 : ℝ) * Real.sin (t / 2))) • b3) t :=
    (hsin.smul_const b0).add (hcos.smul_const b3)
  rw [heq]
  convert hcomb using 1
  ext k
  fin_cases k <;> simp [b0, b3, quaternionOmega_apply]

/-- **Non-degenerate joint ODE and DAE witness**: on `[0, satelliteOptimumHorizon]`, the
single-axis rotation trajectory `axisAngleQuaternion` with unit roll rate `ω = ![1, 0, 0]` solves
the skew-symmetric attitude ODE and vanishes identically in the quadratic DAE unit-norm residual,
maintaining `IsUnitQuaternion` across the entire horizon. -/
theorem satellite_ode_and_dae_unitQuaternion_witness :
    let q : ℝ → EuclideanSpace ℝ (Fin 4) := axisAngleQuaternion
    let ω : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (Fin 3 → ℝ) → ℝ →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ x _ _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![‖x‖ ^ 2 - 1]
    (DifferentiableOn ℝ q (Set.Icc 0 satelliteOptimumHorizon) ∧
      (∀ t ∈ Set.Icc 0 satelliteOptimumHorizon,
        derivWithin q (Set.Icc 0 satelliteOptimumHorizon) t =
          (1 / 2 : ℝ) • quaternionOmega (ω t) (q t)) ∧
      IsUnitQuaternion (q 0) ∧
      ∀ t ∈ Set.Icc 0 satelliteOptimumHorizon, IsUnitQuaternion (q t)) ∧
    (integratedResidual 0 satelliteOptimumHorizon F q ω = 0 ∧
      ∀ t ∈ Set.Icc 0 satelliteOptimumHorizon, IsUnitQuaternion (id (q t))) := by
  intro q ω F
  have hdiff : DifferentiableOn ℝ q (Set.Icc 0 satelliteOptimumHorizon) :=
    fun t _ ↦ (hasDerivAt_axisAngleQuaternion t).differentiableAt.differentiableWithinAt
  have hode : ∀ t ∈ Set.Icc 0 satelliteOptimumHorizon,
      derivWithin q (Set.Icc 0 satelliteOptimumHorizon) t =
        (1 / 2 : ℝ) • quaternionOmega (ω t) (q t) := fun t ht ↦ by
    rw [(hasDerivAt_axisAngleQuaternion t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc satelliteOptimumHorizon_pos t ht)]
  have hunit : ∀ t ∈ Set.Icc 0 satelliteOptimumHorizon, IsUnitQuaternion (q t) :=
    fun t _ ↦ isUnitQuaternion_axisAngleQuaternion t
  have hres : integratedResidual 0 satelliteOptimumHorizon F q ω = 0 := by
    rw [integratedResidual_apply]
    have hzero : ∀ t : ℝ,
        ‖F (derivWithin q (Set.Icc 0 satelliteOptimumHorizon) t) (q t) (ω t) t‖ ^ 2 = 0 := by
      intro t
      have hnorm : ‖q t‖ = 1 := isUnitQuaternion_axisAngleQuaternion t
      have hF : F (derivWithin q (Set.Icc 0 satelliteOptimumHorizon) t) (q t) (ω t) t = 0 := by
        ext k; fin_cases k; simp [F, hnorm]
      simp [hF]
    simp [hzero]
  exact ⟨⟨hdiff, hode, isUnitQuaternion_axisAngleQuaternion 0, hunit⟩, ⟨hres, hunit⟩⟩

/-! ### Satellite Horizon $t_f = 28.630408\,\mathrm{s}$ and Flexible vs. Fixed Switch Alignment -/

/-- None of the $16$ uniform mesh nodes on `[0, satelliteOptimumHorizon]` equals the midpoint
`satelliteOptimumHorizon / 2`. -/
theorem uniformMesh_satellite_ne_half (i : Fin 16) :
    uniformMesh 0 satelliteOptimumHorizon 15 i ≠ satelliteOptimumHorizon / 2 := by
  rw [satelliteOptimumHorizon_def]; exact uniformMesh_fifteen_satellite_ne_half i

/-- Existential reformulation showing no node of the $15$-interval uniform mesh equals
`satelliteOptimumHorizon / 2`. -/
theorem not_exists_uniformMesh_satellite_eq_half :
    ¬ ∃ i : Fin 16, uniformMesh 0 satelliteOptimumHorizon 15 i = satelliteOptimumHorizon / 2 :=
  fun ⟨i, hi⟩ ↦ uniformMesh_satellite_ne_half i hi

/-- Explicit $15$-interval mesh on $[0, t_f]$ placing $7$ equal steps of $t_f / 14$ on
$[0, t_f / 2]$ and $8$ equal steps of $t_f / 16$ on $[t_f / 2, t_f]$. -/
noncomputable def midpointAlignedMesh (tf : ℝ) (k : Fin 16) : ℝ :=
  if k.val ≤ 7 then (k.val : ℝ) * (tf / 14) else tf / 2 + ((k.val : ℝ) - 7) * (tf / 16)

/-- Definitional unfolding of `midpointAlignedMesh`. -/
theorem midpointAlignedMesh_def (tf : ℝ) (k : Fin 16) : midpointAlignedMesh tf k =
    if k.val ≤ 7 then (k.val : ℝ) * (tf / 14) else tf / 2 + ((k.val : ℝ) - 7) * (tf / 16) := rfl

@[simp, grind =]
theorem midpointAlignedMesh_apply (tf : ℝ) (k : Fin 16) : midpointAlignedMesh tf k =
    if k.val ≤ 7 then (k.val : ℝ) * (tf / 14) else tf / 2 + ((k.val : ℝ) - 7) * (tf / 16) := rfl

@[simp high, grind =]
theorem midpointAlignedMesh_zero (tf : ℝ) : midpointAlignedMesh tf 0 = 0 := by
  simp [midpointAlignedMesh_apply]

@[simp high, grind =]
theorem midpointAlignedMesh_last (tf : ℝ) : midpointAlignedMesh tf (Fin.last 15) = tf := by
  rw [midpointAlignedMesh_apply]
  simp only [Fin.val_last, show ¬ (15 ≤ 7) by decide, ↓reduceIte, Nat.cast_ofNat]; ring

@[simp high, grind =]
theorem midpointAlignedMesh_seven (tf : ℝ) : midpointAlignedMesh tf 7 = tf / 2 := by
  rw [midpointAlignedMesh_apply]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, le_refl, ↓reduceIte, Nat.cast_ofNat]
  ring

/-- For $t_f \ge 0$ and $\phi \ge 1 / 14$, `midpointAlignedMesh tf` satisfies
`IsFlexibleMesh 0 tf φ 15`. -/
theorem isFlexibleMesh_midpointAlignedMesh {tf φ : ℝ} (htf : 0 ≤ tf) (hφ : 1 / 14 ≤ φ) :
    IsFlexibleMesh 0 tf φ 15 (midpointAlignedMesh tf) := by
  rw [isFlexibleMesh_iff]
  refine ⟨midpointAlignedMesh_zero tf, midpointAlignedMesh_last tf, fun i ↦ ?_⟩
  rw [Nat.cast_ofNat, sub_zero]
  rcases lt_trichotomy i.val 7 with hlt | heq | hgt
  · have hcs : i.val ≤ 7 := hlt.le
    have hs : i.val + 1 ≤ 7 := hlt
    have hdiff : midpointAlignedMesh tf i.succ - midpointAlignedMesh tf i.castSucc = tf / 14 := by
      rw [midpointAlignedMesh_apply, midpointAlignedMesh_apply]
      simp only [Fin.val_succ, Fin.val_castSucc, hcs, hs, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]; exact ⟨by nlinarith, by nlinarith⟩
  · have hcs : i.castSucc = 7 := by ext; simpa using heq
    have hs : i.succ = 8 := by ext; simp [heq]
    have h8 : midpointAlignedMesh tf 8 = tf / 2 + tf / 16 := by
      rw [midpointAlignedMesh_apply]
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, show ¬ (8 ≤ 7) by decide,
        ↓reduceIte, Nat.cast_ofNat]; ring
    rw [hcs, hs, midpointAlignedMesh_seven, h8]; exact ⟨by nlinarith, by nlinarith⟩
  · have hcs : ¬ (i.val ≤ 7) := not_le.mpr hgt
    have hs : ¬ (i.val + 1 ≤ 7) := by omega
    have hdiff : midpointAlignedMesh tf i.succ - midpointAlignedMesh tf i.castSucc = tf / 16 := by
      rw [midpointAlignedMesh_apply, midpointAlignedMesh_apply]
      simp only [Fin.val_succ, Fin.val_castSucc, hcs, hs, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]; exact ⟨by nlinarith, by nlinarith⟩

/-- **Satellite flexible-mesh midpoint alignment**: at $N = 15$ and $\phi = 1 / 2$,
`midpointAlignedMesh` on `[0, satelliteOptimumHorizon]` satisfies `IsFlexibleMesh` and aligns node
$t_7$ at $t_f / 2$. -/
theorem isFlexibleMesh_satellite_midpointAlignedMesh :
    IsFlexibleMesh 0 satelliteOptimumHorizon (1 / 2) 15
      (midpointAlignedMesh satelliteOptimumHorizon) ∧
    midpointAlignedMesh satelliteOptimumHorizon 7 = satelliteOptimumHorizon / 2 :=
  ⟨isFlexibleMesh_midpointAlignedMesh satelliteOptimumHorizon_pos.le (by norm_num),
    midpointAlignedMesh_seven satelliteOptimumHorizon⟩

/-- Strict monotonicity of the $15$-interval satellite midpoint-aligned flexible mesh. -/
theorem strictMono_satellite_midpointAlignedMesh :
    StrictMono (midpointAlignedMesh satelliteOptimumHorizon) :=
  strictMono_of_isFlexibleMesh (by decide) satelliteOptimumHorizon_pos (by norm_num)
    isFlexibleMesh_satellite_midpointAlignedMesh.1

/-- On the $15$-interval uniform mesh over `[0, satelliteOptimumHorizon]`, every degree-`b` local
Lagrange control on panel $7$ incurs positive $L^2$ error across a jump at $t_f / 2$. -/
theorem uniformMesh_satellite_midpoint_panel_error_pos {Nu b : ℕ}
    {uLeft uRight : Fin Nu → ℝ} (hu : uLeft ≠ uRight)
    (τu : Fin 15 → Fin (b + 1) → ℝ) (c : Fin 15 → Fin (b + 1) → Fin Nu → ℝ) :
    0 < ∫ r in uniformMesh 0 satelliteOptimumHorizon 15 7..
        uniformMesh 0 satelliteOptimumHorizon 15 8,
      ‖(if r < satelliteOptimumHorizon / 2 then uLeft else uRight) -
        localLagrangePoly τu c 7 r‖ ^ 2 := by
  have hmid := uniformMesh_fifteen_half_mem_Ioo satelliteOptimumHorizon_pos
  simp_rw [localLagrangePoly_eq_nodalReconstruct]
  exact integral_norm_step_sub_nodalReconstruct_sq_pos hmid.1 hmid.2 hu (τu 7) (c 7)

/-- On `midpointAlignedMesh satelliteOptimumHorizon`, panel-constant nodal values `uLeft` (`i < 7`)
and `uRight` (`i ≥ 7`) make `piecewiseLagrange` match the midpoint-switching step control on every
open panel `(t_i, t_{i+1})`. -/
theorem piecewiseLagrange_satellite_midpointAlignedMesh_exact_on_Ioo {Nu b : ℕ}
    (uLeft uRight : Fin Nu → ℝ) {τu : Fin 15 → Fin (b + 1) → ℝ}
    (hτu : ∀ i : Fin 15, Function.Injective (τu i)) (i : Fin 15) {r : ℝ}
    (hr : r ∈ Set.Ioo (midpointAlignedMesh satelliteOptimumHorizon i.castSucc)
      (midpointAlignedMesh satelliteOptimumHorizon i.succ)) :
    piecewiseLagrange (Nat.succ_pos 14) (midpointAlignedMesh satelliteOptimumHorizon) τu
        (fun i' _ ↦ if i'.val < 7 then uLeft else uRight) r =
      (if r < satelliteOptimumHorizon / 2 then uLeft else uRight) := by
  have hsm := strictMono_satellite_midpointAlignedMesh
  rw [piecewiseLagrange_eq_local_on_Ioo hsm _ _ i hr, localLagrangePoly_eq_nodalReconstruct,
    Lagrange.nodalReconstruct_const (hτu i)]
  by_cases hi : i.val < 7
  · have hle : i.succ ≤ (7 : Fin 16) := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hr_lt : r < satelliteOptimumHorizon / 2 :=
      hr.2.trans_le ((hsm.monotone hle).trans_eq (midpointAlignedMesh_seven _))
    simp [hi, hr_lt]
  · have hle : (7 : Fin 16) ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hr_gt : satelliteOptimumHorizon / 2 < r :=
      (midpointAlignedMesh_seven _).symm.trans_le (hsm.monotone hle) |>.trans_lt hr.1
    simp [hi, not_lt.mpr hr_gt.le]

end Papers.arxiv_2205_08613

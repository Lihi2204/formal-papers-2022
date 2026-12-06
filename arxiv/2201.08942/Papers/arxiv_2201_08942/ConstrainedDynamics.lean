module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.UdwadiaKalaba
public import Papers.arxiv_2201_08942.ForcedLagrangian
public import Papers.arxiv_2201_08942.HydrodynamicForces

/-!
# Holonomic Surface Constraints and Udwadia–Kalaba Shell Mechanics

Formalization of Section 4 of Mohamed A. Shabara and Ossama Abdelkhalik, *On The Dynamics Of
Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`):
holonomic surface no-deformation constraints, universal rank deficiency of the axisymmetric
constraint Jacobian, Udwadia–Kalaba constraint forces and accelerations, block mass invariance,
and heave-only non-rotating decoupling.

## Main declarations

- **Holonomic surface constraint, Jacobian `A`, & rank deficiency (Eqs. (87), (89))**:
  `surfaceConstraintModalMatrix`, `IsHolonomicSurfaceConstrained`,
  `surfaceInertialPos_eq_undeformed_of_constrained`, `extendedConstraintMatrix`,
  `holonomicJacobianMatrix`, `holonomicJacobianMatrix_eq_extendedConstraintMatrix`,
  `holonomicJacobianMatrix_mulVec_genVelBlockMap`, `holonomicJacobianMatrix_mulVec`,
  `holonomicAccelRhs`, `holonomicAccelRhs_trajectory_eq`,
  `holonomicJacobianMatrix_mulVec_accel_eq_zero`, `not_isUnit_holonomicConstraintGram`.
- **Forced constrained EOM & Udwadia–Kalaba mechanics (Eqs. (88), (90))**:
  `IsForcedConstrainedBuoyEOM`, `partitionExcitationAmp`, `ventedExternalGenForce`,
  `ptoDampingMatrix`, `ptoDamping_in_Dx_iff_external_ptoGenForce`, `buoyConstraintForce`,
  `buoyConstraintForce_eq_udwadiaForce_genMassMatrix`,
  `buoyConstraintForce_eq_modal_udwadiaForce`, `buoyConstrainedAccel`,
  `buoyConstrainedAccel_solves_forcedConstrainedEOM`,
  `buoyConstrainedAccel_heave_nonrotating`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (87) and (89): `surfaceConstraintModalMatrix`, `IsHolonomicSurfaceConstrained`,
  `surfaceInertialPos_eq_undeformed_of_constrained`, `extendedConstraintMatrix`,
  `holonomicJacobianMatrix`, `holonomicJacobianMatrix_eq_extendedConstraintMatrix`,
  `holonomicJacobianMatrix_mulVec_genVelBlockMap`, `holonomicJacobianMatrix_mulVec`,
  `holonomicAccelRhs`, `holonomicAccelRhs_trajectory_eq`,
  `holonomicJacobianMatrix_mulVec_accel_eq_zero`, `not_isUnit_holonomicConstraintGram`.
- Eqs. (88) and (90) and Subsections 4.1–4.2: `IsForcedConstrainedBuoyEOM`,
  `partitionExcitationAmp`, `ventedExternalGenForce`, `ptoDampingMatrix`,
  `ptoDamping_in_Dx_iff_external_ptoGenForce`, `buoyConstraintForce`,
  `buoyConstraintForce_eq_udwadiaForce_genMassMatrix`,
  `buoyConstraintForce_eq_modal_udwadiaForce`, `buoyConstrainedAccel`,
  `buoyConstrainedAccel_solves_forcedConstrainedEOM`,
  `buoyConstrainedAccel_heave_nonrotating`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix
open scoped Matrix MatrixOrder

/-! ### 1. Holonomic Surface Constraint, Jacobian Matrix `A`, and Rank Deficiency -/

section HolonomicSurfaceConstraint

/-- Modal surface constraint matrix $\Phi_c = \Phi_e(\phi_c) \in \mathbb{R}^{3 \times N}$ at
colatitude $\phi_c$. -/
def surfaceConstraintModalMatrix {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) :
    Matrix (Fin 3) (Fin N) ℝ :=
  modalShapeMatrix Ψ_phi Ψ_r φ_c

theorem surfaceConstraintModalMatrix_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) :
    surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c = modalShapeMatrix Ψ_phi Ψ_r φ_c  := by rfl

/-- Holonomic no-deformation shell constraint $\Phi_c \eta = 0$ at colatitude $\phi_c$. -/
def IsHolonomicSurfaceConstrained {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (η : Fin N → ℝ) : Prop :=
  surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ η = 0

theorem isHolonomicSurfaceConstrained_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (η : Fin N → ℝ) :
    IsHolonomicSurfaceConstrained Ψ_phi Ψ_r φ_c η =
      (surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ η = 0)  := by rfl

@[simp, grind =]
theorem isHolonomicSurfaceConstrained_iff {N : ℕ} {Ψ_phi Ψ_r : Fin N → ℝ → ℝ} {φ_c : ℝ}
    {η : Fin N → ℝ} :
    IsHolonomicSurfaceConstrained Ψ_phi Ψ_r φ_c η ↔
      surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ η = 0  := by exact Iff.rfl

/-- At any constrained colatitude $\phi_c$ where `IsHolonomicSurfaceConstrained` holds for
$\eta(t)$, the deformed inertial surface position coincides identically with the undeformed
fixed-shape spherical buoy position. -/
theorem surfaceInertialPos_eq_undeformed_of_constrained {N : ℕ} (r : ℝ)
    (r_sa : ℝ → Fin 3 → ℝ) (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : ℝ → Fin N → ℝ) (φ_c θ t : ℝ)
    (hcon : IsHolonomicSurfaceConstrained Ψ_phi Ψ_r φ_c (η t)) :
    surfaceInertialPos r r_sa C_sa φ_c θ
        (fun φ s ↦ modalMeridionalDisp Ψ_phi (η s) φ)
        (fun φ s ↦ modalRadialDisp Ψ_r (η s) φ) t =
      r_sa t + (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM φ_c θ *ᵥ undeformedSurfVec r) := by
  rw [isHolonomicSurfaceConstrained_iff, surfaceConstraintModalMatrix_def,
    modalShapeMatrix_mulVec] at hcon
  rw [surfaceInertialPos_def, axisymDisp_def, hcon, add_zero]

/-- Extended $3 \times (6 + N)$ holonomic constraint matrix
$\bar{\Phi}_c = \begin{bmatrix} 0 & 0 & \Phi_c \end{bmatrix}$. -/
def extendedConstraintMatrix {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) :
    Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromCols 0 (surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c)

theorem extendedConstraintMatrix_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) :
    extendedConstraintMatrix Ψ_phi Ψ_r φ_c =
      Matrix.fromCols 0 (surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c)  := by rfl

/-- Generalized-coordinate Jacobian constraint matrix $A(\theta) = \bar{\Phi}_c \bar{B}(\theta)$. -/
noncomputable def holonomicJacobianMatrix {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (θ : Fin 3 → ℝ) : Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ :=
  extendedConstraintMatrix Ψ_phi Ψ_r φ_c * genVelBlockMap N θ

theorem holonomicJacobianMatrix_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (θ : Fin 3 → ℝ) :
    holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ =
      extendedConstraintMatrix Ψ_phi Ψ_r φ_c * genVelBlockMap N θ  := by rfl

/-- Because $\bar{\Phi}_c$ vanishes on the translational and Euler-angle blocks and
$\bar{B}(\theta)$ acts as the identity on the modal block, $A(\theta) = \bar{\Phi}_c$ identically
for all $\theta$. -/
@[simp, grind =]
theorem holonomicJacobianMatrix_eq_extendedConstraintMatrix {N : ℕ}
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ) :
    holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ = extendedConstraintMatrix Ψ_phi Ψ_r φ_c := by
  rw [holonomicJacobianMatrix_def, extendedConstraintMatrix_def, genVelBlockMap_def,
    Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]

/-- Transformation of the modal constraint to generalized coordinates via $\bar{\Phi}_c \bar{B}$:
$\bar{\Phi}_c (\bar{B}(\theta) q) = \Phi_c \eta$. -/
theorem holonomicJacobianMatrix_mulVec_genVelBlockMap {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ)
    (φ_c : ℝ) (θ : Fin 3 → ℝ) (q : GeneralizedCoordIdx N → ℝ) :
    extendedConstraintMatrix Ψ_phi Ψ_r φ_c *ᵥ (genVelBlockMap N θ *ᵥ q) =
      surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ fun k ↦ q (Sum.inr k) := by
  rw [Matrix.mulVec_mulVec, ← holonomicJacobianMatrix_def,
    holonomicJacobianMatrix_eq_extendedConstraintMatrix, extendedConstraintMatrix_def]
  have hq : q = Sum.elim (fun i ↦ q (Sum.inl i)) (fun k ↦ q (Sum.inr k)) := by
    ext (i | k) <;> rfl
  conv_lhs => rw [hq]
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]

/-- Action of `extendedConstraintMatrix` on generalized coordinates:
$\bar{\Phi}_c q = \Phi_c \eta$. -/
@[simp, grind =]
theorem extendedConstraintMatrix_mulVec {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (q : GeneralizedCoordIdx N → ℝ) :
    extendedConstraintMatrix Ψ_phi Ψ_r φ_c *ᵥ q =
      surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ fun k ↦ q (Sum.inr k) := by
  rw [extendedConstraintMatrix_def]
  have hq : q = Sum.elim (fun i ↦ q (Sum.inl i)) (fun k ↦ q (Sum.inr k)) := by
    ext (i | k) <;> rfl
  conv_lhs => rw [hq]
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]

/-- Action of `holonomicJacobianMatrix` on generalized coordinates:
$A(\theta) q = \Phi_c \eta$. -/
@[grind =]
theorem holonomicJacobianMatrix_mulVec {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (θ : Fin 3 → ℝ) (q : GeneralizedCoordIdx N → ℝ) :
    holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ *ᵥ q =
      surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ fun k ↦ q (Sum.inr k) := by
  rw [holonomicJacobianMatrix_eq_extendedConstraintMatrix, extendedConstraintMatrix_mulVec]

/-- Second-order holonomic acceleration right-hand side vector
$b = -(\ddot{A} q + 2 \dot{A} \dot{q})$. -/
def holonomicAccelRhs {N : ℕ} (A_ddot A_dot : Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ)
    (q q_dot : GeneralizedCoordIdx N → ℝ) : Fin 3 → ℝ :=
  -(A_ddot *ᵥ q + (2 : ℝ) • (A_dot *ᵥ q_dot))

theorem holonomicAccelRhs_def {N : ℕ} (A_ddot A_dot : Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ)
    (q q_dot : GeneralizedCoordIdx N → ℝ) :
    holonomicAccelRhs A_ddot A_dot q q_dot = -(A_ddot *ᵥ q + (2 : ℝ) • (A_dot *ᵥ q_dot))  := by rfl

@[simp, grind =]
theorem holonomicAccelRhs_zero_derivs {N : ℕ} (q q_dot : GeneralizedCoordIdx N → ℝ) :
    holonomicAccelRhs (0 : Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ) 0 q q_dot = 0 := by
  simp [holonomicAccelRhs_def]

/-- Differentiating any twice-differentiable linear constraint $A(s) q(s) = 0$ yields
$A(t)\ddot{q} = b$ with `b = holonomicAccelRhs A'' (A' t) (q t) (q' t)`. -/
theorem holonomicAccelRhs_trajectory_eq {N : ℕ}
    {A A' : ℝ → Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ}
    {A'' : Matrix (Fin 3) (GeneralizedCoordIdx N) ℝ}
    {q q' : ℝ → GeneralizedCoordIdx N → ℝ} {q'' : GeneralizedCoordIdx N → ℝ} {t : ℝ}
    (hA : ∀ s a idx, HasDerivAt (fun r ↦ A r a idx) (A' s a idx) s)
    (hA' : ∀ a idx, HasDerivAt (fun s ↦ A' s a idx) (A'' a idx) t)
    (hq : ∀ s idx, HasDerivAt (fun r ↦ q r idx) (q' s idx) s)
    (hq' : ∀ idx, HasDerivAt (fun s ↦ q' s idx) (q'' idx) t)
    (hAq : ∀ s, A s *ᵥ q s = 0) :
    A t *ᵥ q'' = holonomicAccelRhs A'' (A' t) (q t) (q' t) :=
  mulVec_second_deriv_eq_neg_of_mulVec_eq_zero hA hA' hq hq' hAq

/-- Along any twice-differentiable trajectory $q(s)$ satisfying the surface constraint
$\Phi_c \eta(s) = 0$, the acceleration satisfies $A(\theta(t))\ddot{q} = 0$ (hence $b = 0$ even
without restricting $\dot{\theta} = 0$, and in particular in heave-only motion). -/
theorem holonomicJacobianMatrix_mulVec_accel_eq_zero {N : ℕ}
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    {q q' : ℝ → GeneralizedCoordIdx N → ℝ} {q'' : GeneralizedCoordIdx N → ℝ} {t : ℝ}
    (hq : ∀ s idx, HasDerivAt (fun r ↦ q r idx) (q' s idx) s)
    (hq' : ∀ idx, HasDerivAt (fun s ↦ q' s idx) (q'' idx) t)
    (hcon : ∀ s, IsHolonomicSurfaceConstrained Ψ_phi Ψ_r φ_c (fun k ↦ q s (Sum.inr k))) :
    holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ *ᵥ q'' = 0 := by
  rw [holonomicJacobianMatrix_eq_extendedConstraintMatrix]
  refine const_mulVec_second_deriv_eq_zero (extendedConstraintMatrix Ψ_phi Ψ_r φ_c) hq hq'
    fun s ↦ ?_
  rw [← holonomicJacobianMatrix_eq_extendedConstraintMatrix Ψ_phi Ψ_r φ_c 0,
    holonomicJacobianMatrix_mulVec]
  exact hcon s

/-- **Universal Rank-Deficiency of the Axisymmetric Surface Constraint**: because the
circumferential row ($a = 1$) of `modalShapeMatrix` vanishes identically by axisymmetry, the
$3 \times 3$ constraint Gram matrix $A(\theta) W A(\theta)^T$ has determinant zero and is never
invertible for any weighting matrix $W$ (necessitating the Moore–Penrose pseudoinverse). -/
theorem not_isUnit_holonomicConstraintGram {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ)
    (θ : Fin 3 → ℝ) (W : Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ) :
    (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ * W *
        (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)ᵀ).det = 0 ∧
      ¬IsUnit (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ * W *
        (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)ᵀ) := by
  let A := holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ
  have hrow1 : ∀ idx : GeneralizedCoordIdx N, A 1 idx = 0 := by
    intro idx
    rw [show A = extendedConstraintMatrix Ψ_phi Ψ_r φ_c from
      holonomicJacobianMatrix_eq_extendedConstraintMatrix _ _ _ _, extendedConstraintMatrix_def]
    rcases idx with (i | k)
    · simp
    · simp [surfaceConstraintModalMatrix_def]
  have hgram_row1 : ∀ j : Fin 3, (A * W * Aᵀ) 1 j = 0 := fun j ↦ by
    simp [Matrix.mul_apply, hrow1]
  have hdet0 : (A * W * Aᵀ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 1 hgram_row1
  exact ⟨hdet0, fun hu ↦ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet0⟩

end HolonomicSurfaceConstraint

/-! ### 2. Forced Constrained Equations of Motion and Udwadia–Kalaba Constraint Force -/

section ForcedConstrainedDynamics

/-- General forced constrained spherical VSB equation of motion:
$\bar{M}(\theta)\ddot{q} + \bar{a} = A(\theta)^T \lambda + Q_{pto} + Q_b + Q_g + Q_e$. -/
def IsForcedConstrainedBuoyEOM {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ) (η : Fin N → ℝ)
    (q_dot q_ddot : GeneralizedCoordIdx N → ℝ) (lam : Fin 3 → ℝ)
    (Q_pto Q_b Q_g Q_e : GeneralizedCoordIdx N → ℝ) : Prop :=
  genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
      genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot =
    (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)ᵀ *ᵥ lam + Q_pto + Q_b + Q_g + Q_e

theorem isForcedConstrainedBuoyEOM_def {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ) (η : Fin N → ℝ)
    (q_dot q_ddot : GeneralizedCoordIdx N → ℝ) (lam : Fin 3 → ℝ)
    (Q_pto Q_b Q_g Q_e : GeneralizedCoordIdx N → ℝ) :
    IsForcedConstrainedBuoyEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee
        Ψ_phi Ψ_r φ_c θ η q_dot q_ddot lam Q_pto Q_b Q_g Q_e =
      (genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
          genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot =
        (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)ᵀ *ᵥ lam + Q_pto + Q_b + Q_g + Q_e)  := by rfl

@[simp, grind =]
theorem isForcedConstrainedBuoyEOM_iff {N : ℕ} {m g : ℝ}
    {J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ}
    {M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    {Ψ_phi Ψ_r : Fin N → ℝ → ℝ} {φ_c : ℝ} {θ : Fin 3 → ℝ} {η : Fin N → ℝ}
    {q_dot q_ddot : GeneralizedCoordIdx N → ℝ} {lam : Fin 3 → ℝ}
    {Q_pto Q_b Q_g Q_e : GeneralizedCoordIdx N → ℝ} :
    IsForcedConstrainedBuoyEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee
        Ψ_phi Ψ_r φ_c θ η q_dot q_ddot lam Q_pto Q_b Q_g Q_e ↔
      genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
          genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot =
        (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)ᵀ *ᵥ lam + Q_pto + Q_b + Q_g + Q_e  :=
  by exact Iff.rfl

/-- Excitation force amplitude $f_{ex,i} = P_{ex} A_i$ on a submerged surface partition of area
$A_i$ under uniform excitation pressure $P_{ex}$. -/
def partitionExcitationAmp (P_ex A_i : ℝ) : ℝ := P_ex * A_i

theorem partitionExcitationAmp_def (P_ex A_i : ℝ) : partitionExcitationAmp P_ex A_i = P_ex * A_i :=
  by rfl

@[simp, grind =]
theorem partitionExcitationAmp_apply (P_ex A_i : ℝ) :
    partitionExcitationAmp P_ex A_i = P_ex * A_i  := by rfl

/-- Total external generalized force $Q = Q_{pto} + Q_{hydro}$ for a vented radiation-free
spherical WEC subject to passive PTO damping and partitioned buoyant + wave-excitation forces. -/
noncomputable def ventedExternalGenForce {p N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ)
    (F_hydro ψ : Fin p → ℝ) (c3 : Fin p → Fin 3 → ℝ) (Φ_e : Fin p → Matrix (Fin 3) (Fin N) ℝ) :
    GeneralizedCoordIdx N → ℝ :=
  ptoGenForce c v_sa + hydroGenForce F_hydro ψ c3 Φ_e

theorem ventedExternalGenForce_def {p N : ℕ} (c : ℝ) (v_sa : Fin 3 → ℝ)
    (F_hydro ψ : Fin p → ℝ) (c3 : Fin p → Fin 3 → ℝ) (Φ_e : Fin p → Matrix (Fin 3) (Fin N) ℝ) :
    ventedExternalGenForce c v_sa F_hydro ψ c3 Φ_e =
      ptoGenForce c v_sa + hydroGenForce F_hydro ψ c3 Φ_e  := by rfl

/-- Translational PTO heave damping matrix $\mathrm{diag}(0, 0, c)$. -/
def ptoDampingMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 0, c]

theorem ptoDampingMatrix_def (c : ℝ) : ptoDampingMatrix c = Matrix.diagonal ![0, 0, c]  := by rfl

private lemma sum_elim_add_cd {α β : Type*} (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ + Sum.elim u₂ v₂ = Sum.elim (u₁ + u₂) (v₁ + v₂) := by
  ext (_ | _) <;> rfl

/-- Equivalence of modeling passive heave PTO damping inside the translational damping matrix
$D_x + \mathrm{diag}(0, 0, c)$ versus as the external generalized force `ptoGenForce c v_sa`. -/
theorem ptoDamping_in_Dx_iff_external_ptoGenForce {N : ℕ} (m g c : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin 3 → ℝ) (η : Fin N → ℝ) (q_dot q_ddot RHS : GeneralizedCoordIdx N → ℝ) :
    genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
        genBiasVec m g J_s J_s_dot (D_x + ptoDampingMatrix c) D_ω M_ee D_ee K_ee θ η q_dot =
          RHS ↔
      genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
          genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot =
        RHS + ptoGenForce c (fun i ↦ q_dot (Sum.inl (Sum.inl i))) := by
  have hdiff : genBiasVec m g J_s J_s_dot (D_x + ptoDampingMatrix c) D_ω M_ee D_ee K_ee θ η
        q_dot =
      genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot -
        ptoGenForce c (fun i ↦ q_dot (Sum.inl (Sum.inl i))) := by
    have hqdot : q_dot = Sum.elim (Sum.elim (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
        (fun i ↦ q_dot (Sum.inl (Sum.inr i)))) (fun k ↦ q_dot (Sum.inr k)) := by
      ext ((i | i) | k) <;> rfl
    rw [genBiasVec_def, genBiasVec_def, ptoGenForce_eq_sumElim]
    conv_lhs => rw [hqdot]
    conv_rhs => arg 1; rw [hqdot]
    simp only [genVelBlockMap_mulVec, genVelBlockMapDeriv_mulVec, systemMassMatrix_mulVec,
      systemDampingMatrix_mulVec, systemRestoringVec_def, sum_elim_add_cd,
      transpose_genVelBlockMap_mulVec]
    ext ((i | i) | k)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec,
        ptoDampingMatrix_def, Matrix.mulVec_diagonal]
      fin_cases i <;> simp; ring
    · simp
    · simp
  rw [hdiff]
  constructor <;> intro h <;> ext idx
  · have hidx := congrFun h idx
    simp only [Pi.add_apply, Pi.sub_apply] at hidx ⊢
    linarith
  · have hidx := congrFun h idx
    simp only [Pi.add_apply, Pi.sub_apply] at hidx ⊢
    linarith

/-- Udwadia–Kalaba generalized constraint force
$Q_c = M^{1/2}(A M^{-1/2})^\dagger (b - A M^{-1}(Q - \bar{a}))$. -/
noncomputable def buoyConstraintForce {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) : GeneralizedCoordIdx N → ℝ :=
  udwadiaForce (systemMassMatrix m J_s M_ee) (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)
    (Q - a_bar) b

theorem buoyConstraintForce_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) :
    buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar b =
      udwadiaForce (systemMassMatrix m J_s M_ee) (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)
        (Q - a_bar) b  := by rfl

/-- **Block Mass Invariance of the VSB Constraint Force**: away from gimbal lock
($\cos\theta_2 \neq 0$), for positive-definite $m > 0, \mathcal{J}_s > 0, M_{ee} > 0$, the
Udwadia–Kalaba constraint force computed from the quasi-velocity mass matrix $M$ equals the
Udwadia–Kalaba constraint force computed from the generalized mass matrix
$\bar{M}(\theta) = \bar{B}(\theta)^T M \bar{B}(\theta)$. -/
theorem buoyConstraintForce_eq_udwadiaForce_genMassMatrix {N : ℕ} {m : ℝ}
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) {θ : Fin 3 → ℝ} (hθ : Real.cos (θ 1) ≠ 0)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) :
    buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar b =
      udwadiaForce (genMassMatrix m J_s M_ee θ) (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)
        (Q - a_bar) b := by
  have hM1 : (Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 J_s).PosDef :=
    posDef_fromBlocks_diagonal (Matrix.PosDef.one.smul hm) hJ
  have hB_inj : Function.Injective (euler321RateToBodyOmega θ).mulVec := fun x y hxy ↦ by
    have hdet : IsUnit (euler321RateToBodyOmega θ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_euler321RateToBodyOmega_iff θ).mpr hθ)
    calc x = ((euler321RateToBodyOmega θ)⁻¹ * euler321RateToBodyOmega θ) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (euler321RateToBodyOmega θ)⁻¹ *ᵥ (euler321RateToBodyOmega θ *ᵥ y) := by
          rw [← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hJ_gen : ((euler321RateToBodyOmega θ)ᵀ * J_s * euler321RateToBodyOmega θ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hJ.conjTranspose_mul_mul_same hB_inj
  have hM1' : (Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
      ((euler321RateToBodyOmega θ)ᵀ * J_s * euler321RateToBodyOmega θ)).PosDef :=
    posDef_fromBlocks_diagonal (Matrix.PosDef.one.smul hm) hJ_gen
  rw [buoyConstraintForce_def, systemMassMatrix_def, genMassMatrix_eq_fromBlocks,
    holonomicJacobianMatrix_eq_extendedConstraintMatrix, extendedConstraintMatrix_def]
  exact udwadiaForce_fromBlocks_fromCols_eq_of_posDef hM1 hM1' hM
    (surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c) (Q - a_bar) b

/-- Modal block reduction of `buoyConstraintForce`: the constraint force vanishes identically on
translational and rotational coordinates and reduces on modal coordinates to the $N \times N$
modal Udwadia–Kalaba force. -/
theorem buoyConstraintForce_eq_modal_udwadiaForce {N : ℕ} {m : ℝ}
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) :
    buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar b =
      Sum.elim (0 : Fin 3 ⊕ Fin 3 → ℝ)
        (udwadiaForce M_ee (surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c)
          (fun k ↦ Q (Sum.inr k) - a_bar (Sum.inr k)) b) := by
  have hM1 : (Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 J_s).PosDef :=
    posDef_fromBlocks_diagonal (Matrix.PosDef.one.smul hm) hJ
  have hsplit : Q - a_bar = Sum.elim (fun i ↦ (Q - a_bar) (Sum.inl i))
      (fun k ↦ Q (Sum.inr k) - a_bar (Sum.inr k)) := by
    ext (i | k) <;> rfl
  rw [buoyConstraintForce_def, systemMassMatrix_def,
    holonomicJacobianMatrix_eq_extendedConstraintMatrix, extendedConstraintMatrix_def, hsplit,
    udwadiaForce_fromBlocks_fromCols hM1 hM]

/-- Constrained generalized acceleration vector $\ddot{q}$ solving the forced constrained spherical
VSB equations of motion under the acceleration constraint $A(\theta)\ddot{q} = b$. -/
noncomputable def buoyConstrainedAccel {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) : GeneralizedCoordIdx N → ℝ :=
  udwadiaAccel (genMassMatrix m J_s M_ee θ) (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)
    (Q - a_bar) b

theorem buoyConstrainedAccel_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) (b : Fin 3 → ℝ) :
    buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar b =
      udwadiaAccel (genMassMatrix m J_s M_ee θ) (holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ)
        (Q - a_bar) b  := by rfl

/-- **Fundamental Udwadia–Kalaba & Gauss Least-Constraint Theorem for the Spherical VSB WEC**:
away from gimbal lock ($\cos\theta_2 \neq 0$) with $m > 0, \mathcal{J}_s > 0, M_{ee} > 0$,
`buoyConstrainedAccel` with $b = 0$:
1. solves the forced constrained equation of motion
   $\bar{M}(\theta)\ddot{q} + \bar{a} = Q_c + Q = A(\theta)^T \lambda + Q$ with both
   `buoyConstraintForce` and explicit Lagrange multiplier $\lambda$,
2. satisfies the holonomic acceleration constraint $\Phi_c \ddot{\eta} = 0$,
3. performs zero virtual work on every admissible virtual velocity ($A(\theta) v = 0$), and
4. uniquely minimizes Gauss's compulsion over all accelerations satisfying $\Phi_c a_\eta = 0$. -/
theorem buoyConstrainedAccel_solves_forcedConstrainedEOM {N : ℕ} {m : ℝ} (g : ℝ)
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} (J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    {M_ee : Matrix (Fin N) (Fin N) ℝ} (D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) {θ : Fin 3 → ℝ} (hθ : Real.cos (θ 1) ≠ 0)
    (η : Fin N → ℝ) (q_dot Q_pto Q_b Q_g Q_e : GeneralizedCoordIdx N → ℝ) :
    let a_bar := genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot
    let Q := Q_pto + Q_b + Q_g + Q_e
    let M_bar := genMassMatrix m J_s M_ee θ
    let A := holonomicJacobianMatrix Ψ_phi Ψ_r φ_c θ
    let q_ddot := buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0
    let lam := udwadiaMultiplier M_bar A (Q - a_bar) 0
    let Q_c := buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0
    M_bar *ᵥ q_ddot + a_bar = Q_c + Q ∧
      IsForcedConstrainedBuoyEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee
        Ψ_phi Ψ_r φ_c θ η q_dot q_ddot lam Q_pto Q_b Q_g Q_e ∧
      surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ (fun k ↦ q_ddot (Sum.inr k)) = 0 ∧
      (∀ v : GeneralizedCoordIdx N → ℝ, A *ᵥ v = 0 → dotProduct v Q_c = 0) ∧
      IsLeast (gaussCompulsion M_bar (Q - a_bar) '' {x | A *ᵥ x = 0})
        (gaussCompulsion M_bar (Q - a_bar) q_ddot) := by
  intro a_bar Q M_bar A q_ddot lam Q_c
  have hMbar : M_bar.PosDef := posDef_genMassMatrix hm hJ hM hθ
  have hQc_eq : Q_c = udwadiaForce M_bar A (Q - a_bar) 0 :=
    buoyConstraintForce_eq_udwadiaForce_genMassMatrix hm hJ hM Ψ_phi Ψ_r φ_c hθ Q a_bar 0
  have hmul : M_bar *ᵥ q_ddot = (Q - a_bar) + udwadiaForce M_bar A (Q - a_bar) 0 :=
    mulVec_udwadiaAccel hMbar A (Q - a_bar) 0
  have heom1 : M_bar *ᵥ q_ddot + a_bar = Q_c + Q := by
    rw [hmul, hQc_eq]
    ext idx; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have heom2 : IsForcedConstrainedBuoyEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee
      Ψ_phi Ψ_r φ_c θ η q_dot q_ddot lam Q_pto Q_b Q_g Q_e := by
    rw [isForcedConstrainedBuoyEOM_iff]
    change M_bar *ᵥ q_ddot + a_bar = Aᵀ *ᵥ lam + Q_pto + Q_b + Q_g + Q_e
    rw [heom1, hQc_eq, udwadiaForce_eq_transpose_mulVec_udwadiaMultiplier hMbar]
    ext idx; simp only [Q, Pi.add_apply]; ring
  have h0_range : (0 : Fin 3 → ℝ) ∈ Set.range A.mulVec := ⟨0, Matrix.mulVec_zero A⟩
  have hcon_A : A *ᵥ q_ddot = 0 := constraint_udwadiaAccel_of_mem_range hMbar (Q - a_bar) h0_range
  have hcon_modal : surfaceConstraintModalMatrix Ψ_phi Ψ_r φ_c *ᵥ
      (fun k ↦ q_ddot (Sum.inr k)) = 0 := by
    simpa only [A, holonomicJacobianMatrix_mulVec] using hcon_A
  have hvirt : ∀ v : GeneralizedCoordIdx N → ℝ, A *ᵥ v = 0 → dotProduct v Q_c = 0 := by
    intro v hv
    rw [hQc_eq]
    exact dotProduct_udwadiaForce_eq_zero_of_mulVec_eq_zero hMbar (Q - a_bar) 0 hv
  exact ⟨heom1, heom2, hcon_modal, hvirt,
    isLeast_gaussCompulsion_udwadiaAccel hMbar A (Q - a_bar) h0_range⟩

/-- **Heave-Only Non-Rotating Acceleration Decoupling**: for $\dot{\theta} = 0$,
$\cos\theta_2 \neq 0$, and $b = 0$, the translational acceleration components of
`buoyConstrainedAccel` equal the exact unconstrained Newton–Euler heave/translational acceleration
$m^{-1}(Q_{\mathrm{trans}} - D_x v_{sa} - m g \hat{e}_3)$, decoupled from the shell constraint. -/
theorem buoyConstrainedAccel_heave_nonrotating {N : ℕ} {m : ℝ} (g : ℝ)
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} (J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    {M_ee : Matrix (Fin N) (Fin N) ℝ} (D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) {θ : Fin 3 → ℝ} (hθ : Real.cos (θ 1) ≠ 0)
    (v_sa : Fin 3 → ℝ) (η η_dot : Fin N → ℝ) (Q : GeneralizedCoordIdx N → ℝ) (i : Fin 3) :
    let q_dot := Sum.elim (Sum.elim v_sa (0 : Fin 3 → ℝ)) η_dot
    let a_bar := genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot
    buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0 (Sum.inl (Sum.inl i)) =
      (Q (Sum.inl (Sum.inl i)) - (D_x *ᵥ v_sa + (m * g) • (![0, 0, 1] : Fin 3 → ℝ)) i) / m := by
  intro q_dot a_bar
  have hQc := buoyConstraintForce_eq_modal_udwadiaForce hm hJ hM Ψ_phi Ψ_r φ_c θ Q a_bar 0
  have heq := (buoyConstrainedAccel_solves_forcedConstrainedEOM g J_s_dot D_x D_ω D_ee K_ee
    hm hJ hM Ψ_phi Ψ_r φ_c hθ η q_dot Q 0 0 0).1
  simp only [add_zero] at heq
  let q_ddot := buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0
  have hi : (genMassMatrix m J_s M_ee θ *ᵥ q_ddot) (Sum.inl (Sum.inl i)) +
      a_bar (Sum.inl (Sum.inl i)) =
      buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0 (Sum.inl (Sum.inl i)) +
        Q (Sum.inl (Sum.inl i)) := congrFun heq (Sum.inl (Sum.inl i))
  have hmass : (genMassMatrix m J_s M_ee θ *ᵥ q_ddot) (Sum.inl (Sum.inl i)) =
      m * q_ddot (Sum.inl (Sum.inl i)) := by
    have hqd : q_ddot = Sum.elim (Sum.elim (fun j ↦ q_ddot (Sum.inl (Sum.inl j)))
        (fun j ↦ q_ddot (Sum.inl (Sum.inr j)))) (fun k ↦ q_ddot (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    have hvec : genMassMatrix m J_s M_ee θ *ᵥ q_ddot =
        Sum.elim (Sum.elim (m • fun j ↦ q_ddot (Sum.inl (Sum.inl j)))
          (((euler321RateToBodyOmega θ)ᵀ * J_s * euler321RateToBodyOmega θ) *ᵥ
            fun j ↦ q_ddot (Sum.inl (Sum.inr j))))
          (M_ee *ᵥ fun k ↦ q_ddot (Sum.inr k)) := by
      rw [genMassMatrix_eq_fromBlocks]
      conv_lhs => rw [hqd]
      simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]
    rw [hvec]; rfl
  have habar_i : a_bar (Sum.inl (Sum.inl i)) =
      (D_x *ᵥ v_sa + (m * g) • (![0, 0, 1] : Fin 3 → ℝ)) i := by
    have habar : a_bar = Sum.elim (Sum.elim (D_x *ᵥ v_sa + (m * g) • (![0, 0, 1] : Fin 3 → ℝ))
        (0 : Fin 3 → ℝ)) (D_ee *ᵥ η_dot + K_ee *ᵥ η) :=
      genBiasVec_of_zero_euler_rate m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ v_sa η η_dot
    rw [habar]; rfl
  have hQc_i : buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r φ_c θ Q a_bar 0 (Sum.inl (Sum.inl i)) =
      0 := by rw [hQc]; rfl
  rw [hmass, habar_i, hQc_i, zero_add] at hi
  change q_ddot (Sum.inl (Sum.inl i)) = _
  rw [eq_div_iff hm.ne']
  linarith

end ForcedConstrainedDynamics

attribute [nolint defsWithUnderscore]
  surfaceConstraintModalMatrix IsHolonomicSurfaceConstrained extendedConstraintMatrix
  holonomicJacobianMatrix holonomicAccelRhs IsForcedConstrainedBuoyEOM
  partitionExcitationAmp ventedExternalGenForce ptoDampingMatrix
  buoyConstraintForce buoyConstrainedAccel

end Papers.arxiv_2201_08942

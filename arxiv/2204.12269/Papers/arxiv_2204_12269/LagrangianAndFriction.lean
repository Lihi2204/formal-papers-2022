module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Ecker, K. Schlacher, M. Schöberl,
   "Observer Design for an Inertia Wheel Pendulum with Static Friction", arXiv:2204.12269 (v1),
   https://arxiv.org/abs/2204.12269, DOI: https://doi.org/10.1016/j.ifacol.2022.09.114. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inertia Wheel Pendulum Lagrangian Mechanics and Static Friction

Formalization of the two-degree-of-freedom Lagrangian mechanics, Euler–Lagrange equations of
motion, reduced three-dimensional non-sticking state-space dynamics, Stribeck static-friction law,
stiction reaction-torque condition, sticking subsystem dynamics, and laboratory demonstrator
parameters for the inertia wheel pendulum of L. Ecker, K. Schlacher, and M. Schöberl,
*Observer Design for an Inertia Wheel Pendulum with Static Friction* (`arXiv:2204.12269v1`).

## Main declarations

- **Two-DOF Lagrangian and mass matrix**: `Papers.arxiv_2204_12269.iwpKineticEnergy`,
  `Papers.arxiv_2204_12269.iwpPotentialEnergy`, `Papers.arxiv_2204_12269.iwpLagrangian`,
  `Papers.arxiv_2204_12269.iwpGeneralizedForce`, `Papers.arxiv_2204_12269.iwpGravityTorque`,
  `Papers.arxiv_2204_12269.iwpMassMatrix`,
  `Papers.arxiv_2204_12269.iwpKineticEnergy_eq_quadraticForm`,
  `Papers.arxiv_2204_12269.isSymm_iwpMassMatrix`,
  `Papers.arxiv_2204_12269.det_iwpMassMatrix`,
  `Papers.arxiv_2204_12269.posDef_iwpMassMatrix`,
  `Papers.arxiv_2204_12269.isUnit_iwpMassMatrix_iff`,
  `Papers.arxiv_2204_12269.iwpReducedInertia`,
  `Papers.arxiv_2204_12269.iwpReducedInertia_pos`,
  `Papers.arxiv_2204_12269.inv_iwpReducedInertia`,
  `Papers.arxiv_2204_12269.one_div_iwpReducedInertia`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_zero_zero`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_zero_one`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_one_zero`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_one_one`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_one_one_eq_inv_reducedInertia`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_mulVec_zero`,
  `Papers.arxiv_2204_12269.inv_iwpMassMatrix_mulVec_one`.
- **Fréchet partial derivatives, Euler–Lagrange derivation, and 3D reduction**:
  `Papers.arxiv_2204_12269.iwpLagrangianVelGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpLagrangian_vel`,
  `Papers.arxiv_2204_12269.iwpLagrangianPosGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpLagrangian_pos`,
  `Papers.arxiv_2204_12269.hasDerivAt_iwpLagrangianVelGrad`,
  `Papers.arxiv_2204_12269.eulerLagrange_iwp_iff_eom`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.iwp_eom_iff_nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.hasDerivAt_iwp_eom_iff_nonAdherent`,
  `Papers.arxiv_2204_12269.eulerLagrange_iwp_iff_hasDerivAt_nonAdherent`.
- **Stribeck friction, stiction condition, and sticking subsystem**:
  `Papers.arxiv_2204_12269.stribeckFriction`, `Papers.arxiv_2204_12269.stribeckFriction_zero`,
  `Papers.arxiv_2204_12269.stribeckFriction_neg`,
  `Papers.arxiv_2204_12269.stribeckFriction_of_pos`,
  `Papers.arxiv_2204_12269.stribeckFriction_of_neg`,
  `Papers.arxiv_2204_12269.abs_stribeckFriction_le`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_nhdsWithin_Ioi_zero`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_nhdsWithin_Iio_zero`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_atTop`,
  `Papers.arxiv_2204_12269.hasDerivAt_stribeckFriction_of_pos`,
  `Papers.arxiv_2204_12269.deriv_stribeckFriction_neg_of_pos`,
  `Papers.arxiv_2204_12269.strictAntiOn_stribeckFriction_Ioi`,
  `Papers.arxiv_2204_12269.stictionReactionTorque`, `Papers.arxiv_2204_12269.IsInStiction`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField_two_eq_zero_iff`,
  `Papers.arxiv_2204_12269.exists_stiction_torque_iff_isInStiction`,
  `Papers.arxiv_2204_12269.stictionLagrangian`,
  `Papers.arxiv_2204_12269.adherentVectorField`,
  `Papers.arxiv_2204_12269.stickingReducedVectorField`,
  `Papers.arxiv_2204_12269.hasDerivAt_stictionLagrangian_vel`,
  `Papers.arxiv_2204_12269.hasDerivAt_stictionLagrangian_pos`,
  `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_stickingReduced`,
  `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_adherent`,
  `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_adherent_zero_wheel`,
  `Papers.arxiv_2204_12269.iwpLagrangian_at_zero_wheel_vel`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField_at_stictionReactionTorque`.
- **Laboratory parameters and stiction inertia comparison**: `Papers.arxiv_2204_12269.labA`,
  `Papers.arxiv_2204_12269.labTheta1`, `Papers.arxiv_2204_12269.labTheta2`,
  `Papers.arxiv_2204_12269.labD1`, `Papers.arxiv_2204_12269.labD2`,
  `Papers.arxiv_2204_12269.labRC`, `Papers.arxiv_2204_12269.labRS`,
  `Papers.arxiv_2204_12269.labW20`, `Papers.arxiv_2204_12269.labSamplingTime`,
  `Papers.arxiv_2204_12269.labRC_lt_labRS`,
  `Papers.arxiv_2204_12269.isInStiction_lab_witness`,
  `Papers.arxiv_2204_12269.nonAdherent_at_stiction_ne_literal_adherent_lab`,
  `Papers.arxiv_2204_12269.iwpLagrangian_zero_wheel_ne_literal_stictionLagrangian_lab`,
  `Papers.arxiv_2204_12269.exists_eulerLagrange_nonEquilibrium_trajectory_witness`.

## Source correspondence

- `ifacconf.tex`, Section 2.1:
  `Papers.arxiv_2204_12269.iwpKineticEnergy`, `Papers.arxiv_2204_12269.iwpPotentialEnergy`,
  `Papers.arxiv_2204_12269.iwpLagrangian`, `Papers.arxiv_2204_12269.iwpGeneralizedForce`,
  `Papers.arxiv_2204_12269.iwpGravityTorque`, `Papers.arxiv_2204_12269.iwpMassMatrix`,
  `Papers.arxiv_2204_12269.iwpReducedInertia`,
  `Papers.arxiv_2204_12269.iwpLagrangianVelGrad`,
  `Papers.arxiv_2204_12269.iwpLagrangianPosGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpLagrangian_vel`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpLagrangian_pos`,
  `Papers.arxiv_2204_12269.eulerLagrange_iwp_iff_eom`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.iwp_eom_iff_nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.hasDerivAt_iwp_eom_iff_nonAdherent`.
- `ifacconf.tex`, Section 2.2 (Stribeck curve,
  , ,
  ): `Papers.arxiv_2204_12269.stribeckFriction`,
  `Papers.arxiv_2204_12269.abs_stribeckFriction_le`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_nhdsWithin_Ioi_zero`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_nhdsWithin_Iio_zero`,
  `Papers.arxiv_2204_12269.tendsto_stribeckFriction_atTop`,
  `Papers.arxiv_2204_12269.deriv_stribeckFriction_neg_of_pos`,
  `Papers.arxiv_2204_12269.strictAntiOn_stribeckFriction_Ioi`,
  `Papers.arxiv_2204_12269.stictionReactionTorque`, `Papers.arxiv_2204_12269.IsInStiction`,
  `Papers.arxiv_2204_12269.exists_stiction_torque_iff_isInStiction`,
  `Papers.arxiv_2204_12269.stictionLagrangian`,
  `Papers.arxiv_2204_12269.adherentVectorField`,
  `Papers.arxiv_2204_12269.stickingReducedVectorField`,
  `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_stickingReduced`,
  `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_adherent`,
  `Papers.arxiv_2204_12269.iwpLagrangian_at_zero_wheel_vel`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField_at_stictionReactionTorque`.
- `ifacconf.tex`, Section 3.1 ($T_a = 5\,\mathrm{ms}$) and
  Section 4.1, Table 1: `Papers.arxiv_2204_12269.labA`,
  `Papers.arxiv_2204_12269.labTheta1`, `Papers.arxiv_2204_12269.labTheta2`,
  `Papers.arxiv_2204_12269.labD1`, `Papers.arxiv_2204_12269.labD2`,
  `Papers.arxiv_2204_12269.labRC`, `Papers.arxiv_2204_12269.labRS`,
  `Papers.arxiv_2204_12269.labW20`, `Papers.arxiv_2204_12269.labSamplingTime`,
  `Papers.arxiv_2204_12269.isInStiction_lab_witness`,
  `Papers.arxiv_2204_12269.nonAdherent_at_stiction_ne_literal_adherent_lab`,
  `Papers.arxiv_2204_12269.iwpLagrangian_zero_wheel_ne_literal_stictionLagrangian_lab`.

## Formalization notes

- **Stiction inertia parameter in  and
  **:
  When the wheel is locked in stiction ($\omega_2 = 0$, $\dot{\omega}_2 = 0$), restricting
  $L = T - V$ to $\dot{\varphi}_2 = 0$ yields combined inertia $\theta_1 + \theta_2$
  (`Papers.arxiv_2204_12269.iwpLagrangian_at_zero_wheel_vel`), and substituting the required
  static reaction torque
  $M_S = \frac{\theta_2}{\theta_1 + \theta_2}(-a \sin \varphi_1 + d_1 \omega_1) + M$
  (`Papers.arxiv_2204_12269.nonAdherentVectorField_two_eq_zero_iff`) into
   gives
  $\dot{\omega}_1 = \frac{1}{\theta_1 + \theta_2}(a \sin \varphi_1 - d_1 \omega_1)$
  (`Papers.arxiv_2204_12269.nonAdherentVectorField_at_stictionReactionTorque`). Equations
   and  instead write $\theta_1$ alone
  (setting $M = M_S = 0$ directly in , an approximation for
  $\theta_2 \ll \theta_1$). Both $\theta = \theta_1$ and $\theta = \theta_1 + \theta_2$ are covered
  via `θ` in `Papers.arxiv_2204_12269.stictionLagrangian`,
  `Papers.arxiv_2204_12269.adherentVectorField`, and
  `Papers.arxiv_2204_12269.stickingReducedVectorField`, with Table 1 witnesses in
  `Papers.arxiv_2204_12269.isInStiction_lab_witness`,
  `Papers.arxiv_2204_12269.nonAdherent_at_stiction_ne_literal_adherent_lab`, and
  `Papers.arxiv_2204_12269.iwpLagrangian_zero_wheel_ne_literal_stictionLagrangian_lab`.
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Matrix Filter Dynamics
open scoped Matrix Topology

/-! ### 1. Two-DOF Lagrangian, Mass Matrix, Euler–Lagrange System, and 3D Reduction -/

section TwoDOFLagrangian

/-- Kinetic energy $T(\dot{q}) = \frac{1}{2}\theta_1 \dot{\varphi}_1^2 +
\frac{1}{2}\theta_2 (\dot{\varphi}_1 + \dot{\varphi}_2)^2$ of the inertia wheel pendulum. -/
noncomputable def iwpKineticEnergy (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * θ₁ * (dq 0) ^ 2 + (1 / 2) * θ₂ * (dq 0 + dq 1) ^ 2

theorem iwpKineticEnergy_def (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    iwpKineticEnergy θ₁ θ₂ dq = (1 / 2) * θ₁ * (dq 0) ^ 2 + (1 / 2) * θ₂ * (dq 0 + dq 1) ^ 2 := rfl
@[simp, grind =] theorem iwpKineticEnergy_zero (θ₁ θ₂ : ℝ) : iwpKineticEnergy θ₁ θ₂ 0 = 0 := by
  simp [iwpKineticEnergy_def]
@[simp, grind =] theorem iwpKineticEnergy_vecCons (θ₁ θ₂ ω₁ ω₂ : ℝ) :
    iwpKineticEnergy θ₁ θ₂ ![ω₁, ω₂] = (1 / 2) * θ₁ * ω₁ ^ 2 + (1 / 2) * θ₂ * (ω₁ + ω₂) ^ 2 := rfl

/-- Gravitational potential energy $V(q) = a \cos(\varphi_1)$ of the inertia wheel pendulum. -/
noncomputable def iwpPotentialEnergy (a : ℝ) (q : Fin 2 → ℝ) : ℝ := a * Real.cos (q 0)

theorem iwpPotentialEnergy_def (a : ℝ) (q : Fin 2 → ℝ) :
    iwpPotentialEnergy a q = a * Real.cos (q 0) := rfl
@[simp, grind =] theorem iwpPotentialEnergy_zero (a : ℝ) : iwpPotentialEnergy a 0 = a := by
  simp [iwpPotentialEnergy_def]
@[simp, grind =] theorem iwpPotentialEnergy_vecCons (a φ₁ φ₂ : ℝ) :
    iwpPotentialEnergy a ![φ₁, φ₂] = a * Real.cos φ₁ := rfl

/-- Lagrangian $L(q, \dot{q}) = T(\dot{q}) - V(q)$ of the two-DOF inertia wheel pendulum. -/
noncomputable def iwpLagrangian (θ₁ θ₂ a : ℝ) (q dq : Fin 2 → ℝ) : ℝ :=
  iwpKineticEnergy θ₁ θ₂ dq - iwpPotentialEnergy a q

theorem iwpLagrangian_def (θ₁ θ₂ a : ℝ) (q dq : Fin 2 → ℝ) :
    iwpLagrangian θ₁ θ₂ a q dq = iwpKineticEnergy θ₁ θ₂ dq - iwpPotentialEnergy a q := rfl
@[simp, grind =] theorem iwpLagrangian_vecCons (θ₁ θ₂ a φ₁ φ₂ ω₁ ω₂ : ℝ) :
    iwpLagrangian θ₁ θ₂ a ![φ₁, φ₂] ![ω₁, ω₂] =
      (1 / 2) * θ₁ * ω₁ ^ 2 + (1 / 2) * θ₂ * (ω₁ + ω₂) ^ 2 - a * Real.cos φ₁ := rfl

/-- Generalized non-conservative forces $Q = [-d_1 \dot{\varphi}_1, -d_2 \dot{\varphi}_2 + M -
M_S]^T$ combining viscous damping, motor input torque `M`, and wheel friction torque `Ms`. -/
noncomputable def iwpGeneralizedForce (d₁ d₂ M Ms : ℝ) (dq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-d₁ * dq 0, -d₂ * dq 1 + M - Ms]

theorem iwpGeneralizedForce_def (d₁ d₂ M Ms : ℝ) (dq : Fin 2 → ℝ) :
    iwpGeneralizedForce d₁ d₂ M Ms dq = ![-d₁ * dq 0, -d₂ * dq 1 + M - Ms] := rfl
@[simp, grind =] theorem iwpGeneralizedForce_zero (d₁ d₂ M Ms : ℝ) (dq : Fin 2 → ℝ) :
    iwpGeneralizedForce d₁ d₂ M Ms dq 0 = -d₁ * dq 0 := rfl
@[simp, grind =] theorem iwpGeneralizedForce_one (d₁ d₂ M Ms : ℝ) (dq : Fin 2 → ℝ) :
    iwpGeneralizedForce d₁ d₂ M Ms dq 1 = -d₂ * dq 1 + M - Ms := rfl

/-- Gravitational torque vector $[a \sin(\varphi_1), 0]^T$ of the inertia wheel pendulum. -/
noncomputable def iwpGravityTorque (a : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ := ![a * Real.sin (q 0), 0]

theorem iwpGravityTorque_def (a : ℝ) (q : Fin 2 → ℝ) :
    iwpGravityTorque a q = ![a * Real.sin (q 0), 0] := rfl
@[simp, grind =] theorem iwpGravityTorque_zero (a : ℝ) (q : Fin 2 → ℝ) :
    iwpGravityTorque a q 0 = a * Real.sin (q 0) := rfl
@[simp, grind =] theorem iwpGravityTorque_one (a : ℝ) (q : Fin 2 → ℝ) :
    iwpGravityTorque a q 1 = 0 := rfl

/-- Symmetric mass matrix $\begin{bmatrix} \theta_1 + \theta_2 & \theta_2 \\ \theta_2 & \theta_2
\end{bmatrix}$ of the inertia wheel pendulum. -/
def iwpMassMatrix (θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then θ₁ + θ₂ else θ₂

theorem iwpMassMatrix_def (θ₁ θ₂ : ℝ) :
    iwpMassMatrix θ₁ θ₂ = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then θ₁ + θ₂ else θ₂ := rfl
theorem iwpMassMatrix_apply (θ₁ θ₂ : ℝ) (i j : Fin 2) :
    iwpMassMatrix θ₁ θ₂ i j = if i = 0 ∧ j = 0 then θ₁ + θ₂ else θ₂ := rfl
@[simp, grind =] theorem iwpMassMatrix_zero_zero (θ₁ θ₂ : ℝ) :
    iwpMassMatrix θ₁ θ₂ 0 0 = θ₁ + θ₂ := by simp [iwpMassMatrix_apply]
@[simp, grind =] theorem iwpMassMatrix_zero_one (θ₁ θ₂ : ℝ) :
    iwpMassMatrix θ₁ θ₂ 0 1 = θ₂ := by simp [iwpMassMatrix_apply]
@[simp, grind =] theorem iwpMassMatrix_one_zero (θ₁ θ₂ : ℝ) :
    iwpMassMatrix θ₁ θ₂ 1 0 = θ₂ := by simp [iwpMassMatrix_apply]
@[simp, grind =] theorem iwpMassMatrix_one_one (θ₁ θ₂ : ℝ) :
    iwpMassMatrix θ₁ θ₂ 1 1 = θ₂ := by simp [iwpMassMatrix_apply]

/-- Quadratic-form representation $T(\dot{q}) = \frac{1}{2} \dot{q}^T M \dot{q}$ of the kinetic
energy in terms of `Papers.arxiv_2204_12269.iwpMassMatrix`. -/
theorem iwpKineticEnergy_eq_quadraticForm (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    iwpKineticEnergy θ₁ θ₂ dq = (1 / 2) * (dq ⬝ᵥ iwpMassMatrix θ₁ θ₂ *ᵥ dq) := by
  simp only [iwpKineticEnergy_def, dotProduct, mulVec, Fin.sum_univ_two, iwpMassMatrix_zero_zero,
    iwpMassMatrix_zero_one, iwpMassMatrix_one_zero, iwpMassMatrix_one_one]
  ring

/-- Symmetry of the inertia wheel pendulum mass matrix
`Papers.arxiv_2204_12269.iwpMassMatrix`. -/
theorem isSymm_iwpMassMatrix (θ₁ θ₂ : ℝ) : (iwpMassMatrix θ₁ θ₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem transpose_iwpMassMatrix (θ₁ θ₂ : ℝ) :
    (iwpMassMatrix θ₁ θ₂)ᵀ = iwpMassMatrix θ₁ θ₂ := isSymm_iwpMassMatrix θ₁ θ₂

/-- Determinant $\det M = \theta_1 \theta_2$ of `Papers.arxiv_2204_12269.iwpMassMatrix`. -/
@[simp, grind =] theorem det_iwpMassMatrix (θ₁ θ₂ : ℝ) :
    (iwpMassMatrix θ₁ θ₂).det = θ₁ * θ₂ := by
  rw [Matrix.det_fin_two]
  simp only [iwpMassMatrix_zero_zero, iwpMassMatrix_zero_one, iwpMassMatrix_one_zero,
    iwpMassMatrix_one_one]
  ring

/-- Positive definiteness of `Papers.arxiv_2204_12269.iwpMassMatrix` for `0 < θ₁` and
`0 < θ₂`. -/
theorem posDef_iwpMassMatrix {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (iwpMassMatrix θ₁ θ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_iwpMassMatrix θ₁ θ₂
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, iwpMassMatrix_zero_zero,
      iwpMassMatrix_zero_one, iwpMassMatrix_one_zero, iwpMassMatrix_one_one]
    have hquad : x 0 * ((θ₁ + θ₂) * x 0 + θ₂ * x 1) + x 1 * (θ₂ * x 0 + θ₂ * x 1) =
        θ₁ * (x 0) ^ 2 + θ₂ * (x 0 + x 1) ^ 2 := by ring
    rw [hquad]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx0, zero_add]
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hθ₂ (sq_pos_of_ne_zero hx1))
    · exact add_pos_of_pos_of_nonneg (mul_pos hθ₁ (sq_pos_of_ne_zero hx0)) (by positivity)

/-- Invertibility characterization for `Papers.arxiv_2204_12269.iwpMassMatrix`: the mass matrix
is a unit if and only if both `θ₁ ≠ 0` and `θ₂ ≠ 0`. -/
@[simp, grind =] theorem isUnit_iwpMassMatrix_iff {θ₁ θ₂ : ℝ} :
    IsUnit (iwpMassMatrix θ₁ θ₂) ↔ θ₁ ≠ 0 ∧ θ₂ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_iwpMassMatrix, isUnit_iff_ne_zero, mul_ne_zero_iff]

/-- Reduced inertia parameter $\theta_c = \frac{\theta_1 \theta_2}{\theta_1 + \theta_2}$ governing
the wheel angular acceleration in the reduced state-space equations. -/
noncomputable def iwpReducedInertia (θ₁ θ₂ : ℝ) : ℝ := θ₁ * θ₂ / (θ₁ + θ₂)

theorem iwpReducedInertia_def (θ₁ θ₂ : ℝ) : iwpReducedInertia θ₁ θ₂ = θ₁ * θ₂ / (θ₁ + θ₂) := rfl

/-- Positivity of `Papers.arxiv_2204_12269.iwpReducedInertia` for `0 < θ₁` and `0 < θ₂`. -/
theorem iwpReducedInertia_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 < iwpReducedInertia θ₁ θ₂ := div_pos (mul_pos hθ₁ hθ₂) (add_pos hθ₁ hθ₂)

/-- Harmonic-sum identity $\theta_c^{-1} = \theta_1^{-1} + \theta_2^{-1}$ for nonzero inertias with
nonzero sum. -/
theorem inv_iwpReducedInertia {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (hsum : θ₁ + θ₂ ≠ 0) :
    (iwpReducedInertia θ₁ θ₂)⁻¹ = θ₁⁻¹ + θ₂⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hadd : θ₁⁻¹ + θ₂⁻¹ = (θ₁ + θ₂) / (θ₁ * θ₂) := by rw [inv_add_inv hθ₁ hθ₂, add_comm]
  rw [iwpReducedInertia_def, hadd]
  field_simp

/-- Reciprocal identity $1 / \theta_c = 1 / \theta_1 + 1 / \theta_2$ for nonzero inertias with
nonzero sum. -/
theorem one_div_iwpReducedInertia {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (hsum : θ₁ + θ₂ ≠ 0) :
    1 / iwpReducedInertia θ₁ θ₂ = 1 / θ₁ + 1 / θ₂ := by
  simpa only [one_div] using inv_iwpReducedInertia hθ₁ hθ₂ hsum

private lemma inv_iwpMassMatrix_eq_of {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMassMatrix θ₁ θ₂)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then θ₁⁻¹ else -θ₁⁻¹)
        else (if j = 0 then -θ₁⁻¹ else θ₁⁻¹ + θ₂⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    iwpMassMatrix_zero_zero, iwpMassMatrix_zero_one, iwpMassMatrix_one_zero,
    iwpMassMatrix_one_one, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, not_false_eq_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> · field_simp; ring

/-- Explicit `(0, 0)` entry $\theta_1^{-1}$ of `(iwpMassMatrix θ₁ θ₂)⁻¹`. -/
@[simp, grind =] theorem inv_iwpMassMatrix_zero_zero {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMassMatrix θ₁ θ₂)⁻¹ 0 0 = θ₁⁻¹ := by rw [inv_iwpMassMatrix_eq_of hθ₁ hθ₂]; simp
/-- Explicit `(0, 1)` entry $-\theta_1^{-1}$ of `(iwpMassMatrix θ₁ θ₂)⁻¹`. -/
@[simp, grind =] theorem inv_iwpMassMatrix_zero_one {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMassMatrix θ₁ θ₂)⁻¹ 0 1 = -θ₁⁻¹ := by rw [inv_iwpMassMatrix_eq_of hθ₁ hθ₂]; simp
/-- Explicit `(1, 0)` entry $-\theta_1^{-1}$ of `(iwpMassMatrix θ₁ θ₂)⁻¹`. -/
@[simp, grind =] theorem inv_iwpMassMatrix_one_zero {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMassMatrix θ₁ θ₂)⁻¹ 1 0 = -θ₁⁻¹ := by rw [inv_iwpMassMatrix_eq_of hθ₁ hθ₂]; simp
/-- Explicit `(1, 1)` entry $\theta_1^{-1} + \theta_2^{-1}$ of `(iwpMassMatrix θ₁ θ₂)⁻¹`. -/
@[simp, grind =] theorem inv_iwpMassMatrix_one_one {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMassMatrix θ₁ θ₂)⁻¹ 1 1 = θ₁⁻¹ + θ₂⁻¹ := by rw [inv_iwpMassMatrix_eq_of hθ₁ hθ₂]; simp

/-- Expression of `(iwpMassMatrix θ₁ θ₂)⁻¹ 1 1` as `(iwpReducedInertia θ₁ θ₂)⁻¹`. -/
theorem inv_iwpMassMatrix_one_one_eq_inv_reducedInertia {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (hsum : θ₁ + θ₂ ≠ 0) : (iwpMassMatrix θ₁ θ₂)⁻¹ 1 1 = (iwpReducedInertia θ₁ θ₂)⁻¹ := by
  rw [inv_iwpMassMatrix_one_one hθ₁ hθ₂, inv_iwpReducedInertia hθ₁ hθ₂ hsum]

/-- First coordinate $(p_1 - p_2) / \theta_1$ of the inverse mass-matrix action $M^{-1} p$. -/
theorem inv_iwpMassMatrix_mulVec_zero {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (p : Fin 2 → ℝ) :
    ((iwpMassMatrix θ₁ θ₂)⁻¹ *ᵥ p) 0 = (p 0 - p 1) / θ₁ := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, inv_iwpMassMatrix_zero_zero hθ₁ hθ₂,
    inv_iwpMassMatrix_zero_one hθ₁ hθ₂]; ring
/-- Second coordinate $-(p_1 - p_2) / \theta_1 + p_2 / \theta_2$ of $M^{-1} p$. -/
theorem inv_iwpMassMatrix_mulVec_one {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (p : Fin 2 → ℝ) :
    ((iwpMassMatrix θ₁ θ₂)⁻¹ *ᵥ p) 1 = -(p 0 - p 1) / θ₁ + p 1 / θ₂ := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, inv_iwpMassMatrix_one_zero hθ₁ hθ₂,
    inv_iwpMassMatrix_one_one hθ₁ hθ₂]; ring

/-- Velocity gradient $\frac{\partial L}{\partial \dot{q}} = M \dot{q}$ (conjugate generalized
momentum) of `Papers.arxiv_2204_12269.iwpLagrangian`. -/
noncomputable def iwpLagrangianVelGrad (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  iwpMassMatrix θ₁ θ₂ *ᵥ dq

theorem iwpLagrangianVelGrad_def (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    iwpLagrangianVelGrad θ₁ θ₂ dq = iwpMassMatrix θ₁ θ₂ *ᵥ dq := rfl
@[simp, grind =] theorem iwpLagrangianVelGrad_zero (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    iwpLagrangianVelGrad θ₁ θ₂ dq 0 = (θ₁ + θ₂) * dq 0 + θ₂ * dq 1 := by
  simp [iwpLagrangianVelGrad_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem iwpLagrangianVelGrad_one (θ₁ θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    iwpLagrangianVelGrad θ₁ θ₂ dq 1 = θ₂ * dq 0 + θ₂ * dq 1 := by
  simp [iwpLagrangianVelGrad_def, mulVec, dotProduct, Fin.sum_univ_two]

/-- Fréchet derivative of `v ↦ iwpLagrangian θ₁ θ₂ a q v` with respect to generalized velocity `dq`
is represented via `Dynamics.dotProductCLM` by
`Papers.arxiv_2204_12269.iwpLagrangianVelGrad`. -/
theorem hasFDerivAt_iwpLagrangian_vel (θ₁ θ₂ a : ℝ) (q dq : Fin 2 → ℝ) :
    HasFDerivAt (fun v ↦ iwpLagrangian θ₁ θ₂ a q v)
      (dotProductCLM (iwpLagrangianVelGrad θ₁ θ₂ dq)) dq := by
  have hfun : (fun v ↦ iwpLagrangian θ₁ θ₂ a q v) =
      fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ iwpMassMatrix θ₁ θ₂ *ᵥ v) - iwpPotentialEnergy a q := by
    ext v; rw [iwpLagrangian_def, iwpKineticEnergy_eq_quadraticForm]
  rw [hfun, iwpLagrangianVelGrad_def]
  exact (hasFDerivAt_quadraticForm (isSymm_iwpMassMatrix θ₁ θ₂) dq).sub_const
    (iwpPotentialEnergy a q)

/-- Position gradient $\frac{\partial L}{\partial q} = [a \sin(\varphi_1), 0]^T$ of
`Papers.arxiv_2204_12269.iwpLagrangian`. -/
noncomputable def iwpLagrangianPosGrad (a : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ := iwpGravityTorque a q

theorem iwpLagrangianPosGrad_def (a : ℝ) (q : Fin 2 → ℝ) :
    iwpLagrangianPosGrad a q = iwpGravityTorque a q := rfl
@[simp, grind =] theorem iwpLagrangianPosGrad_zero (a : ℝ) (q : Fin 2 → ℝ) :
    iwpLagrangianPosGrad a q 0 = a * Real.sin (q 0) := rfl
@[simp, grind =] theorem iwpLagrangianPosGrad_one (a : ℝ) (q : Fin 2 → ℝ) :
    iwpLagrangianPosGrad a q 1 = 0 := rfl

/-- Fréchet derivative of `r ↦ iwpLagrangian θ₁ θ₂ a r dq` with respect to generalized position `q`
is represented via `Dynamics.dotProductCLM` by
`Papers.arxiv_2204_12269.iwpLagrangianPosGrad`. -/
theorem hasFDerivAt_iwpLagrangian_pos (θ₁ θ₂ a : ℝ) (q dq : Fin 2 → ℝ) :
    HasFDerivAt (fun r ↦ iwpLagrangian θ₁ θ₂ a r dq)
      (dotProductCLM (iwpLagrangianPosGrad a q)) q := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hcos := (Real.hasDerivAt_cos (proj0 q)).comp_hasFDerivAt q proj0.hasFDerivAt
  have hpot : HasFDerivAt (fun r : Fin 2 → ℝ ↦ iwpPotentialEnergy a r) _ q := hcos.const_mul a
  have hlag := (hasFDerivAt_const (iwpKineticEnergy θ₁ θ₂ dq) q).fun_sub hpot
  refine hlag.congr_fderiv ?_
  ext h
  simp only [zero_sub, neg_apply, smul_apply, proj0, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotProductCLM_apply, dotProduct, Fin.sum_univ_two, iwpLagrangianPosGrad_zero,
    iwpLagrangianPosGrad_one]
  ring

/-- Time derivative of the conjugate momentum `s ↦ iwpLagrangianVelGrad θ₁ θ₂ (dq s)` along any
velocity curve `dq` differentiable at `t` with derivative `ddq_t` equals `M *ᵥ ddq_t`. -/
theorem hasDerivAt_iwpLagrangianVelGrad (θ₁ θ₂ : ℝ) {dq : ℝ → Fin 2 → ℝ} {ddq_t : Fin 2 → ℝ}
    {t : ℝ} (hdq : HasDerivAt dq ddq_t t) :
    HasDerivAt (fun s ↦ iwpLagrangianVelGrad θ₁ θ₂ (dq s))
      (iwpMassMatrix θ₁ θ₂ *ᵥ ddq_t) t := by
  simpa only [Function.comp_def, iwpLagrangianVelGrad_def, mulVecCLM_apply] using
    (mulVecCLM (iwpMassMatrix θ₁ θ₂)).hasFDerivAt.comp_hasDerivAt t hdq

/-- Equivalence between the Euler–Lagrange equation $\frac{\mathrm{d}}{\mathrm{d}t}
\frac{\partial L}{\partial \dot{q}} - \frac{\partial L}{\partial q} = Q$ and the second-order
matrix equation of motion $M \ddot{q} - [a \sin(\varphi_1), 0]^T = Q$. -/
theorem eulerLagrange_iwp_iff_eom {θ₁ θ₂ a d₁ d₂ M Ms : ℝ} {q dq : ℝ → Fin 2 → ℝ}
    {ddq_t : Fin 2 → ℝ} {t : ℝ} (hdq : HasDerivAt dq ddq_t t) :
    HasDerivAt (fun s ↦ iwpLagrangianVelGrad θ₁ θ₂ (dq s))
        (iwpLagrangianPosGrad a (q t) + iwpGeneralizedForce d₁ d₂ M Ms (dq t)) t ↔
      iwpMassMatrix θ₁ θ₂ *ᵥ ddq_t - iwpGravityTorque a (q t) =
        iwpGeneralizedForce d₁ d₂ M Ms (dq t) := by
  have hvel := hasDerivAt_iwpLagrangianVelGrad θ₁ θ₂ hdq
  constructor
  · intro hEL
    have heq := hvel.unique hEL
    rw [iwpLagrangianPosGrad_def] at heq
    rw [heq, add_sub_cancel_left]
  · intro heom
    have heq : iwpMassMatrix θ₁ θ₂ *ᵥ ddq_t =
        iwpLagrangianPosGrad a (q t) + iwpGeneralizedForce d₁ d₂ M Ms (dq t) := by
      rw [iwpLagrangianPosGrad_def, ← heom, add_sub_cancel]
    rwa [← heq]

/-- Reduced three-dimensional first-order vector field of the non-sticking inertia wheel pendulum
for state `x = ![φ₁, ω₁, ω₂]`, omitting the cyclic wheel angle `φ₂`. -/
noncomputable def nonAdherentVectorField (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1,
    (1 / θ₁) * (a * Real.sin (x 0) - d₁ * x 1 + d₂ * x 2 - M + Ms),
    -(a / θ₁) * Real.sin (x 0) + (d₁ / θ₁) * x 1 +
      (1 / iwpReducedInertia θ₁ θ₂) * (M - Ms - d₂ * x 2)]

theorem nonAdherentVectorField_def (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x =
      ![x 1,
        (1 / θ₁) * (a * Real.sin (x 0) - d₁ * x 1 + d₂ * x 2 - M + Ms),
        -(a / θ₁) * Real.sin (x 0) + (d₁ / θ₁) * x 1 +
          (1 / iwpReducedInertia θ₁ θ₂) * (M - Ms - d₂ * x 2)] := rfl
@[simp, grind =] theorem nonAdherentVectorField_zero (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x 0 = x 1 := rfl
@[simp, grind =] theorem nonAdherentVectorField_one (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x 1 =
      (1 / θ₁) * (a * Real.sin (x 0) - d₁ * x 1 + d₂ * x 2 - M + Ms) := rfl
@[simp, grind =] theorem nonAdherentVectorField_two (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x 2 =
      -(a / θ₁) * Real.sin (x 0) + (d₁ / θ₁) * x 1 +
        (1 / iwpReducedInertia θ₁ θ₂) * (M - Ms - d₂ * x 2) := rfl

/-- Algebraic equivalence between the second-order equations of motion for `(q, dq, ddq)` and the
reduced 3D vector field `Papers.arxiv_2204_12269.nonAdherentVectorField` at `![q 0, dq 0, dq 1]`
for `0 < θ₁` and `0 < θ₂`, exhibiting independence from `φ₂ = q 1`. -/
theorem iwp_eom_iff_nonAdherentVectorField {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ M Ms : ℝ) (q dq ddq : Fin 2 → ℝ) :
    iwpMassMatrix θ₁ θ₂ *ᵥ ddq - iwpGravityTorque a q =
        iwpGeneralizedForce d₁ d₂ M Ms dq ↔
      ![dq 0, ddq 0, ddq 1] =
        nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms ![q 0, dq 0, dq 1] := by
  have h1 : θ₁ ≠ 0 := hθ₁.ne'
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have hsum : θ₁ + θ₂ ≠ 0 := (add_pos hθ₁ hθ₂).ne'
  rw [funext_iff, Fin.forall_fin_two, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.sub_apply, mulVec,
    dotProduct, Fin.sum_univ_two, iwpMassMatrix_zero_zero, iwpMassMatrix_zero_one,
    iwpMassMatrix_one_zero, iwpMassMatrix_one_one, iwpGravityTorque_zero, iwpGravityTorque_one,
    iwpGeneralizedForce_zero, iwpGeneralizedForce_one, nonAdherentVectorField_zero,
    nonAdherentVectorField_one, nonAdherentVectorField_two, cons_val_zero, cons_val_one,
    cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons,
    one_div_iwpReducedInertia h1 h2 hsum, true_and]
  constructor
  · rintro ⟨heq0, heq1⟩
    have hddq0 : θ₁ * ddq 0 = a * Real.sin (q 0) - d₁ * dq 0 + d₂ * dq 1 - M + Ms := by linarith
    have hddq0' : ddq 0 = (1 / θ₁) * (a * Real.sin (q 0) - d₁ * dq 0 + d₂ * dq 1 - M + Ms) := by
      rw [← hddq0]; field_simp
    have hddq_sum : ddq 0 + ddq 1 = (1 / θ₂) * (M - Ms - d₂ * dq 1) := by
      have htmp : θ₂ * (ddq 0 + ddq 1) = M - Ms - d₂ * dq 1 := by linarith
      rw [← htmp]; field_simp
    refine ⟨hddq0', ?_⟩
    have hddq1 : ddq 1 = -ddq 0 + (1 / θ₂) * (M - Ms - d₂ * dq 1) := by linarith
    rw [hddq1, hddq0']; field_simp; ring
  · rintro ⟨hddq0, hddq1⟩
    rw [hddq0, hddq1]
    constructor <;> · field_simp; ring

private lemma hasDerivAt_fin_two {f₀ f₁ : ℝ → ℝ} {v₀ v₁ t : ℝ}
    (h0 : HasDerivAt f₀ v₀ t) (h1 : HasDerivAt f₁ v₁ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![v₀, v₁] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_fin_three {f₀ f₁ f₂ : ℝ → ℝ} {v₀ v₁ v₂ t : ℝ}
    (h0 : HasDerivAt f₀ v₀ t) (h1 : HasDerivAt f₁ v₁ t) (h2 : HasDerivAt f₂ v₂ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![v₀, v₁, v₂] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Trajectory-level equivalence between the second-order equations of motion along curves `q, dq`
satisfying `HasDerivAt q (dq t) t` and `HasDerivAt dq ddq_t t` and the reduced 3D ODE driven by
`Papers.arxiv_2204_12269.nonAdherentVectorField` for `0 < θ₁` and `0 < θ₂`. -/
theorem hasDerivAt_iwp_eom_iff_nonAdherent {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {a d₁ d₂ M Ms : ℝ} {q dq : ℝ → Fin 2 → ℝ} {ddq_t : Fin 2 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq ddq_t t) :
    iwpMassMatrix θ₁ θ₂ *ᵥ ddq_t - iwpGravityTorque a (q t) =
        iwpGeneralizedForce d₁ d₂ M Ms (dq t) ↔
      HasDerivAt (fun s ↦ ![q s 0, dq s 0, dq s 1])
        (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms ![q t 0, dq t 0, dq t 1]) t := by
  have hkin := hasDerivAt_fin_three ((hasDerivAt_pi.mp hq) 0) ((hasDerivAt_pi.mp hdq) 0)
    ((hasDerivAt_pi.mp hdq) 1)
  rw [iwp_eom_iff_nonAdherentVectorField hθ₁ hθ₂]
  exact ⟨fun heq ↦ heq ▸ hkin, fun hode ↦ hkin.unique hode⟩

/-- Direct trajectory-level equivalence between the two-DOF Euler–Lagrange equation and the reduced
three-dimensional non-sticking ODE for `0 < θ₁` and `0 < θ₂`. -/
theorem eulerLagrange_iwp_iff_hasDerivAt_nonAdherent {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {a d₁ d₂ M Ms : ℝ} {q dq : ℝ → Fin 2 → ℝ} {ddq_t : Fin 2 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq ddq_t t) :
    HasDerivAt (fun s ↦ iwpLagrangianVelGrad θ₁ θ₂ (dq s))
        (iwpLagrangianPosGrad a (q t) + iwpGeneralizedForce d₁ d₂ M Ms (dq t)) t ↔
      HasDerivAt (fun s ↦ ![q s 0, dq s 0, dq s 1])
        (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms ![q t 0, dq t 0, dq t 1]) t :=
  (eulerLagrange_iwp_iff_eom hdq).trans (hasDerivAt_iwp_eom_iff_nonAdherent hθ₁ hθ₂ hq hdq)

end TwoDOFLagrangian

/-! ### 2. Stribeck Friction Curve, Stiction Condition, and Sticking Equations -/

section StribeckAndStiction

/-- Stribeck friction torque curve $M_S(\omega_2) = r_C \mathrm{sgn}(\omega_2) + (r_S - r_C)
\exp(-(\omega_2 / w_{2,0})^2) \mathrm{sgn}(\omega_2)$ with Coulomb friction `rC`, breakaway
stiction torque `rS`, and Stribeck velocity scale `w20`. -/
noncomputable def stribeckFriction (rC rS w20 ω₂ : ℝ) : ℝ :=
  rC * Real.sign ω₂ + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2) * Real.sign ω₂

theorem stribeckFriction_def (rC rS w20 ω₂ : ℝ) :
    stribeckFriction rC rS w20 ω₂ =
      rC * Real.sign ω₂ + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2) * Real.sign ω₂ := rfl

/-- At zero relative angular velocity, `Papers.arxiv_2204_12269.stribeckFriction` vanishes
(`Real.sign 0 = 0`). -/
@[simp, grind =] theorem stribeckFriction_zero (rC rS w20 : ℝ) :
    stribeckFriction rC rS w20 0 = 0 := by
  rw [stribeckFriction_def, Real.sign_zero, mul_zero, mul_zero, add_zero]

/-- Odd symmetry $M_S(-\omega_2) = -M_S(\omega_2)$ of
`Papers.arxiv_2204_12269.stribeckFriction`. -/
@[simp, grind =] theorem stribeckFriction_neg (rC rS w20 ω₂ : ℝ) :
    stribeckFriction rC rS w20 (-ω₂) = -stribeckFriction rC rS w20 ω₂ := by
  rw [stribeckFriction_def, stribeckFriction_def, Real.sign_neg, neg_div, neg_sq]; ring

/-- Formula $M_S(\omega_2) = r_C + (r_S - r_C) \exp(-(\omega_2 / w_{2,0})^2)$ for `0 < ω₂`. -/
theorem stribeckFriction_of_pos (rC rS w20 : ℝ) {ω₂ : ℝ} (hω : 0 < ω₂) :
    stribeckFriction rC rS w20 ω₂ = rC + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2) := by
  rw [stribeckFriction_def, Real.sign_of_pos hω, mul_one, mul_one]

/-- Formula $M_S(\omega_2) = -(r_C + (r_S - r_C) \exp(-(\omega_2 / w_{2,0})^2))$ for `ω₂ < 0`. -/
theorem stribeckFriction_of_neg (rC rS w20 : ℝ) {ω₂ : ℝ} (hω : ω₂ < 0) :
    stribeckFriction rC rS w20 ω₂ = -(rC + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2)) := by
  rw [stribeckFriction_def, Real.sign_of_neg hω]; ring

/-- Uniform bound $|M_S(\omega_2)| \le \max(r_C, r_S)$ for `0 ≤ rC` and `0 ≤ rS`. -/
theorem abs_stribeckFriction_le {rC rS : ℝ} (hrC : 0 ≤ rC) (hrS : 0 ≤ rS) (w20 ω₂ : ℝ) :
    |stribeckFriction rC rS w20 ω₂| ≤ max rC rS := by
  set α : ℝ := Real.exp (-(ω₂ / w20) ^ 2)
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hconv_nonneg : 0 ≤ rC + (rS - rC) * α := by
    have heq : rC + (rS - rC) * α = (1 - α) * rC + α * rS := by ring
    rw [heq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hrC) (mul_nonneg hα0 hrS)
  have hconv_le : rC + (rS - rC) * α ≤ max rC rS := by
    calc rC + (rS - rC) * α = (1 - α) * rC + α * rS := by ring
      _ ≤ (1 - α) * max rC rS + α * max rC rS :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left rC rS) (sub_nonneg.mpr hα1))
            (mul_le_mul_of_nonneg_left (le_max_right rC rS) hα0)
      _ = max rC rS := by ring
  rcases lt_trichotomy ω₂ 0 with hneg | rfl | hpos
  · rw [stribeckFriction_of_neg rC rS w20 hneg, abs_neg, abs_of_nonneg hconv_nonneg]; exact hconv_le
  · rw [stribeckFriction_zero, abs_zero]; exact hrC.trans (le_max_left rC rS)
  · rw [stribeckFriction_of_pos rC rS w20 hpos, abs_of_nonneg hconv_nonneg]; exact hconv_le

/-- Right-hand limit $\lim_{\omega_2 \to 0^+} M_S(\omega_2) = r_S$ at breakaway for `w20 ≠ 0`. -/
theorem tendsto_stribeckFriction_nhdsWithin_Ioi_zero (rC rS : ℝ) {w20 : ℝ} (hw : w20 ≠ 0) :
    Tendsto (stribeckFriction rC rS w20) (𝓝[>] 0) (𝓝 rS) := by
  have hdiv : Tendsto (fun ω₂ : ℝ ↦ ω₂ / w20) (𝓝 0) (𝓝 (0 / w20)) :=
    tendsto_id.div tendsto_const_nhds hw
  rw [zero_div] at hdiv
  have hexp_lim : Tendsto (fun ω₂ : ℝ ↦ Real.exp (-(ω₂ / w20) ^ 2)) (𝓝 0) (𝓝 1) := by
    have hcomp := (Real.continuous_exp.tendsto (-(0 : ℝ) ^ 2)).comp (hdiv.pow 2).neg
    simpa only [Function.comp_def, sq, mul_zero, neg_zero, Real.exp_zero] using hcomp
  have hbranch : Tendsto (fun ω₂ : ℝ ↦ rC + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2))
      (𝓝 0) (𝓝 rS) := by
    have hadd := (tendsto_const_nhds (x := rC)).add
      ((tendsto_const_nhds (x := rS - rC)).mul hexp_lim)
    simpa only [mul_one, add_sub_cancel] using hadd
  refine (hbranch.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω₂ hω
  exact (stribeckFriction_of_pos rC rS w20 hω).symm

/-- Left-hand limit $\lim_{\omega_2 \to 0^-} M_S(\omega_2) = -r_S$ at breakaway for `w20 ≠ 0`. -/
theorem tendsto_stribeckFriction_nhdsWithin_Iio_zero (rC rS : ℝ) {w20 : ℝ} (hw : w20 ≠ 0) :
    Tendsto (stribeckFriction rC rS w20) (𝓝[<] 0) (𝓝 (-rS)) := by
  have hneg_map : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans (by simp)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_pos.mpr hx
  have hcomp := ((tendsto_stribeckFriction_nhdsWithin_Ioi_zero rC rS hw).comp hneg_map).neg
  refine hcomp.congr fun ω₂ ↦ ?_
  simp only [Function.comp_apply, stribeckFriction_neg, neg_neg]

/-- High-velocity Coulomb limit $\lim_{\omega_2 \to +\infty} M_S(\omega_2) = r_C$ for `w20 ≠ 0`. -/
theorem tendsto_stribeckFriction_atTop (rC rS : ℝ) {w20 : ℝ} (hw : w20 ≠ 0) :
    Tendsto (stribeckFriction rC rS w20) atTop (𝓝 rC) := by
  have hw2 : 0 < (w20 ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hw)
  have hsq : Tendsto (fun ω₂ : ℝ ↦ (ω₂ / w20) ^ 2) atTop atTop := by
    refine ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const hw2).congr fun ω₂ ↦ ?_
    rw [div_pow, div_eq_mul_inv]
  have hexp : Tendsto (fun ω₂ : ℝ ↦ Real.exp (-(ω₂ / w20) ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  have hlim : Tendsto (fun ω₂ : ℝ ↦ rC + (rS - rC) * Real.exp (-(ω₂ / w20) ^ 2)) atTop (𝓝 rC) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := rC)).add ((tendsto_const_nhds (x := rS - rC)).mul hexp)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω₂ hω
  exact (stribeckFriction_of_pos rC rS w20 hω).symm

/-- Exact derivative of `Papers.arxiv_2204_12269.stribeckFriction` at any positive velocity
`0 < ω₂`. -/
theorem hasDerivAt_stribeckFriction_of_pos (rC rS w20 : ℝ) {ω₂ : ℝ} (hω : 0 < ω₂) :
    HasDerivAt (stribeckFriction rC rS w20)
      (-(2 * (rS - rC) * ω₂ / w20 ^ 2) * Real.exp (-(ω₂ / w20) ^ 2)) ω₂ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / w20) (1 / w20) ω₂ := (hasDerivAt_id ω₂).div_const w20
  have hsq : HasDerivAt (fun x : ℝ ↦ (x / w20) ^ 2) (2 * (ω₂ / w20) * (1 / w20)) ω₂ := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hdiv.fun_pow 2
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x / w20) ^ 2))
      (Real.exp (-(ω₂ / w20) ^ 2) * -(2 * (ω₂ / w20) * (1 / w20))) ω₂ :=
    (Real.hasDerivAt_exp _).comp ω₂ hsq.neg
  have hpos_branch : HasDerivAt (fun x : ℝ ↦ rC + (rS - rC) * Real.exp (-(x / w20) ^ 2))
      (-(2 * (rS - rC) * ω₂ / w20 ^ 2) * Real.exp (-(ω₂ / w20) ^ 2)) ω₂ := by
    convert (hexp.const_mul (rS - rC)).const_add rC using 1; ring
  refine hpos_branch.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hω] with x hx
  exact stribeckFriction_of_pos rC rS w20 hx

/-- Stribeck negative-slope effect on `(0, ∞)`: when `rC < rS` and `w20 ≠ 0`, the derivative of
`Papers.arxiv_2204_12269.stribeckFriction` is strictly negative at every `0 < ω₂`. -/
theorem deriv_stribeckFriction_neg_of_pos {rC rS w20 ω₂ : ℝ} (hr : rC < rS) (hw : w20 ≠ 0)
    (hω : 0 < ω₂) :
    deriv (stribeckFriction rC rS w20) ω₂ < 0 := by
  rw [(hasDerivAt_stribeckFriction_of_pos rC rS w20 hω).deriv, neg_mul]
  exact neg_lt_zero.mpr (mul_pos
    (div_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hr)) hω) (sq_pos_of_ne_zero hw))
    (Real.exp_pos _))

/-- Strict antitonicity of `Papers.arxiv_2204_12269.stribeckFriction` on `(0, ∞)` when `rC < rS`
and `w20 ≠ 0`. -/
theorem strictAntiOn_stribeckFriction_Ioi {rC rS w20 : ℝ} (hr : rC < rS) (hw : w20 ≠ 0) :
    StrictAntiOn (stribeckFriction rC rS w20) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [stribeckFriction_of_pos rC rS w20 hx, stribeckFriction_of_pos rC rS w20 hy]
  have hsq : (x / w20) ^ 2 < (y / w20) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_lt_div_of_pos_right (sq_lt_sq.mpr (by rwa [abs_of_pos hx, abs_of_pos hy]))
      (sq_pos_of_ne_zero hw)
  have hexp : Real.exp (-(y / w20) ^ 2) < Real.exp (-(x / w20) ^ 2) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hsq)
  have hmul := mul_lt_mul_of_pos_left hexp (sub_pos.mpr hr)
  linarith

/-- Constraint reaction torque $\frac{\theta_2}{\theta_1 + \theta_2}(-a \sin(\varphi_1) + d_1
\omega_1) + M$ required to keep $\dot{\omega}_2 = 0$ when $\omega_2 = 0$. -/
noncomputable def stictionReactionTorque (θ₁ θ₂ a d₁ φ₁ ω₁ M : ℝ) : ℝ :=
  (θ₂ / (θ₁ + θ₂)) * (-a * Real.sin φ₁ + d₁ * ω₁) + M

theorem stictionReactionTorque_def (θ₁ θ₂ a d₁ φ₁ ω₁ M : ℝ) :
    stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M =
      (θ₂ / (θ₁ + θ₂)) * (-a * Real.sin φ₁ + d₁ * ω₁) + M := rfl
@[simp, grind =] theorem stictionReactionTorque_at_origin (θ₁ θ₂ a d₁ M : ℝ) :
    stictionReactionTorque θ₁ θ₂ a d₁ 0 0 M = M := by simp [stictionReactionTorque_def]

/-- Static-friction stiction condition $|\frac{\theta_2}{\theta_1 + \theta_2}(-a \sin(\varphi_1) +
d_1 \omega_1) + M| < r_S$ characterizing when the wheel remains locked at $\omega_2 = 0$. -/
def IsInStiction (θ₁ θ₂ a d₁ rS φ₁ ω₁ M : ℝ) : Prop :=
  |stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M| < rS

theorem isInStiction_def (θ₁ θ₂ a d₁ rS φ₁ ω₁ M : ℝ) :
    IsInStiction θ₁ θ₂ a d₁ rS φ₁ ω₁ M = (|stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M| < rS) := rfl
@[simp, grind =] theorem isInStiction_iff {θ₁ θ₂ a d₁ rS φ₁ ω₁ M : ℝ} :
    IsInStiction θ₁ θ₂ a d₁ rS φ₁ ω₁ M ↔ |stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M| < rS :=
  Iff.rfl

/-- Decidability of `Papers.arxiv_2204_12269.IsInStiction` inherited from the real inequality
`|stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M| < rS`. -/
noncomputable instance instDecidableIsInStiction (θ₁ θ₂ a d₁ rS φ₁ ω₁ M : ℝ) :
    Decidable (IsInStiction θ₁ θ₂ a d₁ rS φ₁ ω₁ M) := decidable_of_iff' _ isInStiction_iff

/-- At zero wheel angular velocity `ω₂ = 0`, the wheel angular acceleration in
`Papers.arxiv_2204_12269.nonAdherentVectorField` vanishes (`\dot{\omega}_2 = 0`) if and only if
`Mfric` equals `Papers.arxiv_2204_12269.stictionReactionTorque` (for `0 < θ₁` and `0 < θ₂`). -/
theorem nonAdherentVectorField_two_eq_zero_iff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ φ₁ ω₁ M Mfric : ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Mfric ![φ₁, ω₁, 0] 2 = 0 ↔
      Mfric = stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M := by
  have h1 : θ₁ ≠ 0 := hθ₁.ne'
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have hsum : θ₁ + θ₂ ≠ 0 := (add_pos hθ₁ hθ₂).ne'
  simp only [nonAdherentVectorField_two, cons_val_zero, cons_val_one, cons_val_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons, mul_zero, sub_zero,
    one_div_iwpReducedInertia h1 h2 hsum, stictionReactionTorque_def]
  constructor <;> intro h
  · have hmul : θ₁ * θ₂ * (-(a / θ₁) * Real.sin φ₁ + d₁ / θ₁ * ω₁ +
        (1 / θ₁ + 1 / θ₂) * (M - Mfric)) = 0 := by rw [h, mul_zero]
    have hlin : θ₂ * (-a * Real.sin φ₁ + d₁ * ω₁) + (θ₁ + θ₂) * (M - Mfric) = 0 := by
      calc θ₂ * (-a * Real.sin φ₁ + d₁ * ω₁) + (θ₁ + θ₂) * (M - Mfric)
          = θ₁ * θ₂ * (-(a / θ₁) * Real.sin φ₁ + d₁ / θ₁ * ω₁ +
              (1 / θ₁ + 1 / θ₂) * (M - Mfric)) := by field_simp; ring
        _ = 0 := hmul
    have hM : (θ₁ + θ₂) * Mfric = θ₂ * (-a * Real.sin φ₁ + d₁ * ω₁) + (θ₁ + θ₂) * M := by
      linarith
    calc Mfric = ((θ₁ + θ₂) * Mfric) / (θ₁ + θ₂) := by field_simp
      _ = (θ₂ / (θ₁ + θ₂)) * (-a * Real.sin φ₁ + d₁ * ω₁) + M := by rw [hM]; field_simp
  · rw [h]; field_simp; ring

/-- Existence of an admissible static reaction torque `|Mfric| < rS` keeping `ω₂ = 0` at zero
wheel angular acceleration is equivalent to `Papers.arxiv_2204_12269.IsInStiction` (`0 < θ₁`,
`0 < θ₂`). -/
theorem exists_stiction_torque_iff_isInStiction {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ rS φ₁ ω₁ M : ℝ) :
    (∃ Mfric : ℝ, |Mfric| < rS ∧
        nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Mfric ![φ₁, ω₁, 0] 2 = 0) ↔
      IsInStiction θ₁ θ₂ a d₁ rS φ₁ ω₁ M := by
  simp only [nonAdherentVectorField_two_eq_zero_iff hθ₁ hθ₂, isInStiction_iff, exists_eq_right]

/-- One-DOF stiction Lagrangian $L(\varphi_1, \omega_1) = \frac{1}{2}\theta \omega_1^2 -
a \cos(\varphi_1)$ parameterized by effective pendulum inertia `θ`. -/
noncomputable def stictionLagrangian (θ a φ₁ ω₁ : ℝ) : ℝ := (1 / 2) * θ * ω₁ ^ 2 - a * Real.cos φ₁

theorem stictionLagrangian_def (θ a φ₁ ω₁ : ℝ) :
    stictionLagrangian θ a φ₁ ω₁ = (1 / 2) * θ * ω₁ ^ 2 - a * Real.cos φ₁ := rfl
@[simp, grind =] theorem stictionLagrangian_zero_vel (θ a φ₁ : ℝ) :
    stictionLagrangian θ a φ₁ 0 = -a * Real.cos φ₁ := by simp [stictionLagrangian_def]

/-- Three-dimensional sticking vector field $[\omega_1, \frac{1}{\theta}(a \sin(\varphi_1) - d_1
\omega_1), 0]^T$ for state `x = ![φ₁, ω₁, ω₂]` parameterized by inertia `θ`. -/
noncomputable def adherentVectorField (θ a d₁ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1), 0]

theorem adherentVectorField_def (θ a d₁ : ℝ) (x : Fin 3 → ℝ) :
    adherentVectorField θ a d₁ x = ![x 1, (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1), 0] := rfl
@[simp, grind =] theorem adherentVectorField_zero (θ a d₁ : ℝ) (x : Fin 3 → ℝ) :
    adherentVectorField θ a d₁ x 0 = x 1 := rfl
@[simp, grind =] theorem adherentVectorField_one (θ a d₁ : ℝ) (x : Fin 3 → ℝ) :
    adherentVectorField θ a d₁ x 1 = (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1) := rfl
@[simp, grind =] theorem adherentVectorField_two (θ a d₁ : ℝ) (x : Fin 3 → ℝ) :
    adherentVectorField θ a d₁ x 2 = 0 := rfl

/-- Reduced two-dimensional sticking vector field $[\omega_1, \frac{1}{\theta}(a \sin(\varphi_1) -
d_1 \omega_1)]^T$ for planar pendulum state `x = ![φ₁, ω₁]` parameterized by inertia `θ`. -/
noncomputable def stickingReducedVectorField (θ a d₁ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1)]

theorem stickingReducedVectorField_def (θ a d₁ : ℝ) (x : Fin 2 → ℝ) :
    stickingReducedVectorField θ a d₁ x = ![x 1, (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1)] := rfl
@[simp, grind =] theorem stickingReducedVectorField_zero (θ a d₁ : ℝ) (x : Fin 2 → ℝ) :
    stickingReducedVectorField θ a d₁ x 0 = x 1 := rfl
@[simp, grind =] theorem stickingReducedVectorField_one (θ a d₁ : ℝ) (x : Fin 2 → ℝ) :
    stickingReducedVectorField θ a d₁ x 1 = (1 / θ) * (a * Real.sin (x 0) - d₁ * x 1) := rfl

/-- Partial derivative $\frac{\partial L}{\partial \omega_1} = \theta \omega_1$ of
`Papers.arxiv_2204_12269.stictionLagrangian` with respect to angular velocity. -/
theorem hasDerivAt_stictionLagrangian_vel (θ a φ₁ ω₁ : ℝ) :
    HasDerivAt (fun v ↦ stictionLagrangian θ a φ₁ v) (θ * ω₁) ω₁ := by
  have hsq := (hasDerivAt_id' ω₁).fun_pow 2
  have hkin : HasDerivAt (fun v : ℝ ↦ (1 / 2) * θ * v ^ 2) (θ * ω₁) ω₁ := by
    convert hsq.const_mul ((1 / 2) * θ) using 1; push_cast; ring
  exact hkin.sub_const (a * Real.cos φ₁)

/-- Partial derivative $\frac{\partial L}{\partial \varphi_1} = a \sin(\varphi_1)$ of
`Papers.arxiv_2204_12269.stictionLagrangian` with respect to pendulum angle. -/
theorem hasDerivAt_stictionLagrangian_pos (θ a φ₁ ω₁ : ℝ) :
    HasDerivAt (fun r ↦ stictionLagrangian θ a r ω₁) (a * Real.sin φ₁) φ₁ := by
  have hpot : HasDerivAt (fun r : ℝ ↦ a * Real.cos r) (a * -Real.sin φ₁) φ₁ :=
    (Real.hasDerivAt_cos φ₁).const_mul a
  exact ((hasDerivAt_const φ₁ ((1 / 2) * θ * ω₁ ^ 2)).fun_sub hpot).congr_deriv (by ring)

/-- Equivalence between the 1-DOF Euler–Lagrange equation $\frac{\mathrm{d}}{\mathrm{d}t}(\theta
\omega_1) - a \sin(\varphi_1) = -d_1 \omega_1$ for `stictionLagrangian θ a` and the planar ODE
driven by `stickingReducedVectorField θ a d₁` (`0 < θ`, covering `θ = θ₁` and `θ = θ₁ + θ₂`). -/
theorem eulerLagrange_stiction_iff_stickingReduced {θ : ℝ} (hθ : 0 < θ) {a d₁ : ℝ}
    {φ₁ ω₁ : ℝ → ℝ} {dω₁_t t : ℝ} (hφ₁ : HasDerivAt φ₁ (ω₁ t) t)
    (hω₁ : HasDerivAt ω₁ dω₁_t t) :
    HasDerivAt (fun s ↦ θ * ω₁ s) (a * Real.sin (φ₁ t) - d₁ * ω₁ t) t ↔
      HasDerivAt (fun s ↦ ![φ₁ s, ω₁ s])
        (stickingReducedVectorField θ a d₁ ![φ₁ t, ω₁ t]) t := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hmom : HasDerivAt (fun s ↦ θ * ω₁ s) (θ * dω₁_t) t := hω₁.const_mul θ
  have hkin := hasDerivAt_fin_two hφ₁ hω₁
  constructor
  · intro hEL
    have heq : θ * dω₁_t = a * Real.sin (φ₁ t) - d₁ * ω₁ t := hmom.unique hEL
    have hdω : dω₁_t = (1 / θ) * (a * Real.sin (φ₁ t) - d₁ * ω₁ t) := by rw [← heq]; field_simp
    have hvec : ![ω₁ t, dω₁_t] = stickingReducedVectorField θ a d₁ ![φ₁ t, ω₁ t] := by
      ext i; fin_cases i <;> simp [hdω]
    exact hvec ▸ hkin
  · intro hode
    have hvec := hkin.unique hode
    have hdω : dω₁_t = (1 / θ) * (a * Real.sin (φ₁ t) - d₁ * ω₁ t) := by
      simpa using congr_fun hvec 1
    have heq : θ * dω₁_t = a * Real.sin (φ₁ t) - d₁ * ω₁ t := by rw [hdω]; field_simp
    exact heq ▸ hmom

/-- Equivalence between the 1-DOF Euler–Lagrange equation for `stictionLagrangian θ a` coupled with
`dω₂_t = 0` and the 3D ODE driven by `adherentVectorField θ a d₁` (`0 < θ`, covering both `θ = θ₁`
and `θ = θ₁ + θ₂`). -/
theorem eulerLagrange_stiction_iff_adherent {θ : ℝ} (hθ : 0 < θ) {a d₁ : ℝ}
    {φ₁ ω₁ ω₂ : ℝ → ℝ} {dω₁_t dω₂_t t : ℝ} (hφ₁ : HasDerivAt φ₁ (ω₁ t) t)
    (hω₁ : HasDerivAt ω₁ dω₁_t t) (hω₂ : HasDerivAt ω₂ dω₂_t t) :
    (HasDerivAt (fun s ↦ θ * ω₁ s) (a * Real.sin (φ₁ t) - d₁ * ω₁ t) t ∧ dω₂_t = 0) ↔
      HasDerivAt (fun s ↦ ![φ₁ s, ω₁ s, ω₂ s])
        (adherentVectorField θ a d₁ ![φ₁ t, ω₁ t, ω₂ t]) t := by
  rw [eulerLagrange_stiction_iff_stickingReduced hθ hφ₁ hω₁]
  have hkin2 := hasDerivAt_fin_two hφ₁ hω₁
  have hkin3 := hasDerivAt_fin_three hφ₁ hω₁ hω₂
  constructor
  · rintro ⟨hred, hdω₂⟩
    have hdω₁ : dω₁_t = (1 / θ) * (a * Real.sin (φ₁ t) - d₁ * ω₁ t) := by
      simpa using congr_fun (hkin2.unique hred) 1
    have hvec3 : ![ω₁ t, dω₁_t, dω₂_t] = adherentVectorField θ a d₁ ![φ₁ t, ω₁ t, ω₂ t] := by
      ext i; fin_cases i <;> simp [hdω₁, hdω₂]
    exact hvec3 ▸ hkin3
  · intro hode3
    have hvec3 := hkin3.unique hode3
    have hdω₁ : dω₁_t = (1 / θ) * (a * Real.sin (φ₁ t) - d₁ * ω₁ t) := by
      simpa using congr_fun hvec3 1
    have hdω₂ : dω₂_t = 0 := by simpa using congr_fun hvec3 2
    refine ⟨?_, hdω₂⟩
    have hvec2 : ![ω₁ t, dω₁_t] = stickingReducedVectorField θ a d₁ ![φ₁ t, ω₁ t] := by
      ext i; fin_cases i <;> simp [hdω₁]
    exact hvec2 ▸ hkin2

/-- Specialization of `Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_adherent` to locked
wheel velocity `ω₂ = 0` (`0 < θ`, covering both `θ = θ₁` and `θ = θ₁ + θ₂`). -/
theorem eulerLagrange_stiction_iff_adherent_zero_wheel {θ : ℝ} (hθ : 0 < θ) {a d₁ : ℝ}
    {φ₁ ω₁ : ℝ → ℝ} {dω₁_t t : ℝ} (hφ₁ : HasDerivAt φ₁ (ω₁ t) t)
    (hω₁ : HasDerivAt ω₁ dω₁_t t) :
    HasDerivAt (fun s ↦ θ * ω₁ s) (a * Real.sin (φ₁ t) - d₁ * ω₁ t) t ↔
      HasDerivAt (fun s ↦ ![φ₁ s, ω₁ s, 0])
        (adherentVectorField θ a d₁ ![φ₁ t, ω₁ t, 0]) t := by
  simpa only [and_true] using
    eulerLagrange_stiction_iff_adherent hθ hφ₁ hω₁ (hasDerivAt_const t (0 : ℝ))

/-- Exact holonomic reduction of `Papers.arxiv_2204_12269.iwpLagrangian` at zero relative wheel
angular velocity `dq = ![ω₁, 0]`: the restricted Lagrangian equals
`stictionLagrangian (θ₁ + θ₂) a φ₁ ω₁`. -/
theorem iwpLagrangian_at_zero_wheel_vel (θ₁ θ₂ a φ₁ φ₂ ω₁ : ℝ) :
    iwpLagrangian θ₁ θ₂ a ![φ₁, φ₂] ![ω₁, 0] = stictionLagrangian (θ₁ + θ₂) a φ₁ ω₁ := by
  rw [iwpLagrangian_vecCons, stictionLagrangian_def]; ring

/-- Exact holonomic reduction of `Papers.arxiv_2204_12269.nonAdherentVectorField` at `ω₂ = 0`
under the constraint reaction torque `Mfric = stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M`
(`0 < θ₁`, `0 < θ₂`). -/
theorem nonAdherentVectorField_at_stictionReactionTorque {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (a d₁ d₂ φ₁ ω₁ M : ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M
        (stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M) ![φ₁, ω₁, 0] =
      adherentVectorField (θ₁ + θ₂) a d₁ ![φ₁, ω₁, 0] := by
  have h1 : θ₁ ≠ 0 := hθ₁.ne'
  have hsum : θ₁ + θ₂ ≠ 0 := (add_pos hθ₁ hθ₂).ne'
  have h2 := (nonAdherentVectorField_two_eq_zero_iff hθ₁ hθ₂ a d₁ d₂ φ₁ ω₁ M
    (stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M)).mpr rfl
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, nonAdherentVectorField_one, adherentVectorField_one, cons_val_zero,
      cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons,
      stictionReactionTorque_def]
    field_simp; ring
  · simpa only [Fin.reduceFinMk, adherentVectorField_two] using h2

end StribeckAndStiction

/-! ### 3. Laboratory Demonstrator Parameters and Stiction Inertia Comparison -/

section LaboratoryParameters

/-- Laboratory gravitational potential parameter $a = 0.15535\,\mathrm{kg\,m^2\,s^{-2}}$. -/
noncomputable def labA : ℝ := 0.15535
theorem labA_def : labA = 0.15535 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labA`. -/
theorem labA_pos : 0 < labA := by norm_num [labA_def]
/-- Laboratory pendulum subsystem moment of inertia $\theta_1 = 0.05045\,\mathrm{kg\,m^2}$. -/
noncomputable def labTheta1 : ℝ := 0.05045
theorem labTheta1_def : labTheta1 = 0.05045 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labTheta1`. -/
theorem labTheta1_pos : 0 < labTheta1 := by norm_num [labTheta1_def]
/-- Laboratory inertia wheel moment of inertia $\theta_2 = 0.00113\,\mathrm{kg\,m^2}$. -/
noncomputable def labTheta2 : ℝ := 0.00113
theorem labTheta2_def : labTheta2 = 0.00113 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labTheta2`. -/
theorem labTheta2_pos : 0 < labTheta2 := by norm_num [labTheta2_def]
/-- Laboratory pendulum viscous damping coefficient $d_1 = 0.00885\,\mathrm{kg\,m^2\,s^{-1}}$. -/
noncomputable def labD1 : ℝ := 0.00885
theorem labD1_def : labD1 = 0.00885 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labD1`. -/
theorem labD1_pos : 0 < labD1 := by norm_num [labD1_def]
/-- Laboratory wheel viscous damping coefficient $d_2 = 0.00015\,\mathrm{kg\,m^2\,s^{-1}}$. -/
noncomputable def labD2 : ℝ := 0.00015
theorem labD2_def : labD2 = 0.00015 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labD2`. -/
theorem labD2_pos : 0 < labD2 := by norm_num [labD2_def]
/-- Laboratory Coulomb friction parameter $r_C = 0.0024\,\mathrm{kg\,m^2\,s^{-2}}$. -/
noncomputable def labRC : ℝ := 0.0024
theorem labRC_def : labRC = 0.0024 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labRC`. -/
theorem labRC_pos : 0 < labRC := by norm_num [labRC_def]
/-- Laboratory breakaway stiction parameter $r_S = 0.0026\,\mathrm{kg\,m^2\,s^{-2}}$. -/
noncomputable def labRS : ℝ := 0.0026
theorem labRS_def : labRS = 0.0026 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labRS`. -/
theorem labRS_pos : 0 < labRS := by norm_num [labRS_def]
/-- Strict Stribeck ordering `labRC < labRS` for the laboratory friction parameters. -/
theorem labRC_lt_labRS : labRC < labRS := by norm_num [labRC_def, labRS_def]
/-- Laboratory Stribeck velocity parameter $w_{2,0} = 0.0501\,\mathrm{s^{-1}}$. -/
noncomputable def labW20 : ℝ := 0.0501
theorem labW20_def : labW20 = 0.0501 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labW20`. -/
theorem labW20_pos : 0 < labW20 := by norm_num [labW20_def]
/-- Laboratory sampling period $T_a = 0.005\,\mathrm{s}$ ($5\,\mathrm{ms}$). -/
noncomputable def labSamplingTime : ℝ := 0.005
theorem labSamplingTime_def : labSamplingTime = 0.005 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labSamplingTime`. -/
theorem labSamplingTime_pos : 0 < labSamplingTime := by norm_num [labSamplingTime_def]

/-- On the laboratory demonstrator parameters, the unactuated state
`φ₁ = -1 / 10, ω₁ = 0, M = 0` satisfies the stiction condition
`Papers.arxiv_2204_12269.IsInStiction`. -/
theorem isInStiction_lab_witness :
    IsInStiction labTheta1 labTheta2 labA labD1 labRS (-1 / 10) 0 0 := by
  rw [isInStiction_iff, stictionReactionTorque_def]
  simp only [mul_zero, add_zero]
  have hsin : |Real.sin (-1 / 10 : ℝ)| ≤ 1 / 10 := by
    refine Real.abs_sin_le_abs.trans_eq ?_; norm_num
  rw [labTheta1_def, labTheta2_def, labA_def, labRS_def]
  have hfac : |0.00113 / (0.05045 + 0.00113) * (-0.15535 * Real.sin (-1 / 10 : ℝ))| =
      (0.00113 / (0.05045 + 0.00113) * 0.15535) * |Real.sin (-1 / 10 : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonpos (by norm_num)]; ring
  rw [hfac]
  calc (0.00113 / (0.05045 + 0.00113) * 0.15535) * |Real.sin (-1 / 10 : ℝ)|
      ≤ (0.00113 / (0.05045 + 0.00113) * 0.15535) * (1 / 10) :=
        mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ < 0.0026 := by norm_num

/-- At the stiction state `φ₁ = -1 / 10, ω₁ = 0, ω₂ = 0, M = 0` on the laboratory parameters
(where `Papers.arxiv_2204_12269.isInStiction_lab_witness` holds), the constrained non-sticking
vector field with reaction torque `stictionReactionTorque` (effective inertia
`labTheta1 + labTheta2`) differs from `adherentVectorField labTheta1` evaluated with inertia
`labTheta1` alone. -/
theorem nonAdherent_at_stiction_ne_literal_adherent_lab :
    nonAdherentVectorField labTheta1 labTheta2 labA labD1 labD2 0
        (stictionReactionTorque labTheta1 labTheta2 labA labD1 (-1 / 10) 0 0) ![-1 / 10, 0, 0] ≠
      adherentVectorField labTheta1 labA labD1 ![-1 / 10, 0, 0] := by
  rw [nonAdherentVectorField_at_stictionReactionTorque labTheta1_pos labTheta2_pos]
  intro heq
  have h1 := congr_fun heq 1
  simp only [adherentVectorField_one, cons_val_zero, cons_val_one, mul_zero, sub_zero] at h1
  have hsin_pos : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hsin_ne : Real.sin (-1 / 10 : ℝ) ≠ 0 := by
    rw [show (-1 / 10 : ℝ) = -(1 / 10 : ℝ) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsin_pos.ne'
  have ha_sin_ne : labA * Real.sin (-1 / 10 : ℝ) ≠ 0 := mul_ne_zero labA_pos.ne' hsin_ne
  have hinv : 1 / (labTheta1 + labTheta2) = 1 / labTheta1 := mul_right_cancel₀ ha_sin_ne h1
  rw [labTheta1_def, labTheta2_def] at hinv
  norm_num at hinv

/-- On the laboratory parameters, the two-degree-of-freedom Lagrangian restricted to locked wheel
velocity `dq = ![1, 0]` at `q = ![0, 0]` differs from `stictionLagrangian labTheta1 labA 0 1`
evaluated with inertia `labTheta1` alone. -/
theorem iwpLagrangian_zero_wheel_ne_literal_stictionLagrangian_lab :
    iwpLagrangian labTheta1 labTheta2 labA ![0, 0] ![1, 0] ≠
      stictionLagrangian labTheta1 labA 0 1 := by
  rw [iwpLagrangian_at_zero_wheel_vel, stictionLagrangian_def, stictionLagrangian_def,
    labTheta1_def, labTheta2_def]
  intro heq
  linarith

/-- Joint-hypothesis non-equilibrium trajectory witnesses for
`Papers.arxiv_2204_12269.eulerLagrange_iwp_iff_hasDerivAt_nonAdherent` and
`Papers.arxiv_2204_12269.eulerLagrange_stiction_iff_adherent_zero_wheel`:
there exist non-stationary trajectories with nonzero configuration and nonzero velocity/torque
satisfying both the Euler–Lagrange equations and the non-sticking / sticking ODEs. -/
theorem exists_eulerLagrange_nonEquilibrium_trajectory_witness :
    (∃ (q dq : ℝ → Fin 2 → ℝ) (M Ms : ℝ),
      q 0 0 ≠ 0 ∧ M ≠ 0 ∧
      HasDerivAt (fun s ↦ iwpLagrangianVelGrad labTheta1 labTheta2 (dq s))
        (iwpLagrangianPosGrad labA (q 0) +
          iwpGeneralizedForce labD1 labD2 M Ms (dq 0)) 0 ∧
      HasDerivAt (fun s ↦ ![q s 0, dq s 0, dq s 1])
        (nonAdherentVectorField labTheta1 labTheta2 labA labD1 labD2 M Ms
          ![q 0 0, dq 0 0, dq 0 1]) 0) ∧
    (∃ (a : ℝ) (φ₁ ω₁ : ℝ → ℝ),
      0 < a ∧ φ₁ 0 ≠ 0 ∧ ω₁ 0 ≠ 0 ∧
      HasDerivAt (fun s ↦ (labTheta1 + labTheta2) * ω₁ s)
        (a * Real.sin (φ₁ 0) - labD1 * ω₁ 0) 0 ∧
      HasDerivAt (fun s ↦ ![φ₁ s, ω₁ s, 0])
        (adherentVectorField (labTheta1 + labTheta2) a labD1 ![φ₁ 0, ω₁ 0, 0]) 0) := by
  refine ⟨?_, ?_⟩
  · let M : ℝ := 1
    let Ms : ℝ := 0
    let v : Fin 3 → ℝ := nonAdherentVectorField labTheta1 labTheta2 labA labD1 labD2 M Ms
      ![Real.pi / 6, 1, 0]
    let q : ℝ → Fin 2 → ℝ := fun s ↦ ![Real.pi / 6 + s, 0]
    let dq : ℝ → Fin 2 → ℝ := fun s ↦ ![1 + v 1 * s, v 2 * s]
    refine ⟨q, dq, M, Ms, by simp [q], one_ne_zero, ?_⟩
    have hq0 : q 0 0 = Real.pi / 6 := by simp [q]
    have hdq00 : dq 0 0 = 1 := by simp [dq]
    have hdq01 : dq 0 1 = 0 := by simp [dq]
    have hq0_vec : dq 0 = ![1, 0] := by
      ext i; fin_cases i <;> simp [dq]
    have hq : HasDerivAt q (dq 0) 0 := by
      rw [hq0_vec]
      refine hasDerivAt_fin_two ?_ (hasDerivAt_const 0 0)
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Real.pi / 6)
    have hdq : HasDerivAt dq ![v 1, v 2] 0 := by
      refine hasDerivAt_fin_two ?_ ?_
      · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (v 1)).const_add 1
      · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (v 2)
    have hv0 : v 0 = 1 := rfl
    have hode : HasDerivAt (fun s ↦ ![q s 0, dq s 0, dq s 1])
        (nonAdherentVectorField labTheta1 labTheta2 labA labD1 labD2 M Ms
          ![q 0 0, dq 0 0, dq 0 1]) 0 := by
      have hstate : ![q 0 0, dq 0 0, dq 0 1] = ![Real.pi / 6, 1, 0] := by
        rw [hq0, hdq00, hdq01]
      rw [hstate]
      change HasDerivAt (fun s ↦ ![q s 0, dq s 0, dq s 1]) v 0
      have hv_vec : ![1, v 1, v 2] = v := by
        ext i; fin_cases i
        · exact hv0.symm
        · rfl
        · rfl
      rw [← hv_vec]
      refine hasDerivAt_fin_three ?_ ?_ ?_
      · simpa [q] using (hasDerivAt_id' (0 : ℝ)).const_add (Real.pi / 6)
      · simpa [dq] using ((hasDerivAt_id' (0 : ℝ)).const_mul (v 1)).const_add 1
      · simpa [dq] using (hasDerivAt_id' (0 : ℝ)).const_mul (v 2)
    exact ⟨(eulerLagrange_iwp_iff_hasDerivAt_nonAdherent
      labTheta1_pos labTheta2_pos hq hdq).mpr hode, hode⟩
  · let a : ℝ := 2 * labD1
    let φ₁ : ℝ → ℝ := fun s ↦ Real.pi / 6 + s
    let ω₁ : ℝ → ℝ := fun _ ↦ 1
    refine ⟨a, φ₁, ω₁, mul_pos two_pos labD1_pos, by simp [φ₁], by simp [ω₁], ?_⟩
    have hφ₁ : HasDerivAt φ₁ (ω₁ 0) 0 := by
      simpa [φ₁, ω₁] using (hasDerivAt_id' (0 : ℝ)).const_add (Real.pi / 6)
    have hω₁ : HasDerivAt ω₁ 0 0 := hasDerivAt_const 0 1
    have hEL : HasDerivAt (fun s ↦ (labTheta1 + labTheta2) * ω₁ s)
        (a * Real.sin (φ₁ 0) - labD1 * ω₁ 0) 0 := by
      have h0 : a * Real.sin (φ₁ 0) - labD1 * ω₁ 0 = 0 := by
        simp [a, φ₁, ω₁, add_zero, Real.sin_pi_div_six]; ring
      rw [h0]
      exact hasDerivAt_const 0 ((labTheta1 + labTheta2) * 1)
    exact ⟨hEL, (eulerLagrange_stiction_iff_adherent_zero_wheel
      (add_pos labTheta1_pos labTheta2_pos) hφ₁ hω₁).mp hEL⟩

end LaboratoryParameters

end Papers.arxiv_2204_12269

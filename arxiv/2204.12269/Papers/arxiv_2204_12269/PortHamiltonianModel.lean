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

public import Papers.arxiv_2204_12269.LagrangianAndFriction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Port-Hamiltonian Representation of the Inertia Wheel Pendulum

Formalization of the Legendre transformations, generalized momentum isomorphisms, Hamiltonian
storage functions, skew-symmetric interconnection and positive-semidefinite dissipation matrices,
Willems power-balance relations, and state-space trajectory equivalences for the non-sticking and
sticking inertia wheel pendulum models of L. Ecker, K. Schlacher, and M. Schöberl,
*Observer Design for an Inertia Wheel Pendulum with Static Friction* (`arXiv:2204.12269v1`).

## Main declarations

- **Non-sticking Legendre mapping and Hamiltonian**:
  `Papers.arxiv_2204_12269.iwpMomentumLinearMap`, `Papers.arxiv_2204_12269.iwpMomentumEquiv`,
  `Papers.arxiv_2204_12269.iwpLagrangianVelGrad_eq_momentum`,
  `Papers.arxiv_2204_12269.iwpHamiltonian`,
  `Papers.arxiv_2204_12269.neg_abs_le_iwpHamiltonian`,
  `Papers.arxiv_2204_12269.iwpShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.iwpShiftedHamiltonian_nonneg`,
  `Papers.arxiv_2204_12269.iwpHamiltonian_momentum_eq_energy`,
  `Papers.arxiv_2204_12269.iwp_legendre_transform`.
- **Non-sticking port-Hamiltonian representation and ODE equivalence**:
  `Papers.arxiv_2204_12269.iwpHamiltonianGrad`,
  `Papers.arxiv_2204_12269.iwpHamiltonianGrad_momentum`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpHamiltonian`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.iwpPHInterconnection`,
  `Papers.arxiv_2204_12269.transpose_iwpPHInterconnection`,
  `Papers.arxiv_2204_12269.iwpPHDissipation`,
  `Papers.arxiv_2204_12269.isSymm_iwpPHDissipation`,
  `Papers.arxiv_2204_12269.dotProduct_mulVec_iwpPHDissipation`,
  `Papers.arxiv_2204_12269.posSemidef_iwpPHDissipation`,
  `Papers.arxiv_2204_12269.iwpPHInputMatrix`, `Papers.arxiv_2204_12269.phOutput_iwp`,
  `Papers.arxiv_2204_12269.isPortHamiltonian_iwp`,
  `Papers.arxiv_2204_12269.hasDerivAt_iwpHamiltonian_along`,
  `Papers.arxiv_2204_12269.iwpHamiltonian_sub_le_integral_supply`,
  `Papers.arxiv_2204_12269.iwpMomentumLinearMap_nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.hasDerivAt_nonAdherent_iff_phTrajectory`,
  `Papers.arxiv_2204_12269.isPortHamiltonianTrajectoryOn_iwp_iff`.
- **Sticking port-Hamiltonian representation and dissipation discrepancy**:
  `Papers.arxiv_2204_12269.stickingMomentumLinearMap`,
  `Papers.arxiv_2204_12269.stickingMomentumEquiv`,
  `Papers.arxiv_2204_12269.stickingHamiltonian`,
  `Papers.arxiv_2204_12269.stickingShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.stickingHamiltonian_momentum_eq_energy`,
  `Papers.arxiv_2204_12269.sticking_legendre_transform`,
  `Papers.arxiv_2204_12269.iwpHamiltonian_at_zero_wheel_vel`,
  `Papers.arxiv_2204_12269.stickingHamiltonianGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_stickingHamiltonian`,
  `Papers.arxiv_2204_12269.hasFDerivAt_stickingShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.stickingPHInterconnection`,
  `Papers.arxiv_2204_12269.transpose_stickingPHInterconnection`,
  `Papers.arxiv_2204_12269.stickingPHDissipation`,
  `Papers.arxiv_2204_12269.isSymm_stickingPHDissipation`,
  `Papers.arxiv_2204_12269.posSemidef_stickingPHDissipation`,
  `Papers.arxiv_2204_12269.isPortHamiltonian_sticking`,
  `Papers.arxiv_2204_12269.hasDerivAt_stickingHamiltonian_along`,
  `Papers.arxiv_2204_12269.stickingHamiltonian_le_of_trajectory`,
  `Papers.arxiv_2204_12269.phVectorField_sticking`,
  `Papers.arxiv_2204_12269.stickingMomentumLinearMap_stickingReducedVectorField`,
  `Papers.arxiv_2204_12269.hasDerivAt_stickingReduced_iff_phTrajectory`,
  `Papers.arxiv_2204_12269.isPortHamiltonianTrajectoryOn_sticking_iff`,
  `Papers.arxiv_2204_12269.adherentVectorField_momentum_eq_stickingPH`,
  `Papers.arxiv_2204_12269.hasDerivAt_adherent_iff_stickingPHTrajectory`,
  `Papers.arxiv_2204_12269.hasDerivAt_adherent_zero_wheel_iff_stickingPHTrajectory`,
  `Papers.arxiv_2204_12269.literalStickingPHDissipation`,
  `Papers.arxiv_2204_12269.literalStickingPH_mulVec_grad`,
  `Papers.arxiv_2204_12269.literalStickingPH_eq_stickingReduced_iff`,
  `Papers.arxiv_2204_12269.isInStiction_lab_unit_vel`,
  `Papers.arxiv_2204_12269.isInStiction_lab_unit_angle`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_angle`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_angle`.

## Source correspondence

- `ifacconf.tex`, Section 2.3 (Legendre mapping, generalized momenta
  $p_1, p_2$, and ):
  `Papers.arxiv_2204_12269.iwpMomentumLinearMap`, `Papers.arxiv_2204_12269.iwpMomentumEquiv`,
  `Papers.arxiv_2204_12269.iwpLagrangianVelGrad_eq_momentum`,
  `Papers.arxiv_2204_12269.iwpHamiltonian`,
  `Papers.arxiv_2204_12269.iwpShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.iwpHamiltonian_momentum_eq_energy`,
  `Papers.arxiv_2204_12269.iwp_legendre_transform`,
  `Papers.arxiv_2204_12269.iwpHamiltonianGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_iwpHamiltonian`,
  `Papers.arxiv_2204_12269.iwpPHInterconnection`,
  `Papers.arxiv_2204_12269.iwpPHDissipation`, `Papers.arxiv_2204_12269.iwpPHInputMatrix`,
  `Papers.arxiv_2204_12269.isPortHamiltonian_iwp`,
  `Papers.arxiv_2204_12269.hasDerivAt_iwpHamiltonian_along`,
  `Papers.arxiv_2204_12269.iwpMomentumLinearMap_nonAdherentVectorField`,
  `Papers.arxiv_2204_12269.isPortHamiltonianTrajectoryOn_iwp_iff`.
- `ifacconf.tex`, Section 2.3:
  `Papers.arxiv_2204_12269.stickingMomentumLinearMap`,
  `Papers.arxiv_2204_12269.stickingMomentumEquiv`,
  `Papers.arxiv_2204_12269.stickingHamiltonian`,
  `Papers.arxiv_2204_12269.stickingShiftedHamiltonian`,
  `Papers.arxiv_2204_12269.sticking_legendre_transform`,
  `Papers.arxiv_2204_12269.stickingHamiltonianGrad`,
  `Papers.arxiv_2204_12269.stickingPHInterconnection`,
  `Papers.arxiv_2204_12269.stickingPHDissipation`,
  `Papers.arxiv_2204_12269.isPortHamiltonian_sticking`,
  `Papers.arxiv_2204_12269.isPortHamiltonianTrajectoryOn_sticking_iff`,
  `Papers.arxiv_2204_12269.hasDerivAt_adherent_zero_wheel_iff_stickingPHTrajectory`,
  `Papers.arxiv_2204_12269.literalStickingPHDissipation`,
  `Papers.arxiv_2204_12269.literalStickingPH_mulVec_grad`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_angle`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_angle`.

## Formalization notes

- **Statement discrepancy in **: Before , the
  Hamiltonian is printed with a typographical dot as
  $H = \frac{1}{2}\frac{1}{\theta_1}\dot{p}_1^2 + a \cos(\varphi_1)$ instead of
  $\frac{1}{2}\frac{1}{\theta_1} p_1^2 + a \cos(\varphi_1)$, and in  with
  state $x = [\varphi_1, p_1]^T$ the dissipation matrix is printed as $R = \mathrm{diag}(d_1, 0)$
  instead of $\mathrm{diag}(0, d_1)$. Evaluating $(J - \mathrm{diag}(d_1, 0))(\partial_x H)^T$
  gives $[d_1 a \sin(\varphi_1) + p_1 / \theta, a \sin(\varphi_1)]^T$
  (`Papers.arxiv_2204_12269.literalStickingPH_mulVec_grad`), omitting $-d_1 \omega_1$ from
  $\dot{p}_1$ and adding $d_1 a \sin(\varphi_1)$ to $\dot{\varphi}_1$. With
  `Papers.arxiv_2204_12269.stickingPHDissipation` ($\mathrm{diag}(0, d_1)$), the port-Hamiltonian
  ODE matches  for any $\theta > 0$
  (`Papers.arxiv_2204_12269.isPortHamiltonianTrajectoryOn_sticking_iff`), while Table 1 stiction
  counterexamples for `Papers.arxiv_2204_12269.literalStickingPHDissipation` are proved in
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_vel`,
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labTheta1_unit_angle`, and
  `Papers.arxiv_2204_12269.literalStickingPH_ne_stickingReduced_labCombined_unit_angle`.
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Matrix MeasureTheory intervalIntegral Dynamics
open scoped Matrix

/-! ### 1. Non-Sticking Legendre Mapping and Hamiltonian -/

section NonStickingLegendre

/-- Linear Legendre coordinate map sending $[\varphi_1, \omega_1, \omega_2]^T$ to
$[\varphi_1, p_1, p_2]^T = [\varphi_1, (\theta_1 + \theta_2)\omega_1 + \theta_2 \omega_2,
\theta_2(\omega_1 + \omega_2)]^T$ for the non-sticking inertia wheel pendulum. -/
noncomputable def iwpMomentumLinearMap (θ₁ θ₂ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0, (θ₁ + θ₂) * x 1 + θ₂ * x 2, θ₂ * (x 1 + x 2)]
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring

theorem iwpMomentumLinearMap_def (θ₁ θ₂ : ℝ) (x : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ x = ![x 0, (θ₁ + θ₂) * x 1 + θ₂ * x 2, θ₂ * (x 1 + x 2)] := rfl
@[simp, grind =] theorem iwpMomentumLinearMap_apply_zero (θ₁ θ₂ : ℝ) (x : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ x 0 = x 0 := rfl
@[simp, grind =] theorem iwpMomentumLinearMap_apply_one (θ₁ θ₂ : ℝ) (x : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ x 1 = (θ₁ + θ₂) * x 1 + θ₂ * x 2 := rfl
@[simp, grind =] theorem iwpMomentumLinearMap_apply_two (θ₁ θ₂ : ℝ) (x : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ x 2 = θ₂ * (x 1 + x 2) := rfl

/-- Regular Legendre linear equivalence between velocity state $[\varphi_1, \omega_1, \omega_2]^T$
and momentum state $[\varphi_1, p_1, p_2]^T$ when $\theta_1 \ne 0$ and $\theta_2 \ne 0$. -/
noncomputable def iwpMomentumEquiv {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toLinearMap := iwpMomentumLinearMap θ₁ θ₂
  invFun xp := ![xp 0, (xp 1 - xp 2) / θ₁, -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂]
  left_inv x := funext <| Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr
    ⟨by change ((θ₁ + θ₂) * x 1 + θ₂ * x 2 - θ₂ * (x 1 + x 2)) / θ₁ = x 1; field_simp; ring,
     by change -((θ₁ + θ₂) * x 1 + θ₂ * x 2 - θ₂ * (x 1 + x 2)) / θ₁ +
          θ₂ * (x 1 + x 2) / θ₂ = x 2; field_simp; ring⟩⟩
  right_inv xp := funext <| Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr
    ⟨by change (θ₁ + θ₂) * ((xp 1 - xp 2) / θ₁) +
          θ₂ * (-(xp 1 - xp 2) / θ₁ + xp 2 / θ₂) = xp 1; field_simp; ring,
     by change θ₂ * ((xp 1 - xp 2) / θ₁ + (-(xp 1 - xp 2) / θ₁ + xp 2 / θ₂)) = xp 2
        field_simp; ring⟩⟩

@[simp, grind =] theorem coe_iwpMomentumEquiv {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (iwpMomentumEquiv hθ₁ hθ₂ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = iwpMomentumLinearMap θ₁ θ₂ := rfl
@[simp, grind =] theorem iwpMomentumEquiv_apply {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (x : Fin 3 → ℝ) : iwpMomentumEquiv hθ₁ hθ₂ x = iwpMomentumLinearMap θ₁ θ₂ x := rfl
theorem iwpMomentumEquiv_symm_apply {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (xp : Fin 3 → ℝ) :
    (iwpMomentumEquiv hθ₁ hθ₂).symm xp =
      ![xp 0, (xp 1 - xp 2) / θ₁, -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂] := rfl
@[simp, grind =] theorem iwpMomentumEquiv_symm_apply_zero {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (hθ₂ : θ₂ ≠ 0) (xp : Fin 3 → ℝ) : (iwpMomentumEquiv hθ₁ hθ₂).symm xp 0 = xp 0 := rfl
@[simp, grind =] theorem iwpMomentumEquiv_symm_apply_one {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (hθ₂ : θ₂ ≠ 0) (xp : Fin 3 → ℝ) :
    (iwpMomentumEquiv hθ₁ hθ₂).symm xp 1 = (xp 1 - xp 2) / θ₁ := rfl
@[simp, grind =] theorem iwpMomentumEquiv_symm_apply_two {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (hθ₂ : θ₂ ≠ 0) (xp : Fin 3 → ℝ) :
    (iwpMomentumEquiv hθ₁ hθ₂).symm xp 2 = -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂ := rfl
@[simp, grind =] theorem iwpMomentumEquiv_symm_momentumLinearMap {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (hθ₂ : θ₂ ≠ 0) (x : Fin 3 → ℝ) :
    (iwpMomentumEquiv hθ₁ hθ₂).symm (iwpMomentumLinearMap θ₁ θ₂ x) = x :=
  (iwpMomentumEquiv hθ₁ hθ₂).symm_apply_apply x
@[simp, grind =] theorem iwpMomentumLinearMap_momentumEquiv_symm {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (hθ₂ : θ₂ ≠ 0) (xp : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ ((iwpMomentumEquiv hθ₁ hθ₂).symm xp) = xp :=
  (iwpMomentumEquiv hθ₁ hθ₂).apply_symm_apply xp

/-- Generalized momentum identity $\frac{\partial L}{\partial \dot{q}} = [p_1, p_2]^T$ relating
`Papers.arxiv_2204_12269.iwpLagrangianVelGrad` at `![x 1, x 2]` to
`Papers.arxiv_2204_12269.iwpMomentumLinearMap`. -/
theorem iwpLagrangianVelGrad_eq_momentum (θ₁ θ₂ : ℝ) (x : Fin 3 → ℝ) :
    iwpLagrangianVelGrad θ₁ θ₂ ![x 1, x 2] =
      ![iwpMomentumLinearMap θ₁ θ₂ x 1, iwpMomentumLinearMap θ₁ θ₂ x 2] :=
  funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp; ring⟩

/-- Non-sticking Hamiltonian $H(\varphi_1, p_1, p_2) = \frac{1}{2\theta_1}(p_1 - p_2)^2 +
\frac{1}{2\theta_2} p_2^2 + a \cos(\varphi_1)$ of the inertia wheel pendulum. -/
noncomputable def iwpHamiltonian (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * θ₁)) * (xp 1 - xp 2) ^ 2 + (1 / (2 * θ₂)) * (xp 2) ^ 2 + a * Real.cos (xp 0)
theorem iwpHamiltonian_def (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpHamiltonian θ₁ θ₂ a xp = (1 / (2 * θ₁)) * (xp 1 - xp 2) ^ 2 +
      (1 / (2 * θ₂)) * (xp 2) ^ 2 + a * Real.cos (xp 0) := rfl
@[simp, grind =] theorem iwpHamiltonian_zero (θ₁ θ₂ a : ℝ) :
    iwpHamiltonian θ₁ θ₂ a 0 = a := by simp [iwpHamiltonian_def]
@[simp, grind =] theorem iwpHamiltonian_vecCons (θ₁ θ₂ a φ₁ p₁ p₂ : ℝ) :
    iwpHamiltonian θ₁ θ₂ a ![φ₁, p₁, p₂] =
      (1 / (2 * θ₁)) * (p₁ - p₂) ^ 2 + (1 / (2 * θ₂)) * p₂ ^ 2 + a * Real.cos φ₁ := rfl

private lemma neg_abs_le_mul_cos (a φ : ℝ) : -|a| ≤ a * Real.cos φ := by
  have habs : |a * Real.cos φ| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one φ)
  linarith [neg_abs_le (a * Real.cos φ)]

/-- Uniform lower bound $-|a| \le H(\varphi_1, p_1, p_2)$ on
`Papers.arxiv_2204_12269.iwpHamiltonian` for `0 < θ₁` and `0 < θ₂`. -/
theorem neg_abs_le_iwpHamiltonian {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (a : ℝ)
    (xp : Fin 3 → ℝ) : -|a| ≤ iwpHamiltonian θ₁ θ₂ a xp := by
  rw [iwpHamiltonian_def]
  linarith [mul_nonneg (div_pos one_pos (mul_pos two_pos hθ₁)).le (sq_nonneg (xp 1 - xp 2)),
    mul_nonneg (div_pos one_pos (mul_pos two_pos hθ₂)).le (sq_nonneg (xp 2)),
    neg_abs_le_mul_cos a (xp 0)]

/-- Nonnegative shifted Hamiltonian $H(\varphi_1, p_1, p_2) + |a|$. -/
noncomputable def iwpShiftedHamiltonian (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) : ℝ :=
  iwpHamiltonian θ₁ θ₂ a xp + |a|
theorem iwpShiftedHamiltonian_def (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpShiftedHamiltonian θ₁ θ₂ a xp = iwpHamiltonian θ₁ θ₂ a xp + |a| := rfl

/-- Nonnegativity of `Papers.arxiv_2204_12269.iwpShiftedHamiltonian` for `0 < θ₁` and `0 < θ₂`. -/
theorem iwpShiftedHamiltonian_nonneg {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (a : ℝ)
    (xp : Fin 3 → ℝ) : 0 ≤ iwpShiftedHamiltonian θ₁ θ₂ a xp := by
  rw [iwpShiftedHamiltonian_def]; linarith [neg_abs_le_iwpHamiltonian hθ₁ hθ₂ a xp]

private lemma iwpHamiltonian_eq_energy_symm {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (a φ₂ : ℝ) (xp : Fin 3 → ℝ) :
    let x := (iwpMomentumEquiv hθ₁ hθ₂).symm xp
    iwpHamiltonian θ₁ θ₂ a xp =
      iwpKineticEnergy θ₁ θ₂ ![x 1, x 2] + iwpPotentialEnergy a ![x 0, φ₂] := by
  dsimp only
  rw [iwpHamiltonian_def, iwpKineticEnergy_vecCons, iwpPotentialEnergy_vecCons,
    iwpMomentumEquiv_symm_apply_zero, iwpMomentumEquiv_symm_apply_one,
    iwpMomentumEquiv_symm_apply_two]
  field_simp; ring

/-- Under the generalized momentum map `Papers.arxiv_2204_12269.iwpMomentumLinearMap` (`θ₁ ≠ 0`,
`θ₂ ≠ 0`), `Papers.arxiv_2204_12269.iwpHamiltonian` equals the total mechanical energy
$T(\dot{q}) + V(q)$. -/
theorem iwpHamiltonian_momentum_eq_energy {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (a φ₁ φ₂ ω₁ ω₂ : ℝ) :
    iwpHamiltonian θ₁ θ₂ a (iwpMomentumLinearMap θ₁ θ₂ ![φ₁, ω₁, ω₂]) =
      iwpKineticEnergy θ₁ θ₂ ![ω₁, ω₂] + iwpPotentialEnergy a ![φ₁, φ₂] := by
  have h := iwpHamiltonian_eq_energy_symm hθ₁ hθ₂ a φ₂ (iwpMomentumLinearMap θ₁ θ₂ ![φ₁, ω₁, ω₂])
  dsimp only at h; rwa [iwpMomentumEquiv_symm_momentumLinearMap] at h

/-- Legendre transformation identity $p_1 \omega_1 + p_2 \omega_2 - L(q, \dot{q}) =
H(\varphi_1, p_1, p_2)$ for the non-sticking inertia wheel pendulum (`θ₁ ≠ 0`, `θ₂ ≠ 0`). -/
theorem iwp_legendre_transform {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (a φ₁ φ₂ ω₁ ω₂ : ℝ) :
    let xp := iwpMomentumLinearMap θ₁ θ₂ ![φ₁, ω₁, ω₂]
    xp 1 * ω₁ + xp 2 * ω₂ - iwpLagrangian θ₁ θ₂ a ![φ₁, φ₂] ![ω₁, ω₂] =
      iwpHamiltonian θ₁ θ₂ a xp := by
  dsimp only
  rw [iwpHamiltonian_momentum_eq_energy hθ₁ hθ₂ a φ₁ φ₂ ω₁ ω₂, iwpLagrangian_def]
  simp only [iwpMomentumLinearMap_apply_one, iwpMomentumLinearMap_apply_two,
    iwpKineticEnergy_vecCons, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, tail_cons, head_cons]; ring

end NonStickingLegendre

/-! ### 2. Non-Sticking Port-Hamiltonian Representation and Trajectory Equivalence -/

section NonStickingPortHamiltonian

/-- Gradient vector $\partial_x H = [-a \sin(\varphi_1), (p_1 - p_2)/\theta_1,
-(p_1 - p_2)/\theta_1 + p_2/\theta_2]^T$ of `Papers.arxiv_2204_12269.iwpHamiltonian`. -/
noncomputable def iwpHamiltonianGrad (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-a * Real.sin (xp 0), (xp 1 - xp 2) / θ₁, -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂]
theorem iwpHamiltonianGrad_def (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpHamiltonianGrad θ₁ θ₂ a xp =
      ![-a * Real.sin (xp 0), (xp 1 - xp 2) / θ₁, -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂] := rfl
@[simp, grind =] theorem iwpHamiltonianGrad_zero (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpHamiltonianGrad θ₁ θ₂ a xp 0 = -a * Real.sin (xp 0) := rfl
@[simp, grind =] theorem iwpHamiltonianGrad_one (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpHamiltonianGrad θ₁ θ₂ a xp 1 = (xp 1 - xp 2) / θ₁ := rfl
@[simp, grind =] theorem iwpHamiltonianGrad_two (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    iwpHamiltonianGrad θ₁ θ₂ a xp 2 = -(xp 1 - xp 2) / θ₁ + xp 2 / θ₂ := rfl

/-- Evaluating `Papers.arxiv_2204_12269.iwpHamiltonianGrad` at
`iwpMomentumLinearMap θ₁ θ₂ x` recovers the co-energy vector `![-a * Real.sin (x 0), x 1, x 2]`
when `θ₁ ≠ 0` and `θ₂ ≠ 0`. -/
@[grind =] theorem iwpHamiltonianGrad_momentum {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (a : ℝ) (x : Fin 3 → ℝ) :
    iwpHamiltonianGrad θ₁ θ₂ a (iwpMomentumLinearMap θ₁ θ₂ x) = ![-a * Real.sin (x 0), x 1, x 2] :=
  funext <| Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr
    ⟨by change ((θ₁ + θ₂) * x 1 + θ₂ * x 2 - θ₂ * (x 1 + x 2)) / θ₁ = x 1; field_simp; ring,
     by change -((θ₁ + θ₂) * x 1 + θ₂ * x 2 - θ₂ * (x 1 + x 2)) / θ₁ +
          θ₂ * (x 1 + x 2) / θ₂ = x 2; field_simp; ring⟩⟩

/-- Fréchet derivative of `Papers.arxiv_2204_12269.iwpHamiltonian` at `xp` is represented via
`Dynamics.dotProductCLM` by `Papers.arxiv_2204_12269.iwpHamiltonianGrad`. -/
theorem hasFDerivAt_iwpHamiltonian (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    HasFDerivAt (iwpHamiltonian θ₁ θ₂ a) (dotProductCLM (iwpHamiltonianGrad θ₁ θ₂ a xp)) xp := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hsub := (p1.hasFDerivAt (x := xp)).fun_sub (p2.hasFDerivAt (x := xp))
  have hsq1 := ((hasDerivAt_pow 2 (xp 1 - xp 2)).comp_hasFDerivAt xp hsub).const_mul (1 / (2 * θ₁))
  have hsq2 := ((hasDerivAt_pow 2 (p2 xp)).comp_hasFDerivAt xp
    (p2.hasFDerivAt (x := xp))).const_mul (1 / (2 * θ₂))
  have hcos := ((Real.hasDerivAt_cos (p0 xp)).comp_hasFDerivAt xp
    (p0.hasFDerivAt (x := xp))).const_mul a
  have hsum : HasFDerivAt (iwpHamiltonian θ₁ θ₂ a) _ xp := (hsq1.fun_add hsq2).fun_add hcos
  refine hsum.congr_fderiv ?_
  have hc1 : (1 / (2 * θ₁)) * (2 * (xp 1 - xp 2)) = (xp 1 - xp 2) / θ₁ := by
    rw [one_div_mul_eq_div, mul_div_mul_left _ _ two_ne_zero]
  have hc2 : (1 / (2 * θ₂)) * (2 * xp 2) = xp 2 / θ₂ := by
    rw [one_div_mul_eq_div, mul_div_mul_left _ _ two_ne_zero]
  ext h
  simp only [add_apply, sub_apply, smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul, dotProductCLM_apply, dotProduct,
    Fin.sum_univ_three, iwpHamiltonianGrad_zero, iwpHamiltonianGrad_one, iwpHamiltonianGrad_two]
  linear_combination (h 1 - h 2) * hc1 + h 2 * hc2

/-- Fréchet derivative of `Papers.arxiv_2204_12269.iwpShiftedHamiltonian` at `xp` is represented
via `Dynamics.dotProductCLM` by `Papers.arxiv_2204_12269.iwpHamiltonianGrad`. -/
theorem hasFDerivAt_iwpShiftedHamiltonian (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    HasFDerivAt (iwpShiftedHamiltonian θ₁ θ₂ a)
      (dotProductCLM (iwpHamiltonianGrad θ₁ θ₂ a xp)) xp :=
  (hasFDerivAt_iwpHamiltonian θ₁ θ₂ a xp).add_const |a|

/-- Skew-symmetric $3 \times 3$ interconnection matrix
$J = \begin{bmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$ of the non-sticking
inertia wheel pendulum. -/
def iwpPHInterconnection : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
theorem iwpPHInterconnection_def : iwpPHInterconnection =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl
theorem iwpPHInterconnection_apply (i j : Fin 3) : iwpPHInterconnection i j =
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- Skew-symmetry $J^T = -J$ of `Papers.arxiv_2204_12269.iwpPHInterconnection`. -/
@[simp, grind =] theorem transpose_iwpPHInterconnection :
    iwpPHInterconnectionᵀ = -iwpPHInterconnection := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iwpPHInterconnection_apply]
@[simp, grind =] theorem iwpPHInterconnection_mulVec (v : Fin 3 → ℝ) :
    iwpPHInterconnection *ᵥ v = ![v 1, -v 0, 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, iwpPHInterconnection_apply]

/-- Diagonal $3 \times 3$ viscous dissipation matrix $R = \mathrm{diag}(0, d_1, d_2)$ of the
non-sticking inertia wheel pendulum. -/
def iwpPHDissipation (d₁ d₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, d₁, d₂]
theorem iwpPHDissipation_def (d₁ d₂ : ℝ) :
    iwpPHDissipation d₁ d₂ = Matrix.diagonal ![0, d₁, d₂] := rfl

/-- Symmetry $R^T = R$ of `Papers.arxiv_2204_12269.iwpPHDissipation`. -/
theorem isSymm_iwpPHDissipation (d₁ d₂ : ℝ) : (iwpPHDissipation d₁ d₂).IsSymm := by
  rw [Matrix.IsSymm, iwpPHDissipation_def, Matrix.diagonal_transpose]
@[simp, grind =] theorem transpose_iwpPHDissipation (d₁ d₂ : ℝ) :
    (iwpPHDissipation d₁ d₂)ᵀ = iwpPHDissipation d₁ d₂ := isSymm_iwpPHDissipation d₁ d₂
@[simp, grind =] theorem iwpPHDissipation_mulVec (d₁ d₂ : ℝ) (v : Fin 3 → ℝ) :
    iwpPHDissipation d₁ d₂ *ᵥ v = ![0, d₁ * v 1, d₂ * v 2] := by
  ext i; fin_cases i <;> simp [iwpPHDissipation_def, Matrix.mulVec_diagonal]

/-- Quadratic dissipation rate $v^T R v = d_1 v_1^2 + d_2 v_2^2$ for
`Papers.arxiv_2204_12269.iwpPHDissipation`. -/
theorem dotProduct_mulVec_iwpPHDissipation (d₁ d₂ : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ iwpPHDissipation d₁ d₂ *ᵥ v = d₁ * (v 1) ^ 2 + d₂ * (v 2) ^ 2 := by
  simp only [iwpPHDissipation_mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons]; ring

/-- Positive semidefiniteness of `Papers.arxiv_2204_12269.iwpPHDissipation` for `0 ≤ d₁` and
`0 ≤ d₂`. -/
theorem posSemidef_iwpPHDissipation {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    (iwpPHDissipation d₁ d₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_iwpPHDissipation d₁ d₂
  · simp only [star_trivial, dotProduct_mulVec_iwpPHDissipation]; positivity

/-- Input port matrix $G = [0, 0, 1]^T$ applying the net wheel torque $u = M - M_S$ to $p_2$. -/
def iwpPHInputMatrix : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
theorem iwpPHInputMatrix_def :
    iwpPHInputMatrix = Matrix.of fun i _ ↦ if i = 2 then 1 else 0 := rfl
@[simp, grind =] theorem iwpPHInputMatrix_mulVec (u : Fin 1 → ℝ) :
    iwpPHInputMatrix *ᵥ u = ![0, 0, u 0] := by
  ext i; fin_cases i <;> simp [iwpPHInputMatrix_def, mulVec, dotProduct]

/-- Collocated power-conjugate output $y = G^T \partial_x H = -(p_1 - p_2)/\theta_1 + p_2/\theta_2$
of the non-sticking port-Hamiltonian representation. -/
theorem phOutput_iwp (θ₁ θ₂ a : ℝ) (xp : Fin 3 → ℝ) :
    phOutput iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) xp =
      ![-(xp 1 - xp 2) / θ₁ + xp 2 / θ₂] := by
  ext i; fin_cases i; simp [phOutput_def, iwpPHInputMatrix_def, mulVec, dotProduct]

/-- The non-sticking inertia wheel pendulum `(iwpPHInterconnection, iwpPHDissipation d₁ d₂,
iwpShiftedHamiltonian θ₁ θ₂ a, iwpHamiltonianGrad θ₁ θ₂ a)` satisfies `Dynamics.IsPortHamiltonian`
for `0 < θ₁`, `0 < θ₂`, `0 ≤ d₁`, and `0 ≤ d₂`. -/
theorem isPortHamiltonian_iwp {θ₁ θ₂ d₁ d₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) :
    IsPortHamiltonian iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      (iwpShiftedHamiltonian θ₁ θ₂ a) (iwpHamiltonianGrad θ₁ θ₂ a) :=
  isPortHamiltonian_iff.mpr ⟨transpose_iwpPHInterconnection, posSemidef_iwpPHDissipation hd₁ hd₂,
    hasFDerivAt_iwpShiftedHamiltonian θ₁ θ₂ a, iwpShiftedHamiltonian_nonneg hθ₁ hθ₂ a⟩

/-- Instantaneous power-balance identity along any curve satisfying the non-sticking
port-Hamiltonian ODE at time `t`, stated directly for the unshifted
`Papers.arxiv_2204_12269.iwpHamiltonian`. -/
theorem hasDerivAt_iwpHamiltonian_along {θ₁ θ₂ a d₁ d₂ : ℝ} {xp : ℝ → Fin 3 → ℝ}
    {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) (u t)) t) :
    HasDerivAt (fun τ ↦ iwpHamiltonian θ₁ θ₂ a (xp τ))
      (phOutput iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) ⬝ᵥ u t -
        iwpHamiltonianGrad θ₁ θ₂ a (xp t) ⬝ᵥ
          iwpPHDissipation d₁ d₂ *ᵥ iwpHamiltonianGrad θ₁ θ₂ a (xp t)) t := by
  rw [← dotProduct_gradH_phVectorField transpose_iwpPHInterconnection iwpPHInputMatrix
    (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) (u t)]
  exact hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hxp (hasFDerivAt_iwpHamiltonian θ₁ θ₂ a (xp t))

/-- Integral Willems dissipation inequality on `[t₀, t₁]` for the unshifted
`Papers.arxiv_2204_12269.iwpHamiltonian` (`0 < θ₁`, `0 < θ₂`, `0 ≤ d₁`, `0 ≤ d₂`, `t₀ ≤ t₁`). -/
theorem iwpHamiltonian_sub_le_integral_supply {θ₁ θ₂ d₁ d₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {xp : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (htraj : IsPortHamiltonianTrajectoryOn iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) xp u (Set.Icc t₀ t₁))
    (hgrad : ContinuousOn (fun t ↦ iwpHamiltonianGrad θ₁ θ₂ a (xp t)) (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    iwpHamiltonian θ₁ θ₂ a (xp t₁) - iwpHamiltonian θ₁ θ₂ a (xp t₀) ≤
      ∫ t in t₀..t₁, phOutput iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) ⬝ᵥ u t := by
  have hshift := H_sub_H_le_integral_supply_of_continuous ht
    (isPortHamiltonian_iwp hθ₁ hθ₂ hd₁ hd₂ a) htraj hgrad hu
  simp only [iwpShiftedHamiltonian_def] at hshift; linarith

/-- Pushforward of `Papers.arxiv_2204_12269.nonAdherentVectorField` under
`Papers.arxiv_2204_12269.iwpMomentumLinearMap` equals the port-Hamiltonian vector field with
input `![M - Ms]` (`0 < θ₁`, `0 < θ₂`). -/
theorem iwpMomentumLinearMap_nonAdherentVectorField {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) :
    iwpMomentumLinearMap θ₁ θ₂ (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x) =
      phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
        (iwpHamiltonianGrad θ₁ θ₂ a) (iwpMomentumLinearMap θ₁ θ₂ x) ![M - Ms] := by
  have h1 : θ₁ ≠ 0 := hθ₁.ne'
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have hsum : θ₁ + θ₂ ≠ 0 := (add_pos hθ₁ hθ₂).ne'
  rw [phVectorField_def, iwpHamiltonianGrad_momentum h1 h2, sub_mulVec,
    iwpPHInterconnection_mulVec, iwpPHDissipation_mulVec, iwpPHInputMatrix_mulVec]
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, iwpMomentumLinearMap_apply_one, nonAdherentVectorField_one,
      nonAdherentVectorField_two, one_div_iwpReducedInertia h1 h2 hsum, Pi.add_apply, Pi.sub_apply,
      cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons]
    field_simp; ring
  · simp only [Fin.reduceFinMk, iwpMomentumLinearMap_apply_two, nonAdherentVectorField_one,
      nonAdherentVectorField_two, one_div_iwpReducedInertia h1 h2 hsum, Pi.add_apply, Pi.sub_apply,
      cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons,
      head_cons]
    field_simp; ring

private lemma hasDerivAt_iwpMomentumLinearMap_comp_iff {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    {x : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (iwpMomentumLinearMap θ₁ θ₂ ∘ x) (iwpMomentumLinearMap θ₁ θ₂ v) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_two,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, (h1.const_mul (θ₁ + θ₂)).add (h2.const_mul θ₂),
    (h1.add h2).const_mul θ₂⟩, fun ⟨hp0, hp1, hp2⟩ ↦ ⟨hp0, ?_, ?_⟩⟩
  · have hfun : (fun s ↦ (iwpMomentumLinearMap θ₁ θ₂ (x s) 1 -
        iwpMomentumLinearMap θ₁ θ₂ (x s) 2) / θ₁) = fun s ↦ x s 1 := funext fun s ↦ by
      simpa only [iwpMomentumEquiv_symm_apply_one hθ₁ hθ₂] using
        congr_fun (iwpMomentumEquiv_symm_momentumLinearMap hθ₁ hθ₂ (x s)) 1
    have hval : (iwpMomentumLinearMap θ₁ θ₂ v 1 - iwpMomentumLinearMap θ₁ θ₂ v 2) / θ₁ = v 1 := by
      simpa only [iwpMomentumEquiv_symm_apply_one hθ₁ hθ₂] using
        congr_fun (iwpMomentumEquiv_symm_momentumLinearMap hθ₁ hθ₂ v) 1
    exact hfun ▸ hval ▸ ((hp1.sub hp2).div_const θ₁)
  · have hfun : (fun s ↦ -(iwpMomentumLinearMap θ₁ θ₂ (x s) 1 -
        iwpMomentumLinearMap θ₁ θ₂ (x s) 2) / θ₁ + iwpMomentumLinearMap θ₁ θ₂ (x s) 2 / θ₂) =
        fun s ↦ x s 2 := funext fun s ↦ by
      simpa only [iwpMomentumEquiv_symm_apply_two hθ₁ hθ₂] using
        congr_fun (iwpMomentumEquiv_symm_momentumLinearMap hθ₁ hθ₂ (x s)) 2
    have hval : -(iwpMomentumLinearMap θ₁ θ₂ v 1 - iwpMomentumLinearMap θ₁ θ₂ v 2) / θ₁ +
        iwpMomentumLinearMap θ₁ θ₂ v 2 / θ₂ = v 2 := by
      simpa only [iwpMomentumEquiv_symm_apply_two hθ₁ hθ₂] using
        congr_fun (iwpMomentumEquiv_symm_momentumLinearMap hθ₁ hθ₂ v) 2
    exact hfun ▸ hval ▸ (((hp1.sub hp2).neg.div_const θ₁).add (hp2.div_const θ₂))

/-- Pointwise ODE equivalence at time `t` between the non-sticking velocity state equation driven
by `Papers.arxiv_2204_12269.nonAdherentVectorField` and the port-Hamiltonian state equation for
`iwpMomentumLinearMap θ₁ θ₂ ∘ x` (`0 < θ₁`, `0 < θ₂`). -/
theorem hasDerivAt_nonAdherent_iff_phTrajectory {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ M Ms : ℝ) (x : ℝ → Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt x (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms (x t)) t ↔
      HasDerivAt (iwpMomentumLinearMap θ₁ θ₂ ∘ x)
        (phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
          (iwpHamiltonianGrad θ₁ θ₂ a) (iwpMomentumLinearMap θ₁ θ₂ (x t)) ![M - Ms]) t := by
  rw [hasDerivAt_iwpMomentumLinearMap_comp_iff hθ₁.ne' hθ₂.ne',
    iwpMomentumLinearMap_nonAdherentVectorField hθ₁ hθ₂]

/-- Trajectory-level equivalence on `s` between `Dynamics.IsPortHamiltonianTrajectoryOn` for
`iwpMomentumLinearMap θ₁ θ₂ ∘ x` with input `t ↦ ![M t - Ms t]` and the non-sticking reduced ODE
driven by `Papers.arxiv_2204_12269.nonAdherentVectorField` (`0 < θ₁`, `0 < θ₂`). -/
theorem isPortHamiltonianTrajectoryOn_iwp_iff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (a d₁ d₂ : ℝ) (M Ms : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    IsPortHamiltonianTrajectoryOn iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
      (iwpHamiltonianGrad θ₁ θ₂ a) (iwpMomentumLinearMap θ₁ θ₂ ∘ x) (fun t ↦ ![M t - Ms t]) s ↔
      ∀ t ∈ s, HasDerivAt x (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ (M t) (Ms t) (x t)) t := by
  rw [isPortHamiltonianTrajectoryOn_iff]
  exact forall₂_congr fun t _ ↦
    (hasDerivAt_nonAdherent_iff_phTrajectory hθ₁ hθ₂ a d₁ d₂ (M t) (Ms t) x t).symm

end NonStickingPortHamiltonian

/-! ### 3. Sticking Port-Hamiltonian Representation and Dissipation Matrix Discrepancy -/

section StickingPortHamiltonian

/-- Linear Legendre coordinate map sending $[\varphi_1, \omega_1]^T$ to
$[\varphi_1, p_1]^T = [\varphi_1, \theta \omega_1]^T$ for effective pendulum inertia `θ`. -/
noncomputable def stickingMomentumLinearMap (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0, θ * x 1]
  map_add' x y := funext <| Fin.forall_fin_two.mpr ⟨rfl, by dsimp; ring⟩
  map_smul' c x := funext <| Fin.forall_fin_two.mpr ⟨rfl, by dsimp; ring⟩
theorem stickingMomentumLinearMap_def (θ : ℝ) (x : Fin 2 → ℝ) :
    stickingMomentumLinearMap θ x = ![x 0, θ * x 1] := rfl
@[simp, grind =] theorem stickingMomentumLinearMap_apply_zero (θ : ℝ) (x : Fin 2 → ℝ) :
    stickingMomentumLinearMap θ x 0 = x 0 := rfl
@[simp, grind =] theorem stickingMomentumLinearMap_apply_one (θ : ℝ) (x : Fin 2 → ℝ) :
    stickingMomentumLinearMap θ x 1 = θ * x 1 := rfl

/-- Regular Legendre linear equivalence between planar velocity state $[\varphi_1, \omega_1]^T$ and
momentum state $[\varphi_1, p_1]^T$ when $\theta \ne 0$. -/
noncomputable def stickingMomentumEquiv {θ : ℝ} (hθ : θ ≠ 0) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toLinearMap := stickingMomentumLinearMap θ
  invFun xp := ![xp 0, xp 1 / θ]
  left_inv x := funext <| Fin.forall_fin_two.mpr ⟨rfl, mul_div_cancel_left₀ (x 1) hθ⟩
  right_inv xp := funext <| Fin.forall_fin_two.mpr ⟨rfl, mul_div_cancel₀ (xp 1) hθ⟩

@[simp, grind =] theorem coe_stickingMomentumEquiv {θ : ℝ} (hθ : θ ≠ 0) :
    (stickingMomentumEquiv hθ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = stickingMomentumLinearMap θ := rfl
@[simp, grind =] theorem stickingMomentumEquiv_apply {θ : ℝ} (hθ : θ ≠ 0) (x : Fin 2 → ℝ) :
    stickingMomentumEquiv hθ x = stickingMomentumLinearMap θ x := rfl
theorem stickingMomentumEquiv_symm_apply {θ : ℝ} (hθ : θ ≠ 0) (xp : Fin 2 → ℝ) :
    (stickingMomentumEquiv hθ).symm xp = ![xp 0, xp 1 / θ] := rfl
@[simp, grind =] theorem stickingMomentumEquiv_symm_apply_zero {θ : ℝ} (hθ : θ ≠ 0)
    (xp : Fin 2 → ℝ) : (stickingMomentumEquiv hθ).symm xp 0 = xp 0 := rfl
@[simp, grind =] theorem stickingMomentumEquiv_symm_apply_one {θ : ℝ} (hθ : θ ≠ 0)
    (xp : Fin 2 → ℝ) : (stickingMomentumEquiv hθ).symm xp 1 = xp 1 / θ := rfl
@[simp, grind =] theorem stickingMomentumEquiv_symm_momentumLinearMap {θ : ℝ} (hθ : θ ≠ 0)
    (x : Fin 2 → ℝ) : (stickingMomentumEquiv hθ).symm (stickingMomentumLinearMap θ x) = x :=
  (stickingMomentumEquiv hθ).symm_apply_apply x
@[simp, grind =] theorem stickingMomentumLinearMap_momentumEquiv_symm {θ : ℝ} (hθ : θ ≠ 0)
    (xp : Fin 2 → ℝ) : stickingMomentumLinearMap θ ((stickingMomentumEquiv hθ).symm xp) = xp :=
  (stickingMomentumEquiv hθ).apply_symm_apply xp

/-- Sticking Hamiltonian $H(\varphi_1, p_1) = \frac{1}{2\theta} p_1^2 + a \cos(\varphi_1)$
parameterized by effective pendulum inertia `θ`. -/
noncomputable def stickingHamiltonian (θ a : ℝ) (xp : Fin 2 → ℝ) : ℝ :=
  (1 / (2 * θ)) * (xp 1) ^ 2 + a * Real.cos (xp 0)
theorem stickingHamiltonian_def (θ a : ℝ) (xp : Fin 2 → ℝ) :
    stickingHamiltonian θ a xp = (1 / (2 * θ)) * (xp 1) ^ 2 + a * Real.cos (xp 0) := rfl
@[simp, grind =] theorem stickingHamiltonian_zero (θ a : ℝ) :
    stickingHamiltonian θ a 0 = a := by simp [stickingHamiltonian_def]
@[simp, grind =] theorem stickingHamiltonian_vecCons (θ a φ₁ p₁ : ℝ) :
    stickingHamiltonian θ a ![φ₁, p₁] = (1 / (2 * θ)) * p₁ ^ 2 + a * Real.cos φ₁ := rfl

/-- Uniform lower bound $-|a| \le H(\varphi_1, p_1)$ on
`Papers.arxiv_2204_12269.stickingHamiltonian` (`0 < θ`). -/
theorem neg_abs_le_stickingHamiltonian {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (xp : Fin 2 → ℝ) :
    -|a| ≤ stickingHamiltonian θ a xp := by
  rw [stickingHamiltonian_def]
  linarith [mul_nonneg (div_pos one_pos (mul_pos two_pos hθ)).le (sq_nonneg (xp 1)),
    neg_abs_le_mul_cos a (xp 0)]

/-- Nonnegative shifted sticking Hamiltonian $H(\varphi_1, p_1) + |a|$. -/
noncomputable def stickingShiftedHamiltonian (θ a : ℝ) (xp : Fin 2 → ℝ) : ℝ :=
  stickingHamiltonian θ a xp + |a|
theorem stickingShiftedHamiltonian_def (θ a : ℝ) (xp : Fin 2 → ℝ) :
    stickingShiftedHamiltonian θ a xp = stickingHamiltonian θ a xp + |a| := rfl

/-- Nonnegativity of `Papers.arxiv_2204_12269.stickingShiftedHamiltonian` for `0 < θ`. -/
theorem stickingShiftedHamiltonian_nonneg {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (xp : Fin 2 → ℝ) :
    0 ≤ stickingShiftedHamiltonian θ a xp := by
  rw [stickingShiftedHamiltonian_def]; linarith [neg_abs_le_stickingHamiltonian hθ a xp]

/-- Under `Papers.arxiv_2204_12269.stickingMomentumLinearMap` (`θ ≠ 0`),
`Papers.arxiv_2204_12269.stickingHamiltonian` equals the planar mechanical energy
$\frac{1}{2}\theta \omega_1^2 + a \cos(\varphi_1)$. -/
theorem stickingHamiltonian_momentum_eq_energy {θ : ℝ} (hθ : θ ≠ 0) (a φ₁ ω₁ : ℝ) :
    stickingHamiltonian θ a (stickingMomentumLinearMap θ ![φ₁, ω₁]) =
      (1 / 2) * θ * ω₁ ^ 2 + a * Real.cos φ₁ := by
  rw [stickingHamiltonian_def]
  simp only [stickingMomentumLinearMap_apply_zero, stickingMomentumLinearMap_apply_one,
    cons_val_zero, cons_val_one]
  have hpow : (θ * ω₁) ^ 2 = θ * (θ * ω₁ ^ 2) := by ring
  rw [hpow, one_div_mul_eq_div, mul_comm (2 : ℝ) θ, ← div_div, mul_div_cancel_left₀ _ hθ]; ring

/-- Legendre transformation identity $p_1 \omega_1 - L(\varphi_1, \omega_1) = H(\varphi_1, p_1)$
from `Papers.arxiv_2204_12269.stictionLagrangian` to
`Papers.arxiv_2204_12269.stickingHamiltonian` (`θ ≠ 0`). -/
theorem sticking_legendre_transform {θ : ℝ} (hθ : θ ≠ 0) (a φ₁ ω₁ : ℝ) :
    let xp := stickingMomentumLinearMap θ ![φ₁, ω₁]
    xp 1 * ω₁ - stictionLagrangian θ a φ₁ ω₁ = stickingHamiltonian θ a xp := by
  dsimp only
  rw [stickingHamiltonian_momentum_eq_energy hθ a φ₁ ω₁, stictionLagrangian_def]
  simp only [stickingMomentumLinearMap_apply_one, cons_val_zero, cons_val_one]; ring

/-- Holonomic reduction of `Papers.arxiv_2204_12269.iwpHamiltonian` at locked wheel velocity
`ω₂ = 0` yields `stickingHamiltonian (θ₁ + θ₂) a` at the combined-inertia momentum (`θ₁ ≠ 0`,
`θ₂ ≠ 0`, `θ₁ + θ₂ ≠ 0`). -/
theorem iwpHamiltonian_at_zero_wheel_vel {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (hsum : θ₁ + θ₂ ≠ 0) (a φ₁ ω₁ : ℝ) :
    iwpHamiltonian θ₁ θ₂ a (iwpMomentumLinearMap θ₁ θ₂ ![φ₁, ω₁, 0]) =
      stickingHamiltonian (θ₁ + θ₂) a (stickingMomentumLinearMap (θ₁ + θ₂) ![φ₁, ω₁]) := by
  rw [iwpHamiltonian_momentum_eq_energy hθ₁ hθ₂ a φ₁ 0 ω₁ 0,
    stickingHamiltonian_momentum_eq_energy hsum a φ₁ ω₁, iwpKineticEnergy_vecCons,
    iwpPotentialEnergy_vecCons]; ring

/-- Gradient vector $\partial_x H = [-a \sin(\varphi_1), p_1 / \theta]^T$ of
`Papers.arxiv_2204_12269.stickingHamiltonian`. -/
noncomputable def stickingHamiltonianGrad (θ a : ℝ) (xp : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-a * Real.sin (xp 0), xp 1 / θ]
theorem stickingHamiltonianGrad_def (θ a : ℝ) (xp : Fin 2 → ℝ) :
    stickingHamiltonianGrad θ a xp = ![-a * Real.sin (xp 0), xp 1 / θ] := rfl
@[simp, grind =] theorem stickingHamiltonianGrad_zero (θ a : ℝ) (xp : Fin 2 → ℝ) :
    stickingHamiltonianGrad θ a xp 0 = -a * Real.sin (xp 0) := rfl
@[simp, grind =] theorem stickingHamiltonianGrad_one (θ a : ℝ) (xp : Fin 2 → ℝ) :
    stickingHamiltonianGrad θ a xp 1 = xp 1 / θ := rfl

/-- Evaluating `Papers.arxiv_2204_12269.stickingHamiltonianGrad` at
`stickingMomentumLinearMap θ x` recovers `![-a * Real.sin (x 0), x 1]` when `θ ≠ 0`. -/
@[grind =] theorem stickingHamiltonianGrad_momentum {θ : ℝ} (hθ : θ ≠ 0) (a : ℝ) (x : Fin 2 → ℝ) :
    stickingHamiltonianGrad θ a (stickingMomentumLinearMap θ x) = ![-a * Real.sin (x 0), x 1] :=
  funext <| Fin.forall_fin_two.mpr ⟨rfl, by simp [mul_div_cancel_left₀ (x 1) hθ]⟩

/-- Fréchet derivative of `Papers.arxiv_2204_12269.stickingHamiltonian` at `xp` is represented
via `Dynamics.dotProductCLM` by `Papers.arxiv_2204_12269.stickingHamiltonianGrad`. -/
theorem hasFDerivAt_stickingHamiltonian (θ a : ℝ) (xp : Fin 2 → ℝ) :
    HasFDerivAt (stickingHamiltonian θ a) (dotProductCLM (stickingHamiltonianGrad θ a xp)) xp := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hsq := ((hasDerivAt_pow 2 (p1 xp)).comp_hasFDerivAt xp
    (p1.hasFDerivAt (x := xp))).const_mul (1 / (2 * θ))
  have hcos := ((Real.hasDerivAt_cos (p0 xp)).comp_hasFDerivAt xp
    (p0.hasFDerivAt (x := xp))).const_mul a
  have hsum : HasFDerivAt (stickingHamiltonian θ a) _ xp := hsq.fun_add hcos
  refine hsum.congr_fderiv ?_
  have hc : (1 / (2 * θ)) * (2 * xp 1) = xp 1 / θ := by
    rw [one_div_mul_eq_div, mul_div_mul_left _ _ two_ne_zero]
  ext h
  simp only [add_apply, smul_apply, p0, p1, ContinuousLinearMap.proj_apply, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, smul_eq_mul, dotProductCLM_apply, dotProduct, Fin.sum_univ_two,
    stickingHamiltonianGrad_zero, stickingHamiltonianGrad_one]
  linear_combination h 1 * hc

/-- Fréchet derivative of `Papers.arxiv_2204_12269.stickingShiftedHamiltonian` at `xp` is
represented via `Dynamics.dotProductCLM` by `Papers.arxiv_2204_12269.stickingHamiltonianGrad`. -/
theorem hasFDerivAt_stickingShiftedHamiltonian (θ a : ℝ) (xp : Fin 2 → ℝ) :
    HasFDerivAt (stickingShiftedHamiltonian θ a)
      (dotProductCLM (stickingHamiltonianGrad θ a xp)) xp :=
  (hasFDerivAt_stickingHamiltonian θ a xp).add_const |a|

/-- Canonical skew-symmetric $2 \times 2$ interconnection matrix
$J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ of the sticking pendulum subsystem. -/
def stickingPHInterconnection : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
theorem stickingPHInterconnection_def : stickingPHInterconnection =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl
theorem stickingPHInterconnection_apply (i j : Fin 2) : stickingPHInterconnection i j =
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- Skew-symmetry $J^T = -J$ of `Papers.arxiv_2204_12269.stickingPHInterconnection`. -/
@[simp, grind =] theorem transpose_stickingPHInterconnection :
    stickingPHInterconnectionᵀ = -stickingPHInterconnection := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stickingPHInterconnection_apply]
@[simp, grind =] theorem stickingPHInterconnection_mulVec (v : Fin 2 → ℝ) :
    stickingPHInterconnection *ᵥ v = ![v 1, -v 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, stickingPHInterconnection_apply]

/-- Repaired $2 \times 2$ dissipation matrix $R = \mathrm{diag}(0, d_1)$ placing pendulum viscous
damping in the momentum coordinate $p_1$ of state $x = [\varphi_1, p_1]^T$. -/
def stickingPHDissipation (d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, d₁]
theorem stickingPHDissipation_def (d₁ : ℝ) :
    stickingPHDissipation d₁ = Matrix.diagonal ![0, d₁] := rfl

/-- Symmetry $R^T = R$ of `Papers.arxiv_2204_12269.stickingPHDissipation`. -/
theorem isSymm_stickingPHDissipation (d₁ : ℝ) : (stickingPHDissipation d₁).IsSymm := by
  rw [Matrix.IsSymm, stickingPHDissipation_def, Matrix.diagonal_transpose]
@[simp, grind =] theorem transpose_stickingPHDissipation (d₁ : ℝ) :
    (stickingPHDissipation d₁)ᵀ = stickingPHDissipation d₁ := isSymm_stickingPHDissipation d₁
@[simp, grind =] theorem stickingPHDissipation_mulVec (d₁ : ℝ) (v : Fin 2 → ℝ) :
    stickingPHDissipation d₁ *ᵥ v = ![0, d₁ * v 1] := by
  ext i; fin_cases i <;> simp [stickingPHDissipation_def, Matrix.mulVec_diagonal]

/-- Quadratic dissipation rate $v^T R v = d_1 v_1^2$ for
`Papers.arxiv_2204_12269.stickingPHDissipation`. -/
theorem dotProduct_mulVec_stickingPHDissipation (d₁ : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ stickingPHDissipation d₁ *ᵥ v = d₁ * (v 1) ^ 2 := by
  simp only [stickingPHDissipation_mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero,
    cons_val_one]; ring

/-- Positive semidefiniteness of `Papers.arxiv_2204_12269.stickingPHDissipation` for `0 ≤ d₁`. -/
theorem posSemidef_stickingPHDissipation {d₁ : ℝ} (hd₁ : 0 ≤ d₁) :
    (stickingPHDissipation d₁).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_stickingPHDissipation d₁
  · simp only [star_trivial, dotProduct_mulVec_stickingPHDissipation]; positivity

/-- The repaired sticking pendulum representation `(stickingPHInterconnection,
stickingPHDissipation d₁, stickingShiftedHamiltonian θ a, stickingHamiltonianGrad θ a)` satisfies
`Dynamics.IsPortHamiltonian` for `0 < θ` and `0 ≤ d₁`. -/
theorem isPortHamiltonian_sticking {θ d₁ : ℝ} (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) (a : ℝ) :
    IsPortHamiltonian stickingPHInterconnection (stickingPHDissipation d₁)
      (stickingShiftedHamiltonian θ a) (stickingHamiltonianGrad θ a) :=
  isPortHamiltonian_iff.mpr ⟨transpose_stickingPHInterconnection,
    posSemidef_stickingPHDissipation hd₁, hasFDerivAt_stickingShiftedHamiltonian θ a,
    stickingShiftedHamiltonian_nonneg hθ a⟩

/-- Instantaneous energy-dissipation identity
$\frac{\mathrm{d}}{\mathrm{d}t} H = -d_1 (p_1/\theta)^2$ along any curve satisfying the repaired
sticking port-Hamiltonian ODE at time `t`. -/
theorem hasDerivAt_stickingHamiltonian_along {θ a d₁ : ℝ} {xp : ℝ → Fin 2 → ℝ}
    {u : ℝ → Fin 0 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) (xp t) (u t)) t) :
    HasDerivAt (fun τ ↦ stickingHamiltonian θ a (xp τ)) (-(d₁ * (xp t 1 / θ) ^ 2)) t := by
  have hraw := hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hxp
    (hasFDerivAt_stickingHamiltonian θ a (xp t))
  rw [dotProduct_gradH_phVectorField transpose_stickingPHInterconnection] at hraw
  refine hraw.congr_deriv ?_
  rw [phOutput_def, Matrix.transpose_zero, Matrix.zero_mulVec, zero_dotProduct,
    dotProduct_mulVec_stickingPHDissipation, stickingHamiltonianGrad_one, zero_sub]

/-- Monotonicity $H(x(t_1)) \le H(x(t_0))$ of the unshifted
`Papers.arxiv_2204_12269.stickingHamiltonian` along repaired sticking trajectories on `[t₀, t₁]`
(`0 < θ`, `0 ≤ d₁`, `t₀ ≤ t₁`). -/
theorem stickingHamiltonian_le_of_trajectory {θ d₁ : ℝ} (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) (a : ℝ)
    {xp : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 0 → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (htraj : IsPortHamiltonianTrajectoryOn stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) xp u (Set.Icc t₀ t₁))
    (hgrad : ContinuousOn (fun t ↦ stickingHamiltonianGrad θ a (xp t)) (Set.Icc t₀ t₁)) :
    stickingHamiltonian θ a (xp t₁) ≤ stickingHamiltonian θ a (xp t₀) := by
  have hRg : ContinuousOn (fun t ↦ stickingPHDissipation d₁ *ᵥ stickingHamiltonianGrad θ a (xp t))
      (Set.Icc t₀ t₁) := by
    simpa only [Function.comp_def, mulVecCLM_apply] using
      (mulVecCLM (stickingPHDissipation d₁)).continuous.comp_continuousOn hgrad
  have hshift := H_le_H_of_input_eq_zero ht (isPortHamiltonian_sticking hθ hd₁ a) htraj
    (fun t _ ↦ Subsingleton.elim (u t) 0)
    ((continuousOn_dotProduct hgrad hRg).intervalIntegrable_of_Icc ht)
  simp only [stickingShiftedHamiltonian_def] at hshift; linarith

/-- Explicit coordinate formula $[p_1 / \theta, a \sin(\varphi_1) - d_1 (p_1 / \theta)]^T$ for the
repaired sticking port-Hamiltonian vector field. -/
theorem phVectorField_sticking (θ a d₁ : ℝ) (xp : Fin 2 → ℝ) (u : Fin 0 → ℝ) :
    phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) xp u =
      ![xp 1 / θ, a * Real.sin (xp 0) - d₁ * (xp 1 / θ)] := by
  rw [phVectorField_def, sub_mulVec, stickingPHInterconnection_mulVec, stickingPHDissipation_mulVec,
    Matrix.zero_mulVec, add_zero]
  ext i; fin_cases i <;> simp

/-- Pushforward of `Papers.arxiv_2204_12269.stickingReducedVectorField` under
`Papers.arxiv_2204_12269.stickingMomentumLinearMap` equals the repaired sticking port-Hamiltonian
vector field for any `0 < θ` (covering both `θ = θ₁` and `θ = θ₁ + θ₂`). -/
theorem stickingMomentumLinearMap_stickingReducedVectorField {θ : ℝ} (hθ : 0 < θ)
    (a d₁ : ℝ) (x : Fin 2 → ℝ) (u : Fin 0 → ℝ) :
    stickingMomentumLinearMap θ (stickingReducedVectorField θ a d₁ x) =
      phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
        (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
        (stickingMomentumLinearMap θ x) u := by
  have h0 : θ ≠ 0 := hθ.ne'
  rw [phVectorField_sticking]
  refine funext (Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel_left₀ (x 1) h0], ?_⟩)
  simp only [Fin.isValue, stickingMomentumLinearMap_apply_zero, stickingMomentumLinearMap_apply_one,
    stickingReducedVectorField_one, cons_val_zero, cons_val_one, mul_div_cancel_left₀ (x 1) h0]
  field_simp

private lemma hasDerivAt_stickingMomentumLinearMap_comp_iff {θ : ℝ} (hθ : θ ≠ 0)
    {x : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (stickingMomentumLinearMap θ ∘ x) (stickingMomentumLinearMap θ v) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, hx1.const_mul θ⟩, fun ⟨hp0, hp1⟩ ↦ ⟨hp0, ?_⟩⟩
  have hfun : (fun s ↦ stickingMomentumLinearMap θ (x s) 1 / θ) = fun s ↦ x s 1 :=
    funext fun s ↦ mul_div_cancel_left₀ (x s 1) hθ
  have hval : stickingMomentumLinearMap θ v 1 / θ = v 1 := mul_div_cancel_left₀ (v 1) hθ
  exact hfun ▸ hval ▸ (hp1.div_const θ)

/-- Pointwise ODE equivalence at time `t` between
`Papers.arxiv_2204_12269.stickingReducedVectorField` and the repaired sticking port-Hamiltonian
ODE for `stickingMomentumLinearMap θ ∘ x` (`0 < θ`). -/
theorem hasDerivAt_stickingReduced_iff_phTrajectory {θ : ℝ} (hθ : 0 < θ) (a d₁ : ℝ)
    (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 0 → ℝ) (t : ℝ) :
    HasDerivAt x (stickingReducedVectorField θ a d₁ (x t)) t ↔
      HasDerivAt (stickingMomentumLinearMap θ ∘ x)
        (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
          (stickingMomentumLinearMap θ (x t)) (u t)) t := by
  rw [hasDerivAt_stickingMomentumLinearMap_comp_iff hθ.ne',
    stickingMomentumLinearMap_stickingReducedVectorField hθ a d₁ (x t) (u t)]

/-- Trajectory-level equivalence on `s` between `Dynamics.IsPortHamiltonianTrajectoryOn` for the
repaired sticking system and `Papers.arxiv_2204_12269.stickingReducedVectorField` (`0 < θ`,
covering both `θ = θ₁` and `θ = θ₁ + θ₂`). -/
theorem isPortHamiltonianTrajectoryOn_sticking_iff {θ : ℝ} (hθ : 0 < θ) (a d₁ : ℝ)
    (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 0 → ℝ) (s : Set ℝ) :
    IsPortHamiltonianTrajectoryOn stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
      (stickingMomentumLinearMap θ ∘ x) u s ↔
      ∀ t ∈ s, HasDerivAt x (stickingReducedVectorField θ a d₁ (x t)) t := by
  rw [isPortHamiltonianTrajectoryOn_iff]
  exact forall₂_congr fun t _ ↦
    (hasDerivAt_stickingReduced_iff_phTrajectory hθ a d₁ x u t).symm

/-- Relation between the three-dimensional `Papers.arxiv_2204_12269.adherentVectorField` and the
repaired planar sticking port-Hamiltonian vector field for any `0 < θ`. -/
theorem adherentVectorField_momentum_eq_stickingPH {θ : ℝ} (hθ : 0 < θ) (a d₁ : ℝ)
    (x : Fin 3 → ℝ) (u : Fin 0 → ℝ) :
    stickingMomentumLinearMap θ ![adherentVectorField θ a d₁ x 0, adherentVectorField θ a d₁ x 1] =
      phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
        (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
        (stickingMomentumLinearMap θ ![x 0, x 1]) u := by
  have heq : ![adherentVectorField θ a d₁ x 0, adherentVectorField θ a d₁ x 1] =
      stickingReducedVectorField θ a d₁ ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [heq, stickingMomentumLinearMap_stickingReducedVectorField hθ]

/-- Equivalence between a 3D `Papers.arxiv_2204_12269.adherentVectorField` trajectory at time `t`
and the repaired 2D sticking port-Hamiltonian trajectory paired with zero wheel angular
acceleration (`0 < θ`). -/
theorem hasDerivAt_adherent_iff_stickingPHTrajectory {θ : ℝ} (hθ : 0 < θ) (a d₁ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (u : ℝ → Fin 0 → ℝ) (t : ℝ) :
    HasDerivAt x (adherentVectorField θ a d₁ (x t)) t ↔
      HasDerivAt (fun s ↦ stickingMomentumLinearMap θ ![x s 0, x s 1])
          (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
            (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
            (stickingMomentumLinearMap θ ![x t 0, x t 1]) (u t)) t ∧
        HasDerivAt (fun s ↦ x s 2) 0 t := by
  let x2 : ℝ → Fin 2 → ℝ := fun s ↦ ![x s 0, x s 1]
  change HasDerivAt x (adherentVectorField θ a d₁ (x t)) t ↔
    HasDerivAt (stickingMomentumLinearMap θ ∘ x2)
        (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
          (stickingMomentumLinearMap θ (x2 t)) (u t)) t ∧
      HasDerivAt (fun s ↦ x s 2) 0 t
  rw [← hasDerivAt_stickingReduced_iff_phTrajectory hθ a d₁ x2 u t, hasDerivAt_pi, hasDerivAt_pi,
    Fin.forall_fin_succ, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, h2⟩, fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

/-- Specialization of `Papers.arxiv_2204_12269.hasDerivAt_adherent_iff_stickingPHTrajectory` to
locked-wheel curves `s ↦ ![φ₁ s, ω₁ s, 0]` (`0 < θ`, covering both `θ = θ₁` and `θ = θ₁ + θ₂`). -/
theorem hasDerivAt_adherent_zero_wheel_iff_stickingPHTrajectory {θ : ℝ} (hθ : 0 < θ) (a d₁ : ℝ)
    (φ₁ ω₁ : ℝ → ℝ) (u : ℝ → Fin 0 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ![φ₁ s, ω₁ s, 0]) (adherentVectorField θ a d₁ ![φ₁ t, ω₁ t, 0]) t ↔
      HasDerivAt (fun s ↦ stickingMomentumLinearMap θ ![φ₁ s, ω₁ s])
        (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
          (stickingMomentumLinearMap θ ![φ₁ t, ω₁ t]) (u t)) t := by
  rw [hasDerivAt_adherent_iff_stickingPHTrajectory hθ a d₁ (fun s ↦ ![φ₁ s, ω₁ s, 0]) u t]
  simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, hasDerivAt_const, and_true]

/-- Diagonal $2 \times 2$ matrix $\mathrm{diag}(d_1, 0)$ placing the viscous damping coefficient
$d_1$ in the angle coordinate slot $(0, 0)$ rather than the momentum slot $(1, 1)$. -/
def literalStickingPHDissipation (d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₁, 0]
theorem literalStickingPHDissipation_def (d₁ : ℝ) :
    literalStickingPHDissipation d₁ = Matrix.diagonal ![d₁, 0] := rfl
@[simp, grind =] theorem literalStickingPHDissipation_mulVec (d₁ : ℝ) (v : Fin 2 → ℝ) :
    literalStickingPHDissipation d₁ *ᵥ v = ![d₁ * v 0, 0] := by
  ext i; fin_cases i <;> simp [literalStickingPHDissipation_def, Matrix.mulVec_diagonal]

/-- Evaluating `(stickingPHInterconnection - literalStickingPHDissipation d₁) *ᵥ
stickingHamiltonianGrad θ a xp` yields `![d₁ * a * Real.sin (xp 0) + xp 1 / θ, a * Real.sin (xp 0)]`
rather than the damped momentum dynamics `![xp 1 / θ, a * Real.sin (xp 0) - d₁ * (xp 1 / θ)]`. -/
theorem literalStickingPH_mulVec_grad (θ a d₁ : ℝ) (xp : Fin 2 → ℝ) :
    (stickingPHInterconnection - literalStickingPHDissipation d₁) *ᵥ
        stickingHamiltonianGrad θ a xp =
      ![d₁ * a * Real.sin (xp 0) + xp 1 / θ, a * Real.sin (xp 0)] := by
  rw [sub_mulVec, stickingPHInterconnection_mulVec, literalStickingPHDissipation_mulVec]
  exact funext <| Fin.forall_fin_two.mpr ⟨by simp; ring, by simp⟩

/-- For `θ ≠ 0`, the vector field `(stickingPHInterconnection - literalStickingPHDissipation d₁) *ᵥ
stickingHamiltonianGrad θ a (stickingMomentumLinearMap θ x)` agrees with the momentum pushforward of
`Papers.arxiv_2204_12269.stickingReducedVectorField` at `x` if and only if
`d₁ * a * Real.sin (x 0) = 0` and `d₁ * x 1 = 0`. -/
theorem literalStickingPH_eq_stickingReduced_iff {θ : ℝ} (hθ : θ ≠ 0) (a d₁ : ℝ) (x : Fin 2 → ℝ) :
    (stickingPHInterconnection - literalStickingPHDissipation d₁) *ᵥ
        stickingHamiltonianGrad θ a (stickingMomentumLinearMap θ x) =
      stickingMomentumLinearMap θ (stickingReducedVectorField θ a d₁ x) ↔
      d₁ * a * Real.sin (x 0) = 0 ∧ d₁ * x 1 = 0 := by
  have hcancel : θ * ((1 / θ) * (a * Real.sin (x 0) - d₁ * x 1)) =
      a * Real.sin (x 0) - d₁ * x 1 := by field_simp
  rw [literalStickingPH_mulVec_grad, funext_iff, Fin.forall_fin_two]
  simp only [Fin.isValue, stickingMomentumLinearMap_apply_zero, stickingMomentumLinearMap_apply_one,
    stickingReducedVectorField_zero, stickingReducedVectorField_one, cons_val_zero, cons_val_one,
    mul_div_cancel_left₀ _ hθ, hcancel]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- On the laboratory demonstrator parameters (`Papers.arxiv_2204_12269.labTheta1`,
`Papers.arxiv_2204_12269.labTheta2`, `Papers.arxiv_2204_12269.labA`,
`Papers.arxiv_2204_12269.labD1`, `Papers.arxiv_2204_12269.labRS`), the unactuated unit-velocity
state `φ₁ = 0, ω₁ = 1, M = 0` satisfies the stiction condition
`Papers.arxiv_2204_12269.IsInStiction`. -/
theorem isInStiction_lab_unit_vel :
    IsInStiction labTheta1 labTheta2 labA labD1 labRS 0 1 0 := by
  rw [isInStiction_iff, stictionReactionTorque_def, labTheta1_def, labTheta2_def, labA_def,
    labD1_def, labRS_def]
  simp only [Real.sin_zero, mul_zero, zero_add, add_zero, mul_one]; norm_num

/-- On the laboratory demonstrator parameters (`Papers.arxiv_2204_12269.labTheta1`,
`Papers.arxiv_2204_12269.labTheta2`, `Papers.arxiv_2204_12269.labA`,
`Papers.arxiv_2204_12269.labD1`, `Papers.arxiv_2204_12269.labRS`), the unit-angle zero-velocity
state `φ₁ = 1, ω₁ = 0` with motor torque `M = 3 / 1000` satisfies
`Papers.arxiv_2204_12269.IsInStiction`. -/
theorem isInStiction_lab_unit_angle :
    IsInStiction labTheta1 labTheta2 labA labD1 labRS 1 0 (3 / 1000) := by
  rw [isInStiction_iff, stictionReactionTorque_def, labTheta1_def, labTheta2_def, labA_def,
    labD1_def, labRS_def]
  simp only [mul_zero, add_zero]
  have hsin_gt : 3 / 4 < Real.sin (1 : ℝ) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)]
  have hsin_le : Real.sin (1 : ℝ) ≤ 1 := Real.sin_le_one 1
  rw [abs_lt]; constructor <;> nlinarith

/-- On the laboratory demonstrator parameters with inertia `Papers.arxiv_2204_12269.labTheta1`,
at `![0, 1]` (where `Papers.arxiv_2204_12269.isInStiction_lab_unit_vel` holds),
`Papers.arxiv_2204_12269.literalStickingPHDissipation` fails to reproduce the momentum pushforward
of `Papers.arxiv_2204_12269.stickingReducedVectorField`. -/
theorem literalStickingPH_ne_stickingReduced_labTheta1_unit_vel :
    (stickingPHInterconnection - literalStickingPHDissipation labD1) *ᵥ
        stickingHamiltonianGrad labTheta1 labA (stickingMomentumLinearMap labTheta1 ![0, 1]) ≠
      stickingMomentumLinearMap labTheta1
        (stickingReducedVectorField labTheta1 labA labD1 ![0, 1]) := by
  rw [ne_eq, literalStickingPH_eq_stickingReduced_iff labTheta1_pos.ne']
  rintro ⟨_, h1⟩; simp only [cons_val_one, cons_val_zero, mul_one, labD1_def] at h1; norm_num at h1

/-- On the laboratory demonstrator parameters with combined stiction inertia
`Papers.arxiv_2204_12269.labTheta1 + Papers.arxiv_2204_12269.labTheta2`, at `![0, 1]` (where
`Papers.arxiv_2204_12269.isInStiction_lab_unit_vel` holds),
`Papers.arxiv_2204_12269.literalStickingPHDissipation` fails to reproduce the momentum pushforward
of `Papers.arxiv_2204_12269.stickingReducedVectorField`. -/
theorem literalStickingPH_ne_stickingReduced_labCombined_unit_vel :
    (stickingPHInterconnection - literalStickingPHDissipation labD1) *ᵥ
        stickingHamiltonianGrad (labTheta1 + labTheta2) labA
          (stickingMomentumLinearMap (labTheta1 + labTheta2) ![0, 1]) ≠
      stickingMomentumLinearMap (labTheta1 + labTheta2)
        (stickingReducedVectorField (labTheta1 + labTheta2) labA labD1 ![0, 1]) := by
  rw [ne_eq, literalStickingPH_eq_stickingReduced_iff (add_pos labTheta1_pos labTheta2_pos).ne']
  rintro ⟨_, h1⟩; simp only [cons_val_one, cons_val_zero, mul_one, labD1_def] at h1; norm_num at h1

/-- On the laboratory demonstrator parameters with inertia `Papers.arxiv_2204_12269.labTheta1`,
at `![1, 0]` (where `Papers.arxiv_2204_12269.isInStiction_lab_unit_angle` holds),
`Papers.arxiv_2204_12269.literalStickingPHDissipation` introduces a nonzero drift in the angle
coordinate and disagrees with the momentum pushforward of
`Papers.arxiv_2204_12269.stickingReducedVectorField`. -/
theorem literalStickingPH_ne_stickingReduced_labTheta1_unit_angle :
    (stickingPHInterconnection - literalStickingPHDissipation labD1) *ᵥ
        stickingHamiltonianGrad labTheta1 labA (stickingMomentumLinearMap labTheta1 ![1, 0]) ≠
      stickingMomentumLinearMap labTheta1
        (stickingReducedVectorField labTheta1 labA labD1 ![1, 0]) := by
  rw [ne_eq, literalStickingPH_eq_stickingReduced_iff labTheta1_pos.ne']
  rintro ⟨h0, _⟩; simp only [cons_val_zero] at h0
  have hsin_pos : 0 < Real.sin (1 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  exact (mul_pos (mul_pos labD1_pos labA_pos) hsin_pos).ne' h0

/-- On the laboratory demonstrator parameters with combined stiction inertia
`Papers.arxiv_2204_12269.labTheta1 + Papers.arxiv_2204_12269.labTheta2`, at `![1, 0]` (where
`Papers.arxiv_2204_12269.isInStiction_lab_unit_angle` holds),
`Papers.arxiv_2204_12269.literalStickingPHDissipation` disagrees with the momentum pushforward of
`Papers.arxiv_2204_12269.stickingReducedVectorField`. -/
theorem literalStickingPH_ne_stickingReduced_labCombined_unit_angle :
    (stickingPHInterconnection - literalStickingPHDissipation labD1) *ᵥ
        stickingHamiltonianGrad (labTheta1 + labTheta2) labA
          (stickingMomentumLinearMap (labTheta1 + labTheta2) ![1, 0]) ≠
      stickingMomentumLinearMap (labTheta1 + labTheta2)
        (stickingReducedVectorField (labTheta1 + labTheta2) labA labD1 ![1, 0]) := by
  rw [ne_eq, literalStickingPH_eq_stickingReduced_iff (add_pos labTheta1_pos labTheta2_pos).ne']
  rintro ⟨h0, _⟩; simp only [cons_val_zero] at h0
  have hsin_pos : 0 < Real.sin (1 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  exact (mul_pos (mul_pos labD1_pos labA_pos) hsin_pos).ne' h0

end StickingPortHamiltonian

end Papers.arxiv_2204_12269

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01083.RiemannEquilibrium
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Single Continuous-Limit and Projection Relaxation Strategies for Two-Phase Flows

Un-split mechanical relaxation procedures for the seven-equation biphasic compressible Euler
model, following Appendix D of Marco Petrella, Rémi Abgrall, and Siddhartha Mishra, *On the
discrete equation model for compressible multiphase fluid flows* (`arXiv:2204.01083v1`).

## Main declarations

- **Single continuous-limit relaxation ODE and Newton–Raphson system**:
  `Papers.«arxiv-2204.01083».contRelaxOdeResidual`,
  `Papers.«arxiv-2204.01083».contRelaxOdeResidual_eq_contRelaxSource`,
  `Papers.«arxiv-2204.01083».hasDerivAt_density_of_phasicMass_const`,
  `Papers.«arxiv-2204.01083».phasicMass_mul_deriv_velocity_eq`,
  `Papers.«arxiv-2204.01083».relaxedMixtureVelocity`,
  `Papers.«arxiv-2204.01083».relaxedMixtureVelocity_swap`,
  `Papers.«arxiv-2204.01083».relaxedMixtureVelocity_self`,
  `Papers.«arxiv-2204.01083».relaxedMixtureVelocity_iff`,
  `Papers.«arxiv-2204.01083».hasDerivAt_mixtureMomentum_zero`,
  `Papers.«arxiv-2204.01083».eq_relaxedMixtureVelocity_of_hasDerivWithinAt`,
  `Papers.«arxiv-2204.01083».deriv_internalEnergy_eq_quasiLinear`,
  `Papers.«arxiv-2204.01083».integrated_internalEnergy_of_quasiLinear`,
  `Papers.«arxiv-2204.01083».relaxPhaseEnergyResidual`,
  `Papers.«arxiv-2204.01083».relaxPhaseEnergyResidual_eq_zero_iff_integrated`,
  `Papers.«arxiv-2204.01083».relaxSaturationResidual`,
  `Papers.«arxiv-2204.01083».relaxNewtonSystem`,
  `Papers.«arxiv-2204.01083».relaxNewtonJacA`,
  `Papers.«arxiv-2204.01083».relaxNewtonJacB`,
  `Papers.«arxiv-2204.01083».relaxNewtonJacC`,
  `Papers.«arxiv-2204.01083».relaxNewtonJac`,
  `Papers.«arxiv-2204.01083».hasDerivAt_relaxPhaseEnergyResidual_rho`,
  `Papers.«arxiv-2204.01083».hasDerivAt_relaxPhaseEnergyResidual_p`,
  `Papers.«arxiv-2204.01083».hasDerivAt_relaxSaturationResidual_rho1`,
  `Papers.«arxiv-2204.01083».hasDerivAt_relaxSaturationResidual_rho2`,
  `Papers.«arxiv-2204.01083».det_relaxNewtonJac`,
  `Papers.«arxiv-2204.01083».relaxNewtonJacA_eq_neg_two_mul_soundSpeedSq_of_root`,
  `Papers.«arxiv-2204.01083».det_relaxNewtonJac_neg`,
  `Papers.«arxiv-2204.01083».det_relaxNewtonJac_neg_of_root`,
  `Papers.«arxiv-2204.01083».stiffenedGasRelaxDensity`,
  `Papers.«arxiv-2204.01083».relaxPhaseEnergyResidual_stiffenedGasRelaxDensity`,
  `Papers.«arxiv-2204.01083».det_relaxNewtonJac_stiffenedGas_neg_of_root`,
  `Papers.«arxiv-2204.01083».exists_relaxNewtonSystem_root_and_det_neg`.
- **Linearized Chapman–Enskog projection-relaxation operator**:
  `Papers.«arxiv-2204.01083».primMaxwellianJac`,
  `Papers.«arxiv-2204.01083».primMaxwellianJac_mulVec`,
  `Papers.«arxiv-2204.01083».consRelaxVec₁`, `Papers.«arxiv-2204.01083».consRelaxVec₂`,
  `Papers.«arxiv-2204.01083».primRelaxVec₁`, `Papers.«arxiv-2204.01083».primRelaxVec₂`,
  `Papers.«arxiv-2204.01083».primToConsMap`,
  `Papers.«arxiv-2204.01083».primToConsMap_primMaxwellian`,
  `Papers.«arxiv-2204.01083».primToConsJac`,
  `Papers.«arxiv-2204.01083».hasFDerivAt_primToConsMap`,
  `Papers.«arxiv-2204.01083».consToPrimJac`,
  `Papers.«arxiv-2204.01083».consToPrimJac_mul_primToConsJac`,
  `Papers.«arxiv-2204.01083».primToConsJac_mul_consToPrimJac`,
  `Papers.«arxiv-2204.01083».consToPrimJac_mulVec_consRelaxVec₁`,
  `Papers.«arxiv-2204.01083».consToPrimJac_mulVec_consRelaxVec₂`,
  `Papers.«arxiv-2204.01083».relaxBasisMatrix`,
  `Papers.«arxiv-2204.01083».relaxProjDenom`,
  `Papers.«arxiv-2204.01083».relaxProjDenom_pos`,
  `Papers.«arxiv-2204.01083».relaxProjMatrix`,
  `Papers.«arxiv-2204.01083».relaxProjMatrix_mul_primMaxwellianJac`,
  `Papers.«arxiv-2204.01083».relaxProjMatrix_mulVec_primRelaxVec₁`,
  `Papers.«arxiv-2204.01083».relaxProjMatrix_mulVec_primRelaxVec₂`,
  `Papers.«arxiv-2204.01083».relaxBasisMatrixInv`,
  `Papers.«arxiv-2204.01083».relaxBasisMatrixInv_mul_relaxBasisMatrix`,
  `Papers.«arxiv-2204.01083».relaxBasisMatrix_mul_relaxBasisMatrixInv`,
  `Papers.«arxiv-2204.01083».relaxProjStep`,
  `Papers.«arxiv-2204.01083».relaxProjStep_idempotent`,
  `Papers.«arxiv-2204.01083».relaxProjStep_volFrac_sum`,
  `Papers.«arxiv-2204.01083».relaxProjStep_vel_eq`,
  `Papers.«arxiv-2204.01083».relaxProjStep_pressure_eq`,
  `Papers.«arxiv-2204.01083».relaxProjStep_vel_eq_relaxedMixtureVelocity`,
  `Papers.«arxiv-2204.01083».relaxProjStep_pressure_eq_meanInterfacialPressure`,
  `Papers.«arxiv-2204.01083».relaxProjStep_phasicMass_linearized_zero`,
  `Papers.«arxiv-2204.01083».relaxProjStep_phasicMass_linearized_one`,
  `Papers.«arxiv-2204.01083».relaxProjMatrix_mulVec_eq_zero_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`), Appendix D:
- `\label{subsec:relaxSingle}`, `\label{Rel_full}`, `\label{MaMo-eq}`, `\label{u_mix}`,
  `\label{energy_quasi}`, `\label{F12}`, `\label{F3}` (lines 2061–2143):
  `Papers.«arxiv-2204.01083».contRelaxOdeResidual` through
  `Papers.«arxiv-2204.01083».exists_relaxNewtonSystem_root_and_det_neg`.
- `\label{subsec:relaxproj}`, `\label{eq:Mjac}`, `\label{eq:Rreduced}`, `\label{eq:proj}`
  (lines 2144–2320): `Papers.«arxiv-2204.01083».primMaxwellianJac` through
  `Papers.«arxiv-2204.01083».relaxProjMatrix_mulVec_eq_zero_iff`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2204_01083

open CompressibleEuler
open scoped Matrix

@[expose] public section

noncomputable section

private lemma forall_fin_three_rel {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (m : Fin 3) : P m := by fin_cases m; exacts [h0, h1, h2]

private lemma forall_fin_four_rel {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (m : Fin 4) : P m := by fin_cases m; exacts [h0, h1, h2, h3]

private lemma forall_fin_six_rel {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (m : Fin 6) : P m := by
  fin_cases m; exacts [h0, h1, h2, h3, h4, h5]

private lemma forall_fin_eight_rel {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (m : Fin 8) : P m := by
  fin_cases m; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### Section 1: Continuous-Limit Relaxation ODE Reformulation and Newton–Raphson System -/

/-- Continuous-limit relaxation ODE right-hand side for phase $k$:
$[\mu (p_k - p_l), 0, \lambda (u_l - u_k), \mu p'_I (p_l - p_k) + \lambda u'_I (u_l - u_k)]^T$. -/
def contRelaxOdeResidual (μ lam pI' uI' pk pl uk ul : ℝ) : Fin 4 → ℝ :=
  ![μ * (pk - pl), 0, lam * (ul - uk), μ * pI' * (pl - pk) + lam * uI' * (ul - uk)]
theorem contRelaxOdeResidual_def (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul =
      ![μ * (pk - pl), 0, lam * (ul - uk), μ * pI' * (pl - pk) + lam * uI' * (ul - uk)] := rfl
@[simp, grind =] theorem contRelaxOdeResidual_zero (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul 0 = μ * (pk - pl) := rfl
@[simp, grind =] theorem contRelaxOdeResidual_one (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul 1 = 0 := rfl
@[simp, grind =] theorem contRelaxOdeResidual_two (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul 2 = lam * (ul - uk) := rfl
@[simp, grind =] theorem contRelaxOdeResidual_three (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul 3 =
      μ * pI' * (pl - pk) + lam * uI' * (ul - uk) := rfl

/-- Exact algebraic equivalence between `contRelaxOdeResidual` and `contRelaxSource`. -/
theorem contRelaxOdeResidual_eq_contRelaxSource (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxOdeResidual μ lam pI' uI' pk pl uk ul =
      contRelaxSource μ lam pI' uI' pk pl uk ul := by
  apply funext; refine forall_fin_four_rel ?_ ?_ ?_ ?_ <;>
    simp only [contRelaxOdeResidual_zero, contRelaxOdeResidual_one, contRelaxOdeResidual_two,
      contRelaxOdeResidual_three, contRelaxSource_zero, contRelaxSource_one, contRelaxSource_two,
      contRelaxSource_three] <;> ring

/-- Primitive density ODE $\frac{d}{dt}\rho_k = -(\rho_k / \alpha_k)\frac{d}{dt}\alpha_k$
derived from phasic mass conservation $\frac{d}{dt}(\alpha_k \rho_k) = 0$ when $\alpha_k(t) \ne 0$.
-/
theorem hasDerivAt_density_of_phasicMass_const {α ρ : ℝ → ℝ} {dα dρ t : ℝ}
    (hMass : HasDerivAt (fun τ ↦ α τ * ρ τ) 0 t)
    (hα : HasDerivAt α dα t) (hρ : HasDerivAt ρ dρ t) (hα0 : α t ≠ 0) :
    dρ = -(ρ t / α t) * dα := by
  have hprod : dα * ρ t + α t * dρ = 0 := (hα.mul hρ).unique hMass
  have hmul : α t * dρ = -(ρ t * dα) := by linarith
  calc dρ = (α t * dρ) / α t := (mul_div_cancel_left₀ dρ hα0).symm
    _ = -(ρ t * dα) / α t := by rw [hmul]
    _ = -(ρ t / α t) * dα := by ring

/-- Primitive velocity ODE $\alpha_k \rho_k \frac{d}{dt} u_k = \lambda (u_l - u_k)$ derived from
phasic mass conservation $\frac{d}{dt}(\alpha_k \rho_k) = 0$. -/
theorem phasicMass_mul_deriv_velocity_eq {α ρ u : ℝ → ℝ} {lam ul du t : ℝ}
    (hMom : HasDerivAt (fun τ ↦ α τ * ρ τ * u τ) (lam * (ul - u t)) t)
    (hMass : HasDerivAt (fun τ ↦ α τ * ρ τ) 0 t) (hu : HasDerivAt u du t) :
    α t * ρ t * du = lam * (ul - u t) := by
  have hprod : 0 * u t + (α t * ρ t) * du = lam * (ul - u t) := (hMass.mul hu).unique hMom
  simpa using hprod

/-- Exact mass-weighted relaxed equilibrium velocity
$u^* = (m_1 u_{1,0} + m_2 u_{2,0}) / (m_1 + m_2)$. -/
def relaxedMixtureVelocity (m1 m2 u10 u20 : ℝ) : ℝ := (m1 * u10 + m2 * u20) / (m1 + m2)
theorem relaxedMixtureVelocity_def (m1 m2 u10 u20 : ℝ) :
    relaxedMixtureVelocity m1 m2 u10 u20 = (m1 * u10 + m2 * u20) / (m1 + m2) := rfl

/-- Phase-swap symmetry of `relaxedMixtureVelocity`. -/
theorem relaxedMixtureVelocity_swap (m1 m2 u10 u20 : ℝ) :
    relaxedMixtureVelocity m2 m1 u20 u10 = relaxedMixtureVelocity m1 m2 u10 u20 := by
  rw [relaxedMixtureVelocity_def, relaxedMixtureVelocity_def, add_comm m2 m1,
    add_comm (m2 * u20) (m1 * u10)]

/-- Equal-velocity fixed-point property of `relaxedMixtureVelocity` when $m_1 + m_2 \ne 0$. -/
theorem relaxedMixtureVelocity_self {m1 m2 : ℝ} (hm : m1 + m2 ≠ 0) (u : ℝ) :
    relaxedMixtureVelocity m1 m2 u u = u := by
  rw [relaxedMixtureVelocity_def, ← add_mul, mul_div_cancel_left₀ u hm]

/-- Equivalence between integrated total mixture momentum balance
$m_1 (u^* - u_{1,0}) + m_2 (u^* - u_{2,0}) = 0$ and $u^* = \mathrm{relaxedMixtureVelocity}$ when
$m_1 + m_2 \ne 0$. -/
theorem relaxedMixtureVelocity_iff {m1 m2 u10 u20 uStar : ℝ} (hm : m1 + m2 ≠ 0) :
    m1 * (uStar - u10) + m2 * (uStar - u20) = 0 ↔
      uStar = relaxedMixtureVelocity m1 m2 u10 u20 := by
  rw [relaxedMixtureVelocity_def]
  have hid : m1 * (uStar - u10) + m2 * (uStar - u20) =
      uStar * (m1 + m2) - (m1 * u10 + m2 * u20) := by ring
  rw [hid, sub_eq_zero, eq_div_iff hm]

/-- Total mixture momentum $m_1 u_1 + m_2 u_2$ has zero time derivative under opposite phasic
velocity relaxation forces $\lambda (u_2 - u_1)$ and $\lambda (u_1 - u_2)$ and conserved phasic
masses $\frac{d}{dt} m_1 = \frac{d}{dt} m_2 = 0$. -/
theorem hasDerivAt_mixtureMomentum_zero {m1 m2 u1 u2 : ℝ → ℝ} {lam du1 du2 t : ℝ}
    (hm1 : HasDerivAt m1 0 t) (hm2 : HasDerivAt m2 0 t)
    (hu1 : HasDerivAt u1 du1 t) (hu2 : HasDerivAt u2 du2 t)
    (h1 : m1 t * du1 = lam * (u2 t - u1 t)) (h2 : m2 t * du2 = lam * (u1 t - u2 t)) :
    HasDerivAt (fun τ ↦ m1 τ * u1 τ + m2 τ * u2 τ) 0 t :=
  (HasDerivAt.add (hm1.mul hu1) (hm2.mul hu2)).congr_deriv
    (by rw [zero_mul, zero_add, zero_mul, zero_add, h1, h2]; ring)

/-- Integrating the conserved-mass momentum relaxation ODE along a preconnected time set `s`
from `t₀` to `tStar` (where `u1 tStar = u2 tStar = uStar`) yields
`uStar = relaxedMixtureVelocity (m1 t₀) (m2 t₀) (u1 t₀) (u2 t₀)` (`\ref{u_mix}`). -/
theorem eq_relaxedMixtureVelocity_of_hasDerivWithinAt {m1 m2 u1 u2 : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hmom : ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ m1 τ * u1 τ + m2 τ * u2 τ) 0 s t)
    (hm1 : ∀ t ∈ s, HasDerivWithinAt m1 0 s t) (hm2 : ∀ t ∈ s, HasDerivWithinAt m2 0 s t)
    {t₀ tStar uStar : ℝ} (ht₀ : t₀ ∈ s) (htStar : tStar ∈ s)
    (hm : m1 t₀ + m2 t₀ ≠ 0) (hu1Star : u1 tStar = uStar) (hu2Star : u2 tStar = uStar) :
    uStar = relaxedMixtureVelocity (m1 t₀) (m2 t₀) (u1 t₀) (u2 t₀) := by
  have hM := phasicMass_const_of_hasDerivWithinAt_zero hs hmom htStar ht₀
  have h1 := phasicMass_const_of_hasDerivWithinAt_zero hs hm1 htStar ht₀
  have h2 := phasicMass_const_of_hasDerivWithinAt_zero hs hm2 htStar ht₀
  rw [h1, h2, hu1Star, hu2Star] at hM
  exact (relaxedMixtureVelocity_iff hm).mp (by linarith [hM])

/-- Quasi-linear internal energy ODE
$\frac{d}{dt} e_k = (u'_I - u_k) \frac{d}{dt} u_k + (p'_I / \rho_k^2) \frac{d}{dt} \rho_k$
when $\alpha_k \ne 0$ and $\rho_k \ne 0$. -/
theorem deriv_internalEnergy_eq_quasiLinear {α ρ u du de pI' uI' dα dρ : ℝ}
    (hE : α * ρ * (u * du + de) = -pI' * dα + α * ρ * uI' * du)
    (hdα : dα = -(α / ρ) * dρ) (hα : α ≠ 0) (hρ : ρ ≠ 0) :
    de = (uI' - u) * du + (pI' / ρ ^ 2) * dρ := by
  have hαr2 : α * ρ ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hρ)
  have hmul : α * ρ ^ 2 * de = α * ρ ^ 2 * ((uI' - u) * du + (pI' / ρ ^ 2) * dρ) := by
    calc α * ρ ^ 2 * de = ρ * (α * ρ * (u * du + de)) - α * ρ ^ 2 * u * du := by ring
      _ = ρ * (-pI' * (-(α / ρ) * dρ) + α * ρ * uI' * du) - α * ρ ^ 2 * u * du := by
        rw [hE, hdα]
      _ = α * ρ ^ 2 * ((uI' - u) * du + (pI' / ρ ^ 2) * dρ) := by
        field_simp [hρ]; ring
  exact mul_left_cancel₀ hαr2 hmul

/-- Integrated phasic energy jump residual
$F_k(\rho_k, p) = 2 \rho_k \rho_{k,0}(e_k(\rho_k, p) - e_{k,0}) -
\rho_k \rho_{k,0}(u^* - u_{k,0})^2 - 2 p (\rho_k - \rho_{k,0})$. -/
def relaxPhaseEnergyResidual (e : ℝ → ℝ → ℝ) (ρ0 u0 e0 uStar ρ p : ℝ) : ℝ :=
  2 * ρ * ρ0 * (e ρ p - e0) - ρ * ρ0 * (uStar - u0) ^ 2 - 2 * p * (ρ - ρ0)
theorem relaxPhaseEnergyResidual_def (e : ℝ → ℝ → ℝ) (ρ0 u0 e0 uStar ρ p : ℝ) :
    relaxPhaseEnergyResidual e ρ0 u0 e0 uStar ρ p =
      2 * ρ * ρ0 * (e ρ p - e0) - ρ * ρ0 * (uStar - u0) ^ 2 - 2 * p * (ρ - ρ0) := rfl

/-- Mixture volume-fraction saturation residual $F_3(\rho_1, \rho_2) = m_{1,0}/\rho_1 +
m_{2,0}/\rho_2 - 1$. -/
def relaxSaturationResidual (m10 m20 ρ1 ρ2 : ℝ) : ℝ := m10 / ρ1 + m20 / ρ2 - 1
theorem relaxSaturationResidual_def (m10 m20 ρ1 ρ2 : ℝ) :
    relaxSaturationResidual m10 m20 ρ1 ρ2 = m10 / ρ1 + m20 / ρ2 - 1 := rfl

/-- Nonlinear $3 \times 3$ equilibrium relaxation residual $F(\rho_1, \rho_2, p) =
[F_1(\rho_1, p), F_2(\rho_2, p), F_3(\rho_1, \rho_2)]^T$ for $x = [\rho_1, \rho_2, p]^T$. -/
def relaxNewtonSystem (e1 e2 : ℝ → ℝ → ℝ) (m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![relaxPhaseEnergyResidual e1 ρ10 u10 e10 uStar (x 0) (x 2),
    relaxPhaseEnergyResidual e2 ρ20 u20 e20 uStar (x 1) (x 2),
    relaxSaturationResidual m10 m20 (x 0) (x 1)]
theorem relaxNewtonSystem_def (e1 e2 : ℝ → ℝ → ℝ) (m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ)
    (x : Fin 3 → ℝ) :
    relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x =
      ![relaxPhaseEnergyResidual e1 ρ10 u10 e10 uStar (x 0) (x 2),
        relaxPhaseEnergyResidual e2 ρ20 u20 e20 uStar (x 1) (x 2),
        relaxSaturationResidual m10 m20 (x 0) (x 1)] := rfl
@[simp, grind =] theorem relaxNewtonSystem_zero
    (e1 e2 : ℝ → ℝ → ℝ) (m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ) (x : Fin 3 → ℝ) :
    relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x 0 =
      relaxPhaseEnergyResidual e1 ρ10 u10 e10 uStar (x 0) (x 2) := rfl
@[simp, grind =] theorem relaxNewtonSystem_one
    (e1 e2 : ℝ → ℝ → ℝ) (m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ) (x : Fin 3 → ℝ) :
    relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x 1 =
      relaxPhaseEnergyResidual e2 ρ20 u20 e20 uStar (x 1) (x 2) := rfl
@[simp, grind =] theorem relaxNewtonSystem_two
    (e1 e2 : ℝ → ℝ → ℝ) (m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ) (x : Fin 3 → ℝ) :
    relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x 2 =
      relaxSaturationResidual m10 m20 (x 0) (x 1) := rfl

/-- Partial derivative $A_k = \partial_{\rho_k} F_k(\rho_k, p)$ in the Newton–Raphson Jacobian. -/
def relaxNewtonJacA (e : ℝ → ℝ → ℝ) (ρ0 u0 e0 uStar ρ p : ℝ) : ℝ :=
  2 * ρ0 * (e ρ p - e0) + 2 * ρ * ρ0 * deriv (fun r ↦ e r p) ρ - ρ0 * (uStar - u0) ^ 2 - 2 * p
theorem relaxNewtonJacA_def (e : ℝ → ℝ → ℝ) (ρ0 u0 e0 uStar ρ p : ℝ) :
    relaxNewtonJacA e ρ0 u0 e0 uStar ρ p =
      2 * ρ0 * (e ρ p - e0) + 2 * ρ * ρ0 * deriv (fun r ↦ e r p) ρ -
        ρ0 * (uStar - u0) ^ 2 - 2 * p := rfl

/-- Partial derivative $B_k = \partial_p F_k(\rho_k, p)$ in the Newton–Raphson Jacobian. -/
def relaxNewtonJacB (e : ℝ → ℝ → ℝ) (ρ0 ρ p : ℝ) : ℝ :=
  2 * ρ * ρ0 * deriv (e ρ) p - 2 * (ρ - ρ0)
theorem relaxNewtonJacB_def (e : ℝ → ℝ → ℝ) (ρ0 ρ p : ℝ) :
    relaxNewtonJacB e ρ0 ρ p = 2 * ρ * ρ0 * deriv (e ρ) p - 2 * (ρ - ρ0) := rfl

/-- Partial derivative $C_k = \partial_{\rho_k} F_3 = -m_{k,0} / \rho_k^2$. -/
def relaxNewtonJacC (m0 ρ : ℝ) : ℝ := -m0 / ρ ^ 2
theorem relaxNewtonJacC_def (m0 ρ : ℝ) : relaxNewtonJacC m0 ρ = -m0 / ρ ^ 2 := rfl

/-- Assembled $3 \times 3$ Newton–Raphson Jacobian matrix
$DF = \begin{bmatrix} A_1 & 0 & B_1 \\ 0 & A_2 & B_2 \\ C_1 & C_2 & 0 \end{bmatrix}$. -/
def relaxNewtonJac (A1 B1 C1 A2 B2 C2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![A1, 0, B1], ![0, A2, B2], ![C1, C2, 0]]
theorem relaxNewtonJac_def (A1 B1 C1 A2 B2 C2 : ℝ) :
    relaxNewtonJac A1 B1 C1 A2 B2 C2 = ![![A1, 0, B1], ![0, A2, B2], ![C1, C2, 0]] := rfl
@[simp, grind =] theorem relaxNewtonJac_apply (A1 B1 C1 A2 B2 C2 : ℝ) (i j : Fin 3) :
    relaxNewtonJac A1 B1 C1 A2 B2 C2 i j =
      ![![A1, 0, B1], ![0, A2, B2], ![C1, C2, 0]] i j := rfl

/-- Density derivative $\partial_\rho F_k(\rho, p) = A_k$ when $r \mapsto e(r, p)$ is
differentiable at $\rho$. -/
theorem hasDerivAt_relaxPhaseEnergyResidual_rho {e : ℝ → ℝ → ℝ} {ρ0 u0 e0 uStar ρ p : ℝ}
    (he : DifferentiableAt ℝ (fun r ↦ e r p) ρ) :
    HasDerivAt (fun r ↦ relaxPhaseEnergyResidual e ρ0 u0 e0 uStar r p)
      (relaxNewtonJacA e ρ0 u0 e0 uStar ρ p) ρ := by
  have h1 : HasDerivAt (fun r ↦ (2 * ρ0) * r) ((2 * ρ0) * 1) ρ :=
    (hasDerivAt_id ρ).const_mul (2 * ρ0)
  have h2 : HasDerivAt (fun r ↦ e r p - e0) (deriv (fun r ↦ e r p) ρ - 0) ρ :=
    HasDerivAt.sub he.hasDerivAt (hasDerivAt_const ρ e0)
  have h3 : HasDerivAt (fun r ↦ (ρ0 * (uStar - u0) ^ 2) * r) ((ρ0 * (uStar - u0) ^ 2) * 1) ρ :=
    (hasDerivAt_id ρ).const_mul (ρ0 * (uStar - u0) ^ 2)
  have h4 : HasDerivAt (fun r ↦ (2 * p) * (r - ρ0)) ((2 * p) * (1 - 0)) ρ :=
    (HasDerivAt.sub (hasDerivAt_id ρ) (hasDerivAt_const ρ ρ0)).const_mul (2 * p)
  have htot : HasDerivAt
      (fun r ↦ (2 * ρ0) * r * (e r p - e0) - (ρ0 * (uStar - u0) ^ 2) * r - (2 * p) * (r - ρ0))
      (((2 * ρ0) * 1 * (e ρ p - e0) + (2 * ρ0) * ρ * (deriv (fun r ↦ e r p) ρ - 0)) -
        (ρ0 * (uStar - u0) ^ 2) * 1 - (2 * p) * (1 - 0)) ρ :=
    HasDerivAt.sub (HasDerivAt.sub (h1.mul h2) h3) h4
  have hfn : (fun r ↦ (2 * ρ0) * r * (e r p - e0) - (ρ0 * (uStar - u0) ^ 2) * r -
      (2 * p) * (r - ρ0)) = fun r ↦ relaxPhaseEnergyResidual e ρ0 u0 e0 uStar r p := by
    ext r; rw [relaxPhaseEnergyResidual_def]; ring
  rw [← hfn]
  exact htot.congr_deriv (by rw [relaxNewtonJacA_def]; ring)

/-- Pressure derivative $\partial_p F_k(\rho, p) = B_k$ when $q \mapsto e(\rho, q)$ is
differentiable at $p$. -/
theorem hasDerivAt_relaxPhaseEnergyResidual_p {e : ℝ → ℝ → ℝ} {ρ0 u0 e0 uStar ρ p : ℝ}
    (he : DifferentiableAt ℝ (e ρ) p) :
    HasDerivAt (fun q ↦ relaxPhaseEnergyResidual e ρ0 u0 e0 uStar ρ q)
      (relaxNewtonJacB e ρ0 ρ p) p := by
  have h1 : HasDerivAt (fun q ↦ (2 * ρ * ρ0) * (e ρ q - e0))
      ((2 * ρ * ρ0) * (deriv (e ρ) p - 0)) p :=
    (HasDerivAt.sub he.hasDerivAt (hasDerivAt_const p e0)).const_mul (2 * ρ * ρ0)
  have h2 : HasDerivAt (fun _ : ℝ ↦ ρ * ρ0 * (uStar - u0) ^ 2) 0 p :=
    hasDerivAt_const p _
  have h3 : HasDerivAt (fun q ↦ (2 * (ρ - ρ0)) * q) ((2 * (ρ - ρ0)) * 1) p :=
    (hasDerivAt_id p).const_mul (2 * (ρ - ρ0))
  have htot : HasDerivAt
      (fun q ↦ (2 * ρ * ρ0) * (e ρ q - e0) - ρ * ρ0 * (uStar - u0) ^ 2 - (2 * (ρ - ρ0)) * q)
      ((2 * ρ * ρ0) * (deriv (e ρ) p - 0) - 0 - (2 * (ρ - ρ0)) * 1) p :=
    HasDerivAt.sub (HasDerivAt.sub h1 h2) h3
  have hfn : (fun q ↦ (2 * ρ * ρ0) * (e ρ q - e0) - ρ * ρ0 * (uStar - u0) ^ 2 -
      (2 * (ρ - ρ0)) * q) = fun q ↦ relaxPhaseEnergyResidual e ρ0 u0 e0 uStar ρ q := by
    ext q; rw [relaxPhaseEnergyResidual_def]; ring
  rw [← hfn]
  exact htot.congr_deriv (by rw [relaxNewtonJacB_def]; ring)

/-- First-density derivative $\partial_{\rho_1} F_3(\rho_1, \rho_2) = C_1 = -m_{1,0} / \rho_1^2$
when $\rho_1 \ne 0$. -/
theorem hasDerivAt_relaxSaturationResidual_rho1 {m10 m20 ρ1 ρ2 : ℝ} (hρ1 : ρ1 ≠ 0) :
    HasDerivAt (fun r ↦ relaxSaturationResidual m10 m20 r ρ2)
      (relaxNewtonJacC m10 ρ1) ρ1 := by
  have htot : HasDerivAt (fun r ↦ m10 * r⁻¹ + (m20 / ρ2 - 1))
      (m10 * -(ρ1 ^ 2)⁻¹ + 0) ρ1 :=
    HasDerivAt.add ((hasDerivAt_inv hρ1).const_mul m10) (hasDerivAt_const ρ1 (m20 / ρ2 - 1))
  have hfn : (fun r ↦ m10 * r⁻¹ + (m20 / ρ2 - 1)) =
      fun r ↦ relaxSaturationResidual m10 m20 r ρ2 := by
    ext r; rw [relaxSaturationResidual_def, div_eq_mul_inv]; ring
  rw [← hfn]
  exact htot.congr_deriv (by rw [relaxNewtonJacC_def]; ring)

/-- Second-density derivative $\partial_{\rho_2} F_3(\rho_1, \rho_2) = C_2 = -m_{2,0} / \rho_2^2$
when $\rho_2 \ne 0$. -/
theorem hasDerivAt_relaxSaturationResidual_rho2 {m10 m20 ρ1 ρ2 : ℝ} (hρ2 : ρ2 ≠ 0) :
    HasDerivAt (fun r ↦ relaxSaturationResidual m10 m20 ρ1 r)
      (relaxNewtonJacC m20 ρ2) ρ2 := by
  have htot : HasDerivAt (fun r ↦ (m10 / ρ1 - 1) + m20 * r⁻¹)
      (0 + m20 * -(ρ2 ^ 2)⁻¹) ρ2 :=
    HasDerivAt.add (hasDerivAt_const ρ2 (m10 / ρ1 - 1)) ((hasDerivAt_inv hρ2).const_mul m20)
  have hfn : (fun r ↦ (m10 / ρ1 - 1) + m20 * r⁻¹) =
      fun r ↦ relaxSaturationResidual m10 m20 ρ1 r := by
    ext r; rw [relaxSaturationResidual_def, div_eq_mul_inv]; ring
  rw [← hfn]
  exact htot.congr_deriv (by rw [relaxNewtonJacC_def]; ring)

/-- Exact determinant $\det(DF) = -A_1 B_2 C_2 - A_2 B_1 C_1$ of the $3 \times 3$ Newton–Raphson
Jacobian `relaxNewtonJac`. -/
theorem det_relaxNewtonJac (A1 B1 C1 A2 B2 C2 : ℝ) :
    (relaxNewtonJac A1 B1 C1 A2 B2 C2).det = -A1 * B2 * C2 - A2 * B1 * C1 := by
  rw [Matrix.det_fin_three]; simp only [relaxNewtonJac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Closed-form relaxed phasic density $\rho_k^*(p)$ solving $F_k(\rho_k^*, p) = 0$ for the
stiffened-gas equation of state $e(\rho, p) = (p + \gamma \pi_0) / ((\gamma - 1)\rho)$. -/
def stiffenedGasRelaxDensity (γ π0 ρ0 u0 e0 uStar p : ℝ) : ℝ :=
  ρ0 * (2 * (p + γ * π0) + 2 * (γ - 1) * p) /
    ((γ - 1) * ρ0 * (2 * e0 + (uStar - u0) ^ 2) + 2 * (γ - 1) * p)
theorem stiffenedGasRelaxDensity_def (γ π0 ρ0 u0 e0 uStar p : ℝ) :
    stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p =
      ρ0 * (2 * (p + γ * π0) + 2 * (γ - 1) * p) /
        ((γ - 1) * ρ0 * (2 * e0 + (uStar - u0) ^ 2) + 2 * (γ - 1) * p) := rfl

/-- Exact vanishing of the phasic energy jump residual $F_k(\rho_k^*(p), p) = 0$ at
`stiffenedGasRelaxDensity` when $\gamma \ne 1$ and the numerator and denominator are nonzero. -/
theorem relaxPhaseEnergyResidual_stiffenedGasRelaxDensity {γ π0 ρ0 u0 e0 uStar p : ℝ}
    (hγ : γ ≠ 1)
    (hnum : ρ0 * (2 * (p + γ * π0) + 2 * (γ - 1) * p) ≠ 0)
    (hden : (γ - 1) * ρ0 * (2 * e0 + (uStar - u0) ^ 2) + 2 * (γ - 1) * p ≠ 0) :
    relaxPhaseEnergyResidual (stiffenedGasInternalEnergy γ π0) ρ0 u0 e0 uStar
      (stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p) p = 0 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hρ : stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p ≠ 0 := by
    rw [stiffenedGasRelaxDensity_def]; exact div_ne_zero hnum hden
  have hmul : stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p *
      stiffenedGasInternalEnergy γ π0 (stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p) p =
      (p + γ * π0) / (γ - 1) := by
    rw [stiffenedGasInternalEnergy_def]; field_simp [hγ1, hρ]
  let D := (γ - 1) * ρ0 * (2 * e0 + (uStar - u0) ^ 2) + 2 * (γ - 1) * p
  let N := ρ0 * (2 * (p + γ * π0) + 2 * (γ - 1) * p)
  have hD : D ≠ 0 := hden
  have hd1 : ∀ x : ℝ, D * (γ - 1) * (x / D) = (γ - 1) * x := by
    intro x; rw [mul_right_comm, mul_div_cancel₀ _ hD, mul_comm]
  have hd2 : ∀ x : ℝ, D * (γ - 1) * (x / (γ - 1)) = D * x := by
    intro x; rw [mul_assoc, mul_div_cancel₀ _ hγ1]
  apply mul_left_cancel₀ (mul_ne_zero hD hγ1)
  rw [mul_zero, relaxPhaseEnergyResidual_def,
    show 2 * stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p * ρ0 *
        (stiffenedGasInternalEnergy γ π0 (stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p) p - e0) =
      2 * ρ0 * (stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p *
        stiffenedGasInternalEnergy γ π0 (stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p) p) -
        2 * stiffenedGasRelaxDensity γ π0 ρ0 u0 e0 uStar p * ρ0 * e0 by ring,
    hmul, stiffenedGasRelaxDensity_def]
  change D * (γ - 1) * (2 * ρ0 * ((p + γ * π0) / (γ - 1)) - 2 * (N / D) * ρ0 * e0 -
    (N / D) * ρ0 * (uStar - u0) ^ 2 - 2 * p * (N / D - ρ0)) = 0
  have hrew : D * (γ - 1) * (2 * ρ0 * ((p + γ * π0) / (γ - 1)) - 2 * (N / D) * ρ0 * e0 -
      (N / D) * ρ0 * (uStar - u0) ^ 2 - 2 * p * (N / D - ρ0)) =
    2 * ρ0 * (D * (γ - 1) * ((p + γ * π0) / (γ - 1))) -
      2 * ρ0 * e0 * (D * (γ - 1) * (N / D)) -
      ρ0 * (uStar - u0) ^ 2 * (D * (γ - 1) * (N / D)) -
      2 * p * (D * (γ - 1) * (N / D)) +
      2 * p * ρ0 * D * (γ - 1) := by ring
  rw [hrew, hd1, hd2]
  dsimp only [D, N]
  ring

/-- Integrating the quasi-linear internal energy ODE
$\frac{d}{dt} e = (u'_I - u) \frac{d}{dt} u + (p'_I / \rho^2) \frac{d}{dt} \rho$ between $t_0$ and
$t^*$ via the Fundamental Theorem of Calculus yields the integrated jump identity
(`\ref{energy_quasi}` and Appendix D.1):
$e^* - e_0 = \frac{1}{2}(u^* - u_0)[2\overline{u}'_I - (u^* + u_0)] -
\overline{p}'_I(1/\rho^* - 1/\rho_0)$. -/
theorem integrated_internalEnergy_of_quasiLinear {e u ρ uI' pI' du dρ : ℝ → ℝ}
    {t0 tStar e0 eStar u0 uStar ρ0 ρStar uBar pBar : ℝ}
    (he0 : e t0 = e0) (heStar : e tStar = eStar)
    (hu0 : u t0 = u0) (huStar : u tStar = uStar)
    (hρ0 : ρ t0 = ρ0) (hρStar : ρ tStar = ρStar)
    (he : ∀ t ∈ Set.uIcc t0 tStar,
      HasDerivAt e ((uI' t - u t) * du t + (pI' t / (ρ t) ^ 2) * dρ t) t)
    (hu : ∀ t ∈ Set.uIcc t0 tStar, HasDerivAt u (du t) t)
    (hint_uI : IntervalIntegrable (fun t ↦ uI' t * du t) MeasureTheory.volume t0 tStar)
    (hint_u : IntervalIntegrable (fun t ↦ u t * du t) MeasureTheory.volume t0 tStar)
    (hint_pI : IntervalIntegrable (fun t ↦ (pI' t / (ρ t) ^ 2) * dρ t)
      MeasureTheory.volume t0 tStar)
    (huBar : (∫ t in t0..tStar, uI' t * du t) = uBar * (u tStar - u t0))
    (hpBar : (∫ t in t0..tStar, pI' t * (-dρ t / (ρ t) ^ 2)) =
      pBar * (1 / ρ tStar - 1 / ρ t0)) :
    eStar - e0 = (1 / 2) * (uStar - u0) * (2 * uBar - (uStar + u0)) -
      pBar * (1 / ρStar - 1 / ρ0) := by
  have hfun : (fun t ↦ uI' t * du t - u t * du t + (pI' t / (ρ t) ^ 2) * dρ t) =
      fun t ↦ (uI' t - u t) * du t + (pI' t / (ρ t) ^ 2) * dρ t :=
    funext fun t ↦ by ring
  have hint_e : IntervalIntegrable
      (fun t ↦ (uI' t - u t) * du t +
        (pI' t / (ρ t) ^ 2) * dρ t) MeasureTheory.volume t0 tStar := by
    rw [← hfun]
    exact (hint_uI.sub hint_u).add hint_pI
  have hI_e := intervalIntegral.integral_eq_sub_of_hasDerivAt he hint_e
  have hu2 : ∀ t ∈ Set.uIcc t0 tStar, HasDerivAt (fun τ ↦ u τ ^ 2 / 2) (u t * du t) t := by
    intro t ht
    have hsq := ((hu t ht).mul (hu t ht)).const_mul (1 / 2)
    have hfun2 : (fun τ ↦ (1 / 2 : ℝ) * (u τ * u τ)) = fun τ ↦ u τ ^ 2 / 2 :=
      funext fun τ ↦ by ring
    rw [← hfun2]
    exact hsq.congr_deriv (by ring)
  have hI_u := intervalIntegral.integral_eq_sub_of_hasDerivAt hu2 hint_u
  have hneg : (fun t ↦ pI' t * (-dρ t / (ρ t) ^ 2)) =
      fun t ↦ -((pI' t / (ρ t) ^ 2) * dρ t) := funext fun t ↦ by ring
  have hI_p : (∫ t in t0..tStar, (pI' t / (ρ t) ^ 2) * dρ t) =
      -(pBar * (1 / ρ tStar - 1 / ρ t0)) := by
    rw [← hpBar, hneg, intervalIntegral.integral_neg, neg_neg]
  rw [← hfun, intervalIntegral.integral_add (hint_uI.sub hint_u) hint_pI,
    intervalIntegral.integral_sub hint_uI hint_u, huBar, hI_u, hI_p,
    he0, heStar, hu0, huStar, hρ0, hρStar] at hI_e
  linarith [hI_e]

/-- At the interfacial approximation $(\overline{u}'_I, \overline{p}'_I) = (u^*, p^*)$, vanishing
of `relaxPhaseEnergyResidual` is equivalent to the integrated energy balance (`main.tex:2107–2112`)
when $\rho_0 \ne 0$ and $\rho^* \ne 0$. -/
theorem relaxPhaseEnergyResidual_eq_zero_iff_integrated
    {e : ℝ → ℝ → ℝ} {ρ0 u0 e0 uStar ρStar pStar : ℝ}
    (hρ0 : ρ0 ≠ 0) (hρStar : ρStar ≠ 0) :
    relaxPhaseEnergyResidual e ρ0 u0 e0 uStar ρStar pStar = 0 ↔
      e ρStar pStar - e0 =
        (1 / 2) * (uStar - u0) * (2 * uStar - (uStar + u0)) -
          pStar * (1 / ρStar - 1 / ρ0) := by
  rw [relaxPhaseEnergyResidual_def]
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hρStar) hρ0)
    field_simp [hρ0, hρStar]
    linarith [h]
  · intro h
    have hmul := congr_arg (fun x ↦ 2 * ρStar * ρ0 * x) h
    field_simp [hρ0, hρStar] at hmul
    linarith [hmul]

/-- At any root $F_k(\rho, p) = 0$ with $\rho \ne 0$, $\partial_p e(\rho, p) > 0$, and
$a^2(\rho, p) \ge 0$, the diagonal Jacobian entry $A_k = \partial_\rho F_k$ equals
$-2 \rho \rho_0 a(\rho, p)^2 \partial_p e(\rho, p)$. -/
theorem relaxNewtonJacA_eq_neg_two_mul_soundSpeedSq_of_root
    {e : ℝ → ℝ → ℝ} {ρ0 u0 e0 uStar ρ p : ℝ}
    (hroot : relaxPhaseEnergyResidual e ρ0 u0 e0 uStar ρ p = 0)
    (hρ : ρ ≠ 0) (hep : 0 < deriv (e ρ) p) (ha : 0 ≤ thermoSoundSpeedSq e ρ p) :
    relaxNewtonJacA e ρ0 u0 e0 uStar ρ p =
      -2 * ρ * ρ0 * (thermoSoundSpeed e ρ p) ^ 2 * deriv (e ρ) p := by
  have hthermo := thermoSoundSpeed_sq_mul_deriv_p hρ hep ha
  rw [relaxPhaseEnergyResidual_def] at hroot
  rw [relaxNewtonJacA_def]
  apply mul_left_cancel₀ hρ
  calc ρ * (2 * ρ0 * (e ρ p - e0) + 2 * ρ * ρ0 * deriv (fun r ↦ e r p) ρ -
        ρ0 * (uStar - u0) ^ 2 - 2 * p)
      = (2 * ρ * ρ0 * (e ρ p - e0) - ρ * ρ0 * (uStar - u0) ^ 2) +
          2 * ρ ^ 2 * ρ0 * deriv (fun r ↦ e r p) ρ - 2 * ρ * p := by ring
    _ = 2 * p * (ρ - ρ0) + 2 * ρ ^ 2 * ρ0 * deriv (fun r ↦ e r p) ρ - 2 * ρ * p := by
          linarith [hroot]
    _ = -2 * ρ0 * (p - ρ ^ 2 * deriv (fun r ↦ e r p) ρ) := by ring
    _ = -2 * ρ0 * (ρ ^ 2 * (thermoSoundSpeed e ρ p) ^ 2 * deriv (e ρ) p) := by
          rw [← hthermo]
    _ = ρ * (-2 * ρ * ρ0 * (thermoSoundSpeed e ρ p) ^ 2 * deriv (e ρ) p) := by ring

/-- Strict negativity $\det(DF) < 0$ whenever $A_k < 0$, $B_k > 0$, and $C_k < 0$. -/
theorem det_relaxNewtonJac_neg {A1 B1 C1 A2 B2 C2 : ℝ}
    (hA1 : A1 < 0) (hB1 : 0 < B1) (hC1 : C1 < 0)
    (hA2 : A2 < 0) (hB2 : 0 < B2) (hC2 : C2 < 0) :
    (relaxNewtonJac A1 B1 C1 A2 B2 C2).det < 0 := by
  rw [det_relaxNewtonJac]
  have h1 : 0 < (-A1) * B2 * (-C2) := mul_pos (mul_pos (neg_pos.mpr hA1) hB2) (neg_pos.mpr hC2)
  have h2 : 0 < (-A2) * B1 * (-C1) := mul_pos (mul_pos (neg_pos.mpr hA2) hB1) (neg_pos.mpr hC1)
  linarith

/-- Strict negativity $\det(DF) < 0$ at any positive root $x = [\rho_1, \rho_2, p]^T$ of
`relaxNewtonSystem` for general equations of state satisfying $\partial_p e_k > 0$, $a_k^2 > 0$,
and $B_k = \partial_p F_k > 0$. -/
theorem det_relaxNewtonJac_neg_of_root
    {e1 e2 : ℝ → ℝ → ℝ} {m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar : ℝ} {x : Fin 3 → ℝ}
    (hroot : relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x = 0)
    (hm10 : 0 < m10) (hm20 : 0 < m20) (hρ10 : 0 < ρ10) (hρ20 : 0 < ρ20)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hep1 : 0 < deriv (e1 (x 0)) (x 2)) (hep2 : 0 < deriv (e2 (x 1)) (x 2))
    (ha1 : 0 < thermoSoundSpeedSq e1 (x 0) (x 2))
    (ha2 : 0 < thermoSoundSpeedSq e2 (x 1) (x 2))
    (hB1 : 0 < relaxNewtonJacB e1 ρ10 (x 0) (x 2))
    (hB2 : 0 < relaxNewtonJacB e2 ρ20 (x 1) (x 2)) :
    (relaxNewtonJac
      (relaxNewtonJacA e1 ρ10 u10 e10 uStar (x 0) (x 2))
      (relaxNewtonJacB e1 ρ10 (x 0) (x 2))
      (relaxNewtonJacC m10 (x 0))
      (relaxNewtonJacA e2 ρ20 u20 e20 uStar (x 1) (x 2))
      (relaxNewtonJacB e2 ρ20 (x 1) (x 2))
      (relaxNewtonJacC m20 (x 1))).det < 0 := by
  have hr1 : relaxPhaseEnergyResidual e1 ρ10 u10 e10 uStar (x 0) (x 2) = 0 := by
    simpa [relaxNewtonSystem_zero] using congr_fun hroot 0
  have hr2 : relaxPhaseEnergyResidual e2 ρ20 u20 e20 uStar (x 1) (x 2) = 0 := by
    simpa [relaxNewtonSystem_one] using congr_fun hroot 1
  have hA1eq := relaxNewtonJacA_eq_neg_two_mul_soundSpeedSq_of_root hr1 hx0.ne' hep1 ha1.le
  have hA2eq := relaxNewtonJacA_eq_neg_two_mul_soundSpeedSq_of_root hr2 hx1.ne' hep2 ha2.le
  have hA1 : relaxNewtonJacA e1 ρ10 u10 e10 uStar (x 0) (x 2) < 0 := by
    rw [hA1eq, thermoSoundSpeed_def, Real.sq_sqrt ha1.le]
    have hpos : 0 < 2 * x 0 * ρ10 * thermoSoundSpeedSq e1 (x 0) (x 2) *
        deriv (e1 (x 0)) (x 2) := by positivity
    linarith
  have hA2 : relaxNewtonJacA e2 ρ20 u20 e20 uStar (x 1) (x 2) < 0 := by
    rw [hA2eq, thermoSoundSpeed_def, Real.sq_sqrt ha2.le]
    have hpos : 0 < 2 * x 1 * ρ20 * thermoSoundSpeedSq e2 (x 1) (x 2) *
        deriv (e2 (x 1)) (x 2) := by positivity
    linarith
  have hC1 : relaxNewtonJacC m10 (x 0) < 0 := by
    rw [relaxNewtonJacC_def]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm10) (sq_pos_of_pos hx0)
  have hC2 : relaxNewtonJacC m20 (x 1) < 0 := by
    rw [relaxNewtonJacC_def]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm20) (sq_pos_of_pos hx1)
  exact det_relaxNewtonJac_neg hA1 hB1 hC1 hA2 hB2 hC2

private lemma stiffenedGas_relaxNewtonJacB_pos_of_root
    {γ π0 ρ0 u0 p0 uStar ρ p : ℝ} (hγ : 1 < γ) (hπ : 0 ≤ π0)
    (hρ0 : 0 < ρ0) (hp0 : 0 < p0) (hρ : 0 < ρ) (hp : 0 < p)
    (hroot : relaxPhaseEnergyResidual (stiffenedGasInternalEnergy γ π0) ρ0 u0
      (stiffenedGasInternalEnergy γ π0 ρ0 p0) uStar ρ p = 0) :
    0 < relaxNewtonJacB (stiffenedGasInternalEnergy γ π0) ρ0 ρ p := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let D := 2 * (p0 + γ * π0) + (γ - 1) * ρ0 * (uStar - u0) ^ 2 + 2 * (γ - 1) * p
  have hD : 0 < D := by dsimp only [D]; positivity
  rw [relaxPhaseEnergyResidual_def, stiffenedGasInternalEnergy_def,
    stiffenedGasInternalEnergy_def] at hroot
  have hroot' := congr_arg (fun z ↦ (γ - 1) * z) hroot
  field_simp [hγ1.ne', hρ.ne', hρ0.ne'] at hroot'
  have hρD : ρ * D = 2 * ρ0 * (γ * p + γ * π0) := by
    dsimp only [D]; linarith [hroot']
  have hprod : D * (γ - 1) * relaxNewtonJacB (stiffenedGasInternalEnergy γ π0) ρ0 ρ p =
      2 * ρ0 * γ * (2 * (p0 + π0) + (γ - 1) * ρ0 * (uStar - u0) ^ 2) := by
    rw [relaxNewtonJacB_def, deriv_stiffenedGasInternalEnergy_p]
    have hB : D * (γ - 1) * (2 * ρ * ρ0 * (1 / ((γ - 1) * ρ)) - 2 * (ρ - ρ0)) =
        2 * (ρ0 * γ * D - (γ - 1) * (ρ * D)) := by
      field_simp [hγ1.ne', hρ.ne']; ring
    rw [hB, hρD]
    dsimp only [D]
    ring
  have hrhs : 0 < 2 * ρ0 * γ * (2 * (p0 + π0) + (γ - 1) * ρ0 * (uStar - u0) ^ 2) := by
    positivity
  rw [← hprod] at hrhs
  exact pos_of_mul_pos_right hrhs (mul_pos hD hγ1).le

/-- Unconditional strict negativity $\det(DF) < 0$ for stiffened-gas equations of state at any
positive root $x = [\rho_1, \rho_2, p]^T$ of `relaxNewtonSystem` with $\gamma_k > 1$, $\pi_k \ge 0$,
$m_{k,0} > 0$, $\rho_{k,0} > 0$, $p_{k,0} > 0$. -/
theorem det_relaxNewtonJac_stiffenedGas_neg_of_root
    {γ1 π1 γ2 π2 m10 m20 ρ10 ρ20 u10 u20 p10 p20 uStar : ℝ} {x : Fin 3 → ℝ}
    (hroot : relaxNewtonSystem
      (stiffenedGasInternalEnergy γ1 π1) (stiffenedGasInternalEnergy γ2 π2)
      m10 m20 ρ10 ρ20 u10 u20
      (stiffenedGasInternalEnergy γ1 π1 ρ10 p10)
      (stiffenedGasInternalEnergy γ2 π2 ρ20 p20) uStar x = 0)
    (hγ1 : 1 < γ1) (hπ1 : 0 ≤ π1) (hγ2 : 1 < γ2) (hπ2 : 0 ≤ π2)
    (hm10 : 0 < m10) (hm20 : 0 < m20) (hρ10 : 0 < ρ10) (hρ20 : 0 < ρ20)
    (hp10 : 0 < p10) (hp20 : 0 < p20)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) :
    (relaxNewtonJac
      (relaxNewtonJacA (stiffenedGasInternalEnergy γ1 π1) ρ10 u10
        (stiffenedGasInternalEnergy γ1 π1 ρ10 p10) uStar (x 0) (x 2))
      (relaxNewtonJacB (stiffenedGasInternalEnergy γ1 π1) ρ10 (x 0) (x 2))
      (relaxNewtonJacC m10 (x 0))
      (relaxNewtonJacA (stiffenedGasInternalEnergy γ2 π2) ρ20 u20
        (stiffenedGasInternalEnergy γ2 π2 ρ20 p20) uStar (x 1) (x 2))
      (relaxNewtonJacB (stiffenedGasInternalEnergy γ2 π2) ρ20 (x 1) (x 2))
      (relaxNewtonJacC m20 (x 1))).det < 0 := by
  have hr1 : relaxPhaseEnergyResidual (stiffenedGasInternalEnergy γ1 π1) ρ10 u10
      (stiffenedGasInternalEnergy γ1 π1 ρ10 p10) uStar (x 0) (x 2) = 0 := by
    simpa [relaxNewtonSystem_zero] using congr_fun hroot 0
  have hr2 : relaxPhaseEnergyResidual (stiffenedGasInternalEnergy γ2 π2) ρ20 u20
      (stiffenedGasInternalEnergy γ2 π2 ρ20 p20) uStar (x 1) (x 2) = 0 := by
    simpa [relaxNewtonSystem_one] using congr_fun hroot 1
  have hγ1s : 0 < γ1 - 1 := sub_pos.mpr hγ1
  have hγ2s : 0 < γ2 - 1 := sub_pos.mpr hγ2
  have hγ1p : 0 < γ1 := zero_lt_one.trans hγ1
  have hγ2p : 0 < γ2 := zero_lt_one.trans hγ2
  have hep1 : 0 < deriv (stiffenedGasInternalEnergy γ1 π1 (x 0)) (x 2) := by
    rw [deriv_stiffenedGasInternalEnergy_p]; positivity
  have hep2 : 0 < deriv (stiffenedGasInternalEnergy γ2 π2 (x 1)) (x 2) := by
    rw [deriv_stiffenedGasInternalEnergy_p]; positivity
  have ha1 : 0 < thermoSoundSpeedSq (stiffenedGasInternalEnergy γ1 π1) (x 0) (x 2) := by
    rw [thermoSoundSpeedSq_stiffenedGasInternalEnergy hγ1 hx0, stiffenedGasSoundSpeedSq_def]
    positivity
  have ha2 : 0 < thermoSoundSpeedSq (stiffenedGasInternalEnergy γ2 π2) (x 1) (x 2) := by
    rw [thermoSoundSpeedSq_stiffenedGasInternalEnergy hγ2 hx1, stiffenedGasSoundSpeedSq_def]
    positivity
  exact det_relaxNewtonJac_neg_of_root hroot hm10 hm20 hρ10 hρ20 hx0 hx1 hep1 hep2 ha1 ha2
    (stiffenedGas_relaxNewtonJacB_pos_of_root hγ1 hπ1 hρ10 hp10 hx0 hx2 hr1)
    (stiffenedGas_relaxNewtonJacB_pos_of_root hγ2 hπ2 hρ20 hp20 hx1 hx2 hr2)

/-- Explicit rational non-equilibrium witness ($\gamma_1 = 7/5$, $\pi_1 = 0$, $\gamma_2 = 5/3$,
$\pi_2 = 0$, $\alpha_{1,0} = \alpha_{2,0} = 1/2$, $\rho_{1,0} = \rho_{2,0} = 1$, $u_{1,0} = -1$,
$u_{2,0} = 1$, $p_{1,0} = p_{2,0} = 1$) with $u_{1,0} \ne u_{2,0}$, exact positive root
$x = [29/28, 29/30, 29/23]^T$ of `relaxNewtonSystem`, and $\det(DF(x)) < 0$. -/
theorem exists_relaxNewtonSystem_root_and_det_neg :
    let γ1 : ℝ := 7 / 5
    let π1 : ℝ := 0
    let γ2 : ℝ := 5 / 3
    let π2 : ℝ := 0
    let α10 : ℝ := 1 / 2
    let α20 : ℝ := 1 / 2
    let ρ10 : ℝ := 1
    let ρ20 : ℝ := 1
    let u10 : ℝ := -1
    let u20 : ℝ := 1
    let p10 : ℝ := 1
    let p20 : ℝ := 1
    let m10 := α10 * ρ10
    let m20 := α20 * ρ20
    let uStar := relaxedMixtureVelocity m10 m20 u10 u20
    let e1 := stiffenedGasInternalEnergy γ1 π1
    let e2 := stiffenedGasInternalEnergy γ2 π2
    let e10 := e1 ρ10 p10
    let e20 := e2 ρ20 p20
    ∃ x : Fin 3 → ℝ,
      u10 ≠ u20 ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧
      relaxNewtonSystem e1 e2 m10 m20 ρ10 ρ20 u10 u20 e10 e20 uStar x = 0 ∧
      (relaxNewtonJac
        (relaxNewtonJacA e1 ρ10 u10 e10 uStar (x 0) (x 2))
        (relaxNewtonJacB e1 ρ10 (x 0) (x 2))
        (relaxNewtonJacC m10 (x 0))
        (relaxNewtonJacA e2 ρ20 u20 e20 uStar (x 1) (x 2))
        (relaxNewtonJacB e2 ρ20 (x 1) (x 2))
        (relaxNewtonJacC m20 (x 1))).det < 0 := by
  dsimp only
  refine ⟨![29 / 28, 29 / 30, 29 / 23], by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · apply funext; refine forall_fin_three_rel ?_ ?_ ?_ <;>
      simp [relaxNewtonSystem_zero, relaxNewtonSystem_one, relaxNewtonSystem_two,
        relaxPhaseEnergyResidual_def, relaxSaturationResidual_def,
        stiffenedGasInternalEnergy_def, relaxedMixtureVelocity_def] <;>
      norm_num
  · have hroot : relaxNewtonSystem
        (stiffenedGasInternalEnergy (7 / 5) 0) (stiffenedGasInternalEnergy (5 / 3) 0)
        (1 / 2 * 1) (1 / 2 * 1) 1 1 (-1) 1
        (stiffenedGasInternalEnergy (7 / 5) 0 1 1)
        (stiffenedGasInternalEnergy (5 / 3) 0 1 1)
        (relaxedMixtureVelocity (1 / 2 * 1) (1 / 2 * 1) (-1) 1)
        ![29 / 28, 29 / 30, 29 / 23] = 0 := by
      apply funext; refine forall_fin_three_rel ?_ ?_ ?_ <;>
        simp [relaxNewtonSystem_zero, relaxNewtonSystem_one, relaxNewtonSystem_two,
          relaxPhaseEnergyResidual_def, relaxSaturationResidual_def,
          stiffenedGasInternalEnergy_def, relaxedMixtureVelocity_def] <;>
        norm_num
    exact det_relaxNewtonJac_stiffenedGas_neg_of_root hroot (by norm_num) (le_refl 0)
      (by norm_num) (le_refl 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 2: Linearized Chapman–Enskog Projection-Relaxation Strategy -/

/-- Primitive Maxwellian $8 \times 6$ Jacobian $dM^{\mathbf{V}}_{\mathbf{u}}$. -/
def primMaxwellianJac : Matrix (Fin 8) (Fin 6) ℝ :=
  ![![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0]]
theorem primMaxwellianJac_def : primMaxwellianJac =
    ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]] := rfl
@[simp, grind =] theorem primMaxwellianJac_apply (i : Fin 8) (j : Fin 6) :
    primMaxwellianJac i j =
      ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]
        i j := rfl

/-- Matrix-vector action of `primMaxwellianJac` coincides with `primMaxwellian`. -/
theorem primMaxwellianJac_mulVec (u : Fin 6 → ℝ) :
    primMaxwellianJac *ᵥ u = primMaxwellian u := by
  apply funext; refine forall_fin_eight_rel ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- First conservative relaxation range basis vector
$\mathbf{V}_1 = [1, 0, 0, -p, -1, 0, 0, p]^T$. -/
def consRelaxVec₁ (p : ℝ) : Fin 8 → ℝ := ![1, 0, 0, -p, -1, 0, 0, p]
private theorem consRelaxVec₁_def (p : ℝ) : consRelaxVec₁ p = ![1, 0, 0, -p, -1, 0, 0, p] := rfl
@[simp, grind =] theorem consRelaxVec₁_zero (p : ℝ) : consRelaxVec₁ p 0 = 1 := rfl
@[simp, grind =] theorem consRelaxVec₁_one (p : ℝ) : consRelaxVec₁ p 1 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₁_two (p : ℝ) : consRelaxVec₁ p 2 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₁_three (p : ℝ) : consRelaxVec₁ p 3 = -p := rfl
@[simp, grind =] theorem consRelaxVec₁_four (p : ℝ) : consRelaxVec₁ p 4 = -1 := rfl
@[simp, grind =] theorem consRelaxVec₁_five (p : ℝ) : consRelaxVec₁ p 5 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₁_six (p : ℝ) : consRelaxVec₁ p 6 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₁_seven (p : ℝ) : consRelaxVec₁ p 7 = p := rfl

/-- Second conservative relaxation range basis vector
$\mathbf{V}_2 = [0, 0, 1, u, 0, 0, -1, -u]^T$. -/
def consRelaxVec₂ (u : ℝ) : Fin 8 → ℝ := ![0, 0, 1, u, 0, 0, -1, -u]
private theorem consRelaxVec₂_def (u : ℝ) : consRelaxVec₂ u = ![0, 0, 1, u, 0, 0, -1, -u] := rfl
@[simp, grind =] theorem consRelaxVec₂_zero (u : ℝ) : consRelaxVec₂ u 0 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₂_one (u : ℝ) : consRelaxVec₂ u 1 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₂_two (u : ℝ) : consRelaxVec₂ u 2 = 1 := rfl
@[simp, grind =] theorem consRelaxVec₂_three (u : ℝ) : consRelaxVec₂ u 3 = u := rfl
@[simp, grind =] theorem consRelaxVec₂_four (u : ℝ) : consRelaxVec₂ u 4 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₂_five (u : ℝ) : consRelaxVec₂ u 5 = 0 := rfl
@[simp, grind =] theorem consRelaxVec₂_six (u : ℝ) : consRelaxVec₂ u 6 = -1 := rfl
@[simp, grind =] theorem consRelaxVec₂_seven (u : ℝ) : consRelaxVec₂ u 7 = -u := rfl

/-- First primitive relaxation range basis vector
$T(M(\mathbf{u})) \mathbf{V}_1 = [1, -\rho_1/\alpha_1, 0, -\rho_1 a_1^2 / \alpha_1,
-1, \rho_2/\alpha_2, 0, \rho_2 a_2^2 / \alpha_2]^T$. -/
def primRelaxVec₁ (α1 ρ1 a1 α2 ρ2 a2 : ℝ) : Fin 8 → ℝ :=
  ![1, -ρ1 / α1, 0, -ρ1 * a1 ^ 2 / α1, -1, ρ2 / α2, 0, ρ2 * a2 ^ 2 / α2]
private theorem primRelaxVec₁_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 =
      ![1, -ρ1 / α1, 0, -ρ1 * a1 ^ 2 / α1, -1, ρ2 / α2, 0, ρ2 * a2 ^ 2 / α2] := rfl
@[simp, grind =] theorem primRelaxVec₁_zero (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 0 = 1 := rfl
@[simp, grind =] theorem primRelaxVec₁_one (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 1 = -ρ1 / α1 := rfl
@[simp, grind =] theorem primRelaxVec₁_two (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 2 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₁_three (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 3 = -ρ1 * a1 ^ 2 / α1 := rfl
@[simp, grind =] theorem primRelaxVec₁_four (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 4 = -1 := rfl
@[simp, grind =] theorem primRelaxVec₁_five (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 5 = ρ2 / α2 := rfl
@[simp, grind =] theorem primRelaxVec₁_six (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 6 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₁_seven (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 7 = ρ2 * a2 ^ 2 / α2 := rfl

/-- Second primitive relaxation range basis vector
$T(M(\mathbf{u})) \mathbf{V}_2 = [0, 0, 1/(\alpha_1 \rho_1), 0, 0, 0, -1/(\alpha_2 \rho_2), 0]^T$.
-/
def primRelaxVec₂ (α1 ρ1 α2 ρ2 : ℝ) : Fin 8 → ℝ :=
  ![0, 0, 1 / (α1 * ρ1), 0, 0, 0, -1 / (α2 * ρ2), 0]
private theorem primRelaxVec₂_def (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 = ![0, 0, 1 / (α1 * ρ1), 0, 0, 0, -1 / (α2 * ρ2), 0] := rfl
@[simp, grind =] theorem primRelaxVec₂_zero (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 0 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₂_one (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 1 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₂_two (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 2 = 1 / (α1 * ρ1) := rfl
@[simp, grind =] theorem primRelaxVec₂_three (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 3 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₂_four (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 4 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₂_five (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 5 = 0 := rfl
@[simp, grind =] theorem primRelaxVec₂_six (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 6 = -1 / (α2 * ρ2) := rfl
@[simp, grind =] theorem primRelaxVec₂_seven (α1 ρ1 α2 ρ2 : ℝ) :
    primRelaxVec₂ α1 ρ1 α2 ρ2 7 = 0 := rfl

/-- Primitive-to-conservative map $\Phi(\mathbf{W})$ mapping
$\mathbf{W} = [\alpha_1, \rho_1, u_1, p_1, \alpha_2, \rho_2, u_2, p_2]^T$ to
$[\alpha_1, \alpha_1 \rho_1, \alpha_1 \rho_1 u_1, \alpha_1 \rho_1 E_1,
\alpha_2, \alpha_2 \rho_2, \alpha_2 \rho_2 u_2, \alpha_2 \rho_2 E_2]^T$. -/
def primToConsMap (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![W 0, W 0 * W 1, W 0 * W 1 * W 2,
    W 0 * W 1 * specificTotalEnergy (e1 (W 1) (W 3)) (W 2),
    W 4, W 4 * W 5, W 4 * W 5 * W 6,
    W 4 * W 5 * specificTotalEnergy (e2 (W 5) (W 7)) (W 6)]
theorem primToConsMap_def (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W =
      ![W 0, W 0 * W 1, W 0 * W 1 * W 2,
        W 0 * W 1 * specificTotalEnergy (e1 (W 1) (W 3)) (W 2),
        W 4, W 4 * W 5, W 4 * W 5 * W 6,
        W 4 * W 5 * specificTotalEnergy (e2 (W 5) (W 7)) (W 6)] := rfl
@[simp, grind =] theorem primToConsMap_zero (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 0 = W 0 := rfl
@[simp, grind =] theorem primToConsMap_one (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 1 = W 0 * W 1 := rfl
@[simp, grind =] theorem primToConsMap_two (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 2 = W 0 * W 1 * W 2 := rfl
@[simp, grind =] theorem primToConsMap_three (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 3 = W 0 * W 1 * specificTotalEnergy (e1 (W 1) (W 3)) (W 2) := rfl
@[simp, grind =] theorem primToConsMap_four (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 4 = W 4 := rfl
@[simp, grind =] theorem primToConsMap_five (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 5 = W 4 * W 5 := rfl
@[simp, grind =] theorem primToConsMap_six (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 6 = W 4 * W 5 * W 6 := rfl
@[simp, grind =] theorem primToConsMap_seven (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsMap e1 e2 W 7 = W 4 * W 5 * specificTotalEnergy (e2 (W 5) (W 7)) (W 6) := rfl

/-- Evaluating `primToConsMap` on `primMaxwellian u` yields `consMaxwellian eos u`. -/
theorem primToConsMap_primMaxwellian (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    primToConsMap (eos 0) (eos 1) (primMaxwellian u) = consMaxwellian eos u := by
  apply funext; refine forall_fin_eight_rel ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- Block-diagonal $8 \times 8$ primitive-to-conservative Jacobian $D\Phi(\mathbf{W})$ for general
equations of state $e_1(\rho_1, p_1), e_2(\rho_2, p_2)$. -/
def primToConsJac (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let E1 := specificTotalEnergy (e1 (W 1) (W 3)) (W 2)
  let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
  let e1p := deriv (e1 (W 1)) (W 3)
  let E2 := specificTotalEnergy (e2 (W 5) (W 7)) (W 6)
  let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
  let e2p := deriv (e2 (W 5)) (W 7)
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![W 1, W 0, 0, 0, 0, 0, 0, 0],
    ![W 1 * W 2, W 0 * W 2, W 0 * W 1, 0, 0, 0, 0, 0],
    ![W 1 * E1, W 0 * E1 + W 0 * W 1 * e1ρ, W 0 * W 1 * W 2, W 0 * W 1 * e1p, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, W 5, W 4, 0, 0],
    ![0, 0, 0, 0, W 5 * W 6, W 4 * W 6, W 4 * W 5, 0],
    ![0, 0, 0, 0, W 5 * E2, W 4 * E2 + W 4 * W 5 * e2ρ, W 4 * W 5 * W 6, W 4 * W 5 * e2p]]
theorem primToConsJac_def (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    primToConsJac e1 e2 W =
      let E1 := specificTotalEnergy (e1 (W 1) (W 3)) (W 2)
      let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
      let e1p := deriv (e1 (W 1)) (W 3)
      let E2 := specificTotalEnergy (e2 (W 5) (W 7)) (W 6)
      let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
      let e2p := deriv (e2 (W 5)) (W 7)
      ![![1, 0, 0, 0, 0, 0, 0, 0],
        ![W 1, W 0, 0, 0, 0, 0, 0, 0],
        ![W 1 * W 2, W 0 * W 2, W 0 * W 1, 0, 0, 0, 0, 0],
        ![W 1 * E1, W 0 * E1 + W 0 * W 1 * e1ρ, W 0 * W 1 * W 2, W 0 * W 1 * e1p, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, W 5, W 4, 0, 0],
        ![0, 0, 0, 0, W 5 * W 6, W 4 * W 6, W 4 * W 5, 0],
        ![0, 0, 0, 0, W 5 * E2, W 4 * E2 + W 4 * W 5 * e2ρ, W 4 * W 5 * W 6,
          W 4 * W 5 * e2p]] := rfl
@[simp, grind =] theorem primToConsJac_apply (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) (i j : Fin 8) :
    primToConsJac e1 e2 W i j =
      (let E1 := specificTotalEnergy (e1 (W 1) (W 3)) (W 2)
      let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
      let e1p := deriv (e1 (W 1)) (W 3)
      let E2 := specificTotalEnergy (e2 (W 5) (W 7)) (W 6)
      let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
      let e2p := deriv (e2 (W 5)) (W 7)
      ![![1, 0, 0, 0, 0, 0, 0, 0],
        ![W 1, W 0, 0, 0, 0, 0, 0, 0],
        ![W 1 * W 2, W 0 * W 2, W 0 * W 1, 0, 0, 0, 0, 0],
        ![W 1 * E1, W 0 * E1 + W 0 * W 1 * e1ρ, W 0 * W 1 * W 2, W 0 * W 1 * e1p, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, W 5, W 4, 0, 0],
        ![0, 0, 0, 0, W 5 * W 6, W 4 * W 6, W 4 * W 5, 0],
        ![0, 0, 0, 0, W 5 * E2, W 4 * E2 + W 4 * W 5 * e2ρ, W 4 * W 5 * W 6,
          W 4 * W 5 * e2p]]) i j := by
  rw [primToConsJac_def]

private lemma hasFDerivAt_primToConsBlock {iα iρ iu ip : Fin 8} {e : ℝ → ℝ → ℝ}
    {de : (ℝ × ℝ) →L[ℝ] ℝ} {W : Fin 8 → ℝ}
    (he : HasFDerivAt (fun q : ℝ × ℝ ↦ e q.1 q.2) de (W iρ, W ip)) :
    let π := fun k : Fin 8 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k
    let deV := de.comp ((π iρ).prod (π ip))
    let dkin := (1 / 2 : ℝ) • (W iu • π iu + W iu • π iu)
    let dm := W iα • π iρ + W iρ • π iα
    HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα) (π iα) W ∧
    HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα * V iρ) dm W ∧
    HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα * V iρ * V iu)
      ((W iα * W iρ) • π iu + W iu • dm) W ∧
    HasFDerivAt (fun V : Fin 8 → ℝ ↦
      V iα * V iρ * specificTotalEnergy (e (V iρ) (V ip)) (V iu))
      ((W iα * W iρ) • (deV + dkin) +
        specificTotalEnergy (e (W iρ) (W ip)) (W iu) • dm) W ∧
    (∀ dW : Fin 8 → ℝ, de (dW iρ, dW ip) =
      deriv (fun r ↦ e r (W ip)) (W iρ) * dW iρ + deriv (e (W iρ)) (W ip) * dW ip) := by
  intro π deV dkin dm
  have hf0 : HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα) (π iα) W := (π iα).hasFDerivAt
  have hf1 : HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα * V iρ) dm W := hf0.mul (π iρ).hasFDerivAt
  have hf2 : HasFDerivAt (fun V : Fin 8 → ℝ ↦ V iα * V iρ * V iu)
      ((W iα * W iρ) • π iu + W iu • dm) W := hf1.mul (π iu).hasFDerivAt
  have heV : HasFDerivAt (fun V : Fin 8 → ℝ ↦ e (V iρ) (V ip)) deV W := by
    have hfun : ((fun q : ℝ × ℝ ↦ e q.1 q.2) ∘ fun x : Fin 8 → ℝ ↦ ((π iρ) x, (π ip) x)) =
        fun V ↦ e (V iρ) (V ip) := by ext V; simp [π]
    rw [← hfun]
    exact he.comp W ((π iρ).hasFDerivAt.prodMk (π ip).hasFDerivAt)
  have hkin : HasFDerivAt (fun V : Fin 8 → ℝ ↦ (V iu) ^ 2 / 2) dkin W := by
    have hfun : (fun V : Fin 8 → ℝ ↦ (1 / 2 : ℝ) * (V iu * V iu)) =
        fun V ↦ (V iu) ^ 2 / 2 := funext fun V ↦ by ring
    rw [← hfun]
    exact ((π iu).hasFDerivAt.mul (π iu).hasFDerivAt).const_mul (1 / 2)
  have hE : HasFDerivAt (fun V : Fin 8 → ℝ ↦ specificTotalEnergy (e (V iρ) (V ip)) (V iu))
      (deV + dkin) W := by
    have hfun : ((fun V : Fin 8 → ℝ ↦ e (V iρ) (V ip)) + fun V : Fin 8 → ℝ ↦ (V iu) ^ 2 / 2) =
        fun V ↦ specificTotalEnergy (e (V iρ) (V ip)) (V iu) :=
      funext fun V ↦ (specificTotalEnergy_def _ _).symm
    rw [← hfun]
    exact heV.add hkin
  have hf3 := hf1.mul hE
  have h10 : HasDerivAt (fun r ↦ e r (W ip)) (de (1, 0)) (W iρ) := by
    have hfun : ((fun q : ℝ × ℝ ↦ e q.1 q.2) ∘ fun x : ℝ ↦ (id x, W ip)) =
        fun r ↦ e r (W ip) := rfl
    rw [← hfun]
    exact (he.comp (W iρ) ((hasDerivAt_id (W iρ)).hasFDerivAt.prodMk
      (hasDerivAt_const (W iρ) (W ip)).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
  have h01 : HasDerivAt (e (W iρ)) (de (0, 1)) (W ip) := by
    have hfun : ((fun q : ℝ × ℝ ↦ e q.1 q.2) ∘ fun x : ℝ ↦ (W iρ, id x)) =
        e (W iρ) := rfl
    rw [← hfun]
    exact (he.comp (W ip) ((hasDerivAt_const (W ip) (W iρ)).hasFDerivAt.prodMk
      (hasDerivAt_id (W ip)).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
  refine ⟨hf0, hf1, hf2, hf3, fun dW ↦ ?_⟩
  have hpair : (dW iρ, dW ip) = dW iρ • (1, (0 : ℝ)) + dW ip • ((0 : ℝ), 1) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10.deriv, h01.deriv]
  ring

/-- Exact Fréchet differentiability of `primToConsMap` with linear derivative
`primToConsJac e1 e2 W`. -/
theorem hasFDerivAt_primToConsMap {e1 e2 : ℝ → ℝ → ℝ} {de1 de2 : (ℝ × ℝ) →L[ℝ] ℝ}
    {W : Fin 8 → ℝ}
    (he1 : HasFDerivAt (fun q : ℝ × ℝ ↦ e1 q.1 q.2) de1 (W 1, W 3))
    (he2 : HasFDerivAt (fun q : ℝ × ℝ ↦ e2 q.1 q.2) de2 (W 5, W 7)) :
    HasFDerivAt (primToConsMap e1 e2)
      (primToConsJac e1 e2 W).mulVecLin.toContinuousLinearMap W := by
  let π := fun k : Fin 8 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k
  let h1 := hasFDerivAt_primToConsBlock (iα := 0) (iρ := 1) (iu := 2) (ip := 3) he1
  let h2 := hasFDerivAt_primToConsBlock (iα := 4) (iρ := 5) (iu := 6) (ip := 7) he2
  let φ' : Fin 8 → (Fin 8 → ℝ) →L[ℝ] ℝ := fun i ↦ match i with
    | 0 => π 0
    | 1 => W 0 • π 1 + W 1 • π 0
    | 2 => (W 0 * W 1) • π 2 + W 2 • (W 0 • π 1 + W 1 • π 0)
    | 3 => (W 0 * W 1) • (de1.comp ((π 1).prod (π 3)) + (1 / 2 : ℝ) • (W 2 • π 2 + W 2 • π 2)) +
        specificTotalEnergy (e1 (W 1) (W 3)) (W 2) • (W 0 • π 1 + W 1 • π 0)
    | 4 => π 4
    | 5 => W 4 • π 5 + W 5 • π 4
    | 6 => (W 4 * W 5) • π 6 + W 6 • (W 4 • π 5 + W 5 • π 4)
    | 7 => (W 4 * W 5) • (de2.comp ((π 5).prod (π 7)) + (1 / 2 : ℝ) • (W 6 • π 6 + W 6 • π 6)) +
        specificTotalEnergy (e2 (W 5) (W 7)) (W 6) • (W 4 • π 5 + W 5 • π 4)
  have hpi : HasFDerivAt (primToConsMap e1 e2) (ContinuousLinearMap.pi φ') W := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.2.2.2.1
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2.1
    · exact h2.2.2.2.1
  refine hpi.congr_fderiv ?_
  ext dW i
  fin_cases i <;>
    simp [φ', π, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, h1.2.2.2.2, h2.2.2.2.2] <;>
    ring

/-- Genuine block-diagonal $8 \times 8$ conservative-to-primitive inverse Jacobian
$T(\mathbf{W}) = (D\Phi(\mathbf{W}))^{-1}$ for general equations of state $e_1, e_2$
(`Appendix D.2`). -/
def consToPrimJac (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
  let e1p := deriv (e1 (W 1)) (W 3)
  let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
  let e2p := deriv (e2 (W 5)) (W 7)
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![-W 1 / W 0, 1 / W 0, 0, 0, 0, 0, 0, 0],
    ![0, -W 2 / (W 0 * W 1), 1 / (W 0 * W 1), 0, 0, 0, 0, 0],
    ![W 1 * e1ρ / (W 0 * e1p), (W 2 ^ 2 / 2 - e1 (W 1) (W 3) - W 1 * e1ρ) / (W 0 * W 1 * e1p),
      -W 2 / (W 0 * W 1 * e1p), 1 / (W 0 * W 1 * e1p), 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, -W 5 / W 4, 1 / W 4, 0, 0],
    ![0, 0, 0, 0, 0, -W 6 / (W 4 * W 5), 1 / (W 4 * W 5), 0],
    ![0, 0, 0, 0, W 5 * e2ρ / (W 4 * e2p),
      (W 6 ^ 2 / 2 - e2 (W 5) (W 7) - W 5 * e2ρ) / (W 4 * W 5 * e2p),
      -W 6 / (W 4 * W 5 * e2p), 1 / (W 4 * W 5 * e2p)]]
theorem consToPrimJac_def (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) :
    consToPrimJac e1 e2 W =
      let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
      let e1p := deriv (e1 (W 1)) (W 3)
      let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
      let e2p := deriv (e2 (W 5)) (W 7)
      ![![1, 0, 0, 0, 0, 0, 0, 0],
        ![-W 1 / W 0, 1 / W 0, 0, 0, 0, 0, 0, 0],
        ![0, -W 2 / (W 0 * W 1), 1 / (W 0 * W 1), 0, 0, 0, 0, 0],
        ![W 1 * e1ρ / (W 0 * e1p),
          (W 2 ^ 2 / 2 - e1 (W 1) (W 3) - W 1 * e1ρ) / (W 0 * W 1 * e1p),
          -W 2 / (W 0 * W 1 * e1p), 1 / (W 0 * W 1 * e1p), 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, -W 5 / W 4, 1 / W 4, 0, 0],
        ![0, 0, 0, 0, 0, -W 6 / (W 4 * W 5), 1 / (W 4 * W 5), 0],
        ![0, 0, 0, 0, W 5 * e2ρ / (W 4 * e2p),
          (W 6 ^ 2 / 2 - e2 (W 5) (W 7) - W 5 * e2ρ) / (W 4 * W 5 * e2p),
          -W 6 / (W 4 * W 5 * e2p), 1 / (W 4 * W 5 * e2p)]] := rfl
@[simp, grind =] theorem consToPrimJac_apply (e1 e2 : ℝ → ℝ → ℝ) (W : Fin 8 → ℝ) (i j : Fin 8) :
    consToPrimJac e1 e2 W i j =
      (let e1ρ := deriv (fun r ↦ e1 r (W 3)) (W 1)
      let e1p := deriv (e1 (W 1)) (W 3)
      let e2ρ := deriv (fun r ↦ e2 r (W 7)) (W 5)
      let e2p := deriv (e2 (W 5)) (W 7)
      ![![1, 0, 0, 0, 0, 0, 0, 0],
        ![-W 1 / W 0, 1 / W 0, 0, 0, 0, 0, 0, 0],
        ![0, -W 2 / (W 0 * W 1), 1 / (W 0 * W 1), 0, 0, 0, 0, 0],
        ![W 1 * e1ρ / (W 0 * e1p),
          (W 2 ^ 2 / 2 - e1 (W 1) (W 3) - W 1 * e1ρ) / (W 0 * W 1 * e1p),
          -W 2 / (W 0 * W 1 * e1p), 1 / (W 0 * W 1 * e1p), 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, -W 5 / W 4, 1 / W 4, 0, 0],
        ![0, 0, 0, 0, 0, -W 6 / (W 4 * W 5), 1 / (W 4 * W 5), 0],
        ![0, 0, 0, 0, W 5 * e2ρ / (W 4 * e2p),
          (W 6 ^ 2 / 2 - e2 (W 5) (W 7) - W 5 * e2ρ) / (W 4 * W 5 * e2p),
          -W 6 / (W 4 * W 5 * e2p), 1 / (W 4 * W 5 * e2p)]]) i j := by
  rw [consToPrimJac_def]

/-- Left inverse identity $T(\mathbf{W}) \, D\Phi(\mathbf{W}) = I_8$ when $\alpha_k \ne 0$,
$\rho_k \ne 0$, and $\partial_p e_k \ne 0$. -/
theorem consToPrimJac_mul_primToConsJac {e1 e2 : ℝ → ℝ → ℝ} {W : Fin 8 → ℝ}
    (hα1 : W 0 ≠ 0) (hρ1 : W 1 ≠ 0) (hep1 : deriv (e1 (W 1)) (W 3) ≠ 0)
    (hα2 : W 4 ≠ 0) (hρ2 : W 5 ≠ 0) (hep2 : deriv (e2 (W 5)) (W 7) ≠ 0) :
    consToPrimJac e1 e2 W * primToConsJac e1 e2 W = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, specificTotalEnergy_def] <;>
    field_simp [hα1, hρ1, hep1, hα2, hρ2, hep2] <;> ring

/-- Right inverse identity $D\Phi(\mathbf{W}) \, T(\mathbf{W}) = I_8$ when $\alpha_k \ne 0$,
$\rho_k \ne 0$, and $\partial_p e_k \ne 0$. -/
theorem primToConsJac_mul_consToPrimJac {e1 e2 : ℝ → ℝ → ℝ} {W : Fin 8 → ℝ}
    (hα1 : W 0 ≠ 0) (hρ1 : W 1 ≠ 0) (hep1 : deriv (e1 (W 1)) (W 3) ≠ 0)
    (hα2 : W 4 ≠ 0) (hρ2 : W 5 ≠ 0) (hep2 : deriv (e2 (W 5)) (W 7) ≠ 0) :
    primToConsJac e1 e2 W * consToPrimJac e1 e2 W = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, specificTotalEnergy_def] <;>
    field_simp [hα1, hρ1, hep1, hα2, hρ2, hep2] <;> ring

/-- Transformation $T(M(\mathbf{u})) \mathbf{V}_1 = \mathrm{primRelaxVec}_1$ using the fundamental
thermodynamic sound-speed identity `thermoSoundSpeed_sq_mul_deriv_p`. -/
theorem consToPrimJac_mulVec_consRelaxVec₁ {e1 e2 : ℝ → ℝ → ℝ} {α1 ρ1 u p α2 ρ2 : ℝ}
    (hρ1 : ρ1 ≠ 0) (hep1 : 0 < deriv (e1 ρ1) p) (ha1 : 0 ≤ thermoSoundSpeedSq e1 ρ1 p)
    (hρ2 : ρ2 ≠ 0) (hep2 : 0 < deriv (e2 ρ2) p) (ha2 : 0 ≤ thermoSoundSpeedSq e2 ρ2 p) :
    consToPrimJac e1 e2 ![α1, ρ1, u, p, α2, ρ2, u, p] *ᵥ consRelaxVec₁ p =
      primRelaxVec₁ α1 ρ1 (thermoSoundSpeed e1 ρ1 p) α2 ρ2 (thermoSoundSpeed e2 ρ2 p) := by
  have ht1 := thermoSoundSpeed_sq_mul_deriv_p hρ1 hep1 ha1
  have ht2 := thermoSoundSpeed_sq_mul_deriv_p hρ2 hep2 ha2
  apply funext; refine forall_fin_eight_rel ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · by_cases hα1 : α1 = 0
    · simp [hα1]
    · field_simp [hα1, hρ1, hep1.ne']
      linarith [ht1]
  · ring
  · by_cases hα2 : α2 = 0
    · simp [hα2]
    · field_simp [hα2, hρ2, hep2.ne']
      linarith [ht2]

/-- Transformation $T(M(\mathbf{u})) \mathbf{V}_2 = \mathrm{primRelaxVec}_2$ of the second
conservative relaxation range vector into primitive variables. -/
theorem consToPrimJac_mulVec_consRelaxVec₂ (e1 e2 : ℝ → ℝ → ℝ) (α1 ρ1 u p α2 ρ2 : ℝ) :
    consToPrimJac e1 e2 ![α1, ρ1, u, p, α2, ρ2, u, p] *ᵥ consRelaxVec₂ u =
      primRelaxVec₂ α1 ρ1 α2 ρ2 := by
  apply funext; refine forall_fin_eight_rel ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- Assembled $8 \times 8$ primitive basis matrix
$S = [dM(\mathbf{u}), T(M(\mathbf{u})) \mathbf{V}_1, T(M(\mathbf{u})) \mathbf{V}_2]$. -/
def relaxBasisMatrix (α1 ρ1 a1 α2 ρ2 a2 : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ![![1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, -ρ1 / α1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1 / (α1 * ρ1)],
    ![0, 0, 0, 1, 0, 0, -ρ1 * a1 ^ 2 / α1, 0],
    ![0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 0, 1, ρ2 / α2, 0],
    ![0, 0, 1, 0, 0, 0, 0, -1 / (α2 * ρ2)],
    ![0, 0, 0, 1, 0, 0, ρ2 * a2 ^ 2 / α2, 0]]
theorem relaxBasisMatrix_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    relaxBasisMatrix α1 ρ1 a1 α2 ρ2 a2 =
      ![![1, 0, 0, 0, 0, 0, 1, 0],
        ![0, 1, 0, 0, 0, 0, -ρ1 / α1, 0],
        ![0, 0, 1, 0, 0, 0, 0, 1 / (α1 * ρ1)],
        ![0, 0, 0, 1, 0, 0, -ρ1 * a1 ^ 2 / α1, 0],
        ![0, 0, 0, 0, 1, 0, -1, 0],
        ![0, 0, 0, 0, 0, 1, ρ2 / α2, 0],
        ![0, 0, 1, 0, 0, 0, 0, -1 / (α2 * ρ2)],
        ![0, 0, 0, 1, 0, 0, ρ2 * a2 ^ 2 / α2, 0]] := rfl
@[simp, grind =] theorem relaxBasisMatrix_apply (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (i j : Fin 8) :
    relaxBasisMatrix α1 ρ1 a1 α2 ρ2 a2 i j =
      ![![1, 0, 0, 0, 0, 0, 1, 0],
        ![0, 1, 0, 0, 0, 0, -ρ1 / α1, 0],
        ![0, 0, 1, 0, 0, 0, 0, 1 / (α1 * ρ1)],
        ![0, 0, 0, 1, 0, 0, -ρ1 * a1 ^ 2 / α1, 0],
        ![0, 0, 0, 0, 1, 0, -1, 0],
        ![0, 0, 0, 0, 0, 1, ρ2 / α2, 0],
        ![0, 0, 1, 0, 0, 0, 0, -1 / (α2 * ρ2)],
        ![0, 0, 0, 1, 0, 0, ρ2 * a2 ^ 2 / α2, 0]] i j := rfl

/-- Acoustic compressibility denominator $d = \alpha_1 \rho_2 a_2^2 + \alpha_2 \rho_1 a_1^2$ in the
projection matrix $\Pi$. -/
def relaxProjDenom (α1 ρ1 a1 α2 ρ2 a2 : ℝ) : ℝ := α1 * ρ2 * a2 ^ 2 + α2 * ρ1 * a1 ^ 2
theorem relaxProjDenom_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 = α1 * ρ2 * a2 ^ 2 + α2 * ρ1 * a1 ^ 2 := rfl

/-- Strict positivity of `relaxProjDenom` when $\alpha_k, \rho_k, a_k > 0$. -/
theorem relaxProjDenom_pos {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hα1 : 0 < α1) (hρ1 : 0 < ρ1) (ha1 : 0 < a1)
    (hα2 : 0 < α2) (hρ2 : 0 < ρ2) (ha2 : 0 < a2) :
    0 < relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 := by
  rw [relaxProjDenom_def]; positivity

/-- Closed-form $6 \times 8$ Abgrall–Perrier projection matrix $\Pi$ onto reduced Maxwellian
variables $\mathbf{u} = [\alpha_1, \rho_1, u, p, \alpha_2, \rho_2]^T$. -/
def relaxProjMatrix (α1 ρ1 a1 α2 ρ2 a2 : ℝ) : Matrix (Fin 6) (Fin 8) ℝ :=
  let m1 := α1 * ρ1
  let m2 := α2 * ρ2
  let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
  ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
    ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
    ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
    ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
    ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
    ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)]]
theorem relaxProjMatrix_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 =
      let m1 := α1 * ρ1
      let m2 := α2 * ρ2
      let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
      ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
        ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
        ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
        ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
        ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
        ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)]] := rfl
@[simp, grind =] theorem relaxProjMatrix_apply (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (i : Fin 6) (j : Fin 8) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 i j =
      (let m1 := α1 * ρ1
      let m2 := α2 * ρ2
      let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
      ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
        ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
        ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
        ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
        ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
        ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)]]) i j := by
  rw [relaxProjMatrix_def]

/-- Left-inverse property $\Pi \cdot dM^{\mathbf{V}}_{\mathbf{u}} = I_6$ when
$\alpha_1 \rho_1 + \alpha_2 \rho_2 \ne 0$ and $d \ne 0$. -/
theorem relaxProjMatrix_mul_primMaxwellianJac {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 * primMaxwellianJac = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals field_simp [hm, hd]
  all_goals rw [relaxProjDenom]
  ring

/-- Annihilation $\Pi \, T(M(\mathbf{u})) \mathbf{V}_1 = \mathbf{0}$ of the first primitive
relaxation range direction when $\alpha_1 \ne 0$, $\alpha_2 \ne 0$, and $d \ne 0$. -/
theorem relaxProjMatrix_mulVec_primRelaxVec₁ {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hα1 : α1 ≠ 0) (hα2 : α2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 = 0 := by
  apply funext; refine forall_fin_six_rel ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  all_goals
    field_simp [hα1, hα2, hd]
    rw [relaxProjDenom_def]
    ring

/-- Annihilation $\Pi \, T(M(\mathbf{u})) \mathbf{V}_2 = \mathbf{0}$ of the second primitive
relaxation range direction when $\alpha_1 \rho_1 \ne 0$, $\alpha_2 \rho_2 \ne 0$, and
$\alpha_1 \rho_1 + \alpha_2 \rho_2 \ne 0$. -/
theorem relaxProjMatrix_mulVec_primRelaxVec₂ {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hm1 : α1 * ρ1 ≠ 0) (hm2 : α2 * ρ2 ≠ 0) (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ primRelaxVec₂ α1 ρ1 α2 ρ2 = 0 := by
  have hα1 : α1 ≠ 0 := left_ne_zero_of_mul hm1
  have hρ1 : ρ1 ≠ 0 := right_ne_zero_of_mul hm1
  have hα2 : α2 ≠ 0 := left_ne_zero_of_mul hm2
  have hρ2 : ρ2 ≠ 0 := right_ne_zero_of_mul hm2
  apply funext; refine forall_fin_six_rel ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  field_simp [hα1, hρ1, hα2, hρ2, hm]
  ring

/-- Explicit $8 \times 8$ inverse $S^{-1}$ of `relaxBasisMatrix` obtained by augmenting $\Pi$
with the two relaxation-coordinate rows. -/
def relaxBasisMatrixInv (α1 ρ1 a1 α2 ρ2 a2 : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let m1 := α1 * ρ1
  let m2 := α2 * ρ2
  let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
  ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
    ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
    ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
    ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
    ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
    ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)],
    ![0, 0, 0, -(α1 * α2 / d), 0, 0, 0, α1 * α2 / d],
    ![0, 0, m1 * m2 / (m1 + m2), 0, 0, 0, -(m1 * m2 / (m1 + m2)), 0]]
theorem relaxBasisMatrixInv_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) :
    relaxBasisMatrixInv α1 ρ1 a1 α2 ρ2 a2 =
      let m1 := α1 * ρ1
      let m2 := α2 * ρ2
      let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
      ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
        ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
        ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
        ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
        ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
        ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)],
        ![0, 0, 0, -(α1 * α2 / d), 0, 0, 0, α1 * α2 / d],
        ![0, 0, m1 * m2 / (m1 + m2), 0, 0, 0, -(m1 * m2 / (m1 + m2)), 0]] := rfl
@[simp, grind =] theorem relaxBasisMatrixInv_apply (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (i j : Fin 8) :
    relaxBasisMatrixInv α1 ρ1 a1 α2 ρ2 a2 i j =
      (let m1 := α1 * ρ1
      let m2 := α2 * ρ2
      let d := relaxProjDenom α1 ρ1 a1 α2 ρ2 a2
      ![![1, 0, 0, α1 * α2 / d, 0, 0, 0, -(α1 * α2 / d)],
        ![0, 1, 0, -(α2 * ρ1 / d), 0, 0, 0, α2 * ρ1 / d],
        ![0, 0, m1 / (m1 + m2), 0, 0, 0, m2 / (m1 + m2), 0],
        ![0, 0, 0, α1 * ρ2 * a2 ^ 2 / d, 0, 0, 0, α2 * ρ1 * a1 ^ 2 / d],
        ![0, 0, 0, -(α1 * α2 / d), 1, 0, 0, α2 * α1 / d],
        ![0, 0, 0, α1 * ρ2 / d, 0, 1, 0, -(α1 * ρ2 / d)],
        ![0, 0, 0, -(α1 * α2 / d), 0, 0, 0, α1 * α2 / d],
        ![0, 0, m1 * m2 / (m1 + m2), 0, 0, 0, -(m1 * m2 / (m1 + m2)), 0]]) i j := by
  rw [relaxBasisMatrixInv_def]

/-- Left inverse identity $S^{-1} S = I_8$ for `relaxBasisMatrix`. -/
theorem relaxBasisMatrixInv_mul_relaxBasisMatrix {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hα1 : α1 ≠ 0) (hρ1 : ρ1 ≠ 0) (hα2 : α2 ≠ 0) (hρ2 : ρ2 ≠ 0)
    (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0) :
    relaxBasisMatrixInv α1 ρ1 a1 α2 ρ2 a2 * relaxBasisMatrix α1 ρ1 a1 α2 ρ2 a2 = 1 := by
  have hm1 : α1 * ρ1 ≠ 0 := mul_ne_zero hα1 hρ1
  have hm2 : α2 * ρ2 ≠ 0 := mul_ne_zero hα2 hρ2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals field_simp [hα1, hρ1, hα2, hρ2, hm1, hm2, hm, hd]
  all_goals try rw [relaxProjDenom]
  all_goals ring

/-- Right inverse identity $S S^{-1} = I_8$ for `relaxBasisMatrix`. -/
theorem relaxBasisMatrix_mul_relaxBasisMatrixInv {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hα1 : α1 ≠ 0) (hρ1 : ρ1 ≠ 0) (hα2 : α2 ≠ 0) (hρ2 : ρ2 ≠ 0)
    (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0) :
    relaxBasisMatrix α1 ρ1 a1 α2 ρ2 a2 * relaxBasisMatrixInv α1 ρ1 a1 α2 ρ2 a2 = 1 := by
  have hm1 : α1 * ρ1 ≠ 0 := mul_ne_zero hα1 hρ1
  have hm2 : α2 * ρ2 ≠ 0 := mul_ne_zero hα2 hρ2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals field_simp [hα1, hρ1, hα2, hρ2, hm1, hm2, hm, hd]
  all_goals first | (rw [relaxProjDenom]; ring) | ring

/-- Primitive projection-relaxation step
$\mathbf{V}^\infty = M^{\mathbf{V}}(\Pi \mathbf{V}^0)$. -/
def relaxProjStep (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) : Fin 8 → ℝ :=
  primMaxwellian (relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ V0)
theorem relaxProjStep_def (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 =
      primMaxwellian (relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ V0) := rfl
@[simp, grind =] theorem relaxProjStep_apply (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) (i : Fin 8) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 i =
      primMaxwellian (relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ V0) i := rfl

/-- Idempotence of the projection-relaxation operator `relaxProjStep` when
$\alpha_1 \rho_1 + \alpha_2 \rho_2 \ne 0$ and $d \ne 0$. -/
theorem relaxProjStep_idempotent {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0)
    (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 (relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0) =
      relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 := by
  let y := relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ V0
  change primMaxwellian (relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ primMaxwellian y) = primMaxwellian y
  nth_rw 1 [← primMaxwellianJac_mulVec y]
  rw [Matrix.mulVec_mulVec y, relaxProjMatrix_mul_primMaxwellianJac hm hd, Matrix.one_mulVec]

/-- Exact volume-fraction sum conservation $\alpha_1^\infty + \alpha_2^\infty =
\alpha_1^0 + \alpha_2^0$ under `relaxProjStep`. -/
theorem relaxProjStep_volFrac_sum (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 0 + relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 4 =
      V0 0 + V0 4 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

/-- Mechanical velocity equilibrium $u_1^\infty = u_2^\infty$ in the output of `relaxProjStep`. -/
theorem relaxProjStep_vel_eq (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 2 = relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 6 := rfl

/-- Mechanical pressure equilibrium $p_1^\infty = p_2^\infty$ in the output of `relaxProjStep`. -/
theorem relaxProjStep_pressure_eq (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 3 = relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 7 := rfl

/-- Exact recovery of the mass-weighted mixture velocity $u^\infty =
\mathrm{relaxedMixtureVelocity}(m_1, m_2, u_{1,0}, u_{2,0})$ under `relaxProjStep`. -/
theorem relaxProjStep_vel_eq_relaxedMixtureVelocity (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 2 =
      relaxedMixtureVelocity (α1 * ρ1) (α2 * ρ2) (V0 2) (V0 6) := by
  rw [relaxedMixtureVelocity_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

/-- The relaxed pressure $p^\infty$ produced by `relaxProjStep` equals the
volume-fraction-weighted bulk-modulus average
$\mathrm{meanInterfacialPressure}(\alpha_2 \rho_1 a_1^2, \alpha_1 \rho_2 a_2^2, p_1^0, p_2^0)$. -/
theorem relaxProjStep_pressure_eq_meanInterfacialPressure (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 3 =
      meanInterfacialPressure (α2 * ρ1 * a1 ^ 2) (α1 * ρ2 * a2 ^ 2) (V0 3) (V0 7) := by
  rw [meanInterfacialPressure_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, relaxProjDenom_def]; ring

/-- First-order phasic mass preservation $\alpha_1 (\rho_1^\infty - \rho_1^0) +
\rho_1 (\alpha_1^\infty - \alpha_1^0) = 0$ for phase `0` under `relaxProjStep`. -/
theorem relaxProjStep_phasicMass_linearized_zero (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    α1 * (relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 1 - V0 1) +
      ρ1 * (relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 0 - V0 0) = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

/-- First-order phasic mass preservation $\alpha_2 (\rho_2^\infty - \rho_2^0) +
\rho_2 (\alpha_2^\infty - \alpha_2^0) = 0$ for phase `1` under `relaxProjStep`. -/
theorem relaxProjStep_phasicMass_linearized_one (α1 ρ1 a1 α2 ρ2 a2 : ℝ) (V0 : Fin 8 → ℝ) :
    α2 * (relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 5 - V0 5) +
      ρ2 * (relaxProjStep α1 ρ1 a1 α2 ρ2 a2 V0 4 - V0 4) = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

/-- Exact kernel characterization of `relaxProjMatrix`: $\Pi Y = 0$ if and only if $Y$ lies in the
span of the primitive relaxation range directions `primRelaxVec₁` and `primRelaxVec₂`. -/
theorem relaxProjMatrix_mulVec_eq_zero_iff {α1 ρ1 a1 α2 ρ2 a2 : ℝ}
    (hα1 : α1 ≠ 0) (hρ1 : ρ1 ≠ 0) (hα2 : α2 ≠ 0) (hρ2 : ρ2 ≠ 0)
    (hm : α1 * ρ1 + α2 * ρ2 ≠ 0) (hd : relaxProjDenom α1 ρ1 a1 α2 ρ2 a2 ≠ 0)
    (Y : Fin 8 → ℝ) :
    relaxProjMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ Y = 0 ↔
      ∃ c1 c2 : ℝ, Y = c1 • primRelaxVec₁ α1 ρ1 a1 α2 ρ2 a2 +
        c2 • primRelaxVec₂ α1 ρ1 α2 ρ2 := by
  refine ⟨fun hY ↦ ?_, fun ⟨c1, c2, hY⟩ ↦ ?_⟩
  · let z := relaxBasisMatrixInv α1 ρ1 a1 α2 ρ2 a2 *ᵥ Y
    refine ⟨z 6, z 7, ?_⟩
    have hrec : relaxBasisMatrix α1 ρ1 a1 α2 ρ2 a2 *ᵥ z = Y := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec,
        relaxBasisMatrix_mul_relaxBasisMatrixInv hα1 hρ1 hα2 hρ2 hm hd, Matrix.one_mulVec]
    have hz0 : z 0 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 0
    have hz1 : z 1 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 1
    have hz2 : z 2 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 2
    have hz3 : z 3 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 3
    have hz4 : z 4 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 4
    have hz5 : z 5 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congr_fun hY 5
    rw [← hrec]
    apply funext; refine forall_fin_eight_rel ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hz0, hz1, hz2, hz3, hz4, hz5]
    all_goals ring
  · rw [hY, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      relaxProjMatrix_mulVec_primRelaxVec₁ hα1 hα2 hd,
      relaxProjMatrix_mulVec_primRelaxVec₂ (mul_ne_zero hα1 hρ1) (mul_ne_zero hα2 hρ2) hm,
      smul_zero, smul_zero, add_zero]

end

end

end Papers.arxiv_2204_01083

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Spherically Symmetric Euler–Poisson System and Lane–Emden Reduction

This module formalizes §2.1–§2.2 of Weijie Zhang, Yulong Xing, and Eirik Endeve, *Energy conserving
and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical
symmetry*, `arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`):
1. **Spherical Euler–Poisson conservative formulation (§2.1, §3.3 `eq:problem`)**: ideal-gas EoS,
   physical state admissibility, fluxes, geometric + gravitational sources, and PDE equivalence.
2. **Hydrostatic equilibria and Lane–Emden reduction (§2.2, §3.4.3 `eq:source-term-ud`)**: exact
   equivalence between polytropic hydrostatic equilibria and the Lane–Emden ODE.

## Main declarations

All declarations reside in the `Papers.arxiv_2205_04448` namespace:
* **Spherical Euler–Poisson conservative formulation**: `idealGasPressure`, `nonGravEnergy`,
  `eulerState`, `stateDensity`, `stateMomentum`, `stateEnergy`, `stateVelocity`,
  `stateInternalEnergy`, `statePressure`, `soundSpeed`, `IsPhysicalEulerState`, `soundSpeed_pos`,
  `eulerState_primitive`, `eulerFlux`, `eulerFlux_zero_momentum`, `eulerSource`,
  `SatisfiesMassPDE`, `SatisfiesMomentumPDE`, `SatisfiesEnergyPDE`, `SatisfiesSphericalPoisson`,
  `SatisfiesVectorEuler`, `SatisfiesVectorEulerPoisson`, `satisfiesVectorEulerPoisson_iff`.
* **Hydrostatic equilibria and Lane–Emden reduction**: `hydrostatic_satisfies_euler_pdes`,
  `polytropicPressure`, `SatisfiesPolytropicSteadyDensity`,
  `polytropic_equilibrium_implies_steadyDensity`, `hydrostaticState`, `equilibrium_weak_identity`,
  `equilibrium_weak_identity_source`, `SatisfiesLaneEmden`, `SatisfiesLaneEmdenNat`,
  `satisfiesLaneEmden_natCast_iff`, `SatisfiesLaneEmdenIC`, `laneEmdenAlpha`, `laneEmdenAlpha_pos`,
  `laneEmdenAlphaGamma`, `laneEmdenAlphaGamma_eq_laneEmdenAlpha`,
  `satisfiesPolytropicSteadyDensity_iff_laneEmden`, `laneEmden_scaledDensity_center`.

## Source correspondence

* Section 2.1 (`eq:mass`, `eq:momentum`, `eq:energy`, `eq:eos`, `eq:poisson`) and Section 3.3
  (`eq:problem`): `SatisfiesMassPDE`, `SatisfiesMomentumPDE`, `SatisfiesEnergyPDE`,
  `idealGasPressure`, `SatisfiesSphericalPoisson`, `eulerState`, `eulerFlux`, `eulerSource`,
  `satisfiesVectorEulerPoisson_iff`.
* Section 2.2 (`eq:equilibrium`, `eq:polytropic`, `eq:lane-emden1`, `eq:lane-emden-coef`,
  `eq:lane-emden2`, `eq:lane-emden-boundary2`) and Section 3.4.3 (`eq:source-term-ud`):
  `hydrostatic_satisfies_euler_pdes`, `polytropicPressure`, `SatisfiesPolytropicSteadyDensity`,
  `polytropic_equilibrium_implies_steadyDensity`, `equilibrium_weak_identity`,
  `SatisfiesLaneEmden`, `SatisfiesLaneEmdenIC`, `laneEmdenAlpha`, `laneEmdenAlphaGamma`,
  `satisfiesPolytropicSteadyDensity_iff_laneEmden`.

## Formalization Notes

None (see `Papers.arxiv_2205_04448.LaneEmdenAndEnergy` for §3.4.1 / §4.2(ii) notational notes).
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

/-! ### Private analytic helpers -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma deriv_comp_div_const (g : ℝ → ℝ) (r : ℝ) {α : ℝ} (hα : α ≠ 0) :
    deriv (fun s ↦ g (s / α)) r = deriv g (r / α) / α := by
  by_cases hg : DifferentiableAt ℝ g (r / α)
  · have hdiv : HasDerivAt (fun s : ℝ ↦ s / α) (1 / α) r := by
      simpa [one_div] using (hasDerivAt_id r).div_const α
    have hc : HasDerivAt (fun s ↦ g (s / α)) (deriv g (r / α) * (1 / α)) r :=
      hg.hasDerivAt.comp r hdiv
    rw [hc.deriv, mul_one_div]
  · have hng : ¬ DifferentiableAt ℝ (fun s ↦ g (s / α)) r := by
      intro hcomp
      have hcomp' : DifferentiableAt ℝ (fun s ↦ g (s / α)) ((r / α) * α) := by
        rwa [div_mul_cancel₀ r hα]
      have hmul : DifferentiableAt ℝ (fun z : ℝ ↦ z * α) (r / α) :=
        (differentiableAt_id (𝕜 := ℝ)).mul_const α
      have hback : DifferentiableAt ℝ ((fun s ↦ g (s / α)) ∘ fun z ↦ z * α) (r / α) :=
        hcomp'.comp (r / α) hmul
      have heq : ((fun s ↦ g (s / α)) ∘ fun z ↦ z * α) = g :=
        funext fun z ↦ by dsimp; rw [mul_div_cancel_right₀ z hα]
      exact hg (heq ▸ hback)
    rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, zero_div]

/-! ### §2.1 Spherical Euler–Poisson equations and conservative state/flux vectors -/

/-- Ideal-gas equation of state $p = (\gamma - 1)\rho e$. -/
def idealGasPressure (γ ρe : ℝ) : ℝ := (γ - 1) * ρe
lemma idealGasPressure_def (γ ρe : ℝ) : idealGasPressure γ ρe = (γ - 1) * ρe := rfl

/-- For $\gamma > 1$ and positive internal energy density, the ideal-gas pressure is positive. -/
theorem idealGasPressure_pos {γ ρe : ℝ} (hγ : 1 < γ) (hρe : 0 < ρe) :
    0 < idealGasPressure γ ρe := mul_pos (sub_pos.mpr hγ) hρe

/-- Total non-gravitational energy density $E = \rho e + \frac{1}{2}\rho u^2$. -/
noncomputable def nonGravEnergy (ρ u e : ℝ) : ℝ := ρ * e + (1 / 2 : ℝ) * ρ * u ^ 2
lemma nonGravEnergy_def (ρ u e : ℝ) :
    nonGravEnergy ρ u e = ρ * e + (1 / 2 : ℝ) * ρ * u ^ 2 := rfl
@[simp, grind =] lemma nonGravEnergy_zero_vel (ρ e : ℝ) : nonGravEnergy ρ 0 e = ρ * e := by
  simp [nonGravEnergy]

/-- Conservative Euler state vector $\boldsymbol{u} = (\rho, m, E)^T \in \mathbb{R}^3$. -/
def eulerState (ρ m E : ℝ) : Fin 3 → ℝ := ![ρ, m, E]
lemma eulerState_def (ρ m E : ℝ) : eulerState ρ m E = ![ρ, m, E] := rfl
@[simp, grind =] lemma eulerState_apply_zero (ρ m E : ℝ) : eulerState ρ m E 0 = ρ := rfl
@[simp, grind =] lemma eulerState_apply_one (ρ m E : ℝ) : eulerState ρ m E 1 = m := rfl
@[simp, grind =] lemma eulerState_apply_two (ρ m E : ℝ) : eulerState ρ m E 2 = E := rfl

/-- Mass density component $\rho = U_0$ of a conservative Euler state $U$. -/
def stateDensity (U : Fin 3 → ℝ) : ℝ := U 0
lemma stateDensity_def (U : Fin 3 → ℝ) : stateDensity U = U 0 := rfl
@[simp, grind =] lemma stateDensity_eulerState (ρ m E : ℝ) :
    stateDensity (eulerState ρ m E) = ρ := rfl

/-- Radial momentum density component $m = U_1$ of a conservative Euler state $U$. -/
def stateMomentum (U : Fin 3 → ℝ) : ℝ := U 1
lemma stateMomentum_def (U : Fin 3 → ℝ) : stateMomentum U = U 1 := rfl
@[simp, grind =] lemma stateMomentum_eulerState (ρ m E : ℝ) :
    stateMomentum (eulerState ρ m E) = m := rfl

/-- Total non-gravitational energy density component $E = U_2$ of a conservative Euler state $U$. -/
def stateEnergy (U : Fin 3 → ℝ) : ℝ := U 2
lemma stateEnergy_def (U : Fin 3 → ℝ) : stateEnergy U = U 2 := rfl
@[simp, grind =] lemma stateEnergy_eulerState (ρ m E : ℝ) :
    stateEnergy (eulerState ρ m E) = E := rfl

/-- Radial fluid velocity $u = m / \rho = U_1 / U_0$ extracted from a conservative state $U$. -/
noncomputable def stateVelocity (U : Fin 3 → ℝ) : ℝ := U 1 / U 0
lemma stateVelocity_def (U : Fin 3 → ℝ) : stateVelocity U = U 1 / U 0 := rfl
@[simp, grind =] lemma stateVelocity_zero_momentum (ρ E : ℝ) : stateVelocity ![ρ, 0, E] = 0 := by
  simp [stateVelocity]

/-- Internal energy density $\rho e = E - m^2 / (2\rho)$ extracted from a conservative state $U$. -/
noncomputable def stateInternalEnergy (U : Fin 3 → ℝ) : ℝ := U 2 - (U 1) ^ 2 / (2 * U 0)
lemma stateInternalEnergy_def (U : Fin 3 → ℝ) :
    stateInternalEnergy U = U 2 - (U 1) ^ 2 / (2 * U 0) := rfl
@[simp, grind =] lemma stateInternalEnergy_zero_momentum (ρ E : ℝ) :
    stateInternalEnergy ![ρ, 0, E] = E := by simp [stateInternalEnergy]

/-- Ideal-gas pressure $p = (\gamma - 1)(E - m^2 / (2\rho))$ of a conservative state $U$. -/
noncomputable def statePressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := (γ - 1) * stateInternalEnergy U
lemma statePressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    statePressure γ U = (γ - 1) * stateInternalEnergy U := rfl
@[simp, grind =] lemma statePressure_zero_momentum (γ ρ E : ℝ) :
    statePressure γ ![ρ, 0, E] = (γ - 1) * E := by simp [statePressure]

/-- Adiabatic sound speed $c = \sqrt{\gamma p / \rho}$ of a conservative Euler state $U$. -/
noncomputable def soundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * statePressure γ U / U 0)
lemma soundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    soundSpeed γ U = Real.sqrt (γ * statePressure γ U / U 0) := rfl

/-- Physical admissibility of an ideal-gas Euler state ($\gamma > 1, \rho > 0, p > 0$). -/
def IsPhysicalEulerState (γ : ℝ) (U : Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < U 0 ∧ 0 < statePressure γ U
@[simp, grind =] lemma isPhysicalEulerState_iff (γ : ℝ) (U : Fin 3 → ℝ) :
    IsPhysicalEulerState γ U ↔ 1 < γ ∧ 0 < U 0 ∧ 0 < statePressure γ U := Iff.rfl

/-- Every physically admissible conservative Euler state has strictly positive sound speed. -/
theorem soundSpeed_pos {γ : ℝ} {U : Fin 3 → ℝ} (hU : IsPhysicalEulerState γ U) :
    0 < soundSpeed γ U :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith [hU.1]) hU.2.2) hU.2.1)

/-- Recovery of primitive hydrodynamic variables $(u, p, E)$ from the conservative state built
from $(\rho, \rho u, p / (\gamma - 1) + \frac{1}{2}\rho u^2)$ when $\rho \neq 0$ and
$\gamma \neq 1$. -/
theorem eulerState_primitive {γ ρ u p : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    let U := eulerState ρ (ρ * u) (p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2)
    stateDensity U = ρ ∧ stateMomentum U = ρ * u ∧ stateVelocity U = u ∧
      stateInternalEnergy U = p / (γ - 1) ∧ statePressure γ U = p ∧
      stateEnergy U = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2 := by
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  refine ⟨rfl, rfl, by simp [stateVelocity, eulerState, mul_div_cancel_left₀ u hρ], ?_, ?_, rfl⟩
  · simp only [stateInternalEnergy, eulerState_apply_zero, eulerState_apply_one,
      eulerState_apply_two]
    field_simp; ring
  · simp only [statePressure, stateInternalEnergy, eulerState_apply_zero, eulerState_apply_one,
      eulerState_apply_two]
    field_simp; ring

/-- Conservative Euler flux vector
$\boldsymbol{f}(U) = (m, m^2 / \rho + p, (E + p)(m / \rho))^T \in \mathbb{R}^3$. -/
noncomputable def eulerFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, (U 1) ^ 2 / U 0 + statePressure γ U, (U 2 + statePressure γ U) * (U 1 / U 0)]

lemma eulerFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerFlux γ U =
      ![U 1, (U 1) ^ 2 / U 0 + statePressure γ U, (U 2 + statePressure γ U) * (U 1 / U 0)] := rfl
@[simp, grind =] lemma eulerFlux_apply_zero (γ : ℝ) (U : Fin 3 → ℝ) : eulerFlux γ U 0 = U 1 := rfl
@[simp, grind =] lemma eulerFlux_apply_one (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerFlux γ U 1 = (U 1) ^ 2 / U 0 + statePressure γ U := rfl
@[simp, grind =] lemma eulerFlux_apply_two (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerFlux γ U 2 = (U 2 + statePressure γ U) * (U 1 / U 0) := rfl

/-- At zero momentum, the Euler flux reduces to $(0, (\gamma - 1)E, 0)^T$. -/
@[simp, grind =]
theorem eulerFlux_zero_momentum (γ ρ E : ℝ) :
    eulerFlux γ ![ρ, 0, E] = ![0, (γ - 1) * E, 0] := by
  ext i; fin_cases i <;> simp [eulerFlux]

/-- Evaluation of `eulerFlux` on a primitive ideal-gas state when $\rho \neq 0$ and
$\gamma \neq 1$. -/
theorem eulerFlux_eulerState {γ ρ u p : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2
    eulerFlux γ (eulerState ρ (ρ * u) E) = ![ρ * u, ρ * u ^ 2 + p, (E + p) * u] := by
  intro E
  have hp : statePressure γ (eulerState ρ (ρ * u) E) = p :=
    (eulerState_primitive (u := u) (p := p) hρ hγ).2.2.2.2.1
  ext i; fin_cases i
  · rfl
  · change (ρ * u) ^ 2 / ρ + statePressure γ (eulerState ρ (ρ * u) E) = ρ * u ^ 2 + p
    rw [hp]; field_simp
  · change (E + statePressure γ (eulerState ρ (ρ * u) E)) * (ρ * u / ρ) = (E + p) * u
    rw [hp, mul_div_cancel_left₀ u hρ]

/-- Geometric and gravitational source vector
$\boldsymbol{s}(U, r, \partial_r \Phi) = (0, 2p/r - \rho\,\partial_r \Phi, -m\,\partial_r \Phi)^T$
for the spherically symmetric Euler–Poisson system. -/
noncomputable def eulerSource (γ : ℝ) (U : Fin 3 → ℝ) (r dΦdr : ℝ) : Fin 3 → ℝ :=
  ![0, 2 * statePressure γ U / r - U 0 * dΦdr, -U 1 * dΦdr]

lemma eulerSource_def (γ : ℝ) (U : Fin 3 → ℝ) (r dΦdr : ℝ) :
    eulerSource γ U r dΦdr = ![0, 2 * statePressure γ U / r - U 0 * dΦdr, -U 1 * dΦdr] := rfl
@[simp, grind =] lemma eulerSource_apply_zero (γ : ℝ) (U : Fin 3 → ℝ) (r dΦdr : ℝ) :
    eulerSource γ U r dΦdr 0 = 0 := rfl
@[simp, grind =] lemma eulerSource_apply_one (γ : ℝ) (U : Fin 3 → ℝ) (r dΦdr : ℝ) :
    eulerSource γ U r dΦdr 1 = 2 * statePressure γ U / r - U 0 * dΦdr := rfl
@[simp, grind =] lemma eulerSource_apply_two (γ : ℝ) (U : Fin 3 → ℝ) (r dΦdr : ℝ) :
    eulerSource γ U r dΦdr 2 = -U 1 * dΦdr := rfl

/-- Pointwise spherical mass conservation $\partial_t \rho + r^{-2}\partial_r(r^2 \rho u) = 0$. -/
def SatisfiesMassPDE (ρ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  deriv (fun τ ↦ ρ r τ) t + (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * ρ s t * u s t) r = 0
@[simp, grind =] lemma satisfiesMassPDE_iff (ρ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    SatisfiesMassPDE ρ u r t ↔
      deriv (fun τ ↦ ρ r τ) t + (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * ρ s t * u s t) r = 0 := Iff.rfl

/-- Pointwise spherical momentum equation
$\partial_t(\rho u) + r^{-2}\partial_r(r^2(\rho u^2 + p)) = 2p/r - \rho\,\partial_r \Phi$. -/
def SatisfiesMomentumPDE (ρ u p Φ : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  deriv (fun τ ↦ ρ r τ * u r τ) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (ρ s t * (u s t) ^ 2 + p s t)) r =
    2 * p r t / r - ρ r t * deriv (fun s ↦ Φ s t) r
@[simp, grind =] lemma satisfiesMomentumPDE_iff (ρ u p Φ : ℝ → ℝ → ℝ) (r t : ℝ) :
    SatisfiesMomentumPDE ρ u p Φ r t ↔
      deriv (fun τ ↦ ρ r τ * u r τ) t +
          (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (ρ s t * (u s t) ^ 2 + p s t)) r =
        2 * p r t / r - ρ r t * deriv (fun s ↦ Φ s t) r := Iff.rfl

/-- Pointwise spherical non-gravitational energy equation
$\partial_t E + r^{-2}\partial_r(r^2(E + p)u) = -\rho u\,\partial_r \Phi$. -/
def SatisfiesEnergyPDE (ρ u p E Φ : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  deriv (fun τ ↦ E r τ) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (E s t + p s t) * u s t) r =
    -ρ r t * u r t * deriv (fun s ↦ Φ s t) r
@[simp, grind =] lemma satisfiesEnergyPDE_iff (ρ u p E Φ : ℝ → ℝ → ℝ) (r t : ℝ) :
    SatisfiesEnergyPDE ρ u p E Φ r t ↔
      deriv (fun τ ↦ E r τ) t +
          (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (E s t + p s t) * u s t) r =
        -ρ r t * u r t * deriv (fun s ↦ Φ s t) r := Iff.rfl

/-- Pointwise spherical Poisson equation $r^{-2}\partial_r(r^2\,\partial_r \Phi) = 4\pi G \rho$. -/
def SatisfiesSphericalPoisson (G : ℝ) (ρ Φ : ℝ → ℝ) (r : ℝ) : Prop :=
  (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Φ s) r = 4 * Real.pi * G * ρ r
@[simp, grind =] lemma satisfiesSphericalPoisson_iff (G : ℝ) (ρ Φ : ℝ → ℝ) (r : ℝ) :
    SatisfiesSphericalPoisson G ρ Φ r ↔
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Φ s) r = 4 * Real.pi * G * ρ r := Iff.rfl

/-- Vector balance law
$\partial_t \boldsymbol{u} + r^{-2}\partial_r(r^2\boldsymbol{f}(\boldsymbol{u})) =
\boldsymbol{s}(\boldsymbol{u}, \Phi)$ at $(r, t)$, stated componentwise across `Fin 3`. -/
def SatisfiesVectorEuler (γ : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  ∀ i : Fin 3,
    deriv (fun τ ↦ U r τ i) t + (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * eulerFlux γ (U s t) i) r =
      eulerSource γ (U r t) r (deriv (fun s ↦ Φ s t) r) i
@[simp, grind =] lemma satisfiesVectorEuler_iff (γ : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ)
    (Φ : ℝ → ℝ → ℝ) (r t : ℝ) :
    SatisfiesVectorEuler γ U Φ r t ↔ ∀ i : Fin 3,
      deriv (fun τ ↦ U r τ i) t + (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * eulerFlux γ (U s t) i) r =
        eulerSource γ (U r t) r (deriv (fun s ↦ Φ s t) r) i := Iff.rfl

/-- Coupled vector Euler–Poisson system at $(r, t)$. -/
def SatisfiesVectorEulerPoisson (γ G : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ → ℝ)
    (r t : ℝ) : Prop :=
  SatisfiesVectorEuler γ U Φ r t ∧
    SatisfiesSphericalPoisson G (fun s ↦ stateDensity (U s t)) (fun s ↦ Φ s t) r
@[simp, grind =] lemma satisfiesVectorEulerPoisson_iff_def (γ G : ℝ)
    (U : ℝ → ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ → ℝ) (r t : ℝ) :
    SatisfiesVectorEulerPoisson γ G U Φ r t ↔ SatisfiesVectorEuler γ U Φ r t ∧
      SatisfiesSphericalPoisson G (fun s ↦ stateDensity (U s t)) (fun s ↦ Φ s t) r := Iff.rfl

/-- Equivalence between the conservative vector Euler–Poisson formulation and the scalar mass,
momentum, energy, and Poisson equations when $\gamma \neq 1$ and $\rho(\cdot, t) \neq 0$
on a neighborhood of $r$. -/
theorem satisfiesVectorEulerPoisson_iff {γ G : ℝ} {ρ u p E Φ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hγ : γ ≠ 1) (hρ : ∀ᶠ s in 𝓝 r, ρ s t ≠ 0)
    (hE : ∀ s, E s t = p s t / (γ - 1) + (1 / 2 : ℝ) * ρ s t * (u s t) ^ 2) :
    SatisfiesVectorEulerPoisson γ G
        (fun s τ ↦ eulerState (ρ s τ) (ρ s τ * u s τ) (E s τ)) Φ r t ↔
      SatisfiesMassPDE ρ u r t ∧ SatisfiesMomentumPDE ρ u p Φ r t ∧
        SatisfiesEnergyPDE ρ u p E Φ r t ∧
        SatisfiesSphericalPoisson G (fun s ↦ ρ s t) (fun s ↦ Φ s t) r := by
  have hflux : ∀ᶠ s in 𝓝 r, eulerFlux γ (eulerState (ρ s t) (ρ s t * u s t) (E s t)) =
      ![ρ s t * u s t, ρ s t * (u s t) ^ 2 + p s t, (E s t + p s t) * u s t] := by
    filter_upwards [hρ] with s hs; rw [hE s]; exact eulerFlux_eulerState hs hγ
  have hf0 : (fun s ↦ s ^ 2 * eulerFlux γ (eulerState (ρ s t) (ρ s t * u s t) (E s t)) 0) =ᶠ[𝓝 r]
      fun s ↦ s ^ 2 * ρ s t * u s t := by
    filter_upwards [hflux] with s hs; rw [hs]; exact (mul_assoc _ _ _).symm
  have hf1 : (fun s ↦ s ^ 2 * eulerFlux γ (eulerState (ρ s t) (ρ s t * u s t) (E s t)) 1) =ᶠ[𝓝 r]
      fun s ↦ s ^ 2 * (ρ s t * (u s t) ^ 2 + p s t) := by
    filter_upwards [hflux] with s hs; rw [hs]; rfl
  have hf2 : (fun s ↦ s ^ 2 * eulerFlux γ (eulerState (ρ s t) (ρ s t * u s t) (E s t)) 2) =ᶠ[𝓝 r]
      fun s ↦ s ^ 2 * (E s t + p s t) * u s t := by
    filter_upwards [hflux] with s hs; rw [hs]; exact (mul_assoc _ _ _).symm
  have hpr : statePressure γ (eulerState (ρ r t) (ρ r t * u r t) (E r t)) = p r t := by
    rw [hE r]; exact (eulerState_primitive (u := u r t) (p := p r t) hρ.self_of_nhds hγ).2.2.2.2.1
  rw [SatisfiesVectorEulerPoisson, SatisfiesVectorEuler, forall_fin_three]
  simp only [eulerState_apply_zero, eulerState_apply_one, eulerState_apply_two,
    stateDensity_eulerState, eulerSource_apply_zero, eulerSource_apply_one, eulerSource_apply_two,
    hpr, hf0.deriv_eq, hf1.deriv_eq, hf2.deriv_eq, SatisfiesMassPDE, SatisfiesMomentumPDE,
    SatisfiesEnergyPDE, neg_mul]
  tauto

/-! ### §2.2 Hydrostatic equilibrium and the Lane–Emden equation -/

/-- Every stationary zero-velocity profile $(\rho_0(r), 0, p_0(r), p_0(r)/(\gamma - 1), \Phi_0(r))$
satisfying hydrostatic balance $p_0'(r) = -\rho_0(r)\,\Phi_0'(r)$ at $r > 0$ solves the mass,
momentum, and energy Euler equations for all $t \in \mathbb{R}$. -/
theorem hydrostatic_satisfies_euler_pdes {γ : ℝ} {ρ₀ p₀ Φ₀ : ℝ → ℝ} {r : ℝ} (t : ℝ)
    (hr : 0 < r) (hp₀ : DifferentiableAt ℝ p₀ r)
    (heq : deriv p₀ r = -ρ₀ r * deriv Φ₀ r) :
    SatisfiesMassPDE (fun s _ ↦ ρ₀ s) (fun _ _ ↦ 0) r t ∧
      SatisfiesMomentumPDE (fun s _ ↦ ρ₀ s) (fun _ _ ↦ 0) (fun s _ ↦ p₀ s) (fun s _ ↦ Φ₀ s) r t ∧
      SatisfiesEnergyPDE (fun s _ ↦ ρ₀ s) (fun _ _ ↦ 0) (fun s _ ↦ p₀ s)
        (fun s _ ↦ p₀ s / (γ - 1)) (fun s _ ↦ Φ₀ s) r t := by
  refine ⟨by simp [SatisfiesMassPDE], ?_, by simp [SatisfiesEnergyPDE]⟩
  rw [SatisfiesMomentumPDE]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r)
  have hprod : HasDerivAt (fun s : ℝ ↦ s ^ 2 * p₀ s) (2 * r * p₀ r + r ^ 2 * deriv p₀ r) r :=
    hsq.fun_mul hp₀.hasDerivAt
  have hsimp : (fun s : ℝ ↦ s ^ 2 * (ρ₀ s * 0 ^ 2 + p₀ s)) = fun s ↦ s ^ 2 * p₀ s := by ext s; ring
  rw [hsimp, hprod.deriv, heq]
  have hr0 : r ≠ 0 := hr.ne'
  simp only [mul_zero, deriv_const]; field_simp; ring

/-- Polytropic equation of state $p = \kappa \rho^\gamma$. -/
noncomputable def polytropicPressure (κ γ ρ : ℝ) : ℝ := κ * ρ ^ γ
lemma polytropicPressure_def (κ γ ρ : ℝ) : polytropicPressure κ γ ρ = κ * ρ ^ γ := rfl

/-- Positivity of polytropic pressure for $\kappa > 0$ and $\rho > 0$. -/
theorem polytropicPressure_pos {κ γ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    0 < polytropicPressure κ γ ρ := mul_pos hκ (Real.rpow_pos_of_pos hρ γ)

/-- Steady-state second-order ODE
$r^{-2}\partial_r((r^2 / \rho)\kappa\gamma\rho^{\gamma - 1}\,\partial_r\rho) = -4\pi G\rho$
for a spherically symmetric polytropic hydrostatic density profile $\rho(r)$. -/
def SatisfiesPolytropicSteadyDensity (κ γ G : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : Prop :=
  (1 / r ^ 2) * deriv (fun s ↦ (s ^ 2 / ρ s) * κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s) r =
    -4 * Real.pi * G * ρ r

@[simp, grind =]
lemma satisfiesPolytropicSteadyDensity_iff (κ γ G : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    SatisfiesPolytropicSteadyDensity κ γ G ρ r ↔
      (1 / r ^ 2) * deriv (fun s ↦ (s ^ 2 / ρ s) * κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s) r =
        -4 * Real.pi * G * ρ r := Iff.rfl

private lemma deriv_polytropicPressure_comp_of_eventually_pos {κ γ : ℝ} {ρ : ℝ → ℝ} {s : ℝ}
    (hγ : 1 < γ) (hρs : 0 < ρ s) (hρ_nhds : ∀ᶠ q in 𝓝 s, 0 < ρ q) :
    deriv (polytropicPressure κ γ ∘ ρ) s = κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s := by
  by_cases hκ : κ = 0
  · subst hκ
    have hzero : polytropicPressure 0 γ ∘ ρ = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by
      simp [polytropicPressure]
    simp [hzero]
  · by_cases hdiff : DifferentiableAt ℝ ρ s
    · have hp : HasDerivAt (polytropicPressure κ γ ∘ ρ)
          (κ * (deriv ρ s * γ * (ρ s) ^ (γ - 1))) s :=
        (hdiff.hasDerivAt.rpow_const (Or.inl hρs.ne')).const_mul κ
      rw [hp.deriv]; ring
    · have hnd : ¬ DifferentiableAt ℝ (polytropicPressure κ γ ∘ ρ) s := by
        intro hg
        have hg2 : DifferentiableAt ℝ (fun q ↦ (ρ q) ^ γ) s :=
          (hg.const_mul κ⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun q ↦ by simp [polytropicPressure, inv_mul_cancel_left₀ hκ])
        have hg3 : DifferentiableAt ℝ (fun q ↦ ((ρ q) ^ γ) ^ γ⁻¹) s :=
          hg2.rpow_const (Or.inl (Real.rpow_pos_of_pos hρs γ).ne')
        have hγ0 : γ ≠ 0 := by linarith
        refine hdiff (hg3.congr_of_eventuallyEq ?_)
        filter_upwards [hρ_nhds] with q hq
        rw [← Real.rpow_mul hq.le, mul_inv_cancel₀ hγ0, Real.rpow_one]
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff]; ring

/-- Combining polytropic hydrostatic balance
$\partial_r(\kappa \rho^\gamma) = -\rho\,\partial_r \Phi$ on a neighborhood of $r$ with the
spherical Poisson equation yields `SatisfiesPolytropicSteadyDensity`. -/
theorem polytropic_equilibrium_implies_steadyDensity {κ γ G : ℝ} {ρ Φ : ℝ → ℝ} {r : ℝ}
    (hρr : 0 < ρ r) (hγ : 1 < γ) (hρ_diff : DifferentiableAt ℝ ρ r)
    (heq : ∀ᶠ s in 𝓝 r, deriv (polytropicPressure κ γ ∘ ρ) s = -ρ s * deriv Φ s)
    (hpois : SatisfiesSphericalPoisson G ρ Φ r) :
    SatisfiesPolytropicSteadyDensity κ γ G ρ r := by
  have hpos : ∀ᶠ s in 𝓝 r, 0 < ρ s := hρ_diff.continuousAt.tendsto (Ioi_mem_nhds hρr)
  have hcongr : (fun s ↦ (s ^ 2 / ρ s) * κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s) =ᶠ[𝓝 r]
      fun s ↦ -(s ^ 2 * deriv Φ s) := by
    filter_upwards [hpos, hpos.eventually_nhds, heq] with s hs hs_nhds hseq
    have hchain := deriv_polytropicPressure_comp_of_eventually_pos (κ := κ) hγ hs hs_nhds
    have hs0 : ρ s ≠ 0 := hs.ne'
    calc
      (s ^ 2 / ρ s) * κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s
          = (s ^ 2 / ρ s) * deriv (polytropicPressure κ γ ∘ ρ) s := by rw [hchain]; ring
      _ = -(s ^ 2 * deriv Φ s) := by rw [hseq]; field_simp
  rw [SatisfiesPolytropicSteadyDensity, hcongr.deriv_eq, deriv.fun_neg]
  rw [SatisfiesSphericalPoisson] at hpois
  linarith

/-- Conservative hydrostatic equilibrium state vector
$\boldsymbol{u}^d(r) = (\rho^d(r), 0, p^d(r)/(\gamma - 1))^T$. -/
noncomputable def hydrostaticState (γ : ℝ) (ρd pd : ℝ → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  eulerState (ρd r) 0 (pd r / (γ - 1))

lemma hydrostaticState_def (γ : ℝ) (ρd pd : ℝ → ℝ) (r : ℝ) :
    hydrostaticState γ ρd pd r = eulerState (ρd r) 0 (pd r / (γ - 1)) := rfl

@[simp, grind =]
lemma eulerFlux_hydrostaticState {γ : ℝ} (hγ : γ ≠ 1) (ρd pd : ℝ → ℝ) (r : ℝ) :
    eulerFlux γ (hydrostaticState γ ρd pd r) = ![0, pd r, 0] := by
  rw [hydrostaticState_def, eulerState_def, eulerFlux_zero_momentum,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hγ)]

/-- Continuous equilibrium weak identity over any radial cell $[a, b]$ ($a \le b$), including
cells touching $a = 0$: for any $C^1$ hydrostatic profile $(\rho^d, p^d, \Phi^d)$ with
$(p^d)' = -\rho^d (\Phi^d)'$ and any $C^1$ test vector field $v : \mathbb{R} \to \mathbb{R}^3$,
boundary flux terms balance interior flux-derivative and hydrostatic source integrals. -/
theorem equilibrium_weak_identity {γ : ℝ} {ρd pd Φd : ℝ → ℝ} {v : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hγ : γ ≠ 1) (hab : a ≤ b) (hρ_cont : ContinuousOn ρd (Icc a b))
    (hΦ_cont : ContinuousOn (deriv Φd) (Icc a b))
    (hpd_diff : ∀ r ∈ Icc a b, DifferentiableAt ℝ pd r)
    (heq : ∀ r ∈ Icc a b, deriv pd r = -ρd r * deriv Φd r)
    (hv_diff : ∀ r ∈ Icc a b, DifferentiableAt ℝ v r)
    (hdv_cont : ContinuousOn (deriv v) (Icc a b)) :
    let ud := hydrostaticState γ ρd pd
    b ^ 2 * (eulerFlux γ (ud b) ⬝ᵥ v b) - a ^ 2 * (eulerFlux γ (ud a) ⬝ᵥ v a) -
      (∫ r in a..b, (eulerFlux γ (ud r) ⬝ᵥ deriv v r) * r ^ 2) -
      (∫ r in a..b, (2 * pd r * r - ρd r * deriv Φd r * r ^ 2) * v r 1) = 0 := by
  intro ud
  have hdot : ∀ r (w : Fin 3 → ℝ), eulerFlux γ (ud r) ⬝ᵥ w = pd r * w 1 := fun r w ↦ by
    simp [ud, eulerFlux_hydrostaticState hγ, dotProduct, Fin.sum_univ_three]
  have hpd_cont : ContinuousOn pd (Icc a b) := fun r hr ↦
    (hpd_diff r hr).continuousAt.continuousWithinAt
  have hv1_cont : ContinuousOn (fun r ↦ v r 1) (Icc a b) := fun r hr ↦
    ((continuous_apply 1).continuousAt.comp (hv_diff r hr).continuousAt).continuousWithinAt
  have hdv1_cont : ContinuousOn (fun r ↦ deriv v r 1) (Icc a b) :=
    (continuous_apply 1).comp_continuousOn hdv_cont
  let f1 : ℝ → ℝ := fun r ↦ (eulerFlux γ (ud r) ⬝ᵥ deriv v r) * r ^ 2
  let f2 : ℝ → ℝ := fun r ↦ (2 * pd r * r - ρd r * deriv Φd r * r ^ 2) * v r 1
  let F : ℝ → ℝ := fun r ↦ r ^ 2 * (pd r * v r 1)
  have hf1_int : IntervalIntegrable f1 volume a b :=
    (((hpd_cont.mul hdv1_cont).mul (continuousOn_id.pow 2)).congr
      fun r _ ↦ by simp [f1, hdot]).intervalIntegrable_of_Icc hab
  have hf2_int : IntervalIntegrable f2 volume a b :=
    ((((continuousOn_const.mul hpd_cont).mul continuousOn_id).sub
      ((hρ_cont.mul hΦ_cont).mul (continuousOn_id.pow 2))).mul
      hv1_cont).intervalIntegrable_of_Icc hab
  have hF_deriv : ∀ r ∈ Ioo a b, HasDerivAt F (f1 r + f2 r) r := fun r hr ↦ by
    have hr' : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r)
    convert hsq.fun_mul ((hpd_diff r hr').hasDerivAt.fun_mul
      ((hasDerivAt_pi.mp (hv_diff r hr').hasDerivAt) 1)) using 1
    simp only [f1, f2, hdot, heq r hr']; ring
  have hftc : ∫ r in a..b, (f1 r + f2 r) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((continuousOn_id.pow 2).mul (hpd_cont.mul hv1_cont)) hF_deriv (hf1_int.add hf2_int)
  rw [intervalIntegral.integral_add hf1_int hf2_int] at hftc
  rw [hdot b (v b), hdot a (v a)]
  change F b - F a - (∫ r in a..b, f1 r) - (∫ r in a..b, f2 r) = 0; linarith

/-- On cells $[a, b]$ with $0 < a \le b$, the source integral in `equilibrium_weak_identity` equals
$\int_a^b (\boldsymbol{s}(\boldsymbol{u}^d, \Phi^d) \cdot \boldsymbol{v})\,r^2\,\mathrm{d}r$. -/
theorem equilibrium_weak_identity_source {γ : ℝ} {ρd pd Φd : ℝ → ℝ} {v : ℝ → Fin 3 → ℝ}
    {a b : ℝ} (hγ : γ ≠ 1) (ha : 0 < a) (hab : a ≤ b)
    (hρ_cont : ContinuousOn ρd (Icc a b)) (hΦ_cont : ContinuousOn (deriv Φd) (Icc a b))
    (hpd_diff : ∀ r ∈ Icc a b, DifferentiableAt ℝ pd r)
    (heq : ∀ r ∈ Icc a b, deriv pd r = -ρd r * deriv Φd r)
    (hv_diff : ∀ r ∈ Icc a b, DifferentiableAt ℝ v r)
    (hdv_cont : ContinuousOn (deriv v) (Icc a b)) :
    let ud := hydrostaticState γ ρd pd
    b ^ 2 * (eulerFlux γ (ud b) ⬝ᵥ v b) - a ^ 2 * (eulerFlux γ (ud a) ⬝ᵥ v a) -
      (∫ r in a..b, (eulerFlux γ (ud r) ⬝ᵥ deriv v r) * r ^ 2) -
      (∫ r in a..b, (eulerSource γ (ud r) r (deriv Φd r) ⬝ᵥ v r) * r ^ 2) = 0 := by
  intro ud
  have hbase := equilibrium_weak_identity hγ hab hρ_cont hΦ_cont hpd_diff heq hv_diff hdv_cont
  have hcongr : (∫ r in a..b, (eulerSource γ (ud r) r (deriv Φd r) ⬝ᵥ v r) * r ^ 2) =
      ∫ r in a..b, (2 * pd r * r - ρd r * deriv Φd r * r ^ 2) * v r 1 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hab] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    have hsrc : eulerSource γ (ud r) r (deriv Φd r) =
        ![0, 2 * pd r / r - ρd r * deriv Φd r, 0] := by
      ext i; fin_cases i
      · rfl
      · change 2 * statePressure γ (eulerState (ρd r) 0 (pd r / (γ - 1))) / r -
            ρd r * deriv Φd r = 2 * pd r / r - ρd r * deriv Φd r
        rw [eulerState_def, statePressure_zero_momentum, mul_div_cancel₀ _ (sub_ne_zero.mpr hγ)]
      · change -(0 : ℝ) * deriv Φd r = 0; ring
    have hdot_src : eulerSource γ (ud r) r (deriv Φd r) ⬝ᵥ v r =
        (2 * pd r / r - ρd r * deriv Φd r) * v r 1 := by
      rw [hsrc]; simp [dotProduct, Fin.sum_univ_three]
    rw [hdot_src]; field_simp
  rwa [hcongr]

/-- Dimensionless Lane–Emden equation $\xi^{-2}\partial_\xi(\xi^2\,\partial_\xi \theta) = -\theta^n$
with real polytropic index $n \in \mathbb{R}$ (using `Real.rpow`). -/
def SatisfiesLaneEmden (n : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = -(θ ξ) ^ n
@[simp, grind =] lemma satisfiesLaneEmden_iff (n : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    SatisfiesLaneEmden n θ ξ ↔
      (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = -(θ ξ) ^ n := Iff.rfl

/-- Dimensionless Lane–Emden equation $\xi^{-2}\partial_\xi(\xi^2\,\partial_\xi \theta) = -\theta^n$
with natural-number polytropic index $n \in \mathbb{N}$ (using algebraic power). -/
def SatisfiesLaneEmdenNat (n : ℕ) (θ : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = -(θ ξ) ^ n
@[simp, grind =] lemma satisfiesLaneEmdenNat_iff (n : ℕ) (θ : ℝ → ℝ) (ξ : ℝ) :
    SatisfiesLaneEmdenNat n θ ξ ↔
      (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = -(θ ξ) ^ n := Iff.rfl

/-- For every $n \in \mathbb{N}$, `SatisfiesLaneEmden ↑n` and `SatisfiesLaneEmdenNat n` coincide. -/
@[grind =] theorem satisfiesLaneEmden_natCast_iff (n : ℕ) (θ : ℝ → ℝ) (ξ : ℝ) :
    SatisfiesLaneEmden (n : ℝ) θ ξ ↔ SatisfiesLaneEmdenNat n θ ξ := by
  simp [SatisfiesLaneEmden, SatisfiesLaneEmdenNat, Real.rpow_natCast]

/-- Central initial conditions $\theta(0) = 1$ and $\theta'(0) = 0$ for the Lane–Emden ODE. -/
def SatisfiesLaneEmdenIC (θ : ℝ → ℝ) : Prop := θ 0 = 1 ∧ deriv θ 0 = 0
@[simp, grind =] lemma satisfiesLaneEmdenIC_iff (θ : ℝ → ℝ) :
    SatisfiesLaneEmdenIC θ ↔ θ 0 = 1 ∧ deriv θ 0 = 0 := Iff.rfl

/-- Lane–Emden scale $\alpha = \sqrt{((n + 1)\kappa \lambda^{(1 - n)/n}) / (4\pi G)}$. -/
noncomputable def laneEmdenAlpha (n κ G lam : ℝ) : ℝ :=
  Real.sqrt (((n + 1) * κ * lam ^ ((1 - n) / n)) / (4 * Real.pi * G))
lemma laneEmdenAlpha_def (n κ G lam : ℝ) :
    laneEmdenAlpha n κ G lam =
      Real.sqrt (((n + 1) * κ * lam ^ ((1 - n) / n)) / (4 * Real.pi * G)) := rfl

/-- Equivalent $\gamma$-form
$\alpha = \sqrt{(\gamma / (\gamma - 1))\kappa \rho_0^{\gamma - 2} / (4\pi G)}$. -/
noncomputable def laneEmdenAlphaGamma (γ κ G ρ₀ : ℝ) : ℝ :=
  Real.sqrt ((γ / (γ - 1)) * κ * ρ₀ ^ (γ - 2) / (4 * Real.pi * G))
lemma laneEmdenAlphaGamma_def (γ κ G ρ₀ : ℝ) :
    laneEmdenAlphaGamma γ κ G ρ₀ =
      Real.sqrt ((γ / (γ - 1)) * κ * ρ₀ ^ (γ - 2) / (4 * Real.pi * G)) := rfl

/-- Strict positivity of $\alpha$ for $n > -1$, $\kappa > 0$, $G > 0$, and $\lambda > 0$. -/
theorem laneEmdenAlpha_pos {n κ G lam : ℝ} (hn : -1 < n) (hκ : 0 < κ) (hG : 0 < G)
    (hlam : 0 < lam) : 0 < laneEmdenAlpha n κ G lam :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by linarith) hκ) (Real.rpow_pos_of_pos hlam _))
    (mul_pos (mul_pos (by positivity) Real.pi_pos) hG))

/-- Squared Lane–Emden radial scale when $n > -1$, $\kappa > 0$, $G > 0$, and $\lambda > 0$. -/
theorem sq_laneEmdenAlpha {n κ G lam : ℝ} (hn : -1 < n) (hκ : 0 < κ) (hG : 0 < G)
    (hlam : 0 < lam) : (laneEmdenAlpha n κ G lam) ^ 2 =
      ((n + 1) * κ * lam ^ ((1 - n) / n)) / (4 * Real.pi * G) :=
  Real.sq_sqrt (div_nonneg
    (mul_nonneg (mul_nonneg (by linarith) hκ.le) (Real.rpow_nonneg hlam.le _))
    (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hG.le))

/-- When $\gamma = (n + 1) / n$ with $n \neq 0$, `laneEmdenAlphaGamma` equals `laneEmdenAlpha`. -/
theorem laneEmdenAlphaGamma_eq_laneEmdenAlpha {n γ κ G ρ₀ : ℝ} (hn : n ≠ 0)
    (hγ : γ = (n + 1) / n) : laneEmdenAlphaGamma γ κ G ρ₀ = laneEmdenAlpha n κ G ρ₀ := by
  rw [laneEmdenAlphaGamma_def, laneEmdenAlpha_def, hγ,
    show (n + 1) / n / ((n + 1) / n - 1) = n + 1 by field_simp; ring,
    show (n + 1) / n - 2 = (1 - n) / n by field_simp; ring]

/-- Exact Lane–Emden scaling equivalence: for $n > 0$, $\gamma = (n + 1)/n$, $\kappa > 0$,
$G > 0$, $\lambda > 0$, $\alpha = \mathrm{laneEmdenAlpha}(n, \kappa, G, \lambda)$, and any
differentiable positive $\theta$ near $r / \alpha$, $\rho(s) = \lambda (\theta(s / \alpha))^n$
satisfies `SatisfiesPolytropicSteadyDensity` at $r$ iff $\theta$ satisfies `SatisfiesLaneEmden` at
$r / \alpha$. -/
theorem satisfiesPolytropicSteadyDensity_iff_laneEmden {n γ κ G lam : ℝ} {θ : ℝ → ℝ} {r : ℝ}
    (hn : 0 < n) (hγ : γ = (n + 1) / n) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam)
    (hθ_pos : ∀ᶠ z in 𝓝 (r / laneEmdenAlpha n κ G lam), 0 < θ z)
    (hθ_diff : ∀ᶠ z in 𝓝 (r / laneEmdenAlpha n κ G lam), DifferentiableAt ℝ θ z) :
    let α := laneEmdenAlpha n κ G lam
    SatisfiesPolytropicSteadyDensity κ γ G (fun s ↦ lam * (θ (s / α)) ^ n) r ↔
      SatisfiesLaneEmden n θ (r / α) := by
  intro α
  have hα_ne : α ≠ 0 := (laneEmdenAlpha_pos (by linarith) hκ hG hlam).ne'
  have hn_ne : n ≠ 0 := hn.ne'
  let ρ : ℝ → ℝ := fun s ↦ lam * (θ (s / α)) ^ n
  have hcont_div : ContinuousAt (fun s : ℝ ↦ s / α) r := continuousAt_id.div_const α
  let C : ℝ := (n + 1) * κ * lam ^ (1 / n) * α
  have hflux_eq : (fun s ↦ (s ^ 2 / ρ s) * κ * γ * (ρ s) ^ (γ - 1) * deriv ρ s) =ᶠ[𝓝 r]
      fun s ↦ C * ((s / α) ^ 2 * deriv θ (s / α)) := by
    filter_upwards [hcont_div.eventually hθ_pos, hcont_div.eventually hθ_diff] with s hs_pos hs_d
    have hs_rpow_pos : 0 < (θ (s / α)) ^ n := Real.rpow_pos_of_pos hs_pos n
    have h1 : HasDerivAt (fun q : ℝ ↦ q / α) (1 / α) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const α
    have hρ_deriv : deriv ρ s = lam * (deriv θ (s / α) * (1 / α) * n * (θ (s / α)) ^ (n - 1)) :=
      (((hs_d.hasDerivAt.comp s h1).rpow_const (Or.inl hs_pos.ne')).const_mul lam).deriv
    have hrpow_ρ : (ρ s) ^ (γ - 1) = lam ^ (1 / n) * θ (s / α) := by
      rw [show γ - 1 = 1 / n by rw [hγ]; field_simp; ring,
        show ρ s = lam * (θ (s / α)) ^ n from rfl,
        Real.mul_rpow hlam.le hs_rpow_pos.le, ← Real.rpow_mul hs_pos.le,
        mul_one_div_cancel hn_ne, Real.rpow_one]
    have hθ_combine : θ (s / α) * (θ (s / α)) ^ (n - 1) = (θ (s / α)) ^ n := by
      have hadd := Real.rpow_add hs_pos 1 (n - 1)
      rw [Real.rpow_one] at hadd; simpa [add_sub_cancel] using hadd.symm
    rw [hρ_deriv, hrpow_ρ, hγ]; simp only [ρ, C]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hθn_ne : (θ (s / α)) ^ n ≠ 0 := hs_rpow_pos.ne'
    calc s ^ 2 / (lam * θ (s / α) ^ n) * κ * ((n + 1) / n) * (lam ^ (1 / n) * θ (s / α)) *
          (lam * (deriv θ (s / α) * (1 / α) * n * θ (s / α) ^ (n - 1)))
        = ((n + 1) * κ * lam ^ (1 / n) * α) * ((s / α) ^ 2 * deriv θ (s / α)) *
            ((lam * n * (θ (s / α) * θ (s / α) ^ (n - 1))) / (lam * n * θ (s / α) ^ n)) := by
          field_simp
      _ = _ := by
          rw [hθ_combine, div_self (mul_ne_zero (mul_ne_zero hlam_ne hn_ne) hθn_ne), mul_one]
  rw [SatisfiesPolytropicSteadyDensity, SatisfiesLaneEmden, hflux_eq.deriv_eq,
    deriv_const_mul_field, deriv_comp_div_const (fun z ↦ z ^ 2 * deriv θ z) r hα_ne]
  have hα_sq := sq_laneEmdenAlpha (n := n) (by linarith) hκ hG hlam
  have hlam_eq : lam ^ (1 / n) = lam * lam ^ ((1 - n) / n) := by
    have h := Real.rpow_add hlam 1 ((1 - n) / n)
    rwa [Real.rpow_one, show 1 + (1 - n) / n = 1 / n by field_simp; ring] at h
  have hC_div : C / α / r ^ 2 = (4 * Real.pi * G * lam) * (1 / (r / α) ^ 2) := by
    have hnk_ne : (n + 1) * κ ≠ 0 := mul_ne_zero (by linarith) hκ.ne'
    have h4piG_ne : 4 * Real.pi * G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) hG.ne'
    have hlam_rpow_ne : lam ^ ((1 - n) / n) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    rw [show C / α = (n + 1) * κ * lam ^ (1 / n) by simp [C, mul_div_cancel_right₀ _ hα_ne],
      show r ^ 2 = α ^ 2 * (r / α) ^ 2 by field_simp,
      show α ^ 2 = ((n + 1) * κ * lam ^ ((1 - n) / n)) / (4 * Real.pi * G) from hα_sq, hlam_eq]
    field_simp
  have hlhs : 1 / r ^ 2 * (C * (deriv (fun z ↦ z ^ 2 * deriv θ z) (r / α) / α)) =
      (4 * Real.pi * G * lam) *
        ((1 / (r / α) ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) (r / α)) := by
    rw [show 1 / r ^ 2 * (C * (deriv (fun z ↦ z ^ 2 * deriv θ z) (r / α) / α)) =
      (C / α / r ^ 2) * deriv (fun z ↦ z ^ 2 * deriv θ z) (r / α) by ring, hC_div]; ring
  rw [hlhs]
  have h4piGlam_ne : 4 * Real.pi * G * lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) hG.ne') hlam.ne'
  change (4 * Real.pi * G * lam) *
      ((1 / (r / α) ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) (r / α)) =
      -4 * Real.pi * G * (lam * θ (r / α) ^ n) ↔ _
  exact ⟨fun h ↦ mul_left_cancel₀ h4piGlam_ne (by linarith), fun h ↦ by rw [h]; ring⟩

/-- Under `SatisfiesLaneEmdenIC θ` (with $\theta$ differentiable at $0$), the scaled density
profile $\rho(s) = \lambda (\theta(s / \alpha))^n$ satisfies $\rho(0) = \lambda$ and
$\rho'(0) = 0$. -/
theorem laneEmden_scaledDensity_center {n lam : ℝ} (α : ℝ) {θ : ℝ → ℝ}
    (hic : SatisfiesLaneEmdenIC θ) (hθ0 : DifferentiableAt ℝ θ 0) :
    let ρ := fun s ↦ lam * (θ (s / α)) ^ n
    ρ 0 = lam ∧ deriv ρ 0 = 0 := by
  rcases hic with ⟨hval, hdval⟩
  refine ⟨by simp [hval], ?_⟩
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / α) (1 / α) 0 := by
    simpa [one_div] using (hasDerivAt_id (0 : ℝ)).div_const α
  have hθ0' : HasDerivAt θ (deriv θ 0) (0 / α) := by simpa [zero_div] using hθ0.hasDerivAt
  have hpos : (θ (0 / α) : ℝ) ≠ 0 := by simp [hval]
  have hrpow : HasDerivAt (fun s : ℝ ↦ (θ (s / α)) ^ n)
      ((deriv θ 0 * (1 / α)) * n * (θ (0 / α)) ^ (n - 1)) 0 :=
    (hθ0'.comp 0 hdiv).rpow_const (Or.inl hpos)
  have hmul : HasDerivAt (fun s ↦ lam * (θ (s / α)) ^ n) 0 0 := by
    convert hrpow.const_mul lam using 1
    rw [hdval]; ring
  exact hmul.deriv

end Papers.arxiv_2205_04448

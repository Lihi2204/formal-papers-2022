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

public import Papers.arxiv_2204_12269.BayesianModelSelection
public import Papers.arxiv_2204_12269.ExtendedKalmanFilter
public import Papers.arxiv_2204_12269.LinearErrorObserver
public import Papers.arxiv_2204_12269.PassiveErrorObserver

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Switched State Observer Synthesis for the Inertia Wheel Pendulum

End-to-end synthesis of the switched static-friction dynamics, fourth-order Runge–Kutta
sampled-data predictors, Bayes-factor probabilistic model selection, switched extended Kalman
filter, switched output-injection observer ($\mathrm{NO}_{\mathrm{L}}$) with finite-step dead-beat
recovery, and switched passive error observer ($\mathrm{NO}_{\mathrm{P}}$) with exponential error
decay for L. Ecker, K. Schlacher, and M. Schöberl, *Observer Design for an Inertia Wheel Pendulum
with Static Friction* (`arXiv:2204.12269v1`).

## Main declarations

- **Switched plant & RK4 predictors**: `Papers.arxiv_2204_12269.iwpSwitchedVectorField`,
  `Papers.arxiv_2204_12269.isInStiction_origin_zero_iff`,
  `Papers.arxiv_2204_12269.iwpSwitchedVectorField_of_stiction`,
  `Papers.arxiv_2204_12269.iwpSwitchedVectorField_of_not_isInStiction`,
  `Papers.arxiv_2204_12269.iwpSwitchedVectorField_eq_constrained_nonAdherent_of_stiction`,
  `Papers.arxiv_2204_12269.iwpNonStickingRK4Step`, `Papers.arxiv_2204_12269.iwpStickingRK4Step`,
  `Papers.arxiv_2204_12269.nonlinearDiscreteRollout_iwpStickingRK4Step_wheel_vel_zero`.
- **Bayes-factor selection**: `Papers.arxiv_2204_12269.iwpAngleOutput`,
  `Papers.arxiv_2204_12269.iwpModelBayesFactor`,
  `Papers.arxiv_2204_12269.condOutputDensity_iwp_gaussian_pos`,
  `Papers.arxiv_2204_12269.isProbabilityMeasure_marginal_iwp_gaussian`,
  `Papers.arxiv_2204_12269.posteriorModelRatio_iwp_gaussian_eq_iwpModelBayesFactor`,
  `Papers.arxiv_2204_12269.one_lt_iwpModelBayesFactor_gaussian_iff`,
  `Papers.arxiv_2204_12269.modelPosteriorProb_lt_iwp_gaussian_iff`.
- **Switched EKF & $\mathrm{NO}_{\mathrm{L}}$**: `Papers.arxiv_2204_12269.ekfCandidateStep`,
  `Papers.arxiv_2204_12269.switchedEKFStep`, `Papers.arxiv_2204_12269.switchedEKFRecursion`,
  `Papers.arxiv_2204_12269.posSemidef_switchedEKFRecursion_snd`,
  `Papers.arxiv_2204_12269.posDef_switchedEKFInnovCov`,
  `Papers.arxiv_2204_12269.iwpSwitchedEKFRecursion`,
  `Papers.arxiv_2204_12269.stickingEmbeddedObserverStep`,
  `Papers.arxiv_2204_12269.switchedLinearErrorObserverStep`,
  `Papers.arxiv_2204_12269.switchedLinearErrorObserver_deadBeat_nonSticking`,
  `Papers.arxiv_2204_12269.switchedLinearErrorObserver_deadBeat_stiction`,
  `Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep`.
- **Switched passive observer ($\mathrm{NO}_{\mathrm{P}}$)**:
  `Papers.arxiv_2204_12269.nonStickingPassiveObserverField`,
  `Papers.arxiv_2204_12269.stickingEmbeddedPassiveObserverField`,
  `Papers.arxiv_2204_12269.switchedPassiveObserverField`,
  `Papers.arxiv_2204_12269.exists_exp_decay_switchedPassiveObserver_nonSticking_regime`,
  `Papers.arxiv_2204_12269.exists_exp_decay_switchedPassiveObserver_nonSticking_regime_vel`,
  `Papers.arxiv_2204_12269.exists_exp_decay_switchedPassiveObserver_stiction_regime`,
  `Papers.arxiv_2204_12269.exists_exp_decay_switchedPassiveObserver_stiction_regime_vel`.

## Source correspondence

- `ifacconf.tex`, Section 2.2 and Section 3.1: `Papers.arxiv_2204_12269.iwpSwitchedVectorField`
  through `Papers.arxiv_2204_12269.nonlinearDiscreteRollout_iwpStickingRK4Step_wheel_vel_zero`.
- `ifacconf.tex`, Section 3.2, Section 3.3, and Section 3.4 (Bayes-factor switching between
  $M_1$ and $M_2$):
  `Papers.arxiv_2204_12269.iwpAngleOutput` through
  `Papers.arxiv_2204_12269.exists_exp_decay_switchedPassiveObserver_stiction_regime_vel`.

## Formalization notes

- As documented in `Papers.arxiv_2204_12269.LagrangianAndFriction`,
  `Papers.arxiv_2204_12269.PortHamiltonianModel`, and
  `Papers.arxiv_2204_12269.PassiveErrorObserver`,
  `Papers.arxiv_2204_12269.iwpSwitchedVectorField` and
  `Papers.arxiv_2204_12269.iwpStickingRK4Step` are parameterized by the effective stiction
  inertia `θSt` so that both the literal printed inertia `θ₁` and the holonomic locked-wheel
  inertia `θ₁ + θ₂` are covered uniformly, while the port-Hamiltonian sticking subsystem uses the
  momentum-coordinate dissipation matrix `Papers.arxiv_2204_12269.stickingPHDissipation`
  ($\mathrm{diag}(0, d_1)$).
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Filter Matrix MeasureTheory ProbabilityTheory Dynamics
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Switched Continuous Vector Field and RK4 Sampled-Data Predictors -/

section SwitchedPlantAndRK4

/-- State-dependent switched continuous-time vector field of the inertia wheel pendulum on
`Fin 3 → ℝ`, following `Papers.arxiv_2204_12269.adherentVectorField` when `x 2 = 0` and
`Papers.arxiv_2204_12269.IsInStiction` holds, and
`Papers.arxiv_2204_12269.nonAdherentVectorField` with `Papers.arxiv_2204_12269.stribeckFriction`
otherwise. -/
noncomputable def iwpSwitchedVectorField (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if x 2 = 0 ∧ IsInStiction θ₁ θ₂ a d₁ rS (x 0) (x 1) M then adherentVectorField θSt a d₁ x
  else nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M (stribeckFriction rC rS w20 (x 2)) x
theorem iwpSwitchedVectorField_def (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M : ℝ) (x : Fin 3 → ℝ) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x =
      if x 2 = 0 ∧ IsInStiction θ₁ θ₂ a d₁ rS (x 0) (x 1) M then adherentVectorField θSt a d₁ x
      else nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M (stribeckFriction rC rS w20 (x 2)) x := rfl
@[simp, grind =] theorem iwpSwitchedVectorField_zero_coord (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M : ℝ)
    (x : Fin 3 → ℝ) : iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x 0 = x 1 := by
  rw [iwpSwitchedVectorField_def]; split_ifs <;> simp
/-- At `(φ₁, ω₁) = (0, 0)` with `M = 0`, `Papers.arxiv_2204_12269.IsInStiction` holds iff
`0 < rS`. -/
theorem isInStiction_origin_zero_iff (θ₁ θ₂ a d₁ rS : ℝ) :
    IsInStiction θ₁ θ₂ a d₁ rS 0 0 0 ↔ 0 < rS := by
  rw [isInStiction_iff, stictionReactionTorque_at_origin, abs_zero]
/-- For `0 < rS`, `(φ₁, ω₁) = (0, 0)` with `M = 0` satisfies
`Papers.arxiv_2204_12269.IsInStiction`. -/
theorem isInStiction_origin (θ₁ θ₂ a d₁ : ℝ) {rS : ℝ} (hrS : 0 < rS) :
    IsInStiction θ₁ θ₂ a d₁ rS 0 0 0 := (isInStiction_origin_zero_iff θ₁ θ₂ a d₁ rS).mpr hrS
/-- In stiction (`x 2 = 0` and `Papers.arxiv_2204_12269.IsInStiction`),
`Papers.arxiv_2204_12269.iwpSwitchedVectorField` reduces to
`Papers.arxiv_2204_12269.adherentVectorField`. -/
theorem iwpSwitchedVectorField_of_stiction {θ₁ θ₂ a d₁ rS M : ℝ} (θSt d₂ rC w20 : ℝ)
    {x : Fin 3 → ℝ} (hω₂ : x 2 = 0) (hst : IsInStiction θ₁ θ₂ a d₁ rS (x 0) (x 1) M) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x = adherentVectorField θSt a d₁ x := by
  rw [iwpSwitchedVectorField_def, ite_eq_left ⟨hω₂, hst⟩]
/-- Outside `Papers.arxiv_2204_12269.IsInStiction`,
`Papers.arxiv_2204_12269.iwpSwitchedVectorField` evaluates
`Papers.arxiv_2204_12269.nonAdherentVectorField` with
`Papers.arxiv_2204_12269.stribeckFriction`. -/
theorem iwpSwitchedVectorField_of_not_isInStiction {θ₁ θ₂ a d₁ rS M : ℝ} (θSt d₂ rC w20 : ℝ)
    {x : Fin 3 → ℝ} (hnst : ¬ IsInStiction θ₁ θ₂ a d₁ rS (x 0) (x 1) M) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x =
      nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M (stribeckFriction rC rS w20 (x 2)) x := by
  rw [iwpSwitchedVectorField_def, ite_eq_right (fun h ↦ hnst h.2)]
/-- Whenever `x 2 ≠ 0`, `Papers.arxiv_2204_12269.iwpSwitchedVectorField` evaluates
`Papers.arxiv_2204_12269.nonAdherentVectorField` with
`Papers.arxiv_2204_12269.stribeckFriction`. -/
theorem iwpSwitchedVectorField_of_wheel_vel_ne_zero (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M : ℝ)
    {x : Fin 3 → ℝ} (hω₂ : x 2 ≠ 0) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x =
      nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M (stribeckFriction rC rS w20 (x 2)) x := by
  rw [iwpSwitchedVectorField_def, ite_eq_right (fun h ↦ hω₂ h.1)]
/-- In stiction, the wheel angular acceleration coordinate of
`Papers.arxiv_2204_12269.iwpSwitchedVectorField` vanishes. -/
theorem iwpSwitchedVectorField_stiction_two_eq_zero {θ₁ θ₂ a d₁ rS M : ℝ} (θSt d₂ rC w20 : ℝ)
    {x : Fin 3 → ℝ} (hω₂ : x 2 = 0) (hst : IsInStiction θ₁ θ₂ a d₁ rS (x 0) (x 1) M) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 M x 2 = 0 := by
  rw [iwpSwitchedVectorField_of_stiction θSt d₂ rC w20 hω₂ hst, adherentVectorField_two]
/-- Holonomic consistency of `Papers.arxiv_2204_12269.iwpSwitchedVectorField` at combined inertia
`θ₁ + θ₂`: when `![φ₁, ω₁, 0]` satisfies `Papers.arxiv_2204_12269.IsInStiction` (`0 < θ₁`,
`0 < θ₂`), the switched vector field agrees with `Papers.arxiv_2204_12269.nonAdherentVectorField`
at `Papers.arxiv_2204_12269.stictionReactionTorque`. -/
theorem iwpSwitchedVectorField_eq_constrained_nonAdherent_of_stiction {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) {a d₁ d₂ rC rS w20 φ₁ ω₁ M : ℝ}
    (hst : IsInStiction θ₁ θ₂ a d₁ rS φ₁ ω₁ M) :
    iwpSwitchedVectorField θ₁ θ₂ (θ₁ + θ₂) a d₁ d₂ rC rS w20 M ![φ₁, ω₁, 0] =
      nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M
        (stictionReactionTorque θ₁ θ₂ a d₁ φ₁ ω₁ M) ![φ₁, ω₁, 0] := by
  have hω₂ : (![φ₁, ω₁, 0] : Fin 3 → ℝ) 2 = 0 := by simp
  have hst' : IsInStiction θ₁ θ₂ a d₁ rS
      ((![φ₁, ω₁, 0] : Fin 3 → ℝ) 0) ((![φ₁, ω₁, 0] : Fin 3 → ℝ) 1) M := by simpa using hst
  rw [iwpSwitchedVectorField_of_stiction (θ₁ + θ₂) d₂ rC w20 hω₂ hst',
    ← nonAdherentVectorField_at_stictionReactionTorque hθ₁ hθ₂]
private lemma adherentVectorField_origin_eq_zero (θSt a d₁ : ℝ) :
    adherentVectorField θSt a d₁ 0 = 0 := by ext i; fin_cases i <;> simp
private lemma nonAdherentVectorField_origin_eq_zero (θ₁ θ₂ a d₁ d₂ rC rS w20 : ℝ) :
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ 0 (stribeckFriction rC rS w20 0) 0 = 0 := by
  ext i; fin_cases i <;> simp
/-- The lower rest state `0 : Fin 3 → ℝ` under `M = 0` is an equilibrium of
`Papers.arxiv_2204_12269.iwpSwitchedVectorField`. -/
@[simp, grind =] theorem iwpSwitchedVectorField_origin_eq_zero (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 : ℝ) :
    iwpSwitchedVectorField θ₁ θ₂ θSt a d₁ d₂ rC rS w20 0 0 = 0 := by
  rw [iwpSwitchedVectorField_def]; split_ifs
  · exact adherentVectorField_origin_eq_zero θSt a d₁
  · exact nonAdherentVectorField_origin_eq_zero θ₁ θ₂ a d₁ d₂ rC rS w20
/-- Sampled-data fourth-order Runge–Kutta one-step predictor $f_{M_1, k}(x_k, M_k, w_k)$ for the
non-sticking inertia wheel pendulum model $M_1$ with Stribeck friction and process noise $w_k$. -/
noncomputable def iwpNonStickingRK4Step (θ₁ θ₂ a d₁ d₂ rC rS w20 Ta : ℝ)
    (x : Fin 3 → ℝ) (M : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rk4ControlledStep (fun z u wk ↦
    nonAdherentVectorField θ₁ θ₂ a d₁ d₂ u (stribeckFriction rC rS w20 (z 2)) z + wk) Ta x M w
theorem iwpNonStickingRK4Step_def (θ₁ θ₂ a d₁ d₂ rC rS w20 Ta : ℝ) (x : Fin 3 → ℝ) (M : ℝ)
    (w : Fin 3 → ℝ) : iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M w =
      rk4ControlledStep (fun z u wk ↦
        nonAdherentVectorField θ₁ θ₂ a d₁ d₂ u (stribeckFriction rC rS w20 (z 2)) z + wk)
        Ta x M w := rfl
/-- Zero sampling-period identity `Ta = 0` for `Papers.arxiv_2204_12269.iwpNonStickingRK4Step`.
-/
@[simp, grind =] theorem iwpNonStickingRK4Step_zero_step (θ₁ θ₂ a d₁ d₂ rC rS w20 : ℝ)
    (x : Fin 3 → ℝ) (M : ℝ) (w : Fin 3 → ℝ) :
    iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 0 x M w = x := by
  rw [iwpNonStickingRK4Step_def, rk4ControlledStep_zero]
/-- Exact discrete equilibrium at `x = 0` under `M = 0` and `w = 0` for
`Papers.arxiv_2204_12269.iwpNonStickingRK4Step`. -/
@[simp, grind =] theorem iwpNonStickingRK4Step_origin (θ₁ θ₂ a d₁ d₂ rC rS w20 Ta : ℝ) :
    iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta 0 0 0 = 0 := by
  rw [iwpNonStickingRK4Step_def]; refine rk4ControlledStep_eq_self_of_eq_zero ?_ Ta
  rw [Pi.zero_apply, nonAdherentVectorField_origin_eq_zero, add_zero]
/-- Sampled-data fourth-order Runge–Kutta one-step predictor $f_{M_2, k}(x_k, M_k, w_k)$ for the
sticking inertia wheel pendulum model $M_2$ with effective stiction inertia `θSt`. -/
noncomputable def iwpStickingRK4Step (θSt a d₁ Ta : ℝ) (x : Fin 3 → ℝ) (M : ℝ)
    (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rk4ControlledStep (fun z _ wk ↦ adherentVectorField θSt a d₁ z + wk) Ta x M w
theorem iwpStickingRK4Step_def (θSt a d₁ Ta : ℝ) (x : Fin 3 → ℝ) (M : ℝ) (w : Fin 3 → ℝ) :
    iwpStickingRK4Step θSt a d₁ Ta x M w =
      rk4ControlledStep (fun z _ wk ↦ adherentVectorField θSt a d₁ z + wk) Ta x M w := rfl
/-- Independence of `Papers.arxiv_2204_12269.iwpStickingRK4Step` from motor input torque `M` in
stiction. -/
theorem iwpStickingRK4Step_indep_torque (θSt a d₁ Ta : ℝ) (x : Fin 3 → ℝ) (M₁ M₂ : ℝ)
    (w : Fin 3 → ℝ) :
    iwpStickingRK4Step θSt a d₁ Ta x M₁ w = iwpStickingRK4Step θSt a d₁ Ta x M₂ w := by
  rw [iwpStickingRK4Step_def, iwpStickingRK4Step_def, rk4ControlledStep_apply,
    rk4ControlledStep_apply]
/-- Zero sampling-period identity `Ta = 0` for `Papers.arxiv_2204_12269.iwpStickingRK4Step`. -/
@[simp, grind =] theorem iwpStickingRK4Step_zero_step (θSt a d₁ : ℝ) (x : Fin 3 → ℝ) (M : ℝ)
    (w : Fin 3 → ℝ) : iwpStickingRK4Step θSt a d₁ 0 x M w = x := by
  rw [iwpStickingRK4Step_def, rk4ControlledStep_zero]
/-- Exact discrete equilibrium at `x = 0` under `M = 0` and `w = 0` for
`Papers.arxiv_2204_12269.iwpStickingRK4Step`. -/
theorem iwpStickingRK4Step_origin (θSt a d₁ Ta : ℝ) :
    iwpStickingRK4Step θSt a d₁ Ta 0 0 0 = 0 := by
  rw [iwpStickingRK4Step_def]; refine rk4ControlledStep_eq_self_of_eq_zero ?_ Ta
  rw [adherentVectorField_origin_eq_zero, add_zero]
/-- Exact discrete equilibrium at `x = 0` and `w = 0` under arbitrary motor torque `M` for
`Papers.arxiv_2204_12269.iwpStickingRK4Step`. -/
@[simp, grind =] theorem iwpStickingRK4Step_zero_state (θSt a d₁ Ta M : ℝ) :
    iwpStickingRK4Step θSt a d₁ Ta 0 M 0 = 0 := by
  rw [iwpStickingRK4Step_indep_torque θSt a d₁ Ta 0 M 0 0, iwpStickingRK4Step_origin]
/-- Closed-form wheel-velocity evolution `(iwpStickingRK4Step θSt a d₁ Ta x M w) 2 = x 2 + Ta * w 2`
across one RK4 step of the sticking predictor. -/
@[simp, grind =] theorem iwpStickingRK4Step_two (θSt a d₁ Ta : ℝ) (x : Fin 3 → ℝ) (M : ℝ)
    (w : Fin 3 → ℝ) : iwpStickingRK4Step θSt a d₁ Ta x M w 2 = x 2 + Ta * w 2 := by
  rw [iwpStickingRK4Step_def, rk4ControlledStep_eq_stages]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adherentVectorField_two, zero_add]; ring
/-- Exact wheel-velocity invariance `(iwpStickingRK4Step θSt a d₁ Ta ![φ₁, ω₁, 0] M 0) 2 = 0` of
the unperturbed sticking RK4 predictor on locked-wheel states. -/
theorem iwpStickingRK4Step_zero_wheel_vel_two (θSt a d₁ Ta φ₁ ω₁ M : ℝ) :
    (iwpStickingRK4Step θSt a d₁ Ta ![φ₁, ω₁, 0] M 0) 2 = 0 := by simp
/-- Multi-step wheel-lock invariance: rolling out `Papers.arxiv_2204_12269.iwpStickingRK4Step`
from `x₀ 2 = 0` under `∀ j, w j 2 = 0` preserves `ω₂ = 0` for all `k : ℕ`. -/
theorem nonlinearDiscreteRollout_iwpStickingRK4Step_wheel_vel_zero (θSt a d₁ Ta : ℝ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ 2 = 0) (M : ℕ → ℝ) {w : ℕ → Fin 3 → ℝ}
    (hw : ∀ j, w j 2 = 0) (k : ℕ) :
    nonlinearDiscreteRollout (fun _ ↦ iwpStickingRK4Step θSt a d₁ Ta) x₀ M w k 2 = 0 := by
  induction k with | zero => exact hx₀ | succ k ih => simp [ih, hw k]

end SwitchedPlantAndRK4

/-! ### 2. Probabilistic Bayes-Factor Model Selection for the Inertia Wheel Pendulum -/

section IWPBayesModelSelection

/-- Scalar pendulum-angle output map $h(x) = \varphi_1 = x_0$ on `Fin 3 → ℝ`. -/
def iwpAngleOutput (x : Fin 3 → ℝ) : ℝ := x 0
theorem iwpAngleOutput_def : iwpAngleOutput = fun x : Fin 3 → ℝ ↦ x 0 := rfl
@[simp, grind =] theorem iwpAngleOutput_apply (x : Fin 3 → ℝ) : iwpAngleOutput x = x 0 := rfl
/-- Compatibility between `Papers.arxiv_2204_12269.iwpAngleOutput`,
`Papers.arxiv_2204_12269.pendulumAngleOutput`, `Papers.arxiv_2204_12269.labAngleOutput`, and
`Papers.arxiv_2204_12269.nonStickingOutputC`. -/
theorem iwpAngleOutput_eq_pendulumAngleOutput (x : Fin 3 → ℝ) :
    iwpAngleOutput x = pendulumAngleOutput (x 0, x 1, x 2) ∧
      labAngleOutput x 0 0 = iwpAngleOutput x ∧ (nonStickingOutputC *ᵥ x) 0 = iwpAngleOutput x := by
  simp
/-- Bayes factor $K = p_Y(y_k \mid M_1) / p_Y(y_k \mid M_2)$ comparing the one-step RK4 predicted
pendulum angles of $M_1$ (`Papers.arxiv_2204_12269.iwpNonStickingRK4Step`) and $M_2$
(`Papers.arxiv_2204_12269.iwpStickingRK4Step`) from `xHatPrev` given `yk` under output noise
density `pV`. -/
noncomputable def iwpModelBayesFactor (pV : ℝ → ℝ) (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ)
    (xHatPrev : Fin 3 → ℝ) (yk : ℝ) : ℝ :=
  observerBayesFactor pV iwpAngleOutput
    (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
    (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk
theorem iwpModelBayesFactor_def (pV : ℝ → ℝ) (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ)
    (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk =
      observerBayesFactor pV iwpAngleOutput
        (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
        (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk := rfl
@[simp, grind =] theorem iwpModelBayesFactor_apply (pV : ℝ → ℝ)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk =
      pV (yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0) /
        pV (yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0) := rfl
/-- Strict positivity of the Gaussian conditional output densities for both candidate RK4
predictions $M_1$ and $M_2$ whenever `v ≠ 0`. -/
theorem condOutputDensity_iwp_gaussian_pos {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    0 < condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
        (iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0) yk ∧
      0 < condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
        (iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0) yk :=
  ⟨condOutputDensity_gaussian_pos hv iwpAngleOutput _ yk,
    condOutputDensity_gaussian_pos hv iwpAngleOutput _ yk⟩
/-- Under zero-mean Gaussian measurement noise (`v ≠ 0`) and normalized nonnegative priors
(`pr₁ + pr₂ = 1`), the two-model marginal output density of $M_1$ and $M_2$ defines a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_marginal_iwp_gaussian {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ)
    {pr₁ pr₂ : ℝ} (hpr₁ : 0 ≤ pr₁) (hpr₂ : 0 ≤ pr₂) (hsum : pr₁ + pr₂ = 1) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (marginalOutputDensity
      (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
        (iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0) y)
      (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
        (iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0) y) pr₁ pr₂)) :=
  isProbabilityMeasure_withDensity_marginalOutputDensity
    (integrable_condOutputDensity_gaussian v iwpAngleOutput _)
    (integrable_condOutputDensity_gaussian v iwpAngleOutput _)
    (integral_condOutputDensity_gaussian_eq_one hv iwpAngleOutput _)
    (integral_condOutputDensity_gaussian_eq_one hv iwpAngleOutput _)
    (fun y ↦ (condOutputDensity_gaussian_pos hv iwpAngleOutput _ y).le)
    (fun y ↦ (condOutputDensity_gaussian_pos hv iwpAngleOutput _ y).le) hpr₁ hpr₂ hsum
/-- Equal-prior posterior-odds identity under zero-mean Gaussian measurement noise (`v ≠ 0`): when
`0 < pr₁` and `pr₁ = pr₂`, `modelPosteriorProb₁ / modelPosteriorProb₂` equals
`Papers.arxiv_2204_12269.iwpModelBayesFactor` and the two posterior probabilities sum to `1`. -/
theorem posteriorModelRatio_iwp_gaussian_eq_iwpModelBayesFactor {v : NNReal} (hv : v ≠ 0)
    {pr₁ pr₂ : ℝ} (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    let pY₁ := condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
      (iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0) yk
    let pY₂ := condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
      (iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0) yk
    modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ / modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ =
        iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
          θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk ∧
      modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ + modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ = 1 := by
  dsimp only
  have hp := condOutputDensity_iwp_gaussian_pos hv θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk
  have hmarg := marginalOutputDensity_pos_of_right hp.1.le hp.2 hpr₁.le (hpr ▸ hpr₁)
  refine ⟨?_, modelPosteriorProb₁_add_modelPosteriorProb₂_eq_one hmarg⟩
  rw [← posteriorModelRatio_apply, iwpModelBayesFactor_def]
  exact posteriorModelRatio_condOutputDensity_eq_observerBayesFactor hp.1.le hp.2 hpr₁ hpr
/-- Closed-form exponential representation of `Papers.arxiv_2204_12269.iwpModelBayesFactor` under
zero-mean Gaussian measurement perturbation (`v ≠ 0`). -/
theorem iwpModelBayesFactor_gaussian_eq_exp {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk =
      Real.exp (((yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0) ^ 2 -
        (yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0) ^ 2) /
          (2 * (v : ℝ))) := by
  simpa only [iwpModelBayesFactor_def, iwpAngleOutput_apply] using
    observerBayesFactor_gaussian_eq_exp hv iwpAngleOutput
      (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
      (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk
/-- Minimum-innovation characterization of non-sticking selection (`1 < K`) under zero-mean
Gaussian perturbation (`v ≠ 0`). -/
theorem one_lt_iwpModelBayesFactor_gaussian_iff {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk ↔
      |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0| <
        |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0| := by
  simpa only [iwpModelBayesFactor_def, iwpAngleOutput_apply] using
    one_lt_observerBayesFactor_gaussian_iff hv iwpAngleOutput
      (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
      (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk
/-- Minimum-innovation characterization of sticking selection (`K < 1`) under zero-mean Gaussian
perturbation (`v ≠ 0`). -/
theorem iwpModelBayesFactor_gaussian_lt_one_iff {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk < 1 ↔
      |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0| <
        |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0| := by
  simpa only [iwpModelBayesFactor_def, iwpAngleOutput_apply] using
    observerBayesFactor_gaussian_lt_one_iff hv iwpAngleOutput
      (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
      (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk
/-- Tie-breaking characterization (`K = 1`) under zero-mean Gaussian perturbation (`v ≠ 0`). -/
theorem iwpModelBayesFactor_gaussian_eq_one_iff {v : NNReal} (hv : v ≠ 0)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M xHatPrev yk = 1 ↔
      |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0| =
        |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0| := by
  simpa only [iwpModelBayesFactor_def, iwpAngleOutput_apply] using
    observerBayesFactor_gaussian_eq_one_iff hv iwpAngleOutput
      (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
      (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk
/-- End-to-end equivalence under zero-mean Gaussian measurement noise (`v ≠ 0`) and equal positive
priors (`0 < pr₁`, `pr₁ = pr₂`): model $M_1$ has strictly larger posterior probability than $M_2$
iff its one-step RK4 predicted pendulum angle is strictly closer to `yk`. -/
theorem modelPosteriorProb_lt_iwp_gaussian_iff {v : NNReal} (hv : v ≠ 0)
    {pr₁ pr₂ : ℝ} (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta M : ℝ) (xHatPrev : Fin 3 → ℝ) (yk : ℝ) :
    modelPosteriorProb₂ (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
          (iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0) yk)
        (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
          (iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0) yk) pr₁ pr₂ <
      modelPosteriorProb₁ (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
          (iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0) yk)
        (condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 v) iwpAngleOutput
          (iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0) yk) pr₁ pr₂ ↔
      |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev M 0 0| <
        |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev M 0 0| := by
  simpa only [iwpAngleOutput_apply] using
    posterior_lt_posterior_gaussian_iff_innovation_lt hv hpr₁ hpr iwpAngleOutput
      (fun x ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x M 0)
      (fun x ↦ iwpStickingRK4Step θSt a d₁ Ta x M 0) xHatPrev yk

end IWPBayesModelSelection

/-! ### 3. Switched Extended Kalman Filter and Switched Linear-Error Observer -/

section SwitchedObservers

private lemma surjective_ekfMeasNoiseJacobian_labAngleOutput (x : Fin 3 → ℝ) :
    Function.Surjective (ekfMeasNoiseJacobian labAngleOutput x).mulVecLin := by
  rw [labAngleOutput_def, ekfMeasNoiseJacobian_add_right]; exact fun z ↦ ⟨z, Matrix.one_mulVec z⟩

section CandidateEKF
variable (f : (Fin 3 → ℝ) → (Fin 1 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
/-- Candidate single-model EKF prediction-and-measurement-update step on
`(Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ` under `Papers.arxiv_2204_12269.labAngleOutput`. -/
noncomputable def ekfCandidateStep (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ)
    (uk : Fin 1 → ℝ) (yk : ℝ) : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  let xMinus := ekfPredictState f prev.1 uk
  let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
    Q prev.2
  let Hk := ekfOutputJacobian labAngleOutput xMinus
  let Mk := ekfMeasNoiseJacobian labAngleOutput xMinus
  (ekfUpdateState labAngleOutput (ekfKalmanGain Hk Mk R PMinus) xMinus ![yk],
    ekfUpdateCov Hk Mk R PMinus)
theorem ekfCandidateStep_def : ekfCandidateStep f Q R = fun prev uk yk ↦
    let xMinus := ekfPredictState f prev.1 uk
    let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
      Q prev.2
    let Hk := ekfOutputJacobian labAngleOutput xMinus
    let Mk := ekfMeasNoiseJacobian labAngleOutput xMinus
    (ekfUpdateState labAngleOutput (ekfKalmanGain Hk Mk R PMinus) xMinus ![yk],
      ekfUpdateCov Hk Mk R PMinus) := rfl
@[simp, grind =] theorem ekfCandidateStep_apply (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ)
    (uk : Fin 1 → ℝ) (yk : ℝ) : ekfCandidateStep f Q R prev uk yk =
      let xMinus := ekfPredictState f prev.1 uk
      let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
        Q prev.2
      let Hk := ekfOutputJacobian labAngleOutput xMinus
      let Mk := ekfMeasNoiseJacobian labAngleOutput xMinus
      (ekfUpdateState labAngleOutput (ekfKalmanGain Hk Mk R PMinus) xMinus ![yk],
        ekfUpdateCov Hk Mk R PMinus) := rfl
/-- Candidate innovation covariance $S_k = H_k P_k^- H_k^T + M_k R M_k^T$ of model `f` at `prev`. -/
noncomputable def ekfCandidateInnovCov (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ)
    (uk : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  let xMinus := ekfPredictState f prev.1 uk
  let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
    Q prev.2
  ekfInnovCov (ekfOutputJacobian labAngleOutput xMinus)
    (ekfMeasNoiseJacobian labAngleOutput xMinus) R PMinus
theorem ekfCandidateInnovCov_def : ekfCandidateInnovCov f Q R = fun prev uk ↦
    let xMinus := ekfPredictState f prev.1 uk
    let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
      Q prev.2
    ekfInnovCov (ekfOutputJacobian labAngleOutput xMinus)
      (ekfMeasNoiseJacobian labAngleOutput xMinus) R PMinus := rfl
@[simp, grind =] theorem ekfCandidateInnovCov_apply
    (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) (uk : Fin 1 → ℝ) :
    ekfCandidateInnovCov f Q R prev uk =
      let xMinus := ekfPredictState f prev.1 uk
      let PMinus := ekfPredictCov (ekfStateJacobian f prev.1 uk) (ekfProcessJacobian f prev.1 uk)
        Q prev.2
      ekfInnovCov (ekfOutputJacobian labAngleOutput xMinus)
        (ekfMeasNoiseJacobian labAngleOutput xMinus) R PMinus := rfl
end CandidateEKF

section SwitchedEKFDefs
variable (pV : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → (Fin 1 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
/-- One-step Bayes-factor switched EKF update selecting between the candidate EKF updates of
competing models `f₁` ($M_1$) and `f₂` ($M_2$) via
`Papers.arxiv_2204_12269.selectModelByBayesFactor`. -/
noncomputable def switchedEKFStep (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ)
    (uk : Fin 1 → ℝ) (yk : ℝ) : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  selectModelByBayesFactor
    (observerBayesFactor pV iwpAngleOutput (fun x ↦ f₁ x uk 0) (fun x ↦ f₂ x uk 0) prev.1 yk)
    (ekfCandidateStep f₁ Q₁ R prev uk yk) (ekfCandidateStep f₂ Q₂ R prev uk yk)
theorem switchedEKFStep_def : switchedEKFStep pV f₁ f₂ Q₁ Q₂ R = fun prev uk yk ↦
    selectModelByBayesFactor
      (observerBayesFactor pV iwpAngleOutput (fun x ↦ f₁ x uk 0) (fun x ↦ f₂ x uk 0) prev.1 yk)
      (ekfCandidateStep f₁ Q₁ R prev uk yk) (ekfCandidateStep f₂ Q₂ R prev uk yk) := rfl
@[simp, grind =] theorem switchedEKFStep_apply (prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ)
    (uk : Fin 1 → ℝ) (yk : ℝ) : switchedEKFStep pV f₁ f₂ Q₁ Q₂ R prev uk yk =
      selectModelByBayesFactor
        (observerBayesFactor pV iwpAngleOutput (fun x ↦ f₁ x uk 0) (fun x ↦ f₂ x uk 0) prev.1 yk)
        (ekfCandidateStep f₁ Q₁ R prev uk yk) (ekfCandidateStep f₂ Q₂ R prev uk yk) := rfl
/-- Sequential Bayes-factor switched EKF recursion producing $(\hat{x}_k^+, P_k^+)$ across all
discrete steps $k \in \mathbb{N}$. -/
noncomputable def switchedEKFRecursion (xHat₀ : Fin 3 → ℝ) (P₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) : ℕ → (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ
  | 0 => (xHat₀, P₀)
  | k + 1 => switchedEKFStep pV f₁ f₂ Q₁ Q₂ R (switchedEKFRecursion xHat₀ P₀ u y k) (u k) (y k)
theorem switchedEKFRecursion_def (xHat₀ : Fin 3 → ℝ) (P₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) : switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y =
      Nat.rec (xHat₀, P₀) fun k prev ↦ switchedEKFStep pV f₁ f₂ Q₁ Q₂ R prev (u k) (y k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [switchedEKFRecursion, ih]
@[simp, grind =] theorem switchedEKFRecursion_zero (xHat₀ : Fin 3 → ℝ)
    (P₀ : Matrix (Fin 3) (Fin 3) ℝ) (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) :
    switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y 0 = (xHat₀, P₀) := rfl
@[simp, grind =] theorem switchedEKFRecursion_succ (xHat₀ : Fin 3 → ℝ)
    (P₀ : Matrix (Fin 3) (Fin 3) ℝ) (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y (k + 1) =
      switchedEKFStep pV f₁ f₂ Q₁ Q₂ R
        (switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y k) (u k) (y k) := rfl
end SwitchedEKFDefs

section SwitchedEKFPositivity
variable (pV : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → (Fin 1 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
  {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
/-- Single-step positive-semidefiniteness preservation for
`Papers.arxiv_2204_12269.switchedEKFStep`. -/
theorem posSemidef_switchedEKFStep_snd {prev : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ}
    (hP : prev.2.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hR : R.PosDef)
    (uk : Fin 1 → ℝ) (yk : ℝ) : (switchedEKFStep pV f₁ f₂ Q₁ Q₂ R prev uk yk).2.PosSemidef := by
  rw [switchedEKFStep_apply, selectModelByBayesFactor_apply]; split_ifs
  · rw [ekfCandidateStep_apply]
    exact posSemidef_ekfUpdateCov _ (posSemidef_ekfPredictCov _ _ hP hQ₁) hR
      (surjective_ekfMeasNoiseJacobian_labAngleOutput _)
  · rw [ekfCandidateStep_apply]
    exact posSemidef_ekfUpdateCov _ (posSemidef_ekfPredictCov _ _ hP hQ₂) hR
      (surjective_ekfMeasNoiseJacobian_labAngleOutput _)
/-- Inductive positive semidefiniteness of $P_k^+$ along
`Papers.arxiv_2204_12269.switchedEKFRecursion` for every `k : ℕ` whenever `P₀.PosSemidef`,
`Q₁.PosSemidef`, `Q₂.PosSemidef`, and `R.PosDef`. -/
theorem posSemidef_switchedEKFRecursion_snd (xHat₀ : Fin 3 → ℝ) {P₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hP₀ : P₀.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hR : R.PosDef)
    (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    (switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y k).2.PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact posSemidef_switchedEKFStep_snd pV f₁ f₂ ih hQ₁ hQ₂ hR (u k) (y k)
/-- Strict positive definiteness of both models' candidate innovation covariances at every step
`k : ℕ` along `Papers.arxiv_2204_12269.switchedEKFRecursion`. -/
theorem posDef_switchedEKFInnovCov (xHat₀ : Fin 3 → ℝ) {P₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hP₀ : P₀.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hR : R.PosDef)
    (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    let cur := switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y k
    (ekfCandidateInnovCov f₁ Q₁ R cur (u k)).PosDef ∧
      (ekfCandidateInnovCov f₂ Q₂ R cur (u k)).PosDef := by
  dsimp only
  have hPk := posSemidef_switchedEKFRecursion_snd pV f₁ f₂ xHat₀ hP₀ hQ₁ hQ₂ hR u y k
  exact ⟨posDef_ekfInnovCov _ (posSemidef_ekfPredictCov _ _ hPk hQ₁) hR
      (surjective_ekfMeasNoiseJacobian_labAngleOutput _),
    posDef_ekfInnovCov _ (posSemidef_ekfPredictCov _ _ hPk hQ₂) hR
      (surjective_ekfMeasNoiseJacobian_labAngleOutput _)⟩
/-- Nonsingularity (`IsUnit`) of both models' candidate innovation covariances at every step
`k : ℕ` along `Papers.arxiv_2204_12269.switchedEKFRecursion` whenever `P₀.PosSemidef`,
`Q₁.PosSemidef`, `Q₂.PosSemidef`, and `R.PosDef`. -/
theorem isUnit_switchedEKFInnovCov (xHat₀ : Fin 3 → ℝ) {P₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hP₀ : P₀.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hR : R.PosDef)
    (u : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    let cur := switchedEKFRecursion pV f₁ f₂ Q₁ Q₂ R xHat₀ P₀ u y k
    IsUnit (ekfCandidateInnovCov f₁ Q₁ R cur (u k)) ∧
      IsUnit (ekfCandidateInnovCov f₂ Q₂ R cur (u k)) := by
  obtain ⟨h₁, h₂⟩ := posDef_switchedEKFInnovCov pV f₁ f₂ xHat₀ hP₀ hQ₁ hQ₂ hR u y k
  exact ⟨h₁.isUnit, h₂.isUnit⟩
end SwitchedEKFPositivity

/-- Concrete inertia wheel pendulum switched EKF recursion pairing
`Papers.arxiv_2204_12269.iwpNonStickingRK4Step` ($M_1$) and
`Papers.arxiv_2204_12269.iwpStickingRK4Step` ($M_2$). -/
noncomputable def iwpSwitchedEKFRecursion (pV : ℝ → ℝ) (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ)
    (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
    (xHat₀ : Fin 3 → ℝ) (P₀ : Matrix (Fin 3) (Fin 3) ℝ) (M y : ℕ → ℝ) :
    ℕ → (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  switchedEKFRecursion pV
    (fun x u w ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x (u 0) w)
    (fun x u w ↦ iwpStickingRK4Step θSt a d₁ Ta x (u 0) w) Q₁ Q₂ R xHat₀ P₀ (fun k ↦ ![M k]) y
theorem iwpSwitchedEKFRecursion_def (pV : ℝ → ℝ) (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ)
    (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
    (xHat₀ : Fin 3 → ℝ) (P₀ : Matrix (Fin 3) (Fin 3) ℝ) (M y : ℕ → ℝ) :
    iwpSwitchedEKFRecursion pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Q₁ Q₂ R xHat₀ P₀ M y =
      switchedEKFRecursion pV
        (fun x u w ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x (u 0) w)
        (fun x u w ↦ iwpStickingRK4Step θSt a d₁ Ta x (u 0) w)
        Q₁ Q₂ R xHat₀ P₀ (fun k ↦ ![M k]) y := rfl
@[simp, grind =] theorem iwpSwitchedEKFRecursion_apply (pV : ℝ → ℝ)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ) (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (xHat₀ : Fin 3 → ℝ) (P₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (M y : ℕ → ℝ) (k : ℕ) :
    iwpSwitchedEKFRecursion pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Q₁ Q₂ R xHat₀ P₀ M y k =
      switchedEKFRecursion pV
        (fun x u w ↦ iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta x (u 0) w)
        (fun x u w ↦ iwpStickingRK4Step θSt a d₁ Ta x (u 0) w)
        Q₁ Q₂ R xHat₀ P₀ (fun j ↦ ![M j]) y k := rfl
/-- With initial covariance `Papers.arxiv_2204_12269.labInitCovP`, process covariance
`Papers.arxiv_2204_12269.labProcessCovQ` for both candidate models, and measurement covariance
`Papers.arxiv_2204_12269.labMeasCovR`, `Papers.arxiv_2204_12269.iwpSwitchedEKFRecursion`
maintains a positive-semidefinite posterior covariance $P_k^+$ at every step `k : ℕ` for any noise
density `pV`, plant parameters, initial estimate `xHat₀`, and input/measurement sequences `M, y`.
-/
theorem posSemidef_iwpSwitchedEKFRecursion_lab (pV : ℝ → ℝ)
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ) (xHat₀ : Fin 3 → ℝ) (M y : ℕ → ℝ) (k : ℕ) :
    (iwpSwitchedEKFRecursion pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta
      labProcessCovQ labProcessCovQ labMeasCovR xHat₀ labInitCovP M y k).2.PosSemidef := by
  rw [iwpSwitchedEKFRecursion_apply]
  exact posSemidef_switchedEKFRecursion_snd pV _ _ xHat₀ posDef_labInitCovP.posSemidef
    posSemidef_labProcessCovQ posSemidef_labProcessCovQ posDef_labMeasCovR _ y k

/-- Planar sticking sampled-data output-injection observer step embedded into `Fin 3 → ℝ` as
`![φ̂₁, ω̂₁, 0]`. -/
noncomputable def stickingEmbeddedObserverStep (θSt a d₁ Ta : ℝ)
    (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ) (yk : ℝ) (xHatk : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let zHat := discreteOutputInjectionObserverStep (sampledTransition (stickingLinearA θSt d₁) Ta)
    (sampledInputMatrix (stickingLinearA θSt d₁) Ta) stickingOutputC Kd₂
    (stickingOutputInjection θSt a yk) ![yk] ![xHatk 0, xHatk 1]
  ![zHat 0, zHat 1, 0]
theorem stickingEmbeddedObserverStep_def (θSt a d₁ Ta : ℝ)
    (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ) (yk : ℝ) (xHatk : Fin 3 → ℝ) :
    stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk =
      let zHat := discreteOutputInjectionObserverStep
        (sampledTransition (stickingLinearA θSt d₁) Ta)
        (sampledInputMatrix (stickingLinearA θSt d₁) Ta) stickingOutputC Kd₂
        (stickingOutputInjection θSt a yk) ![yk] ![xHatk 0, xHatk 1]
      ![zHat 0, zHat 1, 0] := rfl
@[simp, grind =] theorem stickingEmbeddedObserverStep_two (θSt a d₁ Ta : ℝ)
    (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ) (yk : ℝ) (xHatk : Fin 3 → ℝ) :
    stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk 2 = 0 := rfl

section SwitchedNOLDefs
variable (θ₁ θ₂ θSt a d₁ d₂ Ta : ℝ)
  (Kd₁ : Matrix (Fin 3) (Fin 1) ℝ) (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ)
/-- Switched sampled-data nonlinear output-injection observer step ($\mathrm{NO}_{\mathrm{L}}$) on
`Fin 3 → ℝ`, selecting via `Papers.arxiv_2204_12269.selectModelByBayesFactor` between the 3D
non-sticking observer update ($M_1$) and the planar 2D sticking observer update ($M_2$) embedded as
`![φ̂₁, ω̂₁, 0]`. -/
noncomputable def switchedLinearErrorObserverStep (K uk yk : ℝ) (xHatk : Fin 3 → ℝ) : Fin 3 → ℝ :=
  selectModelByBayesFactor K
    (discreteOutputInjectionObserverStep (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
      (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
      (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatk)
    (stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk)
theorem switchedLinearErrorObserverStep_def (K uk yk : ℝ) (xHatk : Fin 3 → ℝ) :
    switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ K uk yk xHatk =
      selectModelByBayesFactor K
        (discreteOutputInjectionObserverStep (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
          (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
          (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatk)
        (stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk) := rfl
@[simp, grind =] theorem switchedLinearErrorObserverStep_apply (K uk yk : ℝ) (xHatk : Fin 3 → ℝ) :
    switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ K uk yk xHatk =
      if 1 < K then
        discreteOutputInjectionObserverStep (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
          (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
          (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatk
      else stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk := rfl
/-- When `1 < K`, `Papers.arxiv_2204_12269.switchedLinearErrorObserverStep` applies the 3D
non-sticking update. -/
theorem switchedLinearErrorObserverStep_of_one_lt {K : ℝ} (hK : 1 < K) (uk yk : ℝ)
    (xHatk : Fin 3 → ℝ) :
    switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ K uk yk xHatk =
      discreteOutputInjectionObserverStep (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
        (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
        (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatk := by
  rw [switchedLinearErrorObserverStep_def, selectModelByBayesFactor_of_one_lt hK]
/-- When `K ≤ 1`, `Papers.arxiv_2204_12269.switchedLinearErrorObserverStep` applies
`Papers.arxiv_2204_12269.stickingEmbeddedObserverStep`, setting the estimated wheel angular
velocity to `0`. -/
theorem switchedLinearErrorObserverStep_of_le_one {K : ℝ} (hK : K ≤ 1) (uk yk : ℝ)
    (xHatk : Fin 3 → ℝ) :
    switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ K uk yk xHatk =
      stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatk := by
  rw [switchedLinearErrorObserverStep_def, selectModelByBayesFactor_of_le_one hK]
end SwitchedNOLDefs

/-- Closed-form estimation error propagation across any `k`-step constant-non-sticking window
(`∀ j < k, 1 < K j`) under zero-order-hold non-sticking dynamics. -/
theorem switchedLinearErrorObserver_error_of_nonSticking_regime {θ₁ θ₂ θSt a d₁ d₂ Ta : ℝ}
    {Kd₁ : Matrix (Fin 3) (Fin 1) ℝ} {Kd₂ : Matrix (Fin 2) (Fin 1) ℝ}
    {K u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ x j +
      sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ
        nonStickingOutputInjection θ₁ θ₂ a (u j) (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂
      (K j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k, 1 < K j) : x k - xHat k =
      ((sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta -
        Kd₁ * nonStickingOutputC) ^ k) *ᵥ (x 0 - xHat 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hprev := ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hxHat j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hK j (Nat.lt_succ_of_lt hj))
    have hstep := (hxHat k hk_lt).trans (switchedLinearErrorObserverStep_of_one_lt θ₁ θ₂ θSt a d₁
      d₂ Ta Kd₁ Kd₂ (hK k hk_lt) (u k) (x k 0) (xHat k))
    have hCx : nonStickingOutputC *ᵥ x k = ![x k 0] := by ext i; fin_cases i; simp
    have herr : x (k + 1) - xHat (k + 1) = (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta -
        Kd₁ * nonStickingOutputC) *ᵥ (x k - xHat k) := by
      simp only [hx k hk_lt, hstep, discreteOutputInjectionObserverStep_def, ← hCx,
        Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
    rw [herr, hprev, Matrix.mulVec_mulVec, ← pow_succ']
/-- Finite-step dead-beat exact state recovery in `k ≥ 3` steps within any constant-non-sticking
regime (`∀ j < k, 1 < K j`) under zero-order-hold non-sticking dynamics with
`Papers.arxiv_2204_12269.ackermannDeadBeatGain` (`0 < θ₁`, `0 < θ₂`, `0 < d₂`, `Ta ≠ 0`). -/
theorem switchedLinearErrorObserver_deadBeat_nonSticking {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (θSt a d₁ : ℝ) {d₂ Ta : ℝ} (hd₂ : 0 < d₂) (hTa : Ta ≠ 0) (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ)
    {K u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hx : ∀ j < k, x (j + 1) = sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ x j +
      sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ
        nonStickingOutputInjection θ₁ θ₂ a (u j) (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta
      (ackermannDeadBeatGain (d := 2)
        (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC)
      Kd₂ (K j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k, 1 < K j) : xHat k = x k ∧ x k - xHat k = 0 := by
  have herr := switchedLinearErrorObserver_error_of_nonSticking_regime hx hxHat hK
  have hnil := pow_sub_ackermannDeadBeatGain_eq_zero (d := 2)
    (isObservable_sampled_nonSticking hθ₁ hθ₂ d₁ hd₂ hTa)
  rw [pow_eq_zero_of_le hk hnil, Matrix.zero_mulVec] at herr
  exact ⟨(sub_eq_zero.mp herr).symm, herr⟩
/-- Closed-form planar estimation error propagation across any `k`-step constant-stiction window
(`∀ j < k, K j ≤ 1`) under zero-order-hold sticking dynamics. -/
theorem switchedLinearErrorObserver_planar_error_of_stiction_regime {θ₁ θ₂ θSt a d₁ d₂ Ta : ℝ}
    {Kd₁ : Matrix (Fin 3) (Fin 1) ℝ} {Kd₂ : Matrix (Fin 2) (Fin 1) ℝ}
    {K u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ}
    (hx_planar : ∀ j < k, ![x (j + 1) 0, x (j + 1) 1] =
      sampledTransition (stickingLinearA θSt d₁) Ta *ᵥ ![x j 0, x j 1] +
        sampledInputMatrix (stickingLinearA θSt d₁) Ta *ᵥ stickingOutputInjection θSt a (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂
      (K j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k, K j ≤ 1) : ![x k 0, x k 1] - ![xHat k 0, xHat k 1] =
      ((sampledTransition (stickingLinearA θSt d₁) Ta -
        Kd₂ * stickingOutputC) ^ k) *ᵥ (![x 0 0, x 0 1] - ![xHat 0 0, xHat 0 1]) := by
  let p : ℕ → Fin 2 → ℝ := fun m ↦ ![x m 0, x m 1]
  let pHat : ℕ → Fin 2 → ℝ := fun m ↦ ![xHat m 0, xHat m 1]
  change p k - pHat k = _
  induction k with
  | zero => ext i; fin_cases i <;> simp [p, pHat]
  | succ k ih =>
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hprev := ih (fun j hj ↦ hx_planar j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hxHat j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hK j (Nat.lt_succ_of_lt hj))
    have hstep := (hxHat k hk_lt).trans (switchedLinearErrorObserverStep_of_le_one θ₁ θ₂ θSt a d₁
      d₂ Ta Kd₁ Kd₂ (hK k hk_lt) (u k) (x k 0) (xHat k))
    have hpHat_succ : pHat (k + 1) = discreteOutputInjectionObserverStep
        (sampledTransition (stickingLinearA θSt d₁) Ta)
        (sampledInputMatrix (stickingLinearA θSt d₁) Ta) stickingOutputC Kd₂
        (stickingOutputInjection θSt a (x k 0)) ![x k 0] (pHat k) := by
      ext i; fin_cases i <;> simp [pHat, hstep, stickingEmbeddedObserverStep_def]
    have hCp : stickingOutputC *ᵥ p k = ![x k 0] := by ext i; fin_cases i; simp [p]
    have herr : p (k + 1) - pHat (k + 1) = (sampledTransition (stickingLinearA θSt d₁) Ta -
        Kd₂ * stickingOutputC) *ᵥ (p k - pHat k) := by
      change ![x (k + 1) 0, x (k + 1) 1] - pHat (k + 1) = _
      rw [hx_planar k hk_lt, hpHat_succ, discreteOutputInjectionObserverStep_def, ← hCp]
      change (sampledTransition (stickingLinearA θSt d₁) Ta *ᵥ p k + _) - _ = _
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
    rw [herr, hprev, Matrix.mulVec_mulVec, ← pow_succ']
/-- Finite-step dead-beat exact 3D state recovery in `k ≥ 2` steps within any constant-stiction
regime (`∀ j < k, K j ≤ 1`) under zero-order-hold sticking dynamics with
`Papers.arxiv_2204_12269.ackermannDeadBeatGain` (`Ta ≠ 0`), recovering all three coordinates
including locked wheel velocity `ω₂ = 0` even from nonzero initial wheel-velocity estimation error.
-/
theorem switchedLinearErrorObserver_deadBeat_stiction (θ₁ θ₂ θSt a d₁ d₂ : ℝ) {Ta : ℝ}
    (hTa : Ta ≠ 0) (Kd₁ : Matrix (Fin 3) (Fin 1) ℝ)
    {K u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hx_planar : ∀ j < k, ![x (j + 1) 0, x (j + 1) 1] =
      sampledTransition (stickingLinearA θSt d₁) Ta *ᵥ ![x j 0, x j 1] +
        sampledInputMatrix (stickingLinearA θSt d₁) Ta *ᵥ stickingOutputInjection θSt a (x j 0))
    (hx_wheel : ∀ j < k, x (j + 1) 2 = 0)
    (hxHat : ∀ j < k, xHat (j + 1) = switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁
      (ackermannDeadBeatGain (d := 1)
        (sampledTransition (stickingLinearA θSt d₁) Ta) stickingOutputC)
      (K j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k, K j ≤ 1) : xHat k = x k ∧ x k - xHat k = 0 := by
  have herr := switchedLinearErrorObserver_planar_error_of_stiction_regime hx_planar hxHat hK
  have hnil := pow_sub_ackermannDeadBeatGain_eq_zero (d := 1)
    (isObservable_sampled_sticking θSt d₁ hTa)
  rw [pow_eq_zero_of_le hk hnil, Matrix.zero_mulVec] at herr
  have h0 : x k 0 = xHat k 0 := sub_eq_zero.mp (by simpa using congr_fun herr 0)
  have h1 : x k 1 = xHat k 1 := sub_eq_zero.mp (by simpa using congr_fun herr 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_lt : m < m + 1 := Nat.lt_succ_self m
  have hxHat2 : xHat (m + 1) 2 = 0 := by
    rw [hxHat m hm_lt, switchedLinearErrorObserverStep_of_le_one θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ _
      (hK m hm_lt), stickingEmbeddedObserverStep_two]
  have heq : xHat (m + 1) = x (m + 1) := by
    ext i; fin_cases i; exacts [h0.symm, h1.symm, hxHat2.trans (hx_wheel m hm_lt).symm]
  exact ⟨heq, sub_eq_zero.mpr heq.symm⟩

section BayesCoupledNOL
variable (pV : ℝ → ℝ) (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ)
  (Kd₁ : Matrix (Fin 3) (Fin 1) ℝ) (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ)

/-- Bayes-factor-coupled switched sampled-data nonlinear output-injection observer step
($\mathrm{NO}_{\mathrm{L}}$) on `Fin 3 → ℝ`, evaluating
`Papers.arxiv_2204_12269.iwpModelBayesFactor` on the candidate RK4 predictors
`Papers.arxiv_2204_12269.iwpNonStickingRK4Step` ($M_1$) and
`Papers.arxiv_2204_12269.iwpStickingRK4Step` ($M_2$) at motor torque `Mk` and dispatching
`Papers.arxiv_2204_12269.switchedLinearErrorObserverStep`. -/
noncomputable def iwpBayesSwitchedNOLStep (Mk uk yk : ℝ) (xHatPrev : Fin 3 → ℝ) : Fin 3 → ℝ :=
  switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂
    (iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk) uk yk xHatPrev
theorem iwpBayesSwitchedNOLStep_def (Mk uk yk : ℝ) (xHatPrev : Fin 3 → ℝ) :
    iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      switchedLinearErrorObserverStep θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂
        (iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk)
        uk yk xHatPrev := rfl
@[simp, grind =] theorem iwpBayesSwitchedNOLStep_apply (Mk uk yk : ℝ) (xHatPrev : Fin 3 → ℝ) :
    iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      if 1 < iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk then
        discreteOutputInjectionObserverStep
          (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
          (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
          (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatPrev
      else stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatPrev := rfl
/-- When `1 < iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk`,
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` selects the 3D non-sticking observer update. -/
theorem iwpBayesSwitchedNOLStep_of_one_lt {Mk uk yk : ℝ} {xHatPrev : Fin 3 → ℝ}
    (hK : 1 < iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk) :
    iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      discreteOutputInjectionObserverStep
        (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
        (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
        (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatPrev :=
  switchedLinearErrorObserverStep_of_one_lt θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ hK uk yk xHatPrev
/-- When `iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk ≤ 1`,
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` selects
`Papers.arxiv_2204_12269.stickingEmbeddedObserverStep`, resetting `ω̂₂` to `0`. -/
theorem iwpBayesSwitchedNOLStep_of_le_one {Mk uk yk : ℝ} {xHatPrev : Fin 3 → ℝ}
    (hK : iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk ≤ 1) :
    iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatPrev :=
  switchedLinearErrorObserverStep_of_le_one θ₁ θ₂ θSt a d₁ d₂ Ta Kd₁ Kd₂ hK uk yk xHatPrev
/-- Under zero-mean Gaussian measurement noise (`v ≠ 0`), when the non-sticking RK4 predictor
(`M₁`) has strictly smaller output innovation than the sticking RK4 predictor (`M₂`),
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` selects the 3D non-sticking observer update. -/
theorem iwpBayesSwitchedNOLStep_gaussian_of_closer_nonSticking {v : NNReal} (hv : v ≠ 0)
    {Mk uk yk : ℝ} {xHatPrev : Fin 3 → ℝ}
    (hcloser : |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev Mk 0 0| <
      |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev Mk 0 0|) :
    iwpBayesSwitchedNOLStep (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      discreteOutputInjectionObserverStep
        (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
        (sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC Kd₁
        (nonStickingOutputInjection θ₁ θ₂ a uk yk) ![yk] xHatPrev :=
  iwpBayesSwitchedNOLStep_of_one_lt (ProbabilityTheory.gaussianPDFReal 0 v)
    θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂
    ((one_lt_iwpModelBayesFactor_gaussian_iff hv
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk).mpr hcloser)
/-- Under zero-mean Gaussian measurement noise (`v ≠ 0`), when the sticking RK4 predictor (`M₂`)
has output innovation less than or equal to that of `M₁`,
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` selects
`Papers.arxiv_2204_12269.stickingEmbeddedObserverStep`. -/
theorem iwpBayesSwitchedNOLStep_gaussian_of_closer_sticking {v : NNReal} (hv : v ≠ 0)
    {Mk uk yk : ℝ} {xHatPrev : Fin 3 → ℝ}
    (hcloser : |yk - iwpStickingRK4Step θSt a d₁ Ta xHatPrev Mk 0 0| ≤
      |yk - iwpNonStickingRK4Step θ₁ θ₂ a d₁ d₂ rC rS w20 Ta xHatPrev Mk 0 0|) :
    iwpBayesSwitchedNOLStep (ProbabilityTheory.gaussianPDFReal 0 v)
        θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ Mk uk yk xHatPrev =
      stickingEmbeddedObserverStep θSt a d₁ Ta Kd₂ yk xHatPrev := by
  have hle : iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 v)
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk ≤ 1 := by
    by_contra! hlt
    linarith [(one_lt_iwpModelBayesFactor_gaussian_iff hv
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Mk xHatPrev yk).mp hlt]
  exact iwpBayesSwitchedNOLStep_of_le_one (ProbabilityTheory.gaussianPDFReal 0 v)
    θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ hle
end BayesCoupledNOL

/-- Closed-form estimation error propagation across any `k`-step window where
`1 < Papers.arxiv_2204_12269.iwpModelBayesFactor` holds at every step along
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep`. -/
theorem iwpBayesSwitchedNOLStep_error_of_nonSticking_regime {pV : ℝ → ℝ}
    {θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ}
    {Kd₁ : Matrix (Fin 3) (Fin 1) ℝ} {Kd₂ : Matrix (Fin 2) (Fin 1) ℝ}
    {M u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ x j +
      sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ
        nonStickingOutputInjection θ₁ θ₂ a (u j) (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = iwpBayesSwitchedNOLStep pV
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ (M j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k,
      1 < iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta (M j) (xHat j) (x j 0)) :
    x k - xHat k = ((sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta -
      Kd₁ * nonStickingOutputC) ^ k) *ᵥ (x 0 - xHat 0) :=
  switchedLinearErrorObserver_error_of_nonSticking_regime hx (fun j hj ↦ (hxHat j hj).trans
    (iwpBayesSwitchedNOLStep_def pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂
      (M j) (u j) (x j 0) (xHat j))) hK
/-- Finite-step dead-beat exact state recovery in `k ≥ 3` steps along
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` whenever
`1 < Papers.arxiv_2204_12269.iwpModelBayesFactor` holds on `j < k`. -/
theorem iwpBayesSwitchedNOLStep_deadBeat_nonSticking {pV : ℝ → ℝ}
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (θSt a d₁ : ℝ) {d₂ : ℝ} (hd₂ : 0 < d₂)
    (rC rS w20 : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0) (Kd₂ : Matrix (Fin 2) (Fin 1) ℝ)
    {M u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hx : ∀ j < k, x (j + 1) = sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ x j +
      sampledInputMatrix (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta *ᵥ
        nonStickingOutputInjection θ₁ θ₂ a (u j) (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta
      (ackermannDeadBeatGain (d := 2)
        (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta) nonStickingOutputC)
      Kd₂ (M j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k,
      1 < iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta (M j) (xHat j) (x j 0)) :
    xHat k = x k ∧ x k - xHat k = 0 :=
  switchedLinearErrorObserver_deadBeat_nonSticking hθ₁ hθ₂ θSt a d₁ hd₂ hTa Kd₂ hk hx
    (fun j hj ↦ (hxHat j hj).trans (iwpBayesSwitchedNOLStep_def pV
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta _ Kd₂ (M j) (u j) (x j 0) (xHat j))) hK
/-- Closed-form planar estimation error propagation across any `k`-step window where
`Papers.arxiv_2204_12269.iwpModelBayesFactor ≤ 1` holds at every step along
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep`. -/
theorem iwpBayesSwitchedNOLStep_planar_error_of_stiction_regime {pV : ℝ → ℝ}
    {θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta : ℝ}
    {Kd₁ : Matrix (Fin 3) (Fin 1) ℝ} {Kd₂ : Matrix (Fin 2) (Fin 1) ℝ}
    {M u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ}
    (hx_planar : ∀ j < k, ![x (j + 1) 0, x (j + 1) 1] =
      sampledTransition (stickingLinearA θSt d₁) Ta *ᵥ ![x j 0, x j 1] +
        sampledInputMatrix (stickingLinearA θSt d₁) Ta *ᵥ stickingOutputInjection θSt a (x j 0))
    (hxHat : ∀ j < k, xHat (j + 1) = iwpBayesSwitchedNOLStep pV
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂ (M j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k,
      iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta (M j) (xHat j) (x j 0) ≤ 1) :
    ![x k 0, x k 1] - ![xHat k 0, xHat k 1] = ((sampledTransition (stickingLinearA θSt d₁) Ta -
      Kd₂ * stickingOutputC) ^ k) *ᵥ (![x 0 0, x 0 1] - ![xHat 0 0, xHat 0 1]) :=
  switchedLinearErrorObserver_planar_error_of_stiction_regime hx_planar (fun j hj ↦
    (hxHat j hj).trans (iwpBayesSwitchedNOLStep_def pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ Kd₂
      (M j) (u j) (x j 0) (xHat j))) hK
/-- Finite-step dead-beat exact 3D state recovery in `k ≥ 2` steps along
`Papers.arxiv_2204_12269.iwpBayesSwitchedNOLStep` whenever
`Papers.arxiv_2204_12269.iwpModelBayesFactor ≤ 1` holds on `j < k` (`Ta ≠ 0`). -/
theorem iwpBayesSwitchedNOLStep_deadBeat_stiction {pV : ℝ → ℝ}
    (θ₁ θ₂ θSt a d₁ d₂ rC rS w20 : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0) (Kd₁ : Matrix (Fin 3) (Fin 1) ℝ)
    {M u : ℕ → ℝ} {x xHat : ℕ → Fin 3 → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hx_planar : ∀ j < k, ![x (j + 1) 0, x (j + 1) 1] =
      sampledTransition (stickingLinearA θSt d₁) Ta *ᵥ ![x j 0, x j 1] +
        sampledInputMatrix (stickingLinearA θSt d₁) Ta *ᵥ stickingOutputInjection θSt a (x j 0))
    (hx_wheel : ∀ j < k, x (j + 1) 2 = 0)
    (hxHat : ∀ j < k, xHat (j + 1) = iwpBayesSwitchedNOLStep pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁
      (ackermannDeadBeatGain (d := 1)
        (sampledTransition (stickingLinearA θSt d₁) Ta) stickingOutputC)
      (M j) (u j) (x j 0) (xHat j))
    (hK : ∀ j < k,
      iwpModelBayesFactor pV θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta (M j) (xHat j) (x j 0) ≤ 1) :
    xHat k = x k ∧ x k - xHat k = 0 :=
  switchedLinearErrorObserver_deadBeat_stiction θ₁ θ₂ θSt a d₁ d₂ hTa Kd₁ hk hx_planar hx_wheel
    (fun j hj ↦ (hxHat j hj).trans (iwpBayesSwitchedNOLStep_def pV
      θ₁ θ₂ θSt a d₁ d₂ rC rS w20 Ta Kd₁ _ (M j) (u j) (x j 0) (xHat j))) hK

end SwitchedObservers

/-! ### 4. Switched Nonlinear Observer with Passive Error Dynamics ($\mathrm{NO}_{\mathrm{P}}$) -/

section SwitchedNOP

/-- Continuous-time non-sticking port-Hamiltonian passive observer vector field ($M_1$) on
`Fin 3 → ℝ` in generalized momentum coordinates `xpHat = ![φ̂₁, p̂₁, p̂₂]`, wrapping
`Papers.arxiv_2204_12269.phObserverField`. -/
noncomputable def nonStickingPassiveObserverField (θ₁ θ₂ a d₁ d₂ α β u y : ℝ)
    (xpHat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
    (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α y xpHat) ![u]
    (nonStickingObserverDamping α β y xpHat) xpHat
theorem nonStickingPassiveObserverField_def (θ₁ θ₂ a d₁ d₂ α β u y : ℝ) :
    nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y = fun xpHat ↦
      phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
        (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α y xpHat) ![u]
        (nonStickingObserverDamping α β y xpHat) xpHat := rfl
@[simp, grind =] theorem nonStickingPassiveObserverField_apply (θ₁ θ₂ a d₁ d₂ α β u y : ℝ)
    (xpHat : Fin 3 → ℝ) : nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y xpHat =
      phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂) iwpPHInputMatrix
        (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α y xpHat) ![u]
        (nonStickingObserverDamping α β y xpHat) xpHat := rfl
/-- Planar sticking port-Hamiltonian passive observer vector field ($M_2$) embedded into
`Fin 3 → ℝ` with zero derivative in the locked wheel momentum coordinate (`xpHat 2`). -/
noncomputable def stickingEmbeddedPassiveObserverField (θSt a d₁ α β y : ℝ)
    (xpHat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let zpHat := phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
    (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θSt a)
    (stickingOutputComp a α y ![xpHat 0, xpHat 1]) (0 : Fin 0 → ℝ)
    (stickingObserverDamping α β y ![xpHat 0, xpHat 1]) ![xpHat 0, xpHat 1]
  ![zpHat 0, zpHat 1, 0]
theorem stickingEmbeddedPassiveObserverField_def (θSt a d₁ α β y : ℝ) :
    stickingEmbeddedPassiveObserverField θSt a d₁ α β y = fun xpHat ↦
      let zpHat := phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
        (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θSt a)
        (stickingOutputComp a α y ![xpHat 0, xpHat 1]) (0 : Fin 0 → ℝ)
        (stickingObserverDamping α β y ![xpHat 0, xpHat 1]) ![xpHat 0, xpHat 1]
      ![zpHat 0, zpHat 1, 0] := rfl
@[simp, grind =] theorem stickingEmbeddedPassiveObserverField_apply (θSt a d₁ α β y : ℝ)
    (xpHat : Fin 3 → ℝ) : stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat =
      let zpHat := phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
        (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θSt a)
        (stickingOutputComp a α y ![xpHat 0, xpHat 1]) (0 : Fin 0 → ℝ)
        (stickingObserverDamping α β y ![xpHat 0, xpHat 1]) ![xpHat 0, xpHat 1]
      ![zpHat 0, zpHat 1, 0] := rfl
@[simp, grind =] theorem stickingEmbeddedPassiveObserverField_two (θSt a d₁ α β y : ℝ)
    (xpHat : Fin 3 → ℝ) : stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat 2 = 0 := rfl
/-- Switched continuous-time port-Hamiltonian passive observer vector field
($\mathrm{NO}_{\mathrm{P}}$) on `Fin 3 → ℝ`, selecting via
`Papers.arxiv_2204_12269.selectModelByBayesFactor` between
`Papers.arxiv_2204_12269.nonStickingPassiveObserverField` ($M_1$) and
`Papers.arxiv_2204_12269.stickingEmbeddedPassiveObserverField` ($M_2$). -/
noncomputable def switchedPassiveObserverField (θ₁ θ₂ θSt a d₁ d₂ α β K u y : ℝ)
    (xpHat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  selectModelByBayesFactor K (nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y xpHat)
    (stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat)
theorem switchedPassiveObserverField_def (θ₁ θ₂ θSt a d₁ d₂ α β K u y : ℝ) :
    switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β K u y = fun xpHat ↦
      selectModelByBayesFactor K (nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y xpHat)
        (stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat) := rfl
@[simp, grind =] theorem switchedPassiveObserverField_apply (θ₁ θ₂ θSt a d₁ d₂ α β K u y : ℝ)
    (xpHat : Fin 3 → ℝ) : switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β K u y xpHat =
      if 1 < K then nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y xpHat
      else stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat := rfl
/-- When `1 < K`, `Papers.arxiv_2204_12269.switchedPassiveObserverField` selects
`Papers.arxiv_2204_12269.nonStickingPassiveObserverField`. -/
theorem switchedPassiveObserverField_of_one_lt
    (θ₁ θ₂ θSt a d₁ d₂ α β : ℝ) {K : ℝ} (hK : 1 < K) (u y : ℝ) (xpHat : Fin 3 → ℝ) :
    switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β K u y xpHat =
      nonStickingPassiveObserverField θ₁ θ₂ a d₁ d₂ α β u y xpHat := by
  rw [switchedPassiveObserverField_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hK h)]
/-- When `K ≤ 1`, `Papers.arxiv_2204_12269.switchedPassiveObserverField` selects
`Papers.arxiv_2204_12269.stickingEmbeddedPassiveObserverField`. -/
theorem switchedPassiveObserverField_of_le_one
    (θ₁ θ₂ θSt a d₁ d₂ α β : ℝ) {K : ℝ} (hK : K ≤ 1) (u y : ℝ) (xpHat : Fin 3 → ℝ) :
    switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β K u y xpHat =
      stickingEmbeddedPassiveObserverField θSt a d₁ α β y xpHat := by
  rw [switchedPassiveObserverField_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hK))]

/-- **Uniform exponential convergence of the switched passive observer ($\mathrm{NO}_{\mathrm{P}}$)
in the non-sticking regime** (`∀ s, 1 < K s`) in generalized momentum coordinates `xp - xpHat`. -/
theorem exists_exp_decay_switchedPassiveObserver_nonSticking_regime
    {α β θ₁ θ₂ d₁ d₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (θSt a : ℝ) (K u : ℝ → ℝ) (xp xpHat : ℝ → Fin 3 → ℝ),
        (∀ s, HasDerivAt xp (phVectorField iwpPHInterconnection
          (iwpPHDissipation d₁ d₂) iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a)
          (xp s) ![u s]) s) →
        (∀ s, HasDerivAt xpHat (switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β
          (K s) (u s) (xp s 0) (xpHat s)) s) →
        (∀ s, 1 < K s) →
        ‖xp t - xpHat t‖ ≤ C * Real.exp (-γ * t) * ‖xp 0 - xpHat 0‖ := by
  obtain ⟨C, γ, hC, hγ, hdecay⟩ :=
    exists_exp_decay_nonStickingPassiveObserver hα hβ hθ₁ hθ₂ hd₁ hd₂
  refine ⟨C, γ, hC, hγ, fun t ht θSt a K u xp xpHat hxp hxpHat hK ↦
    hdecay t ht a (fun s ↦ ![u s]) xp xpHat hxp fun s ↦ (hxpHat s).congr_deriv ?_⟩
  rw [switchedPassiveObserverField_of_one_lt θ₁ θ₂ θSt a d₁ d₂ α β (hK s),
    nonStickingPassiveObserverField_apply]

/-- **Uniform exponential convergence of the switched passive observer ($\mathrm{NO}_{\mathrm{P}}$)
in the non-sticking regime** (`∀ s, 1 < K s`) pulled back to velocity coordinates
$[\varphi_1, \omega_1, \omega_2]^T$ via `Papers.arxiv_2204_12269.iwpMomentumEquiv`. -/
theorem exists_exp_decay_switchedPassiveObserver_nonSticking_regime_vel
    {α β θ₁ θ₂ d₁ d₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (θSt a : ℝ) (K M Ms : ℝ → ℝ) (x xpHat : ℝ → Fin 3 → ℝ),
        (∀ s, HasDerivAt x (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ (M s) (Ms s) (x s)) s) →
        (∀ s, HasDerivAt xpHat (switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β
          (K s) (M s - Ms s) (x s 0) (xpHat s)) s) →
        (∀ s, 1 < K s) →
        let xHat := fun s ↦ (iwpMomentumEquiv hθ₁.ne' hθ₂.ne').symm (xpHat s)
        ‖x t - xHat t‖ ≤ C * Real.exp (-γ * t) * ‖x 0 - xHat 0‖ := by
  obtain ⟨C, γ, hC, hγ, hdecay⟩ :=
    exists_exp_decay_nonStickingPassiveObserver_vel hα hβ hθ₁ hθ₂ hd₁ hd₂
  refine ⟨C, γ, hC, hγ, fun t ht θSt a K M Ms x xpHat hx hxpHat hK ↦
    hdecay t ht a M Ms x xpHat hx fun s ↦ (hxpHat s).congr_deriv ?_⟩
  rw [switchedPassiveObserverField_of_one_lt θ₁ θ₂ θSt a d₁ d₂ α β (hK s),
    nonStickingPassiveObserverField_apply]

private lemma hasDerivAt_planar_stickingEmbedded_of_le_one
    {θ₁ θ₂ θSt a d₁ d₂ α β : ℝ} {K u y : ℝ → ℝ} {xpHat : ℝ → Fin 3 → ℝ}
    (hxpHat : ∀ s, HasDerivAt xpHat
      (switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β (K s) (u s) (y s) (xpHat s)) s)
    (hK : ∀ s, K s ≤ 1) :
    (∀ s, HasDerivAt (fun τ ↦ ![xpHat τ 0, xpHat τ 1])
      (phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
        (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θSt a)
        (stickingOutputComp a α (y s) ![xpHat s 0, xpHat s 1]) (0 : Fin 0 → ℝ)
        (stickingObserverDamping α β (y s) ![xpHat s 0, xpHat s 1]) ![xpHat s 0, xpHat s 1]) s) ∧
      ∀ t : ℝ, xpHat t 2 = xpHat 0 2 := by
  have hpi : ∀ s, ∀ i : Fin 3, HasDerivAt (fun τ ↦ xpHat τ i)
      (stickingEmbeddedPassiveObserverField θSt a d₁ α β (y s) (xpHat s) i) s := fun s ↦
    hasDerivAt_pi.mp ((hxpHat s).congr_deriv
      (switchedPassiveObserverField_of_le_one θ₁ θ₂ θSt a d₁ d₂ α β (hK s) (u s) (y s) (xpHat s)))
  refine ⟨fun s ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i; exacts [hpi s 0, hpi s 1]
  · exact is_const_of_deriv_eq_zero (fun s ↦ (hpi s 2).differentiableAt)
      (fun s ↦ (hpi s 2).deriv) t 0

/-- **Uniform exponential convergence of the switched passive observer ($\mathrm{NO}_{\mathrm{P}}$)
in the stiction regime** (`∀ s, K s ≤ 1`) in generalized momentum coordinates, certifying both
exponential decay of the planar error `![xp t 0, xp t 1] - ![xpHat t 0, xpHat t 1]` and invariance
`xpHat t 2 = xpHat 0 2` of the wheel momentum estimate. -/
theorem exists_exp_decay_switchedPassiveObserver_stiction_regime
    {α β θSt d₁ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθSt : 0 < θSt) (hd₁ : 0 ≤ d₁) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (θ₁ θ₂ a d₂ : ℝ) (K u : ℝ → ℝ) (xp xpHat : ℝ → Fin 3 → ℝ),
        (∀ s, HasDerivAt (fun τ ↦ ![xp τ 0, xp τ 1])
          (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
            (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θSt a)
            ![xp s 0, xp s 1] 0) s) →
        (∀ s, HasDerivAt xpHat (switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β
          (K s) (u s) (xp s 0) (xpHat s)) s) →
        (∀ s, K s ≤ 1) →
        ‖![xp t 0, xp t 1] - ![xpHat t 0, xpHat t 1]‖ ≤
            C * Real.exp (-γ * t) * ‖![xp 0 0, xp 0 1] - ![xpHat 0 0, xpHat 0 1]‖ ∧
          xpHat t 2 = xpHat 0 2 := by
  obtain ⟨C, γ, hC, hγ, hdecay⟩ := exists_exp_decay_stickingPassiveObserver hα hβ hθSt hd₁
  refine ⟨C, γ, hC, hγ, fun t ht θ₁ θ₂ a d₂ K u xp xpHat hxp hxpHat hK ↦ ?_⟩
  obtain ⟨hzpHat, hconst2⟩ := hasDerivAt_planar_stickingEmbedded_of_le_one hxpHat hK
  exact ⟨hdecay t ht a (fun _ ↦ 0) (fun s ↦ ![xp s 0, xp s 1]) (fun s ↦ ![xpHat s 0, xpHat s 1])
    hxp hzpHat, hconst2 t⟩

/-- **Uniform exponential convergence of the switched passive observer ($\mathrm{NO}_{\mathrm{P}}$)
in the stiction regime** (`∀ s, K s ≤ 1`) pulled back to planar velocity coordinates via
`Papers.arxiv_2204_12269.stickingMomentumEquiv`, certifying exponential decay of the planar
velocity error together with invariance of the wheel momentum estimate `xpHat t 2 = xpHat 0 2` and
plant wheel velocity `x t 2 = x 0 2`. -/
theorem exists_exp_decay_switchedPassiveObserver_stiction_regime_vel
    {α β θSt d₁ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθSt : 0 < θSt) (hd₁ : 0 ≤ d₁) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (θ₁ θ₂ a d₂ : ℝ) (K u : ℝ → ℝ) (x xpHat : ℝ → Fin 3 → ℝ),
        (∀ s, HasDerivAt x (adherentVectorField θSt a d₁ (x s)) s) →
        (∀ s, HasDerivAt xpHat (switchedPassiveObserverField θ₁ θ₂ θSt a d₁ d₂ α β
          (K s) (u s) (x s 0) (xpHat s)) s) →
        (∀ s, K s ≤ 1) →
        let zHat := fun s ↦ (stickingMomentumEquiv hθSt.ne').symm ![xpHat s 0, xpHat s 1]
        ‖![x t 0, x t 1] - zHat t‖ ≤
            C * Real.exp (-γ * t) * ‖![x 0 0, x 0 1] - zHat 0‖ ∧
          xpHat t 2 = xpHat 0 2 ∧ x t 2 = x 0 2 := by
  obtain ⟨C, γ, hC, hγ, hdecay⟩ := exists_exp_decay_stickingPassiveObserver_vel hα hβ hθSt hd₁
  refine ⟨C, γ, hC, hγ, fun t ht θ₁ θ₂ a d₂ K u x xpHat hx hxpHat hK ↦ ?_⟩
  obtain ⟨hzpHat, hconst2⟩ := hasDerivAt_planar_stickingEmbedded_of_le_one hxpHat hK
  have hx_planar : ∀ s, HasDerivAt (fun τ ↦ ![x τ 0, x τ 1])
      (stickingReducedVectorField θSt a d₁ ![x s 0, x s 1]) s := fun s ↦ by
    have hpi := hasDerivAt_pi.mp (hx s)
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [hpi 0, hpi 1]
  exact ⟨hdecay t ht a (fun _ ↦ 0) (fun s ↦ ![x s 0, x s 1]) (fun s ↦ ![xpHat s 0, xpHat s 1])
    hx_planar hzpHat, hconst2 t, is_const_of_deriv_eq_zero
      (fun s ↦ ((hasDerivAt_pi.mp (hx s)) 2).differentiableAt)
      (fun s ↦ ((hasDerivAt_pi.mp (hx s)) 2).deriv) t 0⟩

end SwitchedNOP

end Papers.arxiv_2204_12269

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

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2204_12269.LagrangianAndFriction

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Nonlinear Observer with Linear Error Dynamics for the Inertia Wheel Pendulum

Formalization of the Krener–Isidori output-injection decomposition, continuous-time and
sampled-data nonlinear observers with linear error dynamics ($\mathrm{NO}_{\mathrm{L}}$), Kalman
observability, closed-form pole placement, Routh–Hurwitz stabilization, zero-order-hold
discretization with integral defect, unconditional real-spectrum sampled-data observability, dual
Kalman discrete algebraic Riccati design, Ackermann dead-beat observer gains, and laboratory
demonstrator benchmarks for L. Ecker, K. Schlacher, and M. Schöberl, *Observer Design for an
Inertia Wheel Pendulum with Static Friction* (`arXiv:2204.12269v1`).

## Main declarations

- **Output-injection decomposition**: `Papers.arxiv_2204_12269.nonStickingLinearA`,
  `Papers.arxiv_2204_12269.nonStickingOutputC`,
  `Papers.arxiv_2204_12269.nonStickingOutputInjection`,
  `Papers.arxiv_2204_12269.nonAdherentVectorField_eq_linear_add_outputInjection`,
  `Papers.arxiv_2204_12269.stickingLinearA`, `Papers.arxiv_2204_12269.stickingOutputC`,
  `Papers.arxiv_2204_12269.stickingOutputInjection`,
  `Papers.arxiv_2204_12269.stickingReducedVectorField_eq_linear_add_outputInjection`.
- **Continuous-time observer and error ODE**:
  `Papers.arxiv_2204_12269.outputInjectionObserverField`,
  `Papers.arxiv_2204_12269.sub_outputInjectionObserverField`,
  `Papers.arxiv_2204_12269.hasDerivAt_outputInjection_error`,
  `Papers.arxiv_2204_12269.exists_exp_decay_outputInjection_error`,
  `Papers.arxiv_2204_12269.tendsto_outputInjection_error_atTop_zero`.
- **Observability, pole placement, and Hurwitz stabilization**:
  `Papers.arxiv_2204_12269.isObservable_stickingLinearA`,
  `Papers.arxiv_2204_12269.isObservable_nonStickingLinearA_iff`,
  `Papers.arxiv_2204_12269.not_isObservable_nonStickingLinearA_zero_damping`,
  `Papers.arxiv_2204_12269.isObservable_nonStickingLinearA`,
  `Papers.arxiv_2204_12269.stickingPolePlacementGain`,
  `Papers.arxiv_2204_12269.charpoly_stickingLinearA_sub_polePlacement`,
  `Papers.arxiv_2204_12269.isHurwitzStable_stickingLinearA_sub_polePlacement_iff`,
  `Papers.arxiv_2204_12269.exists_hurwitz_gain_sticking`,
  `Papers.arxiv_2204_12269.nonStickingPolePlacementGain`,
  `Papers.arxiv_2204_12269.charpoly_nonStickingLinearA_sub_polePlacement`,
  `Papers.arxiv_2204_12269.isHurwitzStable_nonStickingLinearA_sub_polePlacement_iff`,
  `Papers.arxiv_2204_12269.exists_hurwitz_gain_nonSticking`.
- **Sampled-data discretization, real-spectrum observability, DARE, and dead-beat observer**:
  `Papers.arxiv_2204_12269.sampledTransition`, `Papers.arxiv_2204_12269.sampledInputMatrix`,
  `Papers.arxiv_2204_12269.sampled_trajectory_eq_of_const_outputInjection`,
  `Papers.arxiv_2204_12269.sampled_trajectory_eq_add_discretization_defect`,
  `Papers.arxiv_2204_12269.discreteOutputInjectionObserverStep`,
  `Papers.arxiv_2204_12269.discreteOutputInjection_error_succ`,
  `Papers.arxiv_2204_12269.discreteOutputInjection_error_eq_pow`,
  `Papers.arxiv_2204_12269.tendsto_discreteOutputInjection_error_atTop_zero`,
  `Papers.arxiv_2204_12269.sampled_error_eq_add_discretization_defect`,
  `Papers.arxiv_2204_12269.im_eq_zero_of_eigenvector_stickingLinearA`,
  `Papers.arxiv_2204_12269.im_eq_zero_of_eigenvector_nonStickingLinearA`,
  `Papers.arxiv_2204_12269.isObservable_sampledTransition_of_real_eigenvalues`,
  `Papers.arxiv_2204_12269.isObservable_sampled_sticking`,
  `Papers.arxiv_2204_12269.isObservable_sampled_nonSticking`,
  `Papers.arxiv_2204_12269.exists_schur_gain_sampled_sticking`,
  `Papers.arxiv_2204_12269.exists_schur_gain_sampled_nonSticking`,
  `Papers.arxiv_2204_12269.existsUnique_dualKalman_isStabilizingDARE`,
  `Papers.arxiv_2204_12269.isSchurStable_sub_dualKalmanGain`,
  `Papers.arxiv_2204_12269.existsUnique_dualKalman_sampled_sticking`,
  `Papers.arxiv_2204_12269.existsUnique_dualKalman_sampled_nonSticking`,
  `Papers.arxiv_2204_12269.ackermannDeadBeatGain`,
  `Papers.arxiv_2204_12269.pow_sub_ackermannDeadBeatGain_eq_zero`,
  `Papers.arxiv_2204_12269.singularDualRiccatiCov`,
  `Papers.arxiv_2204_12269.posDef_singularDualRiccatiCov`,
  `Papers.arxiv_2204_12269.exists_posDef_singularDualDARE_ackermannDeadBeatGain`,
  `Papers.arxiv_2204_12269.exists_posDef_singularDualDARE_sampled_sticking`,
  `Papers.arxiv_2204_12269.exists_posDef_singularDualDARE_sampled_nonSticking`,
  `Papers.arxiv_2204_12269.exists_deadBeat_gain_of_isObservable_fin_two`,
  `Papers.arxiv_2204_12269.exists_deadBeat_gain_of_isObservable_fin_three`,
  `Papers.arxiv_2204_12269.isObservable_sampled_sticking_lab`,
  `Papers.arxiv_2204_12269.isObservable_sampled_nonSticking_lab`,
  `Papers.arxiv_2204_12269.exists_deadBeat_gain_sampled_sticking_lab`,
  `Papers.arxiv_2204_12269.exists_deadBeat_gain_sampled_nonSticking_lab`.

## Source correspondence

- `ifacconf.tex`, Section 3.2: output-injection splittings, continuous and
  sampled-data observers, ZOH matrices $(A_d, G_d)$ and discretization defect, continuous and
  sampled-data observability, and Hurwitz/Schur stabilization.
- `ifacconf.tex`, Section 4.1 and
  Section 4.2: dual Kalman stabilizing DARE, $R = 0$ singular dual Kalman DARE to Ackermann
  dead-beat observer equivalence, and laboratory demonstrator benchmarks at $T_a = 5\,\mathrm{ms}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Filter MeasureTheory Matrix Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Output-Injection Decomposition of Non-Sticking and Sticking Dynamics -/

section OutputInjectionDecomposition

/-- Linear state matrix $A$ in the 3D non-sticking output-injection splitting. -/
noncomputable def nonStickingLinearA (θ₁ θ₂ d₁ d₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 1 => -d₁ / θ₁ | 1, 2 => d₂ / θ₁
    | 2, 1 => d₁ / θ₁ | 2, 2 => -d₂ / iwpReducedInertia θ₁ θ₂ | _, _ => 0
theorem nonStickingLinearA_def (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1 | 1, 1 => -d₁ / θ₁ | 1, 2 => d₂ / θ₁
      | 2, 1 => d₁ / θ₁ | 2, 2 => -d₂ / iwpReducedInertia θ₁ θ₂ | _, _ => 0 := rfl
@[simp, grind =] theorem nonStickingLinearA_zero_zero (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 0 0 = 0 := rfl
@[simp, grind =] theorem nonStickingLinearA_zero_one (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 0 1 = 1 := rfl
@[simp, grind =] theorem nonStickingLinearA_zero_two (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 0 2 = 0 := rfl
@[simp, grind =] theorem nonStickingLinearA_one_zero (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 1 0 = 0 := rfl
@[simp, grind =] theorem nonStickingLinearA_one_one (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 1 1 = -d₁ / θ₁ := rfl
@[simp, grind =] theorem nonStickingLinearA_one_two (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 1 2 = d₂ / θ₁ := rfl
@[simp, grind =] theorem nonStickingLinearA_two_zero (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 2 0 = 0 := rfl
@[simp, grind =] theorem nonStickingLinearA_two_one (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 2 1 = d₁ / θ₁ := rfl
@[simp, grind =] theorem nonStickingLinearA_two_two (θ₁ θ₂ d₁ d₂ : ℝ) :
    nonStickingLinearA θ₁ θ₂ d₁ d₂ 2 2 = -d₂ / iwpReducedInertia θ₁ θ₂ := rfl

/-- Pendulum-angle measurement matrix $C = [1, 0, 0]$ for the non-sticking state. -/
def nonStickingOutputC : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
theorem nonStickingOutputC_def :
    nonStickingOutputC = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem nonStickingOutputC_apply (i : Fin 1) (j : Fin 3) :
    nonStickingOutputC i j = if j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem nonStickingOutputC_mulVec_apply (x : Fin 3 → ℝ) (i : Fin 1) :
    (nonStickingOutputC *ᵥ x) i = x 0 := by simp [Matrix.mulVec, dotProduct]

/-- Nonlinear output-injection vector $\alpha(u, y)$ of the 3D non-sticking subsystem. -/
noncomputable def nonStickingOutputInjection (θ₁ θ₂ a u y : ℝ) : Fin 3 → ℝ :=
  ![0, (a / θ₁) * Real.sin y - u / θ₁, -(a / θ₁) * Real.sin y + u / iwpReducedInertia θ₁ θ₂]
theorem nonStickingOutputInjection_def (θ₁ θ₂ a u y : ℝ) :
    nonStickingOutputInjection θ₁ θ₂ a u y = ![0, (a / θ₁) * Real.sin y - u / θ₁,
      -(a / θ₁) * Real.sin y + u / iwpReducedInertia θ₁ θ₂] := rfl
@[simp, grind =] theorem nonStickingOutputInjection_zero (θ₁ θ₂ a u y : ℝ) :
    nonStickingOutputInjection θ₁ θ₂ a u y 0 = 0 := rfl
@[simp, grind =] theorem nonStickingOutputInjection_one (θ₁ θ₂ a u y : ℝ) :
    nonStickingOutputInjection θ₁ θ₂ a u y 1 = (a / θ₁) * Real.sin y - u / θ₁ := rfl
@[simp, grind =] theorem nonStickingOutputInjection_two (θ₁ θ₂ a u y : ℝ) :
    nonStickingOutputInjection θ₁ θ₂ a u y 2 =
      -(a / θ₁) * Real.sin y + u / iwpReducedInertia θ₁ θ₂ := rfl

/-- **Non-sticking output-injection splitting** of
`Papers.arxiv_2204_12269.nonAdherentVectorField`. -/
theorem nonAdherentVectorField_eq_linear_add_outputInjection
    (θ₁ θ₂ a d₁ d₂ M Ms : ℝ) (x : Fin 3 → ℝ) : nonAdherentVectorField θ₁ θ₂ a d₁ d₂ M Ms x =
      nonStickingLinearA θ₁ θ₂ d₁ d₂ *ᵥ x + nonStickingOutputInjection θ₁ θ₂ a (M - Ms) (x 0) := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      nonAdherentVectorField_zero, nonAdherentVectorField_one, nonAdherentVectorField_two,
      nonStickingOutputInjection_zero, nonStickingOutputInjection_one,
      nonStickingOutputInjection_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      nonStickingLinearA_zero_zero, nonStickingLinearA_zero_one, nonStickingLinearA_zero_two,
      nonStickingLinearA_one_zero, nonStickingLinearA_one_one, nonStickingLinearA_one_two,
      nonStickingLinearA_two_zero, nonStickingLinearA_two_one, nonStickingLinearA_two_two] <;> ring

/-- Linear state matrix $A$ in the planar sticking output-injection splitting. -/
noncomputable def stickingLinearA (θ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 1 => -d₁ / θ | _, _ => 0
theorem stickingLinearA_def (θ d₁ : ℝ) : stickingLinearA θ d₁ =
    Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 1 => -d₁ / θ | _, _ => 0 := rfl
@[simp, grind =] theorem stickingLinearA_zero_zero (θ d₁ : ℝ) : stickingLinearA θ d₁ 0 0 = 0 := rfl
@[simp, grind =] theorem stickingLinearA_zero_one (θ d₁ : ℝ) : stickingLinearA θ d₁ 0 1 = 1 := rfl
@[simp, grind =] theorem stickingLinearA_one_zero (θ d₁ : ℝ) : stickingLinearA θ d₁ 1 0 = 0 := rfl
@[simp, grind =] theorem stickingLinearA_one_one (θ d₁ : ℝ) :
    stickingLinearA θ d₁ 1 1 = -d₁ / θ := rfl

/-- Pendulum-angle measurement matrix $C = [1, 0]$ for the planar sticking state. -/
def stickingOutputC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
theorem stickingOutputC_def : stickingOutputC = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem stickingOutputC_apply (i : Fin 1) (j : Fin 2) :
    stickingOutputC i j = if j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem stickingOutputC_mulVec_apply (x : Fin 2 → ℝ) (i : Fin 1) :
    (stickingOutputC *ᵥ x) i = x 0 := by simp [Matrix.mulVec, dotProduct]

/-- Nonlinear output-injection vector $\alpha(y) = [0, \frac{a}{\theta}\sin y]^T$. -/
noncomputable def stickingOutputInjection (θ a y : ℝ) : Fin 2 → ℝ := ![0, (a / θ) * Real.sin y]
theorem stickingOutputInjection_def (θ a y : ℝ) :
    stickingOutputInjection θ a y = ![0, (a / θ) * Real.sin y] := rfl
@[simp, grind =] theorem stickingOutputInjection_zero (θ a y : ℝ) :
    stickingOutputInjection θ a y 0 = 0 := rfl
@[simp, grind =] theorem stickingOutputInjection_one (θ a y : ℝ) :
    stickingOutputInjection θ a y 1 = (a / θ) * Real.sin y := rfl

/-- **Sticking output-injection splitting** of
`Papers.arxiv_2204_12269.stickingReducedVectorField`. -/
theorem stickingReducedVectorField_eq_linear_add_outputInjection (θ a d₁ : ℝ) (x : Fin 2 → ℝ) :
    stickingReducedVectorField θ a d₁ x =
      stickingLinearA θ d₁ *ᵥ x + stickingOutputInjection θ a (x 0) := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, stickingReducedVectorField_zero,
      stickingReducedVectorField_one, stickingOutputInjection_zero, stickingOutputInjection_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, stickingLinearA_zero_zero,
      stickingLinearA_zero_one, stickingLinearA_one_zero, stickingLinearA_one_one] <;> ring

end OutputInjectionDecomposition

/-! ### 2. Continuous-Time Nonlinear Observer and Linear Error Dynamics -/

section ContinuousObserver

/-- Continuous-time nonlinear output-injection observer vector field
$A \hat{x} + \alpha + K (y - C \hat{x})$ on `n → ℝ` for state matrix `A`, output matrix `C`,
observer gain `K`, output-injection vector `αTerm`, measurement `y`, and state estimate `xHat`. -/
def outputInjectionObserverField {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (K : Matrix n p ℝ) (αTerm : n → ℝ) (y : p → ℝ) (xHat : n → ℝ) : n → ℝ :=
  A *ᵥ xHat + αTerm + K *ᵥ (y - C *ᵥ xHat)
theorem outputInjectionObserverField_def {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (K : Matrix n p ℝ) (αTerm : n → ℝ) (y : p → ℝ) (xHat : n → ℝ) :
    outputInjectionObserverField A C K αTerm y xHat =
      A *ᵥ xHat + αTerm + K *ᵥ (y - C *ᵥ xHat) := rfl
@[simp, grind =] theorem outputInjectionObserverField_apply {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix n p ℝ)
    (αTerm : n → ℝ) (y : p → ℝ) (xHat : n → ℝ) (i : n) :
    outputInjectionObserverField A C K αTerm y xHat i =
      (A *ᵥ xHat) i + αTerm i + (K *ᵥ (y - C *ᵥ xHat)) i := rfl

/-- Exact algebraic cancellation of the output-injection vector `αTerm` between the plant vector
`A *ᵥ x + αTerm` and `Papers.arxiv_2204_12269.outputInjectionObserverField` evaluated at
$y = C x$. -/
theorem sub_outputInjectionObserverField {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix n p ℝ) (αTerm x xHat : n → ℝ) :
    (A *ᵥ x + αTerm) - outputInjectionObserverField A C K αTerm (C *ᵥ x) xHat =
      (A - K * C) *ᵥ (x - xHat) := by
  simp only [outputInjectionObserverField_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]; abel

/-- Along a plant trajectory `x` satisfying $\dot{x}(t) = A x(t) + \alpha(u(t), C x(t))$ and an
observer trajectory `xHat` driven by `Papers.arxiv_2204_12269.outputInjectionObserverField` at
$y = C x(t)$, the estimation error $e = x - \hat{x}$ satisfies the linear ODE
$\dot{e}(t) = (A - K C) e(t)$. -/
theorem hasDerivAt_outputInjection_error {n p U : Type*} [Fintype n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {K : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℝ → U} {x xHat : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + α (u t) (C *ᵥ x t)) t)
    (hxHat : HasDerivAt xHat
      (outputInjectionObserverField A C K (α (u t) (C *ᵥ x t)) (C *ᵥ x t) (xHat t)) t) :
    HasDerivAt (fun s ↦ x s - xHat s) ((A - K * C) *ᵥ (x t - xHat t)) t :=
  (hx.sub hxHat).congr_deriv (sub_outputInjectionObserverField A C K _ (x t) (xHat t))

/-- **Exponential convergence of the continuous-time output-injection observer** on $[0, \infty)$
whenever $A - K C$ is Hurwitz stable. -/
theorem exists_exp_decay_outputInjection_error {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {K : Matrix n p ℝ} (hH : (A - K * C).IsHurwitzStable) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ {U : Type*} (α : U → (p → ℝ) → (n → ℝ)) (u : ℝ → U) (x xHat : ℝ → n → ℝ),
        (∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt x (A *ᵥ x s + α (u s) (C *ᵥ x s)) s) →
        (∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt xHat
          (outputInjectionObserverField A C K (α (u s) (C *ᵥ x s)) (C *ᵥ x s) (xHat s)) s) →
        ‖x t - xHat t‖ ≤ M * Real.exp (-γ * t) * ‖x 0 - xHat 0‖ := by
  obtain ⟨M, γ, hM, hγ, hdecay⟩ := hH.exists_exp_decay
  refine ⟨M, γ, hM, hγ, fun t ht U α u x xHat hx hxHat ↦ ?_⟩
  let eGlob : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (s • (A - K * C)) *ᵥ (x 0 - xHat 0)
  have he_on : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ x τ - xHat τ) ((A - K * C) *ᵥ (x s - xHat s)) s :=
    fun s hs ↦ hasDerivAt_outputInjection_error (hx s hs) (hxHat s hs)
  have het : x t - xHat t = eGlob t := by
    simpa only [sub_zero, eGlob] using Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero ht
      (fun s hs ↦ (he_on s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ he_on s hs.1.le) t ⟨ht, le_rfl⟩
  have heGlob_deriv : ∀ s, HasDerivAt eGlob ((A - K * C) *ᵥ eGlob s) s := fun s ↦ by
    simpa only [eGlob, Matrix.mulVec_mulVec] using
      Matrix.hasDerivAt_exp_smul_mulVec (A - K * C) (x 0 - xHat 0) s
  simpa only [het, eGlob, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
    hdecay t ht eGlob heGlob_deriv

/-- **Asymptotic convergence of the continuous-time output-injection observer** on $[0, \infty)$. -/
theorem tendsto_outputInjection_error_atTop_zero {n p U : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {K : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℝ → U} {x xHat : ℝ → n → ℝ} (hH : (A - K * C).IsHurwitzStable)
    (hx : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt x (A *ᵥ x s + α (u s) (C *ᵥ x s)) s)
    (hxHat : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt xHat
      (outputInjectionObserverField A C K (α (u s) (C *ᵥ x s)) (C *ᵥ x s) (xHat s)) s) :
    Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0) := by
  obtain ⟨M, γ, _, hγ, hdecay⟩ := exists_exp_decay_outputInjection_error hH
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ M * Real.exp (-γ * t) * ‖x 0 - xHat 0‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay t ht α u x xHat hx hxHat
  · have harg : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp harg).const_mul M).mul_const ‖x 0 - xHat 0‖

end ContinuousObserver

/-! ### 3. Continuous-Time Kalman Observability, Pole Placement, and Hurwitz Stabilization -/

section ContinuousObservabilityAndPolePlacement

/-- **Unconditional observability of `(stickingLinearA θ d₁, stickingOutputC)`**. -/
theorem isObservable_stickingLinearA (θ d₁ : ℝ) :
    (stickingLinearA θ d₁).IsObservable stickingOutputC := by
  rw [Matrix.isObservable_iff_forall_fin]; intro v hv
  have h0 := congrFun (hv ⟨0, by decide⟩) 0; have h1 := congrFun (hv ⟨1, by decide⟩) 0
  simp only [pow_zero, Matrix.mul_one, pow_one, ← Matrix.mulVec_mulVec,
    stickingOutputC_mulVec_apply, Pi.zero_apply] at h0 h1
  have hv1 : v 1 = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stickingLinearA_zero_zero,
      stickingLinearA_zero_one, zero_mul, one_mul, zero_add] using h1
  ext i; fin_cases i; exacts [h0, hv1]

/-- **Necessary and sufficient observability criterion for `nonStickingLinearA`**:
`(nonStickingLinearA θ₁ θ₂ d₁ d₂, nonStickingOutputC)` is observable iff $d_2 / \theta_1 \ne 0$. -/
theorem isObservable_nonStickingLinearA_iff {θ₁ θ₂ d₁ d₂ : ℝ} :
    (nonStickingLinearA θ₁ θ₂ d₁ d₂).IsObservable nonStickingOutputC ↔ d₂ / θ₁ ≠ 0 := by
  rw [Matrix.isObservable_iff_forall_fin]; constructor
  · intro hobs hd0; let v : Fin 3 → ℝ := ![0, 0, 1]
    have hv_zero : nonStickingLinearA θ₁ θ₂ d₁ d₂ *ᵥ v = 0 := by
      have hrc : -d₂ / iwpReducedInertia θ₁ θ₂ = 0 := by
        rcases div_eq_zero_iff.mp hd0 with rfl | rfl
        · simp
        · rw [iwpReducedInertia_def]; simp
      ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd0, hrc]
    have hv_ker : ∀ k : Fin (Fintype.card (Fin 3)),
        (nonStickingOutputC * nonStickingLinearA θ₁ θ₂ d₁ d₂ ^ (k : ℕ)) *ᵥ v = 0 := by
      rintro ⟨k, _⟩; cases k with
      | zero => ext i; fin_cases i; simp [v]
      | succ _ => rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_zero,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
    have h2 := congrFun (hobs v hv_ker) 2; norm_num [v] at h2
  · intro hd v hv
    have h0 := congrFun (hv ⟨0, by decide⟩) 0; have h1 := congrFun (hv ⟨1, by decide⟩) 0
    have h2 := congrFun (hv ⟨2, by decide⟩) 0
    simp only [pow_zero, Matrix.mul_one, pow_one, sq, ← Matrix.mulVec_mulVec,
      nonStickingOutputC_mulVec_apply, Pi.zero_apply] at h0 h1 h2
    have hv1 : v 1 = 0 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nonStickingLinearA_zero_zero,
        nonStickingLinearA_zero_one, nonStickingLinearA_zero_two, zero_mul, one_mul, add_zero,
        zero_add] using h1
    have hrow1 : (nonStickingLinearA θ₁ θ₂ d₁ d₂ *ᵥ v) 1 = (d₂ / θ₁) * v 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1]
    have h2' : (nonStickingLinearA θ₁ θ₂ d₁ d₂ *ᵥ v) 1 = 0 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nonStickingLinearA_zero_zero,
        nonStickingLinearA_zero_one, nonStickingLinearA_zero_two, zero_mul, one_mul, add_zero,
        zero_add] using h2
    ext i; fin_cases i; exacts [h0, hv1, (mul_eq_zero.mp (hrow1 ▸ h2')).resolve_left hd]

/-- When wheel viscous damping vanishes (`d₂ = 0`), the wheel-spin vector `![0, 0, 1]` lies in the
kernels of both `nonStickingLinearA θ₁ θ₂ d₁ 0` and `nonStickingOutputC`, witnessing failure of
Kalman observability. -/
theorem not_isObservable_nonStickingLinearA_zero_damping (θ₁ θ₂ d₁ : ℝ) :
    ![0, 0, (1 : ℝ)] ≠ 0 ∧ nonStickingLinearA θ₁ θ₂ d₁ 0 *ᵥ ![0, 0, 1] = 0 ∧
      nonStickingOutputC *ᵥ ![0, 0, 1] = 0 ∧
      ¬ (nonStickingLinearA θ₁ θ₂ d₁ 0).IsObservable nonStickingOutputC := by
  refine ⟨fun h ↦ by have := congrFun h 2; norm_num at this, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i; simp
  · rw [isObservable_nonStickingLinearA_iff]; simp

/-- **Kalman observability of the non-sticking linear subsystem** for $\theta_1 > 0, d_2 > 0$. -/
theorem isObservable_nonStickingLinearA {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (θ₂ d₁ : ℝ) {d₂ : ℝ}
    (hd₂ : 0 < d₂) : (nonStickingLinearA θ₁ θ₂ d₁ d₂).IsObservable nonStickingOutputC :=
  isObservable_nonStickingLinearA_iff.mpr (div_pos hd₂ hθ₁).ne'

/-- Closed-form observer gain assigning $X^2 + c_1 X + c_0$ to the planar sticking error matrix. -/
noncomputable def stickingPolePlacementGain (θ d₁ c₁ c₀ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => c₁ - d₁ / θ | 1 => c₀ - (c₁ - d₁ / θ) * (d₁ / θ)
theorem stickingPolePlacementGain_def (θ d₁ c₁ c₀ : ℝ) :
    stickingPolePlacementGain θ d₁ c₁ c₀ = Matrix.of fun i _ ↦
      match i with | 0 => c₁ - d₁ / θ | 1 => c₀ - (c₁ - d₁ / θ) * (d₁ / θ) := rfl
@[simp, grind =] theorem stickingPolePlacementGain_zero (θ d₁ c₁ c₀ : ℝ) (j : Fin 1) :
    stickingPolePlacementGain θ d₁ c₁ c₀ 0 j = c₁ - d₁ / θ := rfl
@[simp, grind =] theorem stickingPolePlacementGain_one (θ d₁ c₁ c₀ : ℝ) (j : Fin 1) :
    stickingPolePlacementGain θ d₁ c₁ c₀ 1 j = c₀ - (c₁ - d₁ / θ) * (d₁ / θ) := rfl

/-- For all `θ, d₁, c₁, c₀ : ℝ`, `Papers.arxiv_2204_12269.stickingPolePlacementGain` assigns
the quadratic characteristic polynomial $X^2 + c_1 X + c_0$ to the planar sticking error matrix. -/
theorem charpoly_stickingLinearA_sub_polePlacement (θ d₁ c₁ c₀ : ℝ) :
    (stickingLinearA θ d₁ - stickingPolePlacementGain θ d₁ c₁ c₀ * stickingOutputC).charpoly =
      X ^ 2 + C c₁ * X + C c₀ := by
  let M := stickingLinearA θ d₁ - stickingPolePlacementGain θ d₁ c₁ c₀ * stickingOutputC
  change M.charpoly = _; rw [Matrix.charpoly, Matrix.det_fin_two]
  have h00 : M 0 0 = -(c₁ - d₁ / θ) := by simp [M, Matrix.mul_apply]
  have h01 : M 0 1 = 1 := by simp [M, Matrix.mul_apply]
  have h10 : M 1 0 = -(c₀ - (c₁ - d₁ / θ) * (d₁ / θ)) := by simp [M, Matrix.mul_apply]
  have h11 : M 1 1 = -(d₁ / θ) := by simp [M, Matrix.mul_apply, neg_div]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    h00, h01, h10, h11, map_neg, map_sub, map_mul, map_one]; ring

/-- Hurwitz stability characterization of the pole-placed planar sticking error matrix. -/
theorem isHurwitzStable_stickingLinearA_sub_polePlacement_iff (θ d₁ c₁ c₀ : ℝ) :
    (stickingLinearA θ d₁ -
        stickingPolePlacementGain θ d₁ c₁ c₀ * stickingOutputC).IsHurwitzStable ↔
      0 < c₁ ∧ 0 < c₀ := by
  let M := stickingLinearA θ d₁ - stickingPolePlacementGain θ d₁ c₁ c₀ * stickingOutputC
  change M.IsHurwitzStable ↔ _; rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : M.trace = -c₁ := by rw [Matrix.trace_fin_two]; simp [M, Matrix.mul_apply]; ring
  have hdet : M.det = c₀ := by rw [Matrix.det_fin_two]; simp [M, Matrix.mul_apply]; ring
  rw [htr, hdet, neg_lt_zero]

/-- **Existence of a Hurwitz-stabilizing continuous-time observer gain for the sticking model**. -/
theorem exists_hurwitz_gain_sticking (θ d₁ : ℝ) :
    ∃ K : Matrix (Fin 2) (Fin 1) ℝ,
      (stickingLinearA θ d₁ - K * stickingOutputC).IsHurwitzStable :=
  ⟨stickingPolePlacementGain θ d₁ 2 1,
    (isHurwitzStable_stickingLinearA_sub_polePlacement_iff θ d₁ 2 1).mpr ⟨by norm_num, by norm_num⟩⟩

/-- Closed-form observer gain assigning $X^3 + c_2 X^2 + c_1 X + c_0$ to the 3D error matrix. -/
noncomputable def nonStickingPolePlacementGain (θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ : ℝ) :
    Matrix (Fin 3) (Fin 1) ℝ :=
  let α₁ := d₁ / θ₁; let β₁ := d₂ / θ₁; let βc := d₂ / iwpReducedInertia θ₁ θ₂
  let k₀ := c₂ - (α₁ + βc); let k₁ := c₁ - k₀ * (α₁ + βc) - α₁ * (βc - β₁)
  Matrix.of fun i _ ↦
    match i with | 0 => k₀ | 1 => k₁ | 2 => (c₀ - k₀ * α₁ * (βc - β₁) - k₁ * βc) / β₁
theorem nonStickingPolePlacementGain_def (θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ : ℝ) :
    nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ =
      let α₁ := d₁ / θ₁; let β₁ := d₂ / θ₁; let βc := d₂ / iwpReducedInertia θ₁ θ₂
      let k₀ := c₂ - (α₁ + βc); let k₁ := c₁ - k₀ * (α₁ + βc) - α₁ * (βc - β₁)
      Matrix.of fun i _ ↦
        match i with | 0 => k₀ | 1 => k₁ | 2 => (c₀ - k₀ * α₁ * (βc - β₁) - k₁ * βc) / β₁ := rfl
@[simp, grind =] theorem nonStickingPolePlacementGain_zero
    (θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ : ℝ) (j : Fin 1) :
    nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ 0 j =
      c₂ - (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂) := rfl
@[simp, grind =] theorem nonStickingPolePlacementGain_one
    (θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ : ℝ) (j : Fin 1) :
    nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ 1 j =
      c₁ - (c₂ - (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂)) *
        (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂) -
        (d₁ / θ₁) * (d₂ / iwpReducedInertia θ₁ θ₂ - d₂ / θ₁) := rfl
@[simp, grind =] theorem nonStickingPolePlacementGain_two
    (θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ : ℝ) (j : Fin 1) :
    nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ 2 j =
      (c₀ - (c₂ - (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂)) * (d₁ / θ₁) *
          (d₂ / iwpReducedInertia θ₁ θ₂ - d₂ / θ₁) -
        (c₁ - (c₂ - (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂)) *
            (d₁ / θ₁ + d₂ / iwpReducedInertia θ₁ θ₂) -
          (d₁ / θ₁) * (d₂ / iwpReducedInertia θ₁ θ₂ - d₂ / θ₁)) *
          (d₂ / iwpReducedInertia θ₁ θ₂)) / (d₂ / θ₁) := rfl

/-- **Exact cubic pole placement for the non-sticking observer** whenever $d_2 / \theta_1 \ne 0$. -/
theorem charpoly_nonStickingLinearA_sub_polePlacement {θ₁ d₂ : ℝ} (θ₂ d₁ c₂ c₁ c₀ : ℝ)
    (hobs : d₂ / θ₁ ≠ 0) : (nonStickingLinearA θ₁ θ₂ d₁ d₂ -
      nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ * nonStickingOutputC).charpoly =
      X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
  let M := nonStickingLinearA θ₁ θ₂ d₁ d₂ -
    nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ * nonStickingOutputC
  change M.charpoly = _
  have hc1 : (1 : Fin 3) ≠ 0 := by decide
  have hc2 : (2 : Fin 3) ≠ 0 := by decide
  have htr : M.trace = -c₂ := by
    rw [Matrix.trace_fin_three]; simp [M, Matrix.mul_apply, hc1, hc2]; ring
  have hm2 : M.principalMinorSum 2 = c₁ := by
    rw [Matrix.principalMinorSum_two_fin_three]; simp [M, Matrix.mul_apply, hc1, hc2]; ring
  have hdet : M.det = -c₀ := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      nonStickingLinearA_zero_zero, nonStickingLinearA_zero_one, nonStickingLinearA_zero_two,
      nonStickingLinearA_one_zero, nonStickingLinearA_one_one, nonStickingLinearA_one_two,
      nonStickingLinearA_two_zero, nonStickingLinearA_two_one, nonStickingLinearA_two_two,
      nonStickingPolePlacementGain_zero, nonStickingPolePlacementGain_one,
      nonStickingPolePlacementGain_two, nonStickingOutputC_apply, ↓reduceIte, hc1, hc2,
      mul_one, mul_zero]
    set α₁ := d₁ / θ₁; set β₁ := d₂ / θ₁; set βc := d₂ / iwpReducedInertia θ₁ θ₂
    have hmul := div_mul_cancel₀ (c₀ - (c₂ - (α₁ + βc)) * α₁ * (βc - β₁) -
      (c₁ - (c₂ - (α₁ + βc)) * (α₁ + βc) - α₁ * (βc - β₁)) * βc) hobs
    linear_combination -hmul
  rw [Matrix.charpoly_fin_three, htr, hm2, hdet, map_neg, map_neg]; ring

/-- Cubic Routh–Hurwitz characterization for the pole-placed non-sticking error matrix. -/
theorem isHurwitzStable_nonStickingLinearA_sub_polePlacement_iff {θ₁ d₂ : ℝ}
    (θ₂ d₁ c₂ c₁ c₀ : ℝ) (hobs : d₂ / θ₁ ≠ 0) : (nonStickingLinearA θ₁ θ₂ d₁ d₂ -
      nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ c₂ c₁ c₀ * nonStickingOutputC).IsHurwitzStable ↔
      0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ ∧ c₀ < c₂ * c₁ :=
  Matrix.isHurwitzStable_fin_three_iff_of_charpoly
    (charpoly_nonStickingLinearA_sub_polePlacement θ₂ d₁ c₂ c₁ c₀ hobs)

/-- **Existence of a Hurwitz-stabilizing continuous-time observer gain** for $\theta_1, d_2 > 0$. -/
theorem exists_hurwitz_gain_nonSticking {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (θ₂ d₁ : ℝ) {d₂ : ℝ}
    (hd₂ : 0 < d₂) : ∃ K : Matrix (Fin 3) (Fin 1) ℝ,
      (nonStickingLinearA θ₁ θ₂ d₁ d₂ - K * nonStickingOutputC).IsHurwitzStable :=
  ⟨nonStickingPolePlacementGain θ₁ θ₂ d₁ d₂ 3 3 1,
    (isHurwitzStable_nonStickingLinearA_sub_polePlacement_iff θ₂ d₁ 3 3 1
      (div_pos hd₂ hθ₁).ne').mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end ContinuousObservabilityAndPolePlacement

/-! ### 4. Sampled-Data Discretization, ZOH Exactness, and Discretization Defect -/

section SampledDataDiscretization

/-- Sampled-data transition matrix $A_d = e^{A T_a}$ over sampling period $T_a$. -/
noncomputable def sampledTransition {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Ta : ℝ) : Matrix n n ℝ := NormedSpace.exp (Ta • A)
theorem sampledTransition_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (Ta : ℝ) : sampledTransition A Ta = NormedSpace.exp (Ta • A) := rfl
@[simp, grind =] theorem sampledTransition_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : sampledTransition A 0 = 1 := by simp [sampledTransition_def]
/-- One-parameter semigroup law $e^{(s + t) A} = e^{s A} e^{t A}$ for
`Papers.arxiv_2204_12269.sampledTransition` over any finite index type `n` and times `s,
  t : ℝ`. -/
theorem sampledTransition_add {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (s t : ℝ) : sampledTransition A (s + t) = sampledTransition A s * sampledTransition A t := by
  rw [sampledTransition_def, sampledTransition_def, sampledTransition_def, add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

/-- Sampled-data zero-order-hold input matrix $G_d = \int_0^{T_a} e^{A \tau}\,\mathrm{d}\tau$. -/
noncomputable def sampledInputMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Ta : ℝ) : Matrix n n ℝ := ∫ τ in (0 : ℝ)..Ta, NormedSpace.exp (τ • A)
theorem sampledInputMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (Ta : ℝ) : sampledInputMatrix A Ta = ∫ τ in (0 : ℝ)..Ta, NormedSpace.exp (τ • A) := rfl
@[simp, grind =] theorem sampledInputMatrix_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : sampledInputMatrix A 0 = 0 := by simp [sampledInputMatrix_def]

private lemma continuous_exp_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Entrywise evaluation of `Papers.arxiv_2204_12269.sampledInputMatrix`. -/
@[simp, grind =] theorem sampledInputMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Ta : ℝ) (i j : n) :
    sampledInputMatrix A Ta i j = ∫ τ in (0 : ℝ)..Ta, NormedSpace.exp (τ • A) i j := by
  let ev : Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  change ev (sampledInputMatrix A Ta) = _; rw [sampledInputMatrix_def,
    ← ev.intervalIntegral_comp_comm ((continuous_exp_smul_real A).intervalIntegrable 0 Ta)]; rfl

/-- Action of `sampledInputMatrix A Ta` on a vector `v : n → ℝ`. -/
theorem sampledInputMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Ta : ℝ) (v : n → ℝ) :
    sampledInputMatrix A Ta *ᵥ v = ∫ τ in (0 : ℝ)..Ta, NormedSpace.exp (τ • A) *ᵥ v := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    ({ toFun := fun M ↦ M *ᵥ v, map_add' := fun X Y ↦ Matrix.add_mulVec X Y v,
       map_smul' := fun c X ↦ Matrix.smul_mulVec c X v } :
      Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
  change L (sampledInputMatrix A Ta) = _; rw [sampledInputMatrix_def,
    ← L.intervalIntegral_comp_comm ((continuous_exp_smul_real A).intervalIntegrable 0 Ta)]; rfl

/-- Change-of-variables identity rewriting `sampledInputMatrix A Ta *ᵥ v` as the shifted
variation-of-constants integral $\int_{t_k}^{t_k + T_a} e^{(t_k + T_a - s) A} v\,\mathrm{d}s$. -/
theorem sampledInputMatrix_mulVec_eq_shifted_integral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (tk Ta : ℝ) (v : n → ℝ) : sampledInputMatrix A Ta *ᵥ v =
      ∫ s in tk..(tk + Ta), NormedSpace.exp ((tk + Ta - s) • A) *ᵥ v := by
  rw [sampledInputMatrix_mulVec]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ v) (tk + Ta) (a := tk) (b := tk + Ta)
  rw [show tk + Ta - (tk + Ta) = (0 : ℝ) by ring, show tk + Ta - tk = Ta by ring] at hsub
  exact hsub.symm

/-- For a continuous trajectory `x` on `[tk, tk + Ta]` (`0 ≤ Ta`) satisfying
$\dot{x}(s) = A x(s) + \alpha(u(s), y(s))$ with constant $\alpha(u(s), y(s)) = \alpha_0$ on
`(tk, tk + Ta)`, the state at `tk + Ta` equals the exact zero-order-hold transition
`sampledTransition A Ta *ᵥ x tk + sampledInputMatrix A Ta *ᵥ α₀`. -/
theorem sampled_trajectory_eq_of_const_outputInjection {n U Y : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α : U → Y → (n → ℝ)} {u : ℝ → U} {y : ℝ → Y}
    {x : ℝ → n → ℝ} {α₀ : n → ℝ} {tk Ta : ℝ}
    (hTa : 0 ≤ Ta) (hx_cont : ContinuousOn x (Set.Icc tk (tk + Ta)))
    (hderiv : ∀ s ∈ Set.Ioo tk (tk + Ta), HasDerivAt x (A *ᵥ x s + α (u s) (y s)) s)
    (hconst : ∀ s ∈ Set.Ioo tk (tk + Ta), α (u s) (y s) = α₀) :
    x (tk + Ta) = sampledTransition A Ta *ᵥ x tk + sampledInputMatrix A Ta *ᵥ α₀ := by
  have hle : tk ≤ tk + Ta := by linarith
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hle hx_cont
    (intervalIntegrable_const (c := α₀))
    (fun s hs ↦ by simpa only [hconst s hs] using hderiv s hs) (tk + Ta) ⟨hle, le_rfl⟩
  rw [hvoc, Matrix.linearVariationOfConstants_def, show tk + Ta - tk = Ta by ring,
    ← sampledTransition_def, ← sampledInputMatrix_mulVec_eq_shifted_integral]

/-- For a continuous trajectory `x` on `[tk, tk + Ta]` (`0 ≤ Ta`) with interval-integrable output
injection `s ↦ α (u s) (y s)` satisfying $\dot{x}(s) = A x(s) + \alpha(u(s), y(s))$ on
`(tk, tk + Ta)`, `x (tk + Ta)` equals the zero-order-hold update at `α (u tk) (y tk)` plus the
integral defect $\int_{t_k}^{t_k + T_a} e^{(t_k + T_a - s) A} (\alpha(u(s), y(s)) -
\alpha(u(t_k), y(t_k)))\,\mathrm{d}s$. -/
theorem sampled_trajectory_eq_add_discretization_defect {n U Y : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {α : U → Y → (n → ℝ)} {u : ℝ → U} {y : ℝ → Y} {x : ℝ → n → ℝ} {tk Ta : ℝ}
    (hTa : 0 ≤ Ta) (hx_cont : ContinuousOn x (Set.Icc tk (tk + Ta)))
    (hα_int : IntervalIntegrable (fun s ↦ α (u s) (y s)) volume tk (tk + Ta))
    (hderiv : ∀ s ∈ Set.Ioo tk (tk + Ta), HasDerivAt x (A *ᵥ x s + α (u s) (y s)) s) :
    x (tk + Ta) = sampledTransition A Ta *ᵥ x tk + sampledInputMatrix A Ta *ᵥ α (u tk) (y tk) +
      ∫ s in tk..(tk + Ta),
        NormedSpace.exp ((tk + Ta - s) • A) *ᵥ (α (u s) (y s) - α (u tk) (y tk)) := by
  have hle : tk ≤ tk + Ta := by linarith
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hle hx_cont hα_int hderiv
    (tk + Ta) ⟨hle, le_rfl⟩
  rw [hvoc, Matrix.linearVariationOfConstants_def, show tk + Ta - tk = Ta by ring,
    ← sampledTransition_def, sampledInputMatrix_mulVec_eq_shifted_integral A tk Ta]
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((tk + Ta - s) • A) :=
    (continuous_exp_smul_real A).comp (continuous_const.sub continuous_id)
  have hint_mulVec : ∀ {f : ℝ → n → ℝ}, IntervalIntegrable f volume tk (tk + Ta) →
      IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((tk + Ta - s) • A) *ᵥ f s) volume tk (tk + Ta) := by
    intro f hf
    have heq : (fun s ↦ NormedSpace.exp ((tk + Ta - s) • A) *ᵥ f s) = ∑ i : n, ∑ j : n,
        fun s ↦ NormedSpace.exp ((tk + Ta - s) • A) i j • Pi.single i (f s j) := by
      ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq]; refine IntervalIntegrable.sum Finset.univ fun i _ ↦
      IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
    let Pj : (n → ℝ) →L[ℝ] (n → ℝ) := (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap
      |>.comp (ContinuousLinearMap.proj (R := ℝ) j)
    have hfij : IntervalIntegrable
        (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (f s j)) volume tk (tk + Ta) :=
      ⟨Pj.integrable_comp hf.1, Pj.integrable_comp hf.2⟩
    have hMij : Continuous fun s ↦ NormedSpace.exp ((tk + Ta - s) • A) i j := by fun_prop
    exact hfij.continuousOn_smul hMij.continuousOn
  have hsub_int : (∫ s in tk..(tk + Ta),
        NormedSpace.exp ((tk + Ta - s) • A) *ᵥ (α (u s) (y s) - α (u tk) (y tk))) =
      (∫ s in tk..(tk + Ta), NormedSpace.exp ((tk + Ta - s) • A) *ᵥ α (u s) (y s)) -
        ∫ s in tk..(tk + Ta), NormedSpace.exp ((tk + Ta - s) • A) *ᵥ α (u tk) (y tk) := by
    rw [← intervalIntegral.integral_sub (hint_mulVec hα_int) (hint_mulVec intervalIntegrable_const)]
    exact intervalIntegral.integral_congr fun s _ ↦ Matrix.mulVec_sub _ _ _
  rw [hsub_int]; abel

/-- Sampled-data nonlinear output-injection observer update
$A_d \hat{x}_k + G_d \alpha_k + K_d (y_k - C \hat{x}_k)$ on `n → ℝ` for discrete transition matrix
`Ad`, input matrix `Gd`, output matrix `C`, discrete observer gain `Kd`, output-injection vector
`αk`, measurement `yk`, and state estimate `xHatk`. -/
def discreteOutputInjectionObserverStep {n p : Type*} [Fintype n] [Fintype p]
    (Ad Gd : Matrix n n ℝ) (C : Matrix p n ℝ) (Kd : Matrix n p ℝ)
    (αk : n → ℝ) (yk : p → ℝ) (xHatk : n → ℝ) : n → ℝ :=
  Ad *ᵥ xHatk + Gd *ᵥ αk + Kd *ᵥ (yk - C *ᵥ xHatk)
theorem discreteOutputInjectionObserverStep_def {n p : Type*} [Fintype n] [Fintype p]
    (Ad Gd : Matrix n n ℝ) (C : Matrix p n ℝ) (Kd : Matrix n p ℝ)
    (αk : n → ℝ) (yk : p → ℝ) (xHatk : n → ℝ) :
    discreteOutputInjectionObserverStep Ad Gd C Kd αk yk xHatk =
      Ad *ᵥ xHatk + Gd *ᵥ αk + Kd *ᵥ (yk - C *ᵥ xHatk) := rfl
@[simp, grind =] theorem discreteOutputInjectionObserverStep_apply
    {n p : Type*} [Fintype n] [Fintype p] (Ad Gd : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Kd : Matrix n p ℝ) (αk : n → ℝ) (yk : p → ℝ) (xHatk : n → ℝ) (i : n) :
    discreteOutputInjectionObserverStep Ad Gd C Kd αk yk xHatk i =
      (Ad *ᵥ xHatk) i + (Gd *ᵥ αk) i + (Kd *ᵥ (yk - C *ᵥ xHatk)) i := rfl

/-- When the sampled-data plant evolves via $x_{k+1} = A_d x_k + G_d \alpha(u_k, C x_k)$ and the
observer updates via `Papers.arxiv_2204_12269.discreteOutputInjectionObserverStep` at
$y_k = C x_k$, the one-step estimation error $e_k = x_k - \hat{x}_k$ satisfies
$e_{k+1} = (A_d - K_d C) e_k$. -/
theorem discreteOutputInjection_error_succ {n p U : Type*} [Fintype n] [Fintype p]
    {Ad Gd : Matrix n n ℝ} {C : Matrix p n ℝ} {Kd : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℕ → U} {x xHat : ℕ → n → ℝ} {k : ℕ}
    (hx : x (k + 1) = Ad *ᵥ x k + Gd *ᵥ α (u k) (C *ᵥ x k))
    (hxHat : xHat (k + 1) =
      discreteOutputInjectionObserverStep Ad Gd C Kd (α (u k) (C *ᵥ x k)) (C *ᵥ x k) (xHat k)) :
    x (k + 1) - xHat (k + 1) = (Ad - Kd * C) *ᵥ (x k - xHat k) := by
  simp only [hx, hxHat, discreteOutputInjectionObserverStep_def, Matrix.sub_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

/-- Closed-form matrix-power identity $x_k - \hat{x}_k = (A_d - K_d C)^k (x_0 - \hat{x}_0)$ across
all `k : ℕ` for zero-order-hold plant and
`Papers.arxiv_2204_12269.discreteOutputInjectionObserverStep` trajectories. -/
theorem discreteOutputInjection_error_eq_pow {n p U : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {Ad Gd : Matrix n n ℝ} {C : Matrix p n ℝ} {Kd : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℕ → U} {x xHat : ℕ → n → ℝ}
    (hx : ∀ j : ℕ, x (j + 1) = Ad *ᵥ x j + Gd *ᵥ α (u j) (C *ᵥ x j))
    (hxHat : ∀ j : ℕ, xHat (j + 1) =
      discreteOutputInjectionObserverStep Ad Gd C Kd (α (u j) (C *ᵥ x j)) (C *ᵥ x j) (xHat j))
    (k : ℕ) : x k - xHat k = ((Ad - Kd * C) ^ k) *ᵥ (x 0 - xHat 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [discreteOutputInjection_error_succ (hx k) (hxHat k), ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- When `Ad - Kd * C` is Schur stable (`IsSchurStable`), the estimation error $x_k - \hat{x}_k$
between a zero-order-hold plant and
`Papers.arxiv_2204_12269.discreteOutputInjectionObserverStep` converges to `0` as
$k \to \infty$. -/
theorem tendsto_discreteOutputInjection_error_atTop_zero {n p U : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {Ad Gd : Matrix n n ℝ} {C : Matrix p n ℝ} {Kd : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℕ → U} {x xHat : ℕ → n → ℝ} (hS : (Ad - Kd * C).IsSchurStable)
    (hx : ∀ j : ℕ, x (j + 1) = Ad *ᵥ x j + Gd *ᵥ α (u j) (C *ᵥ x j))
    (hxHat : ∀ j : ℕ, xHat (j + 1) =
      discreteOutputInjectionObserverStep Ad Gd C Kd (α (u j) (C *ᵥ x j)) (C *ᵥ x j) (xHat j)) :
    Tendsto (fun k : ℕ ↦ x k - xHat k) atTop (𝓝 0) := by
  rw [funext (discreteOutputInjection_error_eq_pow hx hxHat)]
  have hcont : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ (x 0 - xHat 0) :=
    continuous_pi fun i ↦ by
      change Continuous fun M : Matrix n n ℝ ↦ ∑ j : n, M i j * (x 0 - xHat 0) j; fun_prop
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hS)

/-- One-step estimation error decomposition between a continuous-time plant on `[tk, tk + Ta]`
(`0 ≤ Ta`) and `Papers.arxiv_2204_12269.discreteOutputInjectionObserverStep`, separating the
linear error update `(sampledTransition A Ta - Kd * C) *ᵥ (x tk - xHatk)` from the integral
discretization defect of `s ↦ α (u s) (C *ᵥ x s)`. -/
theorem sampled_error_eq_add_discretization_defect {n p U : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Kd : Matrix n p ℝ}
    {α : U → (p → ℝ) → (n → ℝ)} {u : ℝ → U} {x : ℝ → n → ℝ} {xHatk : n → ℝ} {tk Ta : ℝ}
    (hTa : 0 ≤ Ta) (hx_cont : ContinuousOn x (Set.Icc tk (tk + Ta)))
    (hα_int : IntervalIntegrable (fun s ↦ α (u s) (C *ᵥ x s)) volume tk (tk + Ta))
    (hderiv : ∀ s ∈ Set.Ioo tk (tk + Ta), HasDerivAt x (A *ᵥ x s + α (u s) (C *ᵥ x s)) s) :
    x (tk + Ta) - discreteOutputInjectionObserverStep (sampledTransition A Ta)
          (sampledInputMatrix A Ta) C Kd (α (u tk) (C *ᵥ x tk)) (C *ᵥ x tk) xHatk =
      (sampledTransition A Ta - Kd * C) *ᵥ (x tk - xHatk) + ∫ s in tk..(tk + Ta),
        NormedSpace.exp ((tk + Ta - s) • A) *ᵥ (α (u s) (C *ᵥ x s) - α (u tk) (C *ᵥ x tk)) := by
  rw [sampled_trajectory_eq_add_discretization_defect hTa hx_cont hα_int hderiv]
  simp only [discreteOutputInjectionObserverStep_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]; abel

end SampledDataDiscretization

/-! ### 5. Real Spectrum and Unconditional Sampled-Data Observability for Every $T_a \ne 0$ -/

section RealSpectrumSampledObservability

/-- Every complex eigenvector eigenvalue $\mu \in \mathbb{C}$ of `stickingLinearA θ d₁` is real. -/
theorem im_eq_zero_of_eigenvector_stickingLinearA {θ d₁ : ℝ} {μ : ℂ} {v : Fin 2 → ℂ}
    (hv : v ≠ 0) (heig : ((stickingLinearA θ d₁).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    μ.im = 0 := by
  have h0 := congrFun heig 0; have h1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    stickingLinearA_zero_zero, stickingLinearA_zero_one, stickingLinearA_one_zero,
    stickingLinearA_one_one, map_zero, map_one, zero_mul, one_mul, zero_add, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  by_cases hv1 : v 1 = 0
  · rw [hv1] at h0; have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
    simp [(mul_eq_zero.mp h0.symm).resolve_right hv0]
  · rw [show μ = algebraMap ℝ ℂ (-d₁ / θ) from
      mul_right_cancel₀ hv1 (by simpa only [mul_comm] using h1.symm)]; exact Complex.ofReal_im _

/-- **Real spectrum of the non-sticking linear state matrix** for $\theta_1 > 0, \theta_2 > 0$. -/
theorem im_eq_zero_of_eigenvector_nonStickingLinearA {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (d₁ d₂ : ℝ) {μ : ℂ} {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (heig : ((nonStickingLinearA θ₁ θ₂ d₁ d₂).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) : μ.im = 0 := by
  have hrc : -d₂ / iwpReducedInertia θ₁ θ₂ = -d₂ / θ₁ - d₂ / θ₂ := by
    have hinv := one_div_iwpReducedInertia hθ₁.ne' hθ₂.ne' (add_pos hθ₁ hθ₂).ne'
    calc -d₂ / iwpReducedInertia θ₁ θ₂ = -d₂ * (1 / iwpReducedInertia θ₁ θ₂) := by ring
      _ = -d₂ * (1 / θ₁ + 1 / θ₂) := by rw [hinv]
      _ = -d₂ / θ₁ - d₂ / θ₂ := by ring
  have hr0 := congrFun heig 0; have hr1 := congrFun heig 1; have hr2 := congrFun heig 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    nonStickingLinearA_zero_zero, nonStickingLinearA_zero_one, nonStickingLinearA_zero_two,
    nonStickingLinearA_one_zero, nonStickingLinearA_one_one, nonStickingLinearA_one_two,
    nonStickingLinearA_two_zero, nonStickingLinearA_two_one, nonStickingLinearA_two_two,
    hrc, Complex.coe_algebraMap, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
    zero_add, add_zero, Pi.smul_apply, smul_eq_mul] at hr0 hr1 hr2
  by_cases hw : v 1 = 0 ∧ v 2 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> simp [hv0, hw.1, hw.2])
    rw [hw.1] at hr0; simp [(mul_eq_zero.mp hr0.symm).resolve_right hv0]
  · have hθ₁ℂ : (θ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₁.ne'
    have hθ₂ℂ : (θ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₂.ne'
    have eq1 : -(d₁ : ℂ) * v 1 + (d₂ : ℂ) * v 2 = μ * (θ₁ : ℂ) * v 1 := by
      have hmul := congrArg ((θ₁ : ℂ) * ·) hr1
      push_cast at hmul; field_simp [hθ₁ℂ] at hmul; linear_combination hmul
    have eq12 : -(d₂ : ℂ) * v 2 = μ * (θ₂ : ℂ) * (v 1 + v 2) := by
      have hadd : ((-((d₂ : ℝ) / θ₂) : ℝ) : ℂ) * v 2 = μ * (v 1 + v 2) := by
        push_cast at hr1 hr2 ⊢; linear_combination hr1 + hr2
      have hmul := congrArg ((θ₂ : ℂ) * ·) hadd
      push_cast at hmul; field_simp [hθ₂ℂ] at hmul; linear_combination hmul
    have eq_sum : -(d₁ : ℂ) * v 1 = μ * ((θ₁ : ℂ) * v 1 + (θ₂ : ℂ) * (v 1 + v 2)) := by
      linear_combination eq1 + eq12
    let E : ℝ := θ₁ * Complex.normSq (v 1) + θ₂ * Complex.normSq (v 1 + v 2)
    let D : ℝ := d₁ * Complex.normSq (v 1) + d₂ * Complex.normSq (v 2)
    have hE_pos : 0 < E := by
      by_cases hv1 : v 1 = 0
      · have hv2 : v 2 ≠ 0 := fun hv2 ↦ hw ⟨hv1, hv2⟩
        exact add_pos_of_nonneg_of_pos (mul_nonneg hθ₁.le (Complex.normSq_nonneg _))
          (mul_pos hθ₂ (Complex.normSq_pos.mpr (by rwa [hv1, zero_add])))
      · exact add_pos_of_pos_of_nonneg (mul_pos hθ₁ (Complex.normSq_pos.mpr hv1))
          (mul_nonneg hθ₂.le (Complex.normSq_nonneg _))
    have hbal : -((D : ℝ) : ℂ) = μ * (E : ℂ) := by
      dsimp only [D, E]; push_cast
      rw [← Complex.mul_conj (v 1), ← Complex.mul_conj (v 2), ← Complex.mul_conj (v 1 + v 2),
        map_add]
      linear_combination starRingEnd ℂ (v 1) * eq_sum + starRingEnd ℂ (v 2) * eq12
    have him := congrArg Complex.im hbal
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im, Complex.ofReal_re,
      mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hE_pos.ne'

private lemma hasSum_exp_mulVec_complex {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (w : n → ℂ) :
    HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((B ^ k) *ᵥ w)) (NormedSpace.exp B *ᵥ w) := by
  let L : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun X ↦ X *ᵥ w, map_add' := fun X Y ↦ Matrix.add_mulVec X Y w,
      map_smul' := fun s X ↦ Matrix.smul_mulVec s X w }
  have hLcont : Continuous L := continuous_pi fun i ↦ by
    change Continuous fun X : Matrix n n ℂ ↦ ∑ j : n, X i j * w j; fun_prop
  have hsum_mat : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • B ^ k) (NormedSpace.exp B) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) B).congr
      fun k ↦ NormedSpace.expSeries_apply_eq B k).hasSum
  refine (hsum_mat.map L.toAddMonoidHom hLcont).congr_fun fun k ↦ ?_
  ext i; simp [L, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma exp_smul_mulVec_of_eigenvector_complex {n : Type*} [Fintype n] [DecidableEq n]
    {Aℂ : Matrix n n ℂ} {η c : ℂ} {w : n → ℂ} (hw : Aℂ *ᵥ w = η • w) :
    NormedSpace.exp (c • Aℂ) *ᵥ w = Complex.exp (c * η) • w := by
  have hpow : ∀ k : ℕ, (c • Aℂ) ^ k *ᵥ w = ((c * η) ^ k) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hw,
        smul_smul, smul_smul]; congr 1; ring
  have hsum_vec := (hasSum_exp_mulVec_complex (c • Aℂ) w).congr_fun
    (g := fun k ↦ ((Nat.factorial k : ℝ)⁻¹ • (c * η) ^ k) • w) fun k ↦ by
      rw [hpow k]; ext i; simp [Complex.real_smul, mul_assoc]
  have hsum_scalar : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (c * η) ^ k)
      (Complex.exp (c * η)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (c * η)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq (c * η) k).hasSum
  exact hsum_vec.unique (hsum_scalar.smul_const w)

private lemma exp_smul_mulVec_of_sq_mulVec_eq_zero_complex {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {c : ℂ} {z : n → ℂ} (hM2 : (M ^ 2) *ᵥ z = 0) :
    NormedSpace.exp (c • M) *ᵥ z = z + c • (M *ᵥ z) := by
  have hpow_zero : ∀ k : ℕ, 2 ≤ k → (c • M) ^ k *ᵥ z = 0 := fun k hk ↦ by
    have hMk : M ^ k = M ^ (k - 2) * M ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [smul_pow, Matrix.smul_mulVec, hMk, ← Matrix.mulVec_mulVec, hM2, Matrix.mulVec_zero,
      smul_zero]
  have hfin : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (((c • M) ^ k) *ᵥ z))
      (∑ k ∈ Finset.range 2, (Nat.factorial k : ℝ)⁻¹ • (((c • M) ^ k) *ᵥ z)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [hpow_zero k (not_lt.mp (Finset.mem_range.not.mp hk)), smul_zero]
  rw [(hasSum_exp_mulVec_complex (c • M) z).unique hfin, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [Matrix.smul_mulVec]

/-- If `(A, C)` is observable (`A.IsObservable C`) and every complex eigenvector eigenvalue of `A`
has zero imaginary part, then `(sampledTransition A Ta, C)` remains observable for every nonzero
sampling period `Ta ≠ 0`. -/
theorem isObservable_sampledTransition_of_real_eigenvalues {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Ta : ℝ}
    (hobs : A.IsObservable C)
    (hreal : ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → μ.im = 0)
    (hTa : Ta ≠ 0) : (sampledTransition A Ta).IsObservable C := by
  rw [Matrix.isObservable_real_iff_pbh]; intro μ v hv heig
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let E : Matrix n n ℂ := NormedSpace.exp ((Ta : ℂ) • Aℂ)
  have hE_eq : (sampledTransition A Ta).map (algebraMap ℝ ℂ) = E := by
    rw [sampledTransition_def, Matrix.exp_map_ofReal]; congr 1; ext i j; simp [Aℂ]
  rw [hE_eq] at heig
  let W : Submodule ℂ (n → ℂ) :=
    { carrier := {w | E *ᵥ w = μ • w}, zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change E *ᵥ (x + y) = μ • (x + y); rw [mulVec_add, hx, hy, smul_add]
      smul_mem' := fun c {x} hx ↦ by
        change E *ᵥ (c • x) = μ • (c • x); rw [mulVec_smul, hx, smul_comm] }
  have hvW : v ∈ W := heig
  have : Nontrivial W := ⟨⟨0, W.zero_mem⟩, ⟨v, hvW⟩, fun h ↦ hv (congrArg Subtype.val h).symm⟩
  have hcomm_AE : E * Aℂ = Aℂ * E := (((Commute.refl Aℂ).smul_left (Ta : ℂ)).exp_left).eq
  have hW_inv : ∀ w ∈ W, Aℂ *ᵥ w ∈ W := fun w hw ↦ by
    change E *ᵥ (Aℂ *ᵥ w) = μ • (Aℂ *ᵥ w)
    rw [Matrix.mulVec_mulVec, hcomm_AE, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  let AW : Module.End ℂ W := Aℂ.mulVecLin.restrict hW_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue AW
  obtain ⟨⟨w₀, hw₀W⟩, hw₀_eig⟩ := hlam.exists_hasEigenvector
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_eig.2 (Subtype.ext h0)
  have hAw₀ : Aℂ *ᵥ w₀ = lam • w₀ := congrArg Subtype.val hw₀_eig.apply_eq_smul
  have hlam_im : lam.im = 0 := hreal lam w₀ hw₀_ne hAw₀
  have hμ_eq : μ = Complex.exp ((Ta : ℂ) * lam) := by
    have hexp_w₀ := exp_smul_mulVec_of_eigenvector_complex (c := (Ta : ℂ)) hAw₀
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw₀_ne
    have hcoord := congrFun (hw₀W.symm.trans hexp_w₀) i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord; exact mul_right_cancel₀ hi₀ hcoord
  let N : Module.End ℂ W := AW - algebraMap ℂ (Module.End ℂ W) lam
  have hN_zero_eig : ∀ (α : ℂ) (x : W), x ≠ 0 → N x = α • x → α = 0 := by
    intro α ⟨x, hxW⟩ hx_ne hNx
    have hx_val_ne : x ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
    have hAx : Aℂ *ᵥ x = (lam + α) • x := by
      have hsub : Aℂ *ᵥ x - lam • x = α • x := congrArg Subtype.val hNx
      rw [add_smul, ← hsub]; abel
    have h_im : (lam + α).im = 0 := hreal (lam + α) x hx_val_ne hAx
    have hexp_x := exp_smul_mulVec_of_eigenvector_complex (c := (Ta : ℂ)) hAx
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hx_val_ne
    have hcoord := congrFun (hxW.symm.trans hexp_x) i₁
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hexp_eq : Complex.exp ((Ta : ℂ) * (lam + α)) = Complex.exp ((Ta : ℂ) * lam) :=
      (mul_right_cancel₀ hi₁ hcoord).symm.trans hμ_eq
    have hre_exp : Real.exp (Ta * (lam + α).re) = Real.exp (Ta * lam.re) := by
      have hlam_re : (lam.re : ℂ) = lam := Complex.ext rfl hlam_im.symm
      have hsum_re : ((lam + α).re : ℂ) = lam + α := Complex.ext rfl h_im.symm
      apply Complex.ofReal_injective
      rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_mul,
        hsum_re, hlam_re]; exact hexp_eq
    have hre_eq : (lam + α).re = lam.re := mul_left_cancel₀ hTa (Real.exp_injective hre_exp)
    exact Complex.ext (by simp only [Complex.add_re, Complex.zero_re] at hre_eq ⊢; linarith)
      (by simp only [Complex.add_im, hlam_im, zero_add, Complex.zero_im] at h_im ⊢; exact h_im)
  have hNv : N ⟨v, hvW⟩ = 0 := by
    by_contra hNv_ne; let K : Submodule ℂ W := LinearMap.ker N
    have hK_ne : K ≠ ⊤ := fun htop ↦ hNv_ne <| LinearMap.mem_ker.mp <| by
      change (⟨v, hvW⟩ : W) ∈ K; rw [htop]; trivial
    have : Nontrivial (W ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hK_ne
    have hK_comap : K ≤ K.comap N := fun u hu ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker.mp hu, map_zero]
    obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue (Submodule.mapQ K K N hK_comap)
    obtain ⟨q, hq_eig⟩ := hβ.exists_hasEigenvector
    obtain ⟨⟨z, hzW⟩, rfl⟩ := Submodule.Quotient.mk_surjective K q
    have hNz_ne : N ⟨z, hzW⟩ ≠ 0 := fun h0 ↦ hq_eig.2 ((Submodule.Quotient.mk_eq_zero K).mpr h0)
    have hN2z_sub : N (N ⟨z, hzW⟩ - β • ⟨z, hzW⟩) = 0 := LinearMap.mem_ker.mp <|
      (Submodule.Quotient.mk_eq_zero K).mp (sub_eq_zero.mpr hq_eig.apply_eq_smul)
    have hN2z_eig : N (N ⟨z, hzW⟩) = β • N ⟨z, hzW⟩ := by
      rw [map_sub, map_smul] at hN2z_sub; exact sub_eq_zero.mp hN2z_sub
    have hN2z : N (N ⟨z, hzW⟩) = 0 := by
      rw [hN2z_eig, hN_zero_eig β (N ⟨z, hzW⟩) hNz_ne hN2z_eig, zero_smul]
    let M : Matrix n n ℂ := Aℂ - lam • (1 : Matrix n n ℂ)
    have hMz_eq : ∀ u : W, M *ᵥ u.1 = (N u).1 := fun u ↦ by
      change (Aℂ - lam • 1) *ᵥ u.1 = Aℂ *ᵥ u.1 - lam • u.1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hMz_ne : M *ᵥ z ≠ 0 := fun h0 ↦ hNz_ne (Subtype.ext (hMz_eq ⟨z, hzW⟩ ▸ h0))
    have hM2z : (M ^ 2) *ᵥ z = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, hMz_eq ⟨z, hzW⟩, hMz_eq (N ⟨z, hzW⟩)]
      exact congrArg Subtype.val hN2z
    have hsplit : (Ta : ℂ) • Aℂ = ((Ta : ℂ) * lam) • (1 : Matrix n n ℂ) + (Ta : ℂ) • M := by
      dsimp only [M]; rw [smul_sub, smul_smul]; abel
    have hcomm_M : Commute (((Ta : ℂ) * lam) • (1 : Matrix n n ℂ)) ((Ta : ℂ) • M) :=
      ((Commute.one_left M).smul_left ((Ta : ℂ) * lam)).smul_right (Ta : ℂ)
    have hexp_scalar :
        NormedSpace.exp (((Ta : ℂ) * lam) • (1 : Matrix n n ℂ)) *ᵥ (z + (Ta : ℂ) • (M *ᵥ z)) =
          Complex.exp ((Ta : ℂ) * lam) • (z + (Ta : ℂ) • (M *ᵥ z)) :=
      exp_smul_mulVec_of_eigenvector_complex (Aℂ := (1 : Matrix n n ℂ)) (η := 1)
        (c := (Ta : ℂ) * lam) (by simp) |>.trans (by rw [mul_one])
    have hEz : E *ᵥ z = μ • (z + (Ta : ℂ) • (M *ᵥ z)) := by
      dsimp only [E]; rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm_M, ← Matrix.mulVec_mulVec,
        exp_smul_mulVec_of_sq_mulVec_eq_zero_complex hM2z, hexp_scalar, ← hμ_eq]
    have hdiff : μ • ((Ta : ℂ) • (M *ᵥ z)) = 0 := by
      have heq := hzW.symm.trans hEz; rw [smul_add] at heq
      exact add_left_cancel (a := μ • z) (by simpa using heq.symm)
    have hTaMz : (Ta : ℂ) • (M *ᵥ z) = 0 :=
      (smul_eq_zero.mp hdiff).resolve_left (hμ_eq ▸ Complex.exp_ne_zero _)
    exact hMz_ne ((smul_eq_zero.mp hTaMz).resolve_left (Complex.ofReal_ne_zero.mpr hTa))
  exact Matrix.isObservable_real_iff_pbh.mp hobs lam v hv
    (sub_eq_zero.mp (congrArg Subtype.val hNv))

/-- **Unconditional sampled-data observability for the planar sticking subsystem** ($T_a \ne 0$). -/
theorem isObservable_sampled_sticking (θ d₁ : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0) :
    (sampledTransition (stickingLinearA θ d₁) Ta).IsObservable stickingOutputC :=
  isObservable_sampledTransition_of_real_eigenvalues (isObservable_stickingLinearA θ d₁)
    (fun _ _ hv heig ↦ im_eq_zero_of_eigenvector_stickingLinearA hv heig) hTa

/-- **Unconditional sampled-data observability for the non-sticking subsystem**
($\theta_1 > 0, \theta_2 > 0, d_2 > 0, T_a \ne 0$). -/
theorem isObservable_sampled_nonSticking {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (d₁ : ℝ) {d₂ Ta : ℝ} (hd₂ : 0 < d₂) (hTa : Ta ≠ 0) :
    (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta).IsObservable nonStickingOutputC :=
  isObservable_sampledTransition_of_real_eigenvalues (isObservable_nonStickingLinearA hθ₁ θ₂ d₁ hd₂)
    (fun _ _ hv heig ↦ im_eq_zero_of_eigenvector_nonStickingLinearA hθ₁ hθ₂ d₁ d₂ hv heig) hTa

end RealSpectrumSampledObservability

/-! ### 6. Schur Stabilization, Dual Kalman DARE, Ackermann Dead-Beat Gain, and Lab Benchmarks -/

section SchurDAREAndDeadBeat

/-- **Existence of a Schur-stabilizing discrete observer gain for the sampled sticking model**. -/
theorem exists_schur_gain_sampled_sticking (θ d₁ : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0) :
    ∃ Kd : Matrix (Fin 2) (Fin 1) ℝ,
      (sampledTransition (stickingLinearA θ d₁) Ta - Kd * stickingOutputC).IsSchurStable :=
  Matrix.isDetectable_iff.mp (isObservable_sampled_sticking θ d₁ hTa).isDetectable

/-- **Existence of a Schur-stabilizing discrete observer gain** for the non-sticking model. -/
theorem exists_schur_gain_sampled_nonSticking {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (d₁ : ℝ) {d₂ Ta : ℝ} (hd₂ : 0 < d₂) (hTa : Ta ≠ 0) : ∃ Kd : Matrix (Fin 3) (Fin 1) ℝ,
      (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta -
        Kd * nonStickingOutputC).IsSchurStable :=
  Matrix.isDetectable_iff.mp (isObservable_sampled_nonSticking hθ₁ hθ₂ d₁ hd₂ hTa).isDetectable

/-- For any observable pair `(Ad, C)` over finite index types `n` and `p` and positive-definite
weight matrices `Q.PosDef` and `R.PosDef`, there exists a unique matrix `P : Matrix n n ℝ` solving
the dual Kalman stabilizing discrete algebraic Riccati equation
`Matrix.IsStabilizingDARE Adᵀ Cᵀ Q R P`. -/
theorem existsUnique_dualKalman_isStabilizingDARE {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {Ad Q : Matrix n n ℝ} {C : Matrix p n ℝ} {R : Matrix p p ℝ}
    (hobs : Ad.IsObservable C) (hQ : Q.PosDef) (hR : R.PosDef) :
    ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE Adᵀ Cᵀ Q R P := by
  have hstab := (Matrix.isObservable_iff_isControllable_transpose_field.mp hobs).isStabilizable
  let Pstar := Matrix.loewnerLim (Matrix.riccatiIter Adᵀ Cᵀ Q R 0)
  obtain ⟨hPstar_psd, hdare⟩ := Matrix.riccatiStep_loewnerLim_riccatiIter hQ.posSemidef hR hstab
  obtain ⟨K, hK⟩ := Matrix.isStabilizable_iff.mp hstab
  have hmono := Matrix.posSemidef_riccatiIter_succ_sub Adᵀ Cᵀ hQ.posSemidef hR
  have hbdd := Matrix.posSemidef_sub_riccatiIter_zero_of_isSchurStable hQ.posSemidef hR hK
  have hiter1 : Matrix.riccatiIter Adᵀ Cᵀ Q R 0 1 = Q := by
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def]; simp
  have hPstar_pos : Pstar.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hQ
    (hiter1 ▸ Matrix.posSemidef_loewnerLim_sub hmono hbdd 1)
  let Kstar := Matrix.lqrGain Adᵀ Cᵀ R Pstar
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hPstar_psd hdare
  have hKTRK_psd : (Kstarᵀ * R * Kstar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same Kstar
  have hschur : (Adᵀ - Cᵀ * Kstar).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨Pstar, Q + Kstarᵀ * R * Kstar, hPstar_pos, hQ.add_posSemidef hKTRK_psd, hstein⟩
  have hPstar_dare := Matrix.isStabilizingDARE_iff.mpr ⟨hPstar_psd, hdare, hschur⟩
  exact ⟨Pstar, hPstar_dare, fun P hP ↦
    Matrix.eq_of_isStabilizingDARE hQ.posSemidef hR hP hPstar_dare⟩

/-- Any dual stabilizing DARE solution `P` yields a Schur-stable observer error matrix
`Ad - Kd * C` via `Kd = (Matrix.lqrGain Adᵀ Cᵀ R P)ᵀ`. -/
theorem isSchurStable_sub_dualKalmanGain {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {Ad Q P : Matrix n n ℝ} {C : Matrix p n ℝ} {R : Matrix p p ℝ}
    (hP : Matrix.IsStabilizingDARE Adᵀ Cᵀ Q R P) :
    (Ad - (Matrix.lqrGain Adᵀ Cᵀ R P)ᵀ * C).IsSchurStable := by
  obtain ⟨-, -, hschur⟩ := Matrix.isStabilizingDARE_iff.mp hP
  have htr : (Adᵀ - Cᵀ * Matrix.lqrGain Adᵀ Cᵀ R P)ᵀ =
      Ad - (Matrix.lqrGain Adᵀ Cᵀ R P)ᵀ * C := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [← htr]; exact hschur.transpose

/-- Unique dual Kalman stabilizing DARE solution for the sampled sticking subsystem whenever
`Ta ≠ 0`, `Q.PosDef`, and `R.PosDef`. -/
theorem existsUnique_dualKalman_sampled_sticking (θ d₁ : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ, Matrix.IsStabilizingDARE
      (sampledTransition (stickingLinearA θ d₁) Ta)ᵀ stickingOutputCᵀ Q R P :=
  existsUnique_dualKalman_isStabilizingDARE (isObservable_sampled_sticking θ d₁ hTa) hQ hR

/-- Unique dual Kalman stabilizing DARE solution for the sampled non-sticking subsystem whenever
`0 < θ₁`, `0 < θ₂`, `0 < d₂`, `Ta ≠ 0`, `Q.PosDef`, and `R.PosDef`. -/
theorem existsUnique_dualKalman_sampled_nonSticking {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (d₁ : ℝ) {d₂ Ta : ℝ} (hd₂ : 0 < d₂) (hTa : Ta ≠ 0)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    ∃! P : Matrix (Fin 3) (Fin 3) ℝ, Matrix.IsStabilizingDARE
      (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)ᵀ nonStickingOutputCᵀ Q R P :=
  existsUnique_dualKalman_isStabilizingDARE
    (isObservable_sampled_nonSticking hθ₁ hθ₂ d₁ hd₂ hTa) hQ hR

/-- Closed-form Ackermann dead-beat observer gain $K_d = A_d^{d+1} \mathcal{O}^{-1} e_{d+1}$ on
`Fin (d + 1)` for scalar output matrix `C : Matrix (Fin 1) (Fin (d + 1)) ℝ`, where $\mathcal{O}$ is
the $(d + 1) \times (d + 1)$ Kalman observability matrix. -/
noncomputable def ackermannDeadBeatGain {d : ℕ} (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (C : Matrix (Fin 1) (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin 1) ℝ :=
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  Matrix.of fun i _ ↦ ((Ad ^ (d + 1)) *ᵥ (O⁻¹ *ᵥ Pi.single (Fin.last d) 1)) i
theorem ackermannDeadBeatGain_def {d : ℕ} (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (C : Matrix (Fin 1) (Fin (d + 1)) ℝ) : ackermannDeadBeatGain Ad C =
      Matrix.of fun i _ ↦ ((Ad ^ (d + 1)) *ᵥ
        ((Matrix.of fun r j : Fin (d + 1) ↦ (C * Ad ^ (r : ℕ)) 0 j)⁻¹ *ᵥ
          Pi.single (Fin.last d) 1)) i := rfl
@[simp, grind =] theorem ackermannDeadBeatGain_apply {d : ℕ}
    (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (C : Matrix (Fin 1) (Fin (d + 1)) ℝ)
    (i : Fin (d + 1)) (j : Fin 1) : ackermannDeadBeatGain Ad C i j =
      ((Ad ^ (d + 1)) *ᵥ ((Matrix.of fun r l : Fin (d + 1) ↦ (C * Ad ^ (r : ℕ)) 0 l)⁻¹ *ᵥ
        Pi.single (Fin.last d) 1)) i := rfl

private lemma deadBeatBasis_spec {d : ℕ}
    {Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {C : Matrix (Fin 1) (Fin (d + 1)) ℝ}
    (hobs : Ad.IsObservable C) :
    let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
    let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
    let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
    (∀ m ≤ d, (C *ᵥ ((Ad ^ m) *ᵥ q)) 0 = if m = d then 1 else 0) ∧ IsUnit Q'.det := by
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  have hO_mulVec : ∀ (x : Fin (d + 1) → ℝ) (r : Fin (d + 1)),
      (O *ᵥ x) r = (C *ᵥ ((Ad ^ (r : ℕ)) *ᵥ x)) 0 := fun x r ↦ by
    have hrow : (O *ᵥ x) r = ((C * Ad ^ (r : ℕ)) *ᵥ x) 0 := by
      simp only [O, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hrow, ← Matrix.mulVec_mulVec]
  have hO_inj : Function.Injective O.mulVec := fun x y hxy ↦ by
    have hsub : O *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    refine sub_eq_zero.mp (Matrix.isObservable_iff_forall_fin.mp hobs (x - y) fun k ↦ ?_)
    ext i; rw [Fin.eq_zero i]; have hr := congrFun hsub ⟨k.1, by simpa using k.2⟩
    simpa only [O, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using hr
  have hO_det := (Matrix.isUnit_iff_isUnit_det O).mp (Matrix.mulVec_injective_iff_isUnit.mp hO_inj)
  let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
  have hOq : O *ᵥ q = Pi.single (Fin.last d) 1 := by
    dsimp only [q]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv O hO_det, Matrix.one_mulVec]
  have hCAq : ∀ m ≤ d, (C *ᵥ ((Ad ^ m) *ᵥ q)) 0 = if m = d then 1 else 0 := fun m hm ↦ by
    have hr := congrFun hOq ⟨m, Nat.lt_succ_of_le hm⟩
    rw [hO_mulVec] at hr; simpa [Pi.single_apply, Fin.ext_iff] using hr
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
  have hOQ' : ∀ r s : Fin (d + 1),
      (O * Q') r s = (C *ᵥ ((Ad ^ ((r : ℕ) + (d - (s : ℕ)))) *ᵥ q)) 0 := fun r s ↦ by
    have hmul : (O * Q') r s = (O *ᵥ ((Ad ^ (d - (s : ℕ))) *ᵥ q)) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q']
    rw [hmul, hO_mulVec, Matrix.mulVec_mulVec _ (Ad ^ (r : ℕ)), ← pow_add]
  have hLow : (O * Q').IsLowerTriangular := fun r s hrs ↦ by
    have hrlt : (r : ℕ) < (s : ℕ) := hrs; have hsle : (s : ℕ) ≤ d := Nat.lt_succ_iff.mp s.2
    rw [hOQ', hCAq ((r : ℕ) + (d - (s : ℕ))) (by omega)]
    simp [show (r : ℕ) + (d - (s : ℕ)) ≠ d by omega]
  have hdet1 : O.det * Q'.det = 1 := by
    rw [← Matrix.det_mul, Matrix.det_of_isLowerTriangular (O * Q') hLow]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hrle : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.2
    simp [hOQ', show (r : ℕ) + (d - (r : ℕ)) = d by omega, hCAq d le_rfl]
  have hQ'_det : IsUnit Q'.det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet1; norm_num at hdet1
  exact ⟨hCAq, hQ'_det⟩

/-- For any observable scalar-output pair `(Ad, C)` (`Ad.IsObservable C`) on `Fin (d + 1)`, the
closed-loop error matrix `Ad - ackermannDeadBeatGain Ad C * C` satisfies
`(Ad - ackermannDeadBeatGain Ad C * C) ^ (d + 1) = 0`. -/
theorem pow_sub_ackermannDeadBeatGain_eq_zero {d : ℕ}
    {Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {C : Matrix (Fin 1) (Fin (d + 1)) ℝ}
    (hobs : Ad.IsObservable C) : (Ad - ackermannDeadBeatGain Ad C * C) ^ (d + 1) = 0 := by
  obtain ⟨hCAq, hQ'_det⟩ := deadBeatBasis_spec hobs
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
  let M := Ad - ackermannDeadBeatGain Ad C * C
  have hKd_mulVec : ∀ w : Fin 1 → ℝ,
      ackermannDeadBeatGain Ad C *ᵥ w = w 0 • ((Ad ^ (d + 1)) *ᵥ q) := fun w ↦ by
    ext i; change ∑ l : Fin 1, ackermannDeadBeatGain Ad C i l * w l = w 0 * ((Ad ^ (d + 1)) *ᵥ q) i
    rw [Fin.sum_univ_one, ackermannDeadBeatGain_apply, mul_comm]
  have hM_step : ∀ v : Fin (d + 1) → ℝ,
      M *ᵥ v = Ad *ᵥ v - (C *ᵥ v) 0 • ((Ad ^ (d + 1)) *ᵥ q) := fun v ↦ by
    dsimp only [M]; rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hKd_mulVec]
  have hM_pow_q : ∀ m ≤ d, (M ^ m) *ᵥ q = (Ad ^ m) *ᵥ q := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hm_le : m ≤ d := Nat.le_of_succ_le hm
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih hm_le, hM_step, hCAq m hm_le]
      simp [show m ≠ d by omega, pow_succ', Matrix.mulVec_mulVec]
  have hM_ann_q : (M ^ (d + 1)) *ᵥ q = 0 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hM_pow_q d le_rfl, hM_step, hCAq d le_rfl]
    simp [pow_succ', Matrix.mulVec_mulVec]
  have hM_ann : ∀ m ≤ d, (M ^ (d + 1)) *ᵥ ((Ad ^ m) *ᵥ q) = 0 := fun m hm ↦ by
    rw [← hM_pow_q m hm, Matrix.mulVec_mulVec, ← pow_add,
      show d + 1 + m = m + (d + 1) by omega, pow_add,
      ← Matrix.mulVec_mulVec, hM_ann_q, Matrix.mulVec_zero]
  have hMQ' : M ^ (d + 1) * Q' = 0 := by
    ext i s; have hQ's : Q' *ᵥ Pi.single s 1 = (Ad ^ (d - (s : ℕ))) *ᵥ q := by ext l; simp [Q']
    simpa using (by rw [← Matrix.mulVec_mulVec, hQ's, hM_ann _ (by omega), Pi.zero_apply] :
      ((M ^ (d + 1) * Q') *ᵥ Pi.single s 1) i = 0)
  calc M ^ (d + 1) = (M ^ (d + 1) * Q') * Q'⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q' hQ'_det, Matrix.mul_one]
    _ = 0 := by rw [hMQ', Matrix.zero_mul]

/-- Covariance matrix $P = Q' (Q')^{\top}$ solving the $R = 0$ singular dual Kalman discrete
algebraic Riccati equation for `(Ad, C)` on `Fin (d + 1)` and yielding the Ackermann dead-beat
observer gain. -/
noncomputable def singularDualRiccatiCov {d : ℕ} (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (C : Matrix (Fin 1) (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
  Q' * Q'ᵀ
theorem singularDualRiccatiCov_def {d : ℕ} (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (C : Matrix (Fin 1) (Fin (d + 1)) ℝ) : singularDualRiccatiCov Ad C =
      let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
      let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
      let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
      Q' * Q'ᵀ := rfl
@[simp, grind =] theorem singularDualRiccatiCov_apply {d : ℕ}
    (Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (C : Matrix (Fin 1) (Fin (d + 1)) ℝ)
    (i j : Fin (d + 1)) : singularDualRiccatiCov Ad C i j =
      ∑ s : Fin (d + 1),
        ((Ad ^ (d - (s : ℕ))) *ᵥ
          ((Matrix.of fun r l : Fin (d + 1) ↦ (C * Ad ^ (r : ℕ)) 0 l)⁻¹ *ᵥ
            Pi.single (Fin.last d) 1)) i *
        ((Ad ^ (d - (s : ℕ))) *ᵥ
          ((Matrix.of fun r l : Fin (d + 1) ↦ (C * Ad ^ (r : ℕ)) 0 l)⁻¹ *ᵥ
            Pi.single (Fin.last d) 1)) j := by
  simp [singularDualRiccatiCov, Matrix.mul_apply]

/-- For any observable scalar-output pair `(Ad, C)` (`Ad.IsObservable C`) on `Fin (d + 1)`,
`Papers.arxiv_2204_12269.singularDualRiccatiCov Ad C` is strictly positive definite. -/
theorem posDef_singularDualRiccatiCov {d : ℕ}
    {Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {C : Matrix (Fin 1) (Fin (d + 1)) ℝ}
    (hobs : Ad.IsObservable C) : (singularDualRiccatiCov Ad C).PosDef := by
  obtain ⟨-, hQ'_det⟩ := deadBeatBasis_spec hobs
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
  have hQ'_inj : Function.Injective Q'.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Q').mpr hQ'_det)
  have hpos := Matrix.PosDef.one.mul_mul_conjTranspose_same hQ'_inj
  rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at hpos
  rw [singularDualRiccatiCov_def]
  exact hpos

/-- **Exact $R = 0$ singular dual Kalman DARE realization of the Ackermann dead-beat observer**:
for any observable scalar-output pair `(Ad, C)` (`Ad.IsObservable C`) on `Fin (d + 1)`, the
positive-definite covariance `P = singularDualRiccatiCov Ad C` and positive-semidefinite process
covariance `Q = q qᵀ` satisfy `C * P * Cᵀ = 1` (hence `IsUnit (C * P * Cᵀ)`), solve the $R = 0$
singular dual discrete algebraic Riccati equation
`Q + Ad * P * Adᵀ - Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ * (C * P * Adᵀ) = P`, and yield the exact
Ackermann dead-beat observer gain `Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ = ackermannDeadBeatGain Ad C`
with `(d + 1)`-step nilpotent closed-loop error matrix. -/
theorem exists_posDef_singularDualDARE_ackermannDeadBeatGain {d : ℕ}
    {Ad : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {C : Matrix (Fin 1) (Fin (d + 1)) ℝ}
    (hobs : Ad.IsObservable C) :
    ∃ P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      P.PosDef ∧ Q.PosSemidef ∧ C * P * Cᵀ = 1 ∧ IsUnit (C * P * Cᵀ) ∧
      Q + Ad * P * Adᵀ - Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ * (C * P * Adᵀ) = P ∧
      Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ = ackermannDeadBeatGain Ad C ∧
      (Ad - (Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹) * C) ^ (d + 1) = 0 := by
  obtain ⟨hCAq, -⟩ := deadBeatBasis_spec hobs
  let O : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r j ↦ (C * Ad ^ (r : ℕ)) 0 j
  let q : Fin (d + 1) → ℝ := O⁻¹ *ᵥ Pi.single (Fin.last d) 1
  let Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i s ↦ ((Ad ^ (d - (s : ℕ))) *ᵥ q) i
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := singularDualRiccatiCov Ad C
  let u : Matrix (Fin (d + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ q i
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := u * uᵀ
  have hP_eq : P = Q' * Q'ᵀ := singularDualRiccatiCov_def Ad C
  have hP_pos : P.PosDef := posDef_singularDualRiccatiCov hobs
  have hQ_psd : Q.PosSemidef := by
    have hpsd := Matrix.posSemidef_self_mul_conjTranspose u
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
  have hCQ' : ∀ s : Fin (d + 1), (C * Q') 0 s = if s = 0 then 1 else 0 := by
    intro s
    have hsle : (s : ℕ) ≤ d := Nat.lt_succ_iff.mp s.2
    have hmul : (C * Q') 0 s = (C *ᵥ ((Ad ^ (d - (s : ℕ))) *ᵥ q)) 0 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q']
    rw [hmul, hCAq (d - (s : ℕ)) (Nat.sub_le d _)]
    have hiff : d - (s : ℕ) = d ↔ s = 0 := by
      rw [Fin.ext_iff]; simp only [Fin.val_zero]; omega
    simp [hiff]
  have hCPC : C * P * Cᵀ = 1 := by
    have hmul : C * P * Cᵀ = (C * Q') * (C * Q')ᵀ := calc
      C * P * Cᵀ = C * (Q' * Q'ᵀ) * Cᵀ := by rw [hP_eq]
      _ = C * Q' * (Q'ᵀ * Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = (C * Q') * (C * Q')ᵀ := by rw [← Matrix.transpose_mul]
    rw [hmul]; ext r l; rw [Fin.eq_zero r, Fin.eq_zero l]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hCQ', Matrix.one_apply_eq]
    have hite : ∀ s : Fin (d + 1),
        (if s = 0 then (1 : ℝ) else 0) * (if s = 0 then (1 : ℝ) else 0) =
          if s = 0 then 1 else 0 := fun s ↦ by split_ifs <;> ring
    simp [hite]
  have hCPC_unit : IsUnit (C * P * Cᵀ) := by rw [hCPC]; exact isUnit_one
  have hCPC_inv : (C * P * Cᵀ)⁻¹ = 1 := by rw [hCPC, inv_one]
  have hAdQ'_col0 : ∀ i : Fin (d + 1), (Ad * Q') i 0 = ((Ad ^ (d + 1)) *ᵥ q) i := by
    intro i
    have hmul : (Ad * Q') i 0 = (Ad *ᵥ ((Ad ^ d) *ᵥ q)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q']
    rw [hmul, Matrix.mulVec_mulVec, ← pow_succ']
  have hgain : Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ = ackermannDeadBeatGain Ad C := by
    rw [hCPC_inv, Matrix.mul_one]
    have hmul : Ad * P * Cᵀ = (Ad * Q') * (C * Q')ᵀ := calc
      Ad * P * Cᵀ = Ad * (Q' * Q'ᵀ) * Cᵀ := by rw [hP_eq]
      _ = Ad * Q' * (Q'ᵀ * Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Ad * Q') * (C * Q')ᵀ := by rw [← Matrix.transpose_mul]
    rw [hmul]; ext i j; rw [Fin.eq_zero j, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hCQ', mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hAdQ'_col0, ackermannDeadBeatGain_apply]
  have hdare : Q + Ad * P * Adᵀ - Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ * (C * P * Adᵀ) = P := by
    have hAdPAd : Ad * P * Adᵀ = (Ad * Q') * (Ad * Q')ᵀ := calc
      Ad * P * Adᵀ = Ad * (Q' * Q'ᵀ) * Adᵀ := by rw [hP_eq]
      _ = Ad * Q' * (Q'ᵀ * Adᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Ad * Q') * (Ad * Q')ᵀ := by rw [← Matrix.transpose_mul]
    have hCPAd : C * P * Adᵀ = (C * Q') * (Ad * Q')ᵀ := calc
      C * P * Adᵀ = C * (Q' * Q'ᵀ) * Adᵀ := by rw [hP_eq]
      _ = C * Q' * (Q'ᵀ * Adᵀ) := by simp only [Matrix.mul_assoc]
      _ = (C * Q') * (Ad * Q')ᵀ := by rw [← Matrix.transpose_mul]
    have hAdQ'_entry : ∀ (i : Fin (d + 1)) (s : Fin (d + 1)),
        (Ad * Q') i s = ((Ad ^ (d - (s : ℕ) + 1)) *ᵥ q) i := by
      intro i s
      have hmul : (Ad * Q') i s = (Ad *ᵥ ((Ad ^ (d - (s : ℕ))) *ᵥ q)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q']
      rw [hmul, Matrix.mulVec_mulVec, ← pow_succ']
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    have hQ_ij : Q i j = q i * q j := by simp [Q, Matrix.mul_apply, u]
    have hKal_ij : (Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹ * (C * P * Adᵀ)) i j =
        ((Ad ^ (d + 1)) *ᵥ q) i * ((Ad ^ (d + 1)) *ᵥ q) j := by
      have hCPAd_0j : ((C * Q') * (Ad * Q')ᵀ) 0 j = ((Ad ^ (d + 1)) *ᵥ q) j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, hCQ', ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hAdQ'_col0]
      rw [hgain, hCPAd, Matrix.mul_apply, Fin.sum_univ_one, hCPAd_0j, ackermannDeadBeatGain_apply]
    let f : ℕ → ℝ := fun m ↦ ((Ad ^ m) *ᵥ q) i * ((Ad ^ m) *ᵥ q) j
    have hP_ij : P i j = (∑ t : Fin d, f (d - (t : ℕ))) + f 0 := by
      rw [hP_eq]
      have hsum : ((Q' * Q'ᵀ) i j) = ∑ s : Fin (d + 1), f (d - (s : ℕ)) := by
        rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Q', Matrix.of_apply, f]
      rw [hsum, Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self]
      rfl
    have hAdPAd_ij : (Ad * P * Adᵀ) i j = f (d + 1) + ∑ t : Fin d, f (d - (t : ℕ)) := by
      rw [hAdPAd]
      have hsum : (((Ad * Q') * (Ad * Q')ᵀ) i j) = ∑ s : Fin (d + 1), f (d - (s : ℕ) + 1) := by
        rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, hAdQ'_entry, f]
      rw [hsum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : (t : ℕ) < d := t.2
      simp only [Fin.val_succ, show d - ((t : ℕ) + 1) + 1 = d - (t : ℕ) by omega]
    have hf0 : f 0 = q i * q j := by simp [f]
    have hfd1 : f (d + 1) = ((Ad ^ (d + 1)) *ᵥ q) i * ((Ad ^ (d + 1)) *ᵥ q) j := rfl
    rw [hQ_ij, hAdPAd_ij, hKal_ij, hP_ij, hf0, hfd1]
    ring
  have hdead : (Ad - (Ad * P * Cᵀ * (C * P * Cᵀ)⁻¹) * C) ^ (d + 1) = 0 := by
    rw [hgain]; exact pow_sub_ackermannDeadBeatGain_eq_zero hobs
  exact ⟨P, Q, hP_pos, hQ_psd, hCPC, hCPC_unit, hdare, hgain, hdead⟩

/-- Exact $R = 0$ singular dual Kalman DARE solution and two-step dead-beat observer gain for
the sampled planar sticking subsystem whenever `Ta ≠ 0`. -/
theorem exists_posDef_singularDualDARE_sampled_sticking (θ d₁ : ℝ) {Ta : ℝ} (hTa : Ta ≠ 0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ Q.PosSemidef ∧ stickingOutputC * P * stickingOutputCᵀ = 1 ∧
      IsUnit (stickingOutputC * P * stickingOutputCᵀ) ∧
      Q + sampledTransition (stickingLinearA θ d₁) Ta * P *
          (sampledTransition (stickingLinearA θ d₁) Ta)ᵀ -
        sampledTransition (stickingLinearA θ d₁) Ta * P * stickingOutputCᵀ *
          (stickingOutputC * P * stickingOutputCᵀ)⁻¹ *
          (stickingOutputC * P * (sampledTransition (stickingLinearA θ d₁) Ta)ᵀ) = P ∧
      sampledTransition (stickingLinearA θ d₁) Ta * P * stickingOutputCᵀ *
        (stickingOutputC * P * stickingOutputCᵀ)⁻¹ =
        ackermannDeadBeatGain (sampledTransition (stickingLinearA θ d₁) Ta) stickingOutputC ∧
      (sampledTransition (stickingLinearA θ d₁) Ta -
        (sampledTransition (stickingLinearA θ d₁) Ta * P * stickingOutputCᵀ *
          (stickingOutputC * P * stickingOutputCᵀ)⁻¹) * stickingOutputC) ^ 2 = 0 :=
  exists_posDef_singularDualDARE_ackermannDeadBeatGain (d := 1)
    (isObservable_sampled_sticking θ d₁ hTa)

/-- Exact $R = 0$ singular dual Kalman DARE solution and three-step dead-beat observer gain for
the sampled 3D non-sticking subsystem whenever `0 < θ₁`, `0 < θ₂`, `0 < d₂`, and `Ta ≠ 0`. -/
theorem exists_posDef_singularDualDARE_sampled_nonSticking
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (d₁ : ℝ) {d₂ Ta : ℝ} (hd₂ : 0 < d₂) (hTa : Ta ≠ 0) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) ℝ,
      P.PosDef ∧ Q.PosSemidef ∧ nonStickingOutputC * P * nonStickingOutputCᵀ = 1 ∧
      IsUnit (nonStickingOutputC * P * nonStickingOutputCᵀ) ∧
      Q + sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta * P *
          (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)ᵀ -
        sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta * P * nonStickingOutputCᵀ *
          (nonStickingOutputC * P * nonStickingOutputCᵀ)⁻¹ *
          (nonStickingOutputC * P * (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)ᵀ) =
        P ∧
      sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta * P * nonStickingOutputCᵀ *
        (nonStickingOutputC * P * nonStickingOutputCᵀ)⁻¹ =
        ackermannDeadBeatGain (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta)
          nonStickingOutputC ∧
      (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta -
        (sampledTransition (nonStickingLinearA θ₁ θ₂ d₁ d₂) Ta * P * nonStickingOutputCᵀ *
          (nonStickingOutputC * P * nonStickingOutputCᵀ)⁻¹) * nonStickingOutputC) ^ 3 = 0 :=
  exists_posDef_singularDualDARE_ackermannDeadBeatGain (d := 2)
    (isObservable_sampled_nonSticking hθ₁ hθ₂ d₁ hd₂ hTa)

/-- For any observable planar scalar-output pair `(Ad, C)` (`Ad.IsObservable C`) on `Fin 2`, there
exists a discrete observer gain `Kd : Matrix (Fin 2) (Fin 1) ℝ` such that `(Ad - Kd * C) ^ 2 = 0`,
`Ad - Kd * C` is nilpotent and Schur stable, and `((Ad - Kd * C) ^ k) *ᵥ e₀ = 0` for every initial
error `e₀ : Fin 2 → ℝ` and step `k ≥ 2`. -/
theorem exists_deadBeat_gain_of_isObservable_fin_two
    {Ad : Matrix (Fin 2) (Fin 2) ℝ} {C : Matrix (Fin 1) (Fin 2) ℝ} (hobs : Ad.IsObservable C) :
    ∃ Kd : Matrix (Fin 2) (Fin 1) ℝ, (Ad - Kd * C) ^ 2 = 0 ∧ IsNilpotent (Ad - Kd * C) ∧
      (Ad - Kd * C).IsSchurStable ∧
      ∀ (e₀ : Fin 2 → ℝ) (k : ℕ), 2 ≤ k → ((Ad - Kd * C) ^ k) *ᵥ e₀ = 0 := by
  have hpow : (Ad - ackermannDeadBeatGain (d := 1) Ad C * C) ^ 2 = 0 :=
    pow_sub_ackermannDeadBeatGain_eq_zero (d := 1) hobs
  exact ⟨_, hpow, ⟨2, hpow⟩, IsNilpotent.isSchurStable ⟨2, hpow⟩,
    fun e₀ _ hk ↦ by rw [pow_eq_zero_of_le hk hpow, Matrix.zero_mulVec]⟩

/-- For any observable three-dimensional scalar-output pair `(Ad, C)` (`Ad.IsObservable C`) on
`Fin 3`, there exists a discrete observer gain `Kd : Matrix (Fin 3) (Fin 1) ℝ` such that
`(Ad - Kd * C) ^ 3 = 0`, `Ad - Kd * C` is nilpotent and Schur stable, and
`((Ad - Kd * C) ^ k) *ᵥ e₀ = 0` for every initial error `e₀ : Fin 3 → ℝ` and step `k ≥ 3`. -/
theorem exists_deadBeat_gain_of_isObservable_fin_three
    {Ad : Matrix (Fin 3) (Fin 3) ℝ} {C : Matrix (Fin 1) (Fin 3) ℝ} (hobs : Ad.IsObservable C) :
    ∃ Kd : Matrix (Fin 3) (Fin 1) ℝ, (Ad - Kd * C) ^ 3 = 0 ∧ IsNilpotent (Ad - Kd * C) ∧
      (Ad - Kd * C).IsSchurStable ∧
      ∀ (e₀ : Fin 3 → ℝ) (k : ℕ), 3 ≤ k → ((Ad - Kd * C) ^ k) *ᵥ e₀ = 0 := by
  have hpow : (Ad - ackermannDeadBeatGain (d := 2) Ad C * C) ^ 3 = 0 :=
    pow_sub_ackermannDeadBeatGain_eq_zero (d := 2) hobs
  exact ⟨_, hpow, ⟨3, hpow⟩, IsNilpotent.isSchurStable ⟨3, hpow⟩,
    fun e₀ _ hk ↦ by rw [pow_eq_zero_of_le hk hpow, Matrix.zero_mulVec]⟩

/-- Sampled-data Kalman observability of the planar sticking subsystem at
`Papers.arxiv_2204_12269.labTheta1`, `Papers.arxiv_2204_12269.labD1`, and
`Papers.arxiv_2204_12269.labSamplingTime`. -/
theorem isObservable_sampled_sticking_lab :
    (sampledTransition (stickingLinearA labTheta1 labD1) labSamplingTime).IsObservable
      stickingOutputC :=
  isObservable_sampled_sticking labTheta1 labD1 labSamplingTime_pos.ne'

/-- Sampled-data Kalman observability of the 3D non-sticking subsystem at
`Papers.arxiv_2204_12269.labTheta1`, `Papers.arxiv_2204_12269.labTheta2`,
`Papers.arxiv_2204_12269.labD1`, `Papers.arxiv_2204_12269.labD2`, and
`Papers.arxiv_2204_12269.labSamplingTime`. -/
theorem isObservable_sampled_nonSticking_lab :
    (sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2)
      labSamplingTime).IsObservable nonStickingOutputC :=
  isObservable_sampled_nonSticking labTheta1_pos labTheta2_pos labD1 labD2_pos
    labSamplingTime_pos.ne'

/-- Existence of a Schur-stable two-step dead-beat observer gain `Kd` for the sampled planar
sticking subsystem at `Papers.arxiv_2204_12269.labTheta1`, `Papers.arxiv_2204_12269.labD1`, and
`Papers.arxiv_2204_12269.labSamplingTime`. -/
theorem exists_deadBeat_gain_sampled_sticking_lab :
    ∃ Kd : Matrix (Fin 2) (Fin 1) ℝ,
      (sampledTransition (stickingLinearA labTheta1 labD1) labSamplingTime -
        Kd * stickingOutputC) ^ 2 = 0 ∧
      (sampledTransition (stickingLinearA labTheta1 labD1) labSamplingTime -
        Kd * stickingOutputC).IsSchurStable := by
  obtain ⟨Kd, hpow, -, hschur, -⟩ :=
    exists_deadBeat_gain_of_isObservable_fin_two isObservable_sampled_sticking_lab
  exact ⟨Kd, hpow, hschur⟩

/-- Existence of a Schur-stable three-step dead-beat observer gain `Kd` for the sampled 3D
non-sticking subsystem at `Papers.arxiv_2204_12269.labTheta1`,
`Papers.arxiv_2204_12269.labTheta2`, `Papers.arxiv_2204_12269.labD1`,
`Papers.arxiv_2204_12269.labD2`, and `Papers.arxiv_2204_12269.labSamplingTime`. -/
theorem exists_deadBeat_gain_sampled_nonSticking_lab :
    ∃ Kd : Matrix (Fin 3) (Fin 1) ℝ,
      (sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2) labSamplingTime -
        Kd * nonStickingOutputC) ^ 3 = 0 ∧
      (sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2) labSamplingTime -
        Kd * nonStickingOutputC).IsSchurStable := by
  obtain ⟨Kd, hpow, -, hschur, -⟩ :=
    exists_deadBeat_gain_of_isObservable_fin_three isObservable_sampled_nonSticking_lab
  exact ⟨Kd, hpow, hschur⟩

end SchurDAREAndDeadBeat

end Papers.arxiv_2204_12269

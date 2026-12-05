module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.HerglotzJacobi
public import PaperLib.Analysis.Variational.JacobiPicone
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Action-Dependent Lagrangian Definitions, Kinetic Foci, and Oscillator Models

Paper-specific definitions and `@[simp]` evaluation APIs for Joseph Ryan,
*"When action is not least for systems with action-dependent Lagrangians"* (`arXiv:2205.10318`),
built on the shared `Variational` Herglotz and Sturm–Liouville carriers under standard Lean axioms:

* Initial-time `t_i = 0` specializations on `[0, t_f]` for Herglotz action solutions, first and
  second variations, reduced second variation `δ²𝒜`, exponential gauge transform `η`, and
  bidirectional Taylor action-variation terms `δ^(n) S_m`.
* Velocity-variation sensitivity, 1D and finite-dimensional determinant kinetic foci (conjugate
  points), and first kinetic focus predicates.
* Constant-damping harmonic oscillator (`g(t) = -a`, `U(t, x) = (1/2) m ω₀² x²`): Herglotz
  Lagrangian, equation-of-motion residual, damped frequency `ω_d`, undamped period `T₀`, action
  eigenvalues `λ_n`, first kinetic focus `t_{KF,1}`, and explicit trajectories across underdamped,
  critically damped, and overdamped regimes.
* Time-dependent harmonic oscillator (TDHO, unit mass, `g(t) = -γ(t)`): Herglotz Lagrangian,
  equation-of-motion residual, general and linearized Taylor effective Schrödinger potentials,
  dimensionless rescaled coefficients, and all six trial-wavefunction families `ψ₁, …, ψ₆`.

## Main declarations

* `Papers.arxiv_2205_10318.IsPaperHerglotzAction`,
  `Papers.arxiv_2205_10318.paperFirstVar`, `Papers.arxiv_2205_10318.paperSecondVar`,
  `Papers.arxiv_2205_10318.paperReducedSecondVar`, `Papers.arxiv_2205_10318.paperGaugeEta`,
  `Papers.arxiv_2205_10318.bidirectionalActionVar`.
* `Papers.arxiv_2205_10318.IsKineticFocus1D`,
  `Papers.arxiv_2205_10318.IsFirstKineticFocus1D`,
  `Papers.arxiv_2205_10318.IsKineticFocusDet`.
* `Papers.arxiv_2205_10318.dampedSHOLagrangian`, `Papers.arxiv_2205_10318.dampedSHOEoM`,
  `Papers.arxiv_2205_10318.dampedFreqSq`, `Papers.arxiv_2205_10318.dampedFreq`,
  `Papers.arxiv_2205_10318.undampedPeriod`, `Papers.arxiv_2205_10318.dampedSHOEigenvalue`,
  `Papers.arxiv_2205_10318.dampedSHOFirstKineticFocus`,
  `Papers.arxiv_2205_10318.underdampedSHOTrajectory`,
  `Papers.arxiv_2205_10318.criticallyDampedSHOTrajectory`,
  `Papers.arxiv_2205_10318.overdampedSHOTrajectory`.
* `Papers.arxiv_2205_10318.tdhoLagrangian`, `Papers.arxiv_2205_10318.tdhoEoM`,
  `Papers.arxiv_2205_10318.tdhoEffectivePotential`,
  `Papers.arxiv_2205_10318.tdhoLinearEffectivePotential`,
  `Papers.arxiv_2205_10318.tdhoScaleIndepPotential`,
  `Papers.arxiv_2205_10318.tdhoTrialPsi1`–`Papers.arxiv_2205_10318.tdhoTrialPsi6`.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`):

* `\label{eq:dSdt}`,
  `\label{eq:eta_def}`: `IsPaperHerglotzAction`, `paperFirstVar`, `paperSecondVar`,
  `paperReducedSecondVar`, `paperGaugeEta`.
* `\label{eq:kinetic_focus}`: `IsKineticFocus1D`, `IsFirstKineticFocus1D`, `IsKineticFocusDet`.
* `\label{eq:S0=S1}`, `\label{eq:S1=S0}` (and `\delta^{(n)} S_m` definition at line 355):
  `bidirectionalActionVar`.
* `\label{subsec:SHO_a}`, `\label{eq:t_KF1_DHO}`:
  `dampedSHOLagrangian`, `dampedSHOEoM`, `dampedFreqSq`, `dampedFreq`, `undampedPeriod`,
  `dampedSHOEigenvalue`, `dampedSHOFirstKineticFocus`, `underdampedSHOTrajectory`,
  `criticallyDampedSHOTrajectory`, `overdampedSHOTrajectory`.
* `\label{subsec:SHO_g}`, `\label{tab:Trial_functions}`:
  `tdhoLagrangian`, `tdhoEoM`, `tdhoEffectivePotential`, `tdhoLinearEffectivePotential`,
  `tdhoScaleIndepPotential`, `tdhoTrialPsi1`–`tdhoTrialPsi6`.

## Formalization notes

None in this definitions module (see `Papers/arxiv_2205_10318/README.md` under
`## Formalization Notes` for statement notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti Variational
open scoped Gradient Interval InnerProductSpace Topology

/-! ### 1. Initial-Time `t_i = 0` Herglotz Action & Variation Specializations -/

section HerglotzZeroInit

/-- Specialization of `Variational.IsHerglotzActionSolOn` to initial time `t_i = 0` on `[0, tf]`:
`S(0) = s₀`, `S` is continuous on `[0, tf]`, and `D_{[0, tf]} S(t) = L(t, x(t), D_{[0, tf]} x(t),
S(t))` on `[0, tf]`. -/
def IsPaperHerglotzAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (tf s₀ : ℝ) (S : ℝ → ℝ) : Prop :=
  IsHerglotzActionSolOn L x 0 tf s₀ S

/-- Definitional unfolding of `IsPaperHerglotzAction`. -/
theorem isPaperHerglotzAction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (tf s₀ : ℝ) (S : ℝ → ℝ) :
    IsPaperHerglotzAction L x tf s₀ S = IsHerglotzActionSolOn L x 0 tf s₀ S := by rfl

@[simp, grind =]
theorem isPaperHerglotzAction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {tf s₀ : ℝ} {S : ℝ → ℝ} :
    IsPaperHerglotzAction L x tf s₀ S ↔ IsHerglotzActionSolOn L x 0 tf s₀ S := by rfl

/-- First variation `f(t) = (dS / dε)|_{ε = 0}` on `[0, t]` (`t_i = 0`). -/
def paperFirstVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) : ℝ :=
  herglotzFirstVar L x S₀ y 0 t

/-- Definitional unfolding of `paperFirstVar`. -/
theorem paperFirstVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) :
    paperFirstVar L x S₀ y = fun t ↦ herglotzFirstVar L x S₀ y 0 t := by rfl

@[simp, grind =]
theorem paperFirstVar_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) :
    paperFirstVar L x S₀ y t = herglotzFirstVar L x S₀ y 0 t := by rfl

/-- Second parameter derivative `f'(t) = (d²S / dε²)|_{ε = 0}` along a stationary Herglotz path on
`[0, t]`. -/
def paperSecondVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) : ℝ :=
  herglotzSecondVar L x S₀ y 0 t

/-- Definitional unfolding of `paperSecondVar`. -/
theorem paperSecondVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) :
    paperSecondVar L x S₀ y = fun t ↦ herglotzSecondVar L x S₀ y 0 t := by rfl

@[simp, grind =]
theorem paperSecondVar_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) :
    paperSecondVar L x S₀ y t = herglotzSecondVar L x S₀ y 0 t := by rfl

/-- Positively rescaled reduced second variation `δ²𝒜(t) = exp(-∫_0^t B) * f'(t)` on `[0, t]`. -/
def paperReducedSecondVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) : ℝ :=
  herglotzReducedSecondVar L x S₀ y 0 t

/-- Definitional unfolding of `paperReducedSecondVar`. -/
theorem paperReducedSecondVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) :
    paperReducedSecondVar L x S₀ y = fun t ↦ herglotzReducedSecondVar L x S₀ y 0 t := by rfl

@[simp, grind =]
theorem paperReducedSecondVar_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) :
    paperReducedSecondVar L x S₀ y t = herglotzReducedSecondVar L x S₀ y 0 t := by rfl

/-- Exponential gauge-transformed variation `η(t) = exp(-(1/2) ∫_0^t B) • y(t)` on `[0, tf]`. -/
def paperGaugeEta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → E) (t : ℝ) : E :=
  Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
    herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) • y t

/-- Definitional unfolding of `paperGaugeEta`. -/
theorem paperGaugeEta_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → E) :
    paperGaugeEta L x S₀ tf y = fun t ↦
      Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) • y t := by rfl

@[simp, grind =]
theorem paperGaugeEta_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → E) (t : ℝ) :
    paperGaugeEta L x S₀ tf y t =
      Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) • y t := by rfl

/-- At initial time `t = 0`, `paperGaugeEta` coincides with `y 0`. -/
theorem paperGaugeEta_zero_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → E) :
    paperGaugeEta L x S₀ tf y 0 = y 0 := by
  simp

/-- Bidirectional `n`-th order Taylor variation term
`δ^(n) S_m := (-1)^(n * m) * (ε^n / n!) * (d^n S / dε^n)|_{ε = r_m}` (`m = 0` at `r_0 = 0`,
`m = 1` at `r_1 = ε`). -/
def bidirectionalActionVar (S_param : ℝ → ℝ) (ε : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n * m) * (ε ^ n / (Nat.factorial n : ℝ)) *
    iteratedDeriv n S_param (if m = 0 then 0 else ε)

/-- Definitional unfolding of `bidirectionalActionVar`. -/
theorem bidirectionalActionVar_def (S_param : ℝ → ℝ) (ε : ℝ) (n m : ℕ) :
    bidirectionalActionVar S_param ε n m =
      (-1 : ℝ) ^ (n * m) * (ε ^ n / (Nat.factorial n : ℝ)) *
        iteratedDeriv n S_param (if m = 0 then 0 else ε) := by rfl

@[simp, grind =]
theorem bidirectionalActionVar_zero_order (S_param : ℝ → ℝ) (ε : ℝ) (m : ℕ) :
    bidirectionalActionVar S_param ε 0 m = S_param (if m = 0 then 0 else ε) := by
  simp [bidirectionalActionVar_def]

@[simp, grind =]
theorem bidirectionalActionVar_m0 (S_param : ℝ → ℝ) (ε : ℝ) (n : ℕ) :
    bidirectionalActionVar S_param ε n 0 =
      (ε ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n S_param 0 := by
  simp [bidirectionalActionVar_def]

@[simp, grind =]
theorem bidirectionalActionVar_m1 (S_param : ℝ → ℝ) (ε : ℝ) (n : ℕ) :
    bidirectionalActionVar S_param ε n 1 =
      (-1 : ℝ) ^ n * (ε ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n S_param ε := by
  simp [bidirectionalActionVar_def]

end HerglotzZeroInit

/-! ### 2. Kinetic Foci (Conjugate Points) -/

section KineticFociDefs

/-- One-dimensional kinetic focus along a velocity-parametrized trajectory family `X(v, t)` at
initial velocity `v₀` and positive time `t > 0`: `v ↦ X(v, t)` is differentiable at `v₀` and
`(∂X / ∂v)(v₀, t) = 0`. -/
def IsKineticFocus1D (X : ℝ → ℝ → ℝ) (v₀ t : ℝ) : Prop :=
  0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧ deriv (fun v ↦ X v t) v₀ = 0

/-- Definitional unfolding of `IsKineticFocus1D`. -/
theorem isKineticFocus1D_def (X : ℝ → ℝ → ℝ) (v₀ t : ℝ) :
    IsKineticFocus1D X v₀ t =
      (0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧ deriv (fun v ↦ X v t) v₀ = 0) := by rfl

@[simp, grind =]
theorem isKineticFocus1D_iff {X : ℝ → ℝ → ℝ} {v₀ t : ℝ} :
    IsKineticFocus1D X v₀ t ↔
      0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧ deriv (fun v ↦ X v t) v₀ = 0 := by rfl

/-- First kinetic focus `t_{KF,1} > 0` in one dimension: `t_{KF,1}` is a kinetic focus and
`(∂X / ∂v)(v₀, t) ≠ 0` for all `t ∈ (0, t_{KF,1})`. -/
def IsFirstKineticFocus1D (X : ℝ → ℝ → ℝ) (v₀ tKF : ℝ) : Prop :=
  IsKineticFocus1D X v₀ tKF ∧ ∀ t ∈ Ioo 0 tKF, deriv (fun v ↦ X v t) v₀ ≠ 0

/-- Definitional unfolding of `IsFirstKineticFocus1D`. -/
theorem isFirstKineticFocus1D_def (X : ℝ → ℝ → ℝ) (v₀ tKF : ℝ) :
    IsFirstKineticFocus1D X v₀ tKF =
      (IsKineticFocus1D X v₀ tKF ∧ ∀ t ∈ Ioo 0 tKF, deriv (fun v ↦ X v t) v₀ ≠ 0) := by rfl

@[simp, grind =]
theorem isFirstKineticFocus1D_iff {X : ℝ → ℝ → ℝ} {v₀ tKF : ℝ} :
    IsFirstKineticFocus1D X v₀ tKF ↔
      IsKineticFocus1D X v₀ tKF ∧ ∀ t ∈ Ioo 0 tKF, deriv (fun v ↦ X v t) v₀ ≠ 0 := by rfl

/-- Finite-dimensional determinant criterion `det [∂x₀(t) / ∂v₀] = 0` (`t > 0`) for a kinetic
focus of a coordinate trajectory family `X : (Fin d → ℝ) → ℝ → (Fin d → ℝ)` at initial velocity
`v₀`. -/
def IsKineticFocusDet {d : ℕ} (X : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (v₀ : Fin d → ℝ) (t : ℝ) :
    Prop :=
  0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧
    LinearMap.det (fderiv ℝ (fun v ↦ X v t) v₀).toLinearMap = 0

/-- Definitional unfolding of `IsKineticFocusDet`. -/
theorem isKineticFocusDet_def {d : ℕ} (X : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (v₀ : Fin d → ℝ)
    (t : ℝ) :
    IsKineticFocusDet X v₀ t =
      (0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧
        LinearMap.det (fderiv ℝ (fun v ↦ X v t) v₀).toLinearMap = 0) := by rfl

@[simp, grind =]
theorem isKineticFocusDet_iff {d : ℕ} {X : (Fin d → ℝ) → ℝ → (Fin d → ℝ)} {v₀ : Fin d → ℝ}
    {t : ℝ} :
    IsKineticFocusDet X v₀ t ↔
      0 < t ∧ DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧
        LinearMap.det (fderiv ℝ (fun v ↦ X v t) v₀).toLinearMap = 0 := by rfl

end KineticFociDefs

/-! ### 3. Constant-Damping Harmonic Oscillator (Section IV.A) -/

section DampedSHODefs

/-- Herglotz Lagrangian `L(t, q, v, S) = (1/2) m v² - (1/2) m ω₀² q² - a S` for a 1D harmonic
oscillator with constant damping `a` (`g(t) = -a`, `U(t, q) = (1/2) m ω₀² q²`). -/
def dampedSHOLagrangian (m ω₀ a : ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ :=
  herglotzPotentialDampingLagrangian m (fun _ q ↦ (1 / 2 : ℝ) * m * ω₀ ^ 2 * q ^ 2) (fun _ ↦ -a)

/-- Definitional unfolding of `dampedSHOLagrangian`. -/
theorem dampedSHOLagrangian_def (m ω₀ a : ℝ) :
    dampedSHOLagrangian m ω₀ a =
      herglotzPotentialDampingLagrangian m (fun _ q ↦ (1 / 2 : ℝ) * m * ω₀ ^ 2 * q ^ 2)
        (fun _ ↦ -a) := by rfl

@[simp, grind =]
theorem dampedSHOLagrangian_apply (m ω₀ a : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    dampedSHOLagrangian m ω₀ a z =
      (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - (1 / 2 : ℝ) * m * ω₀ ^ 2 * z.2.1 ^ 2 + (-a) * z.2.2.2 := by
  rw [dampedSHOLagrangian_def, herglotzPotentialDampingLagrangian_def]

/-- Equation-of-motion residual `x''(t) + a x'(t) + ω₀² x(t)` on `[0, tf]` for the damped
harmonic oscillator. -/
def dampedSHOEoM (ω₀ a : ℝ) (x : ℝ → ℝ) (tf t : ℝ) : ℝ :=
  derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
    a * derivWithin x (Icc 0 tf) t + ω₀ ^ 2 * x t

/-- Definitional unfolding of `dampedSHOEoM`. -/
theorem dampedSHOEoM_def (ω₀ a : ℝ) (x : ℝ → ℝ) (tf : ℝ) :
    dampedSHOEoM ω₀ a x tf = fun t ↦
      derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
        a * derivWithin x (Icc 0 tf) t + ω₀ ^ 2 * x t := by rfl

@[simp, grind =]
theorem dampedSHOEoM_apply (ω₀ a : ℝ) (x : ℝ → ℝ) (tf t : ℝ) :
    dampedSHOEoM ω₀ a x tf t =
      derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
        a * derivWithin x (Icc 0 tf) t + ω₀ ^ 2 * x t := by rfl

/-- Squared damped frequency `ω_d² := ω₀² - a² / 4`. -/
def dampedFreqSq (ω₀ a : ℝ) : ℝ :=
  ω₀ ^ 2 - a ^ 2 / 4

/-- Definitional unfolding of `dampedFreqSq`. -/
theorem dampedFreqSq_def (ω₀ a : ℝ) : dampedFreqSq ω₀ a = ω₀ ^ 2 - a ^ 2 / 4 := by rfl

@[simp, grind =]
theorem dampedFreqSq_zero_damping (ω₀ : ℝ) : dampedFreqSq ω₀ 0 = ω₀ ^ 2 := by
  simp [dampedFreqSq_def]

/-- Damped angular frequency `ω_d := √(ω₀² - a² / 4)` in the underdamped regime. -/
def dampedFreq (ω₀ a : ℝ) : ℝ :=
  Real.sqrt (dampedFreqSq ω₀ a)

/-- Definitional unfolding of `dampedFreq`. -/
theorem dampedFreq_def (ω₀ a : ℝ) : dampedFreq ω₀ a = Real.sqrt (dampedFreqSq ω₀ a) := by rfl

/-- Undamped natural period `T₀ := 2 π / ω₀` (`ω₀ > 0`). -/
def undampedPeriod (ω₀ : ℝ) : ℝ :=
  2 * Real.pi / ω₀

/-- Definitional unfolding of `undampedPeriod`. -/
theorem undampedPeriod_def (ω₀ : ℝ) : undampedPeriod ω₀ = 2 * Real.pi / ω₀ := by rfl

/-- `n`-th action eigenvalue `λ_n = m * ((n π / tf)² - ω₀² + a² / 4)` of the constant-damping
harmonic oscillator on `[0, tf]`. -/
def dampedSHOEigenvalue (m ω₀ a tf : ℝ) (n : ℕ) : ℝ :=
  m * ((n * Real.pi / tf) ^ 2 - ω₀ ^ 2 + a ^ 2 / 4)

/-- Definitional unfolding of `dampedSHOEigenvalue`. -/
theorem dampedSHOEigenvalue_def (m ω₀ a tf : ℝ) (n : ℕ) :
    dampedSHOEigenvalue m ω₀ a tf n = m * ((n * Real.pi / tf) ^ 2 - ω₀ ^ 2 + a ^ 2 / 4) := by rfl

/-- First kinetic focus time `t_{KF,1} = π / ω_d` of the underdamped harmonic oscillator. -/
def dampedSHOFirstKineticFocus (ω₀ a : ℝ) : ℝ :=
  Real.pi / dampedFreq ω₀ a

/-- Definitional unfolding of `dampedSHOFirstKineticFocus`. -/
theorem dampedSHOFirstKineticFocus_def (ω₀ a : ℝ) :
    dampedSHOFirstKineticFocus ω₀ a = Real.pi / dampedFreq ω₀ a := by rfl

/-- Explicit underdamped trajectory `x(v₀, t) = (v₀ / ω_d) e^{-a t / 2} sin(ω_d t)` starting at
`x(v₀, 0) = 0` with initial velocity `v₀`. -/
def underdampedSHOTrajectory (ω₀ a v₀ t : ℝ) : ℝ :=
  (v₀ / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) * Real.sin (dampedFreq ω₀ a * t)

/-- Definitional unfolding of `underdampedSHOTrajectory`. -/
theorem underdampedSHOTrajectory_def (ω₀ a v₀ t : ℝ) :
    underdampedSHOTrajectory ω₀ a v₀ t =
      (v₀ / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) * Real.sin (dampedFreq ω₀ a * t) := by rfl

@[simp, grind =]
theorem underdampedSHOTrajectory_zero_time (ω₀ a v₀ : ℝ) :
    underdampedSHOTrajectory ω₀ a v₀ 0 = 0 := by
  simp [underdampedSHOTrajectory_def]

/-- Explicit critically damped trajectory `x(v₀, t) = v₀ t e^{-ω₀ t}` (`a = 2 ω₀`) starting at
`x(v₀, 0) = 0` with initial velocity `v₀`. -/
def criticallyDampedSHOTrajectory (ω₀ v₀ t : ℝ) : ℝ :=
  v₀ * t * Real.exp (-(ω₀ * t))

/-- Definitional unfolding of `criticallyDampedSHOTrajectory`. -/
theorem criticallyDampedSHOTrajectory_def (ω₀ v₀ t : ℝ) :
    criticallyDampedSHOTrajectory ω₀ v₀ t = v₀ * t * Real.exp (-(ω₀ * t)) := by rfl

@[simp, grind =]
theorem criticallyDampedSHOTrajectory_zero_time (ω₀ v₀ : ℝ) :
    criticallyDampedSHOTrajectory ω₀ v₀ 0 = 0 := by
  simp [criticallyDampedSHOTrajectory_def]

/-- Explicit overdamped trajectory
`x(v₀, t) = (v₀ / (2 κ)) e^{-a t / 2} (e^{κ t} - e^{-κ t})` with `κ = √(a² / 4 - ω₀²) > 0`
(`a > 2 ω₀`). -/
def overdampedSHOTrajectory (ω₀ a v₀ t : ℝ) : ℝ :=
  let κ := Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)
  (v₀ / (2 * κ)) * Real.exp (-(a * t / 2)) * (Real.exp (κ * t) - Real.exp (-(κ * t)))

/-- Definitional unfolding of `overdampedSHOTrajectory`. -/
theorem overdampedSHOTrajectory_def (ω₀ a v₀ t : ℝ) :
    overdampedSHOTrajectory ω₀ a v₀ t =
      let κ := Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)
      (v₀ / (2 * κ)) * Real.exp (-(a * t / 2)) * (Real.exp (κ * t) - Real.exp (-(κ * t))) := by
  rfl

@[simp, grind =]
theorem overdampedSHOTrajectory_zero_time (ω₀ a v₀ : ℝ) :
    overdampedSHOTrajectory ω₀ a v₀ 0 = 0 := by
  simp [overdampedSHOTrajectory_def]

end DampedSHODefs

/-! ### 4. Time-Dependent Harmonic Oscillator & Trial Wavefunctions (Section IV.B) -/

section TDHODefs

/-- Unit-mass Herglotz Lagrangian `L(t, q, v, S) = (1/2) v² - (1/2) freq(t)² q² - γ(t) S` for the
time-dependent harmonic oscillator (`g(t) = -γ(t)`). -/
def tdhoLagrangian (freq γ : ℝ → ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ :=
  herglotzPotentialDampingLagrangian 1 (fun t q ↦ (1 / 2 : ℝ) * freq t ^ 2 * q ^ 2) (fun t ↦ -γ t)

/-- Definitional unfolding of `tdhoLagrangian`. -/
theorem tdhoLagrangian_def (freq γ : ℝ → ℝ) :
    tdhoLagrangian freq γ =
      herglotzPotentialDampingLagrangian 1 (fun t q ↦ (1 / 2 : ℝ) * freq t ^ 2 * q ^ 2)
        (fun t ↦ -γ t) := by rfl

@[simp, grind =]
theorem tdhoLagrangian_apply (freq γ : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    tdhoLagrangian freq γ z =
      (1 / 2 : ℝ) * z.2.2.1 ^ 2 - (1 / 2 : ℝ) * freq z.1 ^ 2 * z.2.1 ^ 2 + (-γ z.1) * z.2.2.2 := by
  rw [tdhoLagrangian_def, herglotzPotentialDampingLagrangian_def]; ring

/-- TDHO equation-of-motion residual `x''(t) + γ(t) x'(t) + freq(t)² x(t)` on `[0, tf]`. -/
def tdhoEoM (freq γ : ℝ → ℝ) (x : ℝ → ℝ) (tf t : ℝ) : ℝ :=
  derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
    γ t * derivWithin x (Icc 0 tf) t + freq t ^ 2 * x t

/-- Definitional unfolding of `tdhoEoM`. -/
theorem tdhoEoM_def (freq γ : ℝ → ℝ) (x : ℝ → ℝ) (tf : ℝ) :
    tdhoEoM freq γ x tf = fun t ↦
      derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
        γ t * derivWithin x (Icc 0 tf) t + freq t ^ 2 * x t := by rfl

@[simp, grind =]
theorem tdhoEoM_apply (freq γ : ℝ → ℝ) (x : ℝ → ℝ) (tf t : ℝ) :
    tdhoEoM freq γ x tf t =
      derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
        γ t * derivWithin x (Icc 0 tf) t + freq t ^ 2 * x t := by rfl

/-- Exact interior effective Schrödinger potential
`R(t) = -freq(t)² + (1/4) γ(t)² + (1/2) γ'(t)` of the TDHO on `[0, tf]`. -/
def tdhoEffectivePotential (freq γ : ℝ → ℝ) (tf t : ℝ) : ℝ :=
  -(freq t ^ 2) + (1 / 4 : ℝ) * γ t ^ 2 + (1 / 2 : ℝ) * derivWithin γ (Icc 0 tf) t

/-- Definitional unfolding of `tdhoEffectivePotential`. -/
theorem tdhoEffectivePotential_def (freq γ : ℝ → ℝ) (tf t : ℝ) :
    tdhoEffectivePotential freq γ tf t =
      -(freq t ^ 2) + (1 / 4 : ℝ) * γ t ^ 2 + (1 / 2 : ℝ) * derivWithin γ (Icc 0 tf) t := by rfl

/-- Linearized Taylor effective Schrödinger potential
`𝒰(t) = -ω₀² + γ₀²/4 + γ₀'/2 - 2 (ω₀ ω₀' - γ₀ γ₀' / 4) t - (ω₀'² - γ₀'² / 4) t²` obtained from
`freq(t) = ω₀ + ω₀' t` and `γ(t) = γ₀ + γ₀' t`. -/
def tdhoLinearEffectivePotential (ω₀ ω₀' γ₀ γ₀' t : ℝ) : ℝ :=
  -(ω₀ ^ 2) + γ₀ ^ 2 / 4 + γ₀' / 2 -
    2 * (ω₀ * ω₀' - γ₀ * γ₀' / 4) * t -
    (ω₀' ^ 2 - γ₀' ^ 2 / 4) * t ^ 2

/-- Definitional unfolding of `tdhoLinearEffectivePotential`. -/
theorem tdhoLinearEffectivePotential_def (ω₀ ω₀' γ₀ γ₀' t : ℝ) :
    tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t =
      -(ω₀ ^ 2) + γ₀ ^ 2 / 4 + γ₀' / 2 -
        2 * (ω₀ * ω₀' - γ₀ * γ₀' / 4) * t -
        (ω₀' ^ 2 - γ₀' ^ 2 / 4) * t ^ 2 := by rfl

/-- Dimensionless scale-independent effective potential in terms of dimensionless time `s = ω₀ t`:
`𝒰_dimless(s) = -1 + γ₀²/(4 ω₀²) + γ₀'/(2 ω₀²) - 2 (ω₀'/ω₀² - γ₀ γ₀'/(4 ω₀³)) s
  - (ω₀'²/ω₀⁴ - γ₀'²/(4 ω₀⁴)) s²`. -/
def tdhoScaleIndepPotential (ω₀ ω₀' γ₀ γ₀' s : ℝ) : ℝ :=
  -1 + γ₀ ^ 2 / (4 * ω₀ ^ 2) + γ₀' / (2 * ω₀ ^ 2) -
    2 * (ω₀' / ω₀ ^ 2 - γ₀ * γ₀' / (4 * ω₀ ^ 3)) * s -
    (ω₀' ^ 2 / ω₀ ^ 4 - γ₀' ^ 2 / (4 * ω₀ ^ 4)) * s ^ 2

/-- Definitional unfolding of `tdhoScaleIndepPotential`. -/
theorem tdhoScaleIndepPotential_def (ω₀ ω₀' γ₀ γ₀' s : ℝ) :
    tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' s =
      -1 + γ₀ ^ 2 / (4 * ω₀ ^ 2) + γ₀' / (2 * ω₀ ^ 2) -
        2 * (ω₀' / ω₀ ^ 2 - γ₀ * γ₀' / (4 * ω₀ ^ 3)) * s -
        (ω₀' ^ 2 / ω₀ ^ 4 - γ₀' ^ 2 / (4 * ω₀ ^ 4)) * s ^ 2 := by rfl

/-- Trial wavefunction `ψ₁(t) = N (1 + α t) sin(π t / tf)`. -/
def tdhoTrialPsi1 (N α tf t : ℝ) : ℝ :=
  N * (1 + α * t) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi1`. -/
theorem tdhoTrialPsi1_def (N α tf t : ℝ) :
    tdhoTrialPsi1 N α tf t = N * (1 + α * t) * Real.sin (Real.pi * t / tf) := by rfl

/-- Trial wavefunction `ψ₂(t) = N exp(α t) sin(π t / tf)`. -/
def tdhoTrialPsi2 (N α tf t : ℝ) : ℝ :=
  N * Real.exp (α * t) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi2`. -/
theorem tdhoTrialPsi2_def (N α tf t : ℝ) :
    tdhoTrialPsi2 N α tf t = N * Real.exp (α * t) * Real.sin (Real.pi * t / tf) := by rfl

/-- Trial wavefunction `ψ₃(t) = N exp(α t²) sin(π t / tf)`. -/
def tdhoTrialPsi3 (N α tf t : ℝ) : ℝ :=
  N * Real.exp (α * t ^ 2) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi3`. -/
theorem tdhoTrialPsi3_def (N α tf t : ℝ) :
    tdhoTrialPsi3 N α tf t = N * Real.exp (α * t ^ 2) * Real.sin (Real.pi * t / tf) := by rfl

/-- Trial wavefunction `ψ₄(t) = N (α + β t) sin(π t / tf)`. -/
def tdhoTrialPsi4 (N α β tf t : ℝ) : ℝ :=
  N * (α + β * t) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi4`. -/
theorem tdhoTrialPsi4_def (N α β tf t : ℝ) :
    tdhoTrialPsi4 N α β tf t = N * (α + β * t) * Real.sin (Real.pi * t / tf) := by rfl

/-- Trial wavefunction `ψ₅(t) = N (α + β t + γ t²) sin(π t / tf)`. -/
def tdhoTrialPsi5 (N α β γ tf t : ℝ) : ℝ :=
  N * (α + β * t + γ * t ^ 2) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi5`. -/
theorem tdhoTrialPsi5_def (N α β γ tf t : ℝ) :
    tdhoTrialPsi5 N α β γ tf t = N * (α + β * t + γ * t ^ 2) * Real.sin (Real.pi * t / tf) := by
  rfl

/-- Trial wavefunction `ψ₆(t) = N (α + β t + γ t² + δ t³) sin(π t / tf)`. -/
def tdhoTrialPsi6 (N α β γ δ tf t : ℝ) : ℝ :=
  N * (α + β * t + γ * t ^ 2 + δ * t ^ 3) * Real.sin (Real.pi * t / tf)

/-- Definitional unfolding of `tdhoTrialPsi6`. -/
theorem tdhoTrialPsi6_def (N α β γ δ tf t : ℝ) :
    tdhoTrialPsi6 N α β γ δ tf t =
      N * (α + β * t + γ * t ^ 2 + δ * t ^ 3) * Real.sin (Real.pi * t / tf) := by rfl

end TDHODefs

end Papers.arxiv_2205_10318

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fruzsina J. Agocs, Alex H. Barnett, "An
   Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent
   Cost", arXiv:2212.06924, https://arxiv.org/abs/2212.06924, DOI:
   https://doi.org/10.1137/23m1546609. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Riccati Phase Functions, Defect Correction, and Interval Matching

This module establishes the foundational analytic and algebraic identities for the adaptive
Riccati defect-correction ODE solver of Agocs and Barnett (`arXiv:2212.06924`).

## Main declarations

* `odeResidual`, `odeResidualReal`, `IsSecondOrderODESolOn`: residual operators and solution
  predicate for the damped second-order linear ODE `u'' + 2 * γ * u' + ω ^ 2 * u = 0`.
* `riccatiResidual`, `riccatiResidualReal`: residual operators for the nonlinear Riccati equation
  `x' + x ^ 2 + 2 * γ * x + ω ^ 2 = 0`.
* `odeResidual_cexp_eq`, `odeResidual_cexp_eq_zero_iff`, `odeResidualReal_cexp_eq`,
  `odeResidualReal_cexp_eq_zero_iff`, `odeResidual_cexp_scaled_eq`: exact logarithmic-derivative
  correspondence between the second-order linear ODE and the Riccati equation for `u = exp ∘ z`
  with `z' = x`.
* `kummerResidual`, `kummerBetaDeriv`, `kummerRiccatiPhase`, `deriv_kummerBetaDeriv_eq`,
  `riccatiResidualReal_kummerRiccatiPhase`, `kummer_to_riccati`, `kummer_to_riccati_contDiffAt`:
  Kummer's phase equation and its bridge to the undamped Riccati equation via
  `x = i * α' - α'' / (2 * α')`.
* `riccatiIter`, `riccatiResidual_riccatiIter_zero`, `riccatiResidual_riccatiIter_zero_undamped`,
  `riccatiIter_one_undamped`, `riccatiResidual_riccatiIter_one_undamped`,
  `riccatiIter_two_undamped`, `riccatiResidual_riccatiIter_two_undamped`, `wkbTerm`,
  `wkbTerm_zero_sq`, `wkbTerm_recurrence_cancel`: Riccati defect-correction iteration, early
  iterates, and WKB coefficient recursion.
* `riccatiResidual_step_eq`, `riccatiResidual_riccatiIter_succ`,
  `differentiableOn_riccatiResidual`, `differentiableOn_riccatiIter_succ`,
  `riccatiResidual_riccatiIter_succ_on`, `riccatiResidualReal_step_eq`,
  `riccatiResidualReal_step_contDiffOn`, `riccatiIter_add_eq`: residual update identity on `ℂ` and
  `ℝ`, holomorphicity propagation on open domains, and telescoping sum formula for `x_j + γ`.
* `uFrom`, `uFrom_self`, `uFrom_ne_zero`, `hasDerivAt_uFrom`, `hasDerivWithinAt_uFrom_Icc`,
  `odeResidualReal_uFrom_eq`, `odeResidualReal_uFrom_div_eq`,
  `odeResidualReal_uFrom_zero_div_eq`: phase-integral exponential ansatz and exact equality
  between relative ODE residual and Riccati residual.
* `matchCoeffPlus`, `matchCoeffMinus`, `existsUnique_matchCoeffs`, `odeResidualReal_linear_comb`,
  `matchedSolution_at_start`, `deriv_matchedSolution_at_start`,
  `odeResidualReal_matchedSolution`, `matchedSolution_on_Icc`: Cauchy-data matching of conjugate
  phase solutions across a timestep interval.

## Source correspondence

Formalizes material from `main-expanded.tex` (`arXiv:2212.06924`):

- `\eqref{ode}`, `\eqref{ic0}`, `\eqref{ic1}`: `odeResidual`, `odeResidualReal`,
  `IsSecondOrderODESolOn`.
- `\eqref{odewkb}`, `\eqref{riccwkb}`, `\eqref{wkbexpansion}`, `\eqref{wkbrecur}`:
  `odeResidual_cexp_scaled_eq`, `wkbTerm`, `wkbTerm_zero_sq`, `wkbTerm_recurrence_cancel`.
- `\eqref{kummer}` and the Kummer-to-Riccati bridge: `kummerResidual`, `kummerBetaDeriv`,
  `kummerRiccatiPhase`, `deriv_kummerBetaDeriv_eq`, `riccatiResidualReal_kummerRiccatiPhase`,
  `kummer_to_riccati`, `kummer_to_riccati_contDiffAt`.
- `\eqref{ricc}`, `\eqref{R}`: `riccatiResidual`, `riccatiResidualReal`, `odeResidual_cexp_eq`,
  `odeResidual_cexp_eq_zero_iff`, `odeResidualReal_cexp_eq`, `odeResidualReal_cexp_eq_zero_iff`.
- `\eqref{init}`, `\eqref{iter}`, `\eqref{x1R1}`: `riccatiIter`,
  `riccatiResidual_riccatiIter_zero`, `riccatiResidual_riccatiIter_zero_undamped`,
  `riccatiIter_one_undamped`, `riccatiResidual_riccatiIter_one_undamped`,
  `riccatiIter_two_undamped`, `riccatiResidual_riccatiIter_two_undamped`.
- , `\eqref{Riter}`: `riccatiResidual_step_eq`,
  `riccatiResidual_riccatiIter_succ`, `riccatiResidual_riccatiIter_succ_on`,
  `riccatiResidualReal_step_eq`, `riccatiResidualReal_step_contDiffOn`.
- Telescope identity in the proof of : `riccatiIter_add_eq`.
- `\eqref{upm}` and Cauchy-data linear system: `uFrom`, `matchCoeffPlus`, `matchCoeffMinus`,
  `existsUnique_matchCoeffs`, `matchedSolution_at_start`, `deriv_matchedSolution_at_start`,
  `odeResidualReal_matchedSolution`, `matchedSolution_on_Icc`.
- , `\eqref{Rode}`: `odeResidualReal_uFrom_div_eq`,
  `odeResidualReal_uFrom_zero_div_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_06924

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Second-Order Linear ODE and Riccati Residual -/

/-- Residual of the damped second-order linear ODE `u'' + 2 * γ * u' + ω ^ 2 * u = 0` on `ℂ`. -/
noncomputable def odeResidual (ω γ u : ℂ → ℂ) (t : ℂ) : ℂ :=
  deriv (deriv u) t + 2 * γ t * deriv u t + (ω t) ^ 2 * u t

/-- Explicit defining formula for `odeResidual`. -/
theorem odeResidual_def (ω γ u : ℂ → ℂ) (t : ℂ) :
    odeResidual ω γ u t = deriv (deriv u) t + 2 * γ t * deriv u t + (ω t) ^ 2 * u t := rfl

/-- Evaluation lemma for `odeResidual`. -/
@[simp, grind =]
theorem odeResidual_apply (ω γ u : ℂ → ℂ) (t : ℂ) :
    odeResidual ω γ u t = deriv (deriv u) t + 2 * γ t * deriv u t + (ω t) ^ 2 * u t := rfl

/-- Residual of the damped second-order linear ODE `u'' + 2 * γ * u' + ω ^ 2 * u = 0` for
real-valued coefficients `ω, γ : ℝ → ℝ` and complex-valued solution `u : ℝ → ℂ`. -/
noncomputable def odeResidualReal (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv u) t + 2 * (γ t : ℂ) * deriv u t + (ω t : ℂ) ^ 2 * u t

/-- Explicit defining formula for `odeResidualReal`. -/
theorem odeResidualReal_def (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (t : ℝ) :
    odeResidualReal ω γ u t =
      deriv (deriv u) t + 2 * (γ t : ℂ) * deriv u t + (ω t : ℂ) ^ 2 * u t := rfl

/-- Evaluation lemma for `odeResidualReal`. -/
@[simp, grind =]
theorem odeResidualReal_apply (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (t : ℝ) :
    odeResidualReal ω γ u t =
      deriv (deriv u) t + 2 * (γ t : ℂ) * deriv u t + (ω t : ℂ) ^ 2 * u t := rfl

/-- A function `u : ℝ → ℂ` solves the damped second-order linear ODE on `S ⊆ ℝ` if `u` and
`deriv u` are differentiable at every `t ∈ S` and `odeResidualReal ω γ u t = 0` on `S`. -/
def IsSecondOrderODESolOn (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧ odeResidualReal ω γ u t = 0

/-- Explicit defining formula for `IsSecondOrderODESolOn`. -/
theorem isSecondOrderODESolOn_def (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (S : Set ℝ) :
    IsSecondOrderODESolOn ω γ u S =
      (∀ t ∈ S, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
        odeResidualReal ω γ u t = 0) := rfl

/-- Characterization of `IsSecondOrderODESolOn`. -/
@[simp, grind =]
theorem isSecondOrderODESolOn_iff (ω γ : ℝ → ℝ) (u : ℝ → ℂ) (S : Set ℝ) :
    IsSecondOrderODESolOn ω γ u S ↔
      ∀ t ∈ S, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
        odeResidualReal ω γ u t = 0 := Iff.rfl

/-- Residual of the nonlinear Riccati equation `x' + x ^ 2 + 2 * γ * x + ω ^ 2` on `ℂ`. -/
noncomputable def riccatiResidual (ω γ x : ℂ → ℂ) (t : ℂ) : ℂ :=
  deriv x t + (x t) ^ 2 + 2 * γ t * x t + (ω t) ^ 2

/-- Explicit defining formula for `riccatiResidual`. -/
theorem riccatiResidual_def (ω γ x : ℂ → ℂ) (t : ℂ) :
    riccatiResidual ω γ x t = deriv x t + (x t) ^ 2 + 2 * γ t * x t + (ω t) ^ 2 := rfl

/-- Evaluation lemma for `riccatiResidual`. -/
@[simp, grind =]
theorem riccatiResidual_apply (ω γ x : ℂ → ℂ) (t : ℂ) :
    riccatiResidual ω γ x t = deriv x t + (x t) ^ 2 + 2 * γ t * x t + (ω t) ^ 2 := rfl

/-- Residual of the nonlinear Riccati equation for real-valued coefficients `ω, γ : ℝ → ℝ` and
complex-valued phase derivative `x : ℝ → ℂ`. -/
noncomputable def riccatiResidualReal (ω γ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv x t + (x t) ^ 2 + 2 * (γ t : ℂ) * x t + (ω t : ℂ) ^ 2

/-- Explicit defining formula for `riccatiResidualReal`. -/
theorem riccatiResidualReal_def (ω γ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) :
    riccatiResidualReal ω γ x t =
      deriv x t + (x t) ^ 2 + 2 * (γ t : ℂ) * x t + (ω t : ℂ) ^ 2 := rfl

/-- Evaluation lemma for `riccatiResidualReal`. -/
@[simp, grind =]
theorem riccatiResidualReal_apply (ω γ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) :
    riccatiResidualReal ω γ x t =
      deriv x t + (x t) ^ 2 + 2 * (γ t : ℂ) * x t + (ω t : ℂ) ^ 2 := rfl

/-- Complex logarithmic-derivative identity: if `z' = x` near `t` and `x` is differentiable at `t`,
then the second-order ODE residual of `u = exp ∘ z` at `t` equals `exp (z t)` times the Riccati
residual of `x` at `t`. -/
theorem odeResidual_cexp_eq (ω γ z x : ℂ → ℂ) {t : ℂ}
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (x s) s) (hx : DifferentiableAt ℂ x t) :
    odeResidual ω γ (fun s ↦ Complex.exp (z s)) t =
      Complex.exp (z t) * riccatiResidual ω γ x t := by
  have hzu : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r ↦ Complex.exp (z r)) (Complex.exp (z s) * x s) s :=
    hz.mono fun s hs ↦ hs.cexp
  have heq : deriv (fun r ↦ Complex.exp (z r)) =ᶠ[𝓝 t] fun s ↦ Complex.exp (z s) * x s :=
    hzu.mono fun s hs ↦ hs.deriv
  have h1 : HasDerivAt (fun r ↦ Complex.exp (z r)) (Complex.exp (z t) * x t) t :=
    hzu.self_of_nhds
  have h2 : HasDerivAt (fun s ↦ Complex.exp (z s) * x s)
      ((Complex.exp (z t) * x t) * x t + Complex.exp (z t) * deriv x t) t :=
    h1.mul hx.hasDerivAt
  rw [odeResidual_apply, riccatiResidual_apply, heq.deriv_eq, h1.deriv, h2.deriv]
  ring

/-- On `ℂ`, `exp ∘ z` satisfies the second-order ODE at `t` if and only if `x = z'` has zero
Riccati residual at `t`. -/
theorem odeResidual_cexp_eq_zero_iff (ω γ z x : ℂ → ℂ) {t : ℂ}
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (x s) s) (hx : DifferentiableAt ℂ x t) :
    odeResidual ω γ (fun s ↦ Complex.exp (z s)) t = 0 ↔ riccatiResidual ω γ x t = 0 := by
  rw [odeResidual_cexp_eq ω γ z x hz hx, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- Real-variable logarithmic-derivative identity: if `z' = x` near `t : ℝ` and `x` is
differentiable at `t`, then the ODE residual of `exp ∘ z` equals `exp (z t)` times the Riccati
residual of `x`. -/
theorem odeResidualReal_cexp_eq (ω γ : ℝ → ℝ) (z x : ℝ → ℂ) {t : ℝ}
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (x s) s) (hx : DifferentiableAt ℝ x t) :
    odeResidualReal ω γ (fun s ↦ Complex.exp (z s)) t =
      Complex.exp (z t) * riccatiResidualReal ω γ x t := by
  have hzu : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r ↦ Complex.exp (z r)) (Complex.exp (z s) * x s) s :=
    hz.mono fun s hs ↦ hs.cexp
  have heq : deriv (fun r ↦ Complex.exp (z r)) =ᶠ[𝓝 t] fun s ↦ Complex.exp (z s) * x s :=
    hzu.mono fun s hs ↦ hs.deriv
  have h1 : HasDerivAt (fun r ↦ Complex.exp (z r)) (Complex.exp (z t) * x t) t :=
    hzu.self_of_nhds
  have h2 : HasDerivAt (fun s ↦ Complex.exp (z s) * x s)
      ((Complex.exp (z t) * x t) * x t + Complex.exp (z t) * deriv x t) t :=
    h1.mul hx.hasDerivAt
  rw [odeResidualReal_apply, riccatiResidualReal_apply, heq.deriv_eq, h1.deriv, h2.deriv]
  ring

/-- On `ℝ`, `exp ∘ z` satisfies the second-order ODE at `t` if and only if `x = z'` has zero
Riccati residual at `t`. -/
theorem odeResidualReal_cexp_eq_zero_iff (ω γ : ℝ → ℝ) (z x : ℝ → ℂ) {t : ℝ}
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (x s) s) (hx : DifferentiableAt ℝ x t) :
    odeResidualReal ω γ (fun s ↦ Complex.exp (z s)) t = 0 ↔
      riccatiResidualReal ω γ x t = 0 := by
  rw [odeResidualReal_cexp_eq ω γ z x hz hx, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- WKB rescaling identity: substituting `u(t) = exp (ω₀ * z(t))` with `z' = x` into
`u'' + 2 * γ * u' + ω₀ ^ 2 * Ω ^ 2 * u` produces `ω₀ * exp (ω₀ * z(t))` times the rescaled
Riccati expression `x' + 2 * γ * x + ω₀ * x ^ 2 + ω₀ * Ω ^ 2`. -/
theorem odeResidual_cexp_scaled_eq (ω₀ : ℂ) (Ω γ z x : ℂ → ℂ) {t : ℂ}
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (x s) s) (hx : DifferentiableAt ℂ x t) :
    odeResidual (fun s ↦ ω₀ * Ω s) γ (fun s ↦ Complex.exp (ω₀ * z s)) t =
      ω₀ * Complex.exp (ω₀ * z t) *
        (deriv x t + 2 * γ t * x t + ω₀ * (x t) ^ 2 + ω₀ * (Ω t) ^ 2) := by
  have hscaled := odeResidual_cexp_eq (fun s ↦ ω₀ * Ω s) γ (fun s ↦ ω₀ * z s)
    (fun s ↦ ω₀ * x s) (hz.mono fun s hs ↦ hs.const_mul ω₀) (hx.const_mul ω₀)
  rw [hscaled, riccatiResidual_apply, deriv_const_mul _ hx]
  ring

/-! ### 2. Kummer's Equation and the Kummer-to-Riccati Bridge -/

/-- Residual of Kummer's phase equation
`(3 / 4) * (α'' / α') ^ 2 - (1 / 2) * (α''' / α') - (α') ^ 2 + ω ^ 2`. -/
noncomputable def kummerResidual (ω α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (deriv (deriv α) t / deriv α t) ^ 2 -
    (1 / 2 : ℝ) * (deriv (deriv (deriv α)) t / deriv α t) - (deriv α t) ^ 2 + (ω t) ^ 2

/-- Explicit defining formula for `kummerResidual`. -/
theorem kummerResidual_def (ω α : ℝ → ℝ) (t : ℝ) :
    kummerResidual ω α t =
      (3 / 4 : ℝ) * (deriv (deriv α) t / deriv α t) ^ 2 -
        (1 / 2 : ℝ) * (deriv (deriv (deriv α)) t / deriv α t) - (deriv α t) ^ 2 + (ω t) ^ 2 :=
  rfl

/-- Evaluation lemma for `kummerResidual`. -/
@[simp, grind =]
theorem kummerResidual_apply (ω α : ℝ → ℝ) (t : ℝ) :
    kummerResidual ω α t =
      (3 / 4 : ℝ) * (deriv (deriv α) t / deriv α t) ^ 2 -
        (1 / 2 : ℝ) * (deriv (deriv (deriv α)) t / deriv α t) - (deriv α t) ^ 2 + (ω t) ^ 2 :=
  rfl

/-- Real damping derivative `β'(t) = -α''(t) / (2 * α'(t))` associated to a Kummer phase
function `α`. -/
noncomputable def kummerBetaDeriv (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv α) t / (2 * deriv α t)

/-- Explicit defining formula for `kummerBetaDeriv`. -/
theorem kummerBetaDeriv_def (α : ℝ → ℝ) (t : ℝ) :
    kummerBetaDeriv α t = -deriv (deriv α) t / (2 * deriv α t) := rfl

/-- Evaluation lemma for `kummerBetaDeriv`. -/
@[simp, grind =]
theorem kummerBetaDeriv_apply (α : ℝ → ℝ) (t : ℝ) :
    kummerBetaDeriv α t = -deriv (deriv α) t / (2 * deriv α t) := rfl

/-- Complex Riccati phase derivative `x(t) = i * α'(t) + β'(t)` induced by a Kummer phase `α`. -/
noncomputable def kummerRiccatiPhase (α : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.I * ((deriv α t : ℝ) : ℂ) + (kummerBetaDeriv α t : ℂ)

/-- Explicit defining formula for `kummerRiccatiPhase`. -/
theorem kummerRiccatiPhase_def (α : ℝ → ℝ) (t : ℝ) :
    kummerRiccatiPhase α t = Complex.I * ((deriv α t : ℝ) : ℂ) + (kummerBetaDeriv α t : ℂ) :=
  rfl

/-- Evaluation lemma for `kummerRiccatiPhase`. -/
@[simp, grind =]
theorem kummerRiccatiPhase_apply (α : ℝ → ℝ) (t : ℝ) :
    kummerRiccatiPhase α t = Complex.I * ((deriv α t : ℝ) : ℂ) + (kummerBetaDeriv α t : ℂ) :=
  rfl

private theorem hasDerivAt_kummerBetaDeriv (α : ℝ → ℝ) {t : ℝ}
    (hα1 : DifferentiableAt ℝ (deriv α) t) (hα2 : DifferentiableAt ℝ (deriv (deriv α)) t)
    (hα0 : deriv α t ≠ 0) :
    HasDerivAt (kummerBetaDeriv α)
      ((-(deriv (deriv (deriv α)) t) * (2 * deriv α t) -
        (-deriv (deriv α) t) * (2 * deriv (deriv α) t)) / (2 * deriv α t) ^ 2) t := by
  have hden : 2 * deriv α t ≠ 0 := mul_ne_zero two_ne_zero hα0
  have hnum : HasDerivAt (fun s ↦ -deriv (deriv α) s) (-deriv (deriv (deriv α)) t) t :=
    hα2.hasDerivAt.neg
  have hden' : HasDerivAt (fun s ↦ 2 * deriv α s) (2 * deriv (deriv α) t) t :=
    hα1.hasDerivAt.const_mul 2
  simpa only [kummerBetaDeriv] using! hnum.div hden' hden

/-- Rewriting Kummer's residual in terms of `β' = -α'' / (2 * α')`:
`β'' - (α') ^ 2 + (β') ^ 2 + ω ^ 2 = kummerResidual ω α`. -/
theorem deriv_kummerBetaDeriv_eq (ω α : ℝ → ℝ) {t : ℝ}
    (hα1 : DifferentiableAt ℝ (deriv α) t) (hα2 : DifferentiableAt ℝ (deriv (deriv α)) t)
    (hα0 : deriv α t ≠ 0) :
    deriv (kummerBetaDeriv α) t - (deriv α t) ^ 2 + (kummerBetaDeriv α t) ^ 2 + (ω t) ^ 2 =
      kummerResidual ω α t := by
  have hβ := hasDerivAt_kummerBetaDeriv α hα1 hα2 hα0
  rw [hβ.deriv, kummerBetaDeriv_apply, kummerResidual_apply]
  field_simp [hα0]
  ring

/-- The complex Riccati phase `x = i * α' + β'` has undamped Riccati residual equal to the real
Kummer residual embedded in `ℂ`. -/
theorem riccatiResidualReal_kummerRiccatiPhase (ω α : ℝ → ℝ) {t : ℝ}
    (hα1 : DifferentiableAt ℝ (deriv α) t) (hα2 : DifferentiableAt ℝ (deriv (deriv α)) t)
    (hα0 : deriv α t ≠ 0) :
    riccatiResidualReal ω 0 (kummerRiccatiPhase α) t = (kummerResidual ω α t : ℂ) := by
  have hβ := hasDerivAt_kummerBetaDeriv α hα1 hα2 hα0
  have hx : HasDerivAt (kummerRiccatiPhase α)
      (Complex.I * ((deriv (deriv α) t : ℝ) : ℂ) +
        ((deriv (kummerBetaDeriv α) t : ℝ) : ℂ)) t := by
    have h1 := (hα1.hasDerivAt.ofReal_comp).const_mul Complex.I
    have h2 := hβ.ofReal_comp
    rw [← hβ.deriv] at h2
    exact h1.add h2
  have hreal := deriv_kummerBetaDeriv_eq ω α hα1 hα2 hα0
  have hre_c : ((deriv (kummerBetaDeriv α) t - (deriv α t) ^ 2 +
      (kummerBetaDeriv α t) ^ 2 + (ω t) ^ 2 : ℝ) : ℂ) = (kummerResidual ω α t : ℂ) := by
    exact_mod_cast hreal
  rw [riccatiResidualReal_apply, hx.deriv, kummerRiccatiPhase_apply, ← hre_c,
    kummerBetaDeriv_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul]
  push_cast
  have hα0c : ((deriv α t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
  field_simp [hα0c]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Kummer-to-Riccati bridge: if `α` is three times differentiable at `t` with `α'(t) ≠ 0` and
satisfies Kummer's equation `kummerResidual ω α t = 0`, then `β' = -α'' / (2 * α')` satisfies
`β'' - (α') ^ 2 + (β') ^ 2 + ω ^ 2 = 0` and `x = i * α' + β'` has zero undamped Riccati
residual at `t`. -/
theorem kummer_to_riccati (ω α : ℝ → ℝ) {t : ℝ}
    (hα1 : DifferentiableAt ℝ (deriv α) t) (hα2 : DifferentiableAt ℝ (deriv (deriv α)) t)
    (hα0 : deriv α t ≠ 0) (hk : kummerResidual ω α t = 0) :
    (deriv (kummerBetaDeriv α) t - (deriv α t) ^ 2 + (kummerBetaDeriv α t) ^ 2 + (ω t) ^ 2 = 0) ∧
      riccatiResidualReal ω 0 (kummerRiccatiPhase α) t = 0 := by
  refine ⟨?_, ?_⟩
  · rw [deriv_kummerBetaDeriv_eq ω α hα1 hα2 hα0, hk]
  · rw [riccatiResidualReal_kummerRiccatiPhase ω α hα1 hα2 hα0, hk, Complex.ofReal_zero]

/-- Smoothness-bundle corollary of `kummer_to_riccati` assuming `ContDiffAt ℝ 3 α t`. -/
theorem kummer_to_riccati_contDiffAt (ω α : ℝ → ℝ) {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hα0 : deriv α t ≠ 0) (hk : kummerResidual ω α t = 0) :
    (deriv (kummerBetaDeriv α) t - (deriv α t) ^ 2 + (kummerBetaDeriv α t) ^ 2 + (ω t) ^ 2 = 0) ∧
      riccatiResidualReal ω 0 (kummerRiccatiPhase α) t = 0 := by
  have hα' : ContDiffWithinAt ℝ 2 (derivWithin α Set.univ) Set.univ t :=
    hα.contDiffWithinAt.derivWithin uniqueDiffOn_univ (by norm_num) (Set.mem_univ t)
  have hα1 : ContDiffAt ℝ 2 (deriv α) t := by
    simpa only [derivWithin_univ, contDiffWithinAt_univ] using hα'
  have hα'' : ContDiffWithinAt ℝ 1 (derivWithin (deriv α) Set.univ) Set.univ t :=
    hα1.contDiffWithinAt.derivWithin uniqueDiffOn_univ (by norm_num) (Set.mem_univ t)
  have hα2 : ContDiffAt ℝ 1 (deriv (deriv α)) t := by
    simpa only [derivWithin_univ, contDiffWithinAt_univ] using hα''
  exact kummer_to_riccati ω α (hα1.differentiableAt (by norm_num))
    (hα2.differentiableAt (by norm_num)) hα0 hk

/-! ### 3. Defect Correction Recurrence, Early Iterates, and WKB Recursion -/

/-- Riccati defect-correction iteration initialized at `x₀(t) = sign * i * ω(t)` and updated via
`x_{j+1}(t) = x_j(t) - R[x_j](t) / (2 * (x_j(t) + γ(t)))`. -/
noncomputable def riccatiIter (ω γ : ℂ → ℂ) (sign : ℂ) : ℕ → ℂ → ℂ
  | 0, t => sign * Complex.I * ω t
  | j + 1, t =>
      riccatiIter ω γ sign j t -
        riccatiResidual ω γ (riccatiIter ω γ sign j) t /
          (2 * (riccatiIter ω γ sign j t + γ t))

/-- Base step of `riccatiIter`. -/
@[simp, grind =]
theorem riccatiIter_zero (ω γ : ℂ → ℂ) (sign t : ℂ) :
    riccatiIter ω γ sign 0 t = sign * Complex.I * ω t := rfl

/-- Recursive step of `riccatiIter`. -/
@[simp, grind =]
theorem riccatiIter_succ (ω γ : ℂ → ℂ) (sign : ℂ) (j : ℕ) (t : ℂ) :
    riccatiIter ω γ sign (j + 1) t =
      riccatiIter ω γ sign j t -
        riccatiResidual ω γ (riccatiIter ω γ sign j) t /
          (2 * (riccatiIter ω γ sign j t + γ t)) := rfl

/-- Initial residual identity for any sign and damping `γ`: when `ω` is differentiable at `t`,
`R[x₀](t) = sign * i * ω'(t) + 2 * sign * i * γ(t) * ω(t) + (1 - sign ^ 2) * ω(t) ^ 2`.
In particular, when `sign ^ 2 = 1`, `R[x₀](t) = sign * i * (ω'(t) + 2 * γ(t) * ω(t))`. -/
theorem riccatiResidual_riccatiIter_zero (ω γ : ℂ → ℂ) (sign : ℂ) {t : ℂ}
    (hω : DifferentiableAt ℂ ω t) :
    riccatiResidual ω γ (riccatiIter ω γ sign 0) t =
      sign * Complex.I * deriv ω t + 2 * sign * Complex.I * γ t * ω t +
        (1 - sign ^ 2) * (ω t) ^ 2 := by
  have hd : HasDerivAt (riccatiIter ω γ sign 0) (sign * Complex.I * deriv ω t) t := by
    simpa only [riccatiIter] using hω.hasDerivAt.const_mul (sign * Complex.I)
  rw [riccatiResidual_apply, hd.deriv, riccatiIter_zero]
  linear_combination (ω t) ^ 2 * Complex.I_sq * sign ^ 2

/-- Initial undamped residual for `x₀ = i * ω`: `R[x₀](t) = i * ω'(t)`. -/
theorem riccatiResidual_riccatiIter_zero_undamped (ω : ℂ → ℂ) {t : ℂ}
    (hω : DifferentiableAt ℂ ω t) :
    riccatiResidual ω 0 (riccatiIter ω 0 1 0) t = Complex.I * deriv ω t := by
  rw [riccatiResidual_riccatiIter_zero ω 0 1 hω]
  simp

/-- Closed-form expression for the first undamped iterate:
`x₁(t) = i * ω(t) - ω'(t) / (2 * ω(t))` whenever `ω` is differentiable at `t` and `ω(t) ≠ 0`. -/
theorem riccatiIter_one_undamped (ω : ℂ → ℂ) {t : ℂ}
    (hω : DifferentiableAt ℂ ω t) (hω0 : ω t ≠ 0) :
    riccatiIter ω 0 1 1 t = Complex.I * ω t - deriv ω t / (2 * ω t) := by
  rw [riccatiIter_succ, riccatiResidual_riccatiIter_zero_undamped ω hω, riccatiIter_zero]
  simp only [Pi.zero_apply, add_zero, one_mul]
  field_simp [Complex.I_ne_zero, hω0]

/-- Exact residual of the first undamped iterate `x₁`:
`R[x₁](t) = -ω''(t) / (2 * ω(t)) + 3 * (ω'(t)) ^ 2 / (4 * ω(t) ^ 2)`. -/
theorem riccatiResidual_riccatiIter_one_undamped (ω : ℂ → ℂ) {t : ℂ}
    (hω : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ ω s)
    (hω' : DifferentiableAt ℂ (deriv ω) t) (hω0 : ω t ≠ 0) :
    riccatiResidual ω 0 (riccatiIter ω 0 1 1) t =
      -deriv (deriv ω) t / (2 * ω t) + 3 * (deriv ω t) ^ 2 / (4 * (ω t) ^ 2) := by
  have hω_cont : ContinuousAt ω t := hω.self_of_nhds.continuousAt
  have hω_ne : ∀ᶠ s in 𝓝 t, ω s ≠ 0 := hω_cont.eventually_ne hω0
  have heq : riccatiIter ω 0 1 1 =ᶠ[𝓝 t] fun s ↦ Complex.I * ω s - deriv ω s / (2 * ω s) := by
    filter_upwards [hω, hω_ne] with s hs hs0
    exact riccatiIter_one_undamped ω hs hs0
  have hωt : DifferentiableAt ℂ ω t := hω.self_of_nhds
  have hdiv : HasDerivAt (fun s ↦ deriv ω s / (2 * ω s))
      ((deriv (deriv ω) t * (2 * ω t) - deriv ω t * (2 * deriv ω t)) / (2 * ω t) ^ 2) t :=
    hω'.hasDerivAt.div (hωt.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hω0)
  have h1 : HasDerivAt (fun s ↦ Complex.I * ω s - deriv ω s / (2 * ω s))
      (Complex.I * deriv ω t -
        (deriv (deriv ω) t * (2 * ω t) - deriv ω t * (2 * deriv ω t)) / (2 * ω t) ^ 2) t :=
    (hωt.hasDerivAt.const_mul Complex.I).sub hdiv
  rw [riccatiResidual_apply, heq.deriv_eq, h1.deriv, riccatiIter_one_undamped ω hωt hω0]
  simp only [Pi.zero_apply, zero_mul, mul_zero]
  field_simp [hω0]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Closed-form expression for the second undamped iterate `x₂(t) = x₁(t) - R[x₁](t) / (2 * x₁(t))`:
when `ω` is twice differentiable near `t` and `ω(t) ≠ 0`,
`x₂(t) = i * ω(t) - ω'(t) / (2 * ω(t)) + δ₁(t)` with
`δ₁(t) = (ω''(t) / (2 * ω(t)) - 3 * ω'(t)^2 / (4 * ω(t)^2)) / (2 * i * ω(t) - ω'(t) / ω(t))`. -/
theorem riccatiIter_two_undamped (ω : ℂ → ℂ) {t : ℂ}
    (hω : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ ω s)
    (hω' : DifferentiableAt ℂ (deriv ω) t) (hω0 : ω t ≠ 0) :
    riccatiIter ω 0 1 2 t =
      Complex.I * ω t - deriv ω t / (2 * ω t) +
        (deriv (deriv ω) t / (2 * ω t) - 3 * (deriv ω t) ^ 2 / (4 * (ω t) ^ 2)) /
          (2 * Complex.I * ω t - deriv ω t / ω t) := by
  have hωt : DifferentiableAt ℂ ω t := hω.self_of_nhds
  rw [riccatiIter_succ, riccatiIter_one_undamped ω hωt hω0,
    riccatiResidual_riccatiIter_one_undamped ω hω hω' hω0]
  simp only [Pi.zero_apply, add_zero]
  have hden : 2 * (Complex.I * ω t - deriv ω t / (2 * ω t)) =
      2 * Complex.I * ω t - deriv ω t / ω t := by
    field_simp [hω0]
  rw [hden]
  ring

/-- Residual update identity specialized to the second undamped iterate `x₂ = x₁ + δ₁`:
`R[x₂](t) = δ₁'(t) + δ₁(t)^2` whenever `x₁, R[x₁]` are differentiable at `t` and `x₁(t) ≠ 0`. -/
theorem riccatiResidual_riccatiIter_two_undamped (ω : ℂ → ℂ) {t : ℂ}
    (hx₁ : DifferentiableAt ℂ (riccatiIter ω 0 1 1) t)
    (hR₁ : DifferentiableAt ℂ (riccatiResidual ω 0 (riccatiIter ω 0 1 1)) t)
    (hx₁0 : riccatiIter ω 0 1 1 t ≠ 0) :
    let δ₁ : ℂ → ℂ := fun z ↦
      -riccatiResidual ω 0 (riccatiIter ω 0 1 1) z / (2 * riccatiIter ω 0 1 1 z)
    riccatiResidual ω 0 (riccatiIter ω 0 1 2) t = deriv δ₁ t + (δ₁ t) ^ 2 := by
  intro δ₁
  have hδ₁ : HasDerivAt δ₁ (deriv δ₁ t) t := by
    have hnum : DifferentiableAt ℂ (fun z ↦ -riccatiResidual ω 0 (riccatiIter ω 0 1 1) z) t :=
      hR₁.neg
    have hden : DifferentiableAt ℂ (fun z ↦ 2 * riccatiIter ω 0 1 1 z) t := hx₁.const_mul 2
    exact (hnum.div hden (mul_ne_zero two_ne_zero hx₁0)).hasDerivAt
  have hfun : riccatiIter ω 0 1 2 = fun z ↦ riccatiIter ω 0 1 1 z + δ₁ z := by
    ext z
    rw [riccatiIter_succ]
    simp only [δ₁, Pi.zero_apply, add_zero]
    ring
  have hsum : HasDerivAt (riccatiIter ω 0 1 2) (deriv (riccatiIter ω 0 1 1) t + deriv δ₁ t) t := by
    rw [hfun]
    exact hx₁.hasDerivAt.add hδ₁
  rw [riccatiResidual_apply, hsum.deriv, riccatiIter_succ]
  simp only [Pi.zero_apply, add_zero, zero_mul, mul_zero]
  have hR₁_eq : deriv (riccatiIter ω 0 1 1) t =
      riccatiResidual ω 0 (riccatiIter ω 0 1 1) t - (riccatiIter ω 0 1 1 t) ^ 2 -
        (ω t) ^ 2 := by
    rw [riccatiResidual_apply]
    simp only [Pi.zero_apply, zero_mul, mul_zero]
    ring
  dsimp only [δ₁]
  rw [hR₁_eq]
  field_simp [hx₁0]
  ring

/-- WKB asymptotic recursion coefficients `x_j(t)` for the undamped rescaled equation
`x' + ω₀ * x ^ 2 + ω₀ * Ω ^ 2 = 0`: `x₀ = sign * i * Ω` and
`x_{j+1} = -(1 / (2 * x₀)) * (x_j' + ∑ k ∈ [1, j], x_k * x_{j+1-k})`. -/
noncomputable def wkbTerm (Ω : ℂ → ℂ) (sign : ℂ) : ℕ → ℂ → ℂ
  | 0, t => sign * Complex.I * Ω t
  | j + 1, t =>
      -(deriv (wkbTerm Ω sign j) t +
        ∑ k : Fin j, wkbTerm Ω sign (k.1 + 1) t * wkbTerm Ω sign (j - k.1) t) /
          (2 * wkbTerm Ω sign 0 t)
termination_by j => j
decreasing_by
  · exact Nat.lt_succ_self _
  · exact Nat.succ_lt_succ (Fin.isLt _)
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  · exact Nat.zero_lt_succ _

/-- Base term of the WKB recursion `wkbTerm`. -/
@[simp, grind =]
theorem wkbTerm_zero (Ω : ℂ → ℂ) (sign t : ℂ) :
    wkbTerm Ω sign 0 t = sign * Complex.I * Ω t := by
  simp [wkbTerm]

/-- Inductive step of the WKB recursion `wkbTerm`. -/
@[simp, grind =]
theorem wkbTerm_succ (Ω : ℂ → ℂ) (sign : ℂ) (j : ℕ) (t : ℂ) :
    wkbTerm Ω sign (j + 1) t =
      -(deriv (wkbTerm Ω sign j) t +
        ∑ k ∈ Finset.Icc 1 j, wkbTerm Ω sign k t * wkbTerm Ω sign (j + 1 - k) t) /
          (2 * wkbTerm Ω sign 0 t) := by
  conv_lhs => unfold wkbTerm
  congr 3
  have hfin :
      (∑ k : Fin j, wkbTerm Ω sign (k.1 + 1) t * wkbTerm Ω sign (j - k.1) t) =
        ∑ k ∈ Finset.range j, wkbTerm Ω sign (k + 1) t * wkbTerm Ω sign (j - k) t :=
    Fin.sum_univ_eq_sum_range (fun k ↦ wkbTerm Ω sign (k + 1) t * wkbTerm Ω sign (j - k) t) j
  rw [hfin]
  have hIcc : Finset.Icc 1 j = Finset.image Nat.succ (Finset.range j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkj⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]

/-- Leading-order WKB cancellation: `x₀ ^ 2 + Ω ^ 2 = 0` when `sign ^ 2 = 1`. -/
theorem wkbTerm_zero_sq (Ω : ℂ → ℂ) {sign t : ℂ} (hsign : sign ^ 2 = 1) :
    (wkbTerm Ω sign 0 t) ^ 2 + (Ω t) ^ 2 = 0 := by
  rw [wkbTerm_zero, mul_pow, mul_pow, Complex.I_sq, hsign]
  ring

/-- Order-by-order cancellation in the WKB recursion: for every `m ≥ 1`, assuming `Ω t ≠ 0` and
`sign ≠ 0`, `x_{m-1}' + ∑ k ∈ range (m + 1), x_k * x_{m-k} = 0`. -/
theorem wkbTerm_recurrence_cancel (Ω : ℂ → ℂ) {sign t : ℂ}
    (hsign : sign ≠ 0) (hΩ : Ω t ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    deriv (wkbTerm Ω sign (m - 1)) t +
      ∑ k ∈ Finset.range (m + 1), wkbTerm Ω sign k t * wkbTerm Ω sign (m - k) t = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hsum :
      ∑ k ∈ Finset.range (j + 1 + 1), wkbTerm Ω sign k t * wkbTerm Ω sign (j + 1 - k) t =
        wkbTerm Ω sign 0 t * wkbTerm Ω sign (j + 1) t +
          wkbTerm Ω sign (j + 1) t * wkbTerm Ω sign 0 t +
          ∑ k ∈ Finset.Icc 1 j, wkbTerm Ω sign k t * wkbTerm Ω sign (j + 1 - k) t := by
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
    have hIcc : Finset.Icc 1 j = Finset.image Nat.succ (Finset.range j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk1, hkj⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
    simp only [Nat.succ_sub_succ_eq_sub]
    ring
  have hx0 : wkbTerm Ω sign 0 t ≠ 0 := by
    rw [wkbTerm_zero]
    exact mul_ne_zero (mul_ne_zero hsign Complex.I_ne_zero) hΩ
  rw [Nat.succ_sub_one, hsum, wkbTerm_succ]
  field_simp [hx0]
  ring

/-! ### 4. Residual Update Identity and Telescoping Formula -/

/-- Pointwise residual update identity: for any `ω, γ, x : ℂ → ℂ` and `t : ℂ` with `x, γ`, and
`R[x]` differentiable at `t` and `x(t) + γ(t) ≠ 0`, setting
`x_next(z) = x(z) - R[x](z) / (2 * (x(z) + γ(z)))` yields
`R[x_next](t) = (1 / (2 * (x t + γ t))) * ((x + γ)'(t) / (x t + γ t) * R[x](t) - R[x]'(t)) +`
`(R[x](t) / (2 * (x t + γ t))) ^ 2`. -/
theorem riccatiResidual_step_eq (ω γ x : ℂ → ℂ) {t : ℂ}
    (hx : DifferentiableAt ℂ x t) (hγ : DifferentiableAt ℂ γ t)
    (hR : DifferentiableAt ℂ (riccatiResidual ω γ x) t) (hne : x t + γ t ≠ 0) :
    riccatiResidual ω γ
        (fun z ↦ x z - riccatiResidual ω γ x z / (2 * (x z + γ z))) t =
      (1 / (2 * (x t + γ t))) *
        ((deriv (fun z ↦ x z + γ z) t / (x t + γ t)) * riccatiResidual ω γ x t -
          deriv (riccatiResidual ω γ x) t) +
        (riccatiResidual ω γ x t / (2 * (x t + γ t))) ^ 2 := by
  have hsum : HasDerivAt (fun z ↦ x z + γ z) (deriv (fun z ↦ x z + γ z) t) t :=
    (hx.add hγ).hasDerivAt
  have hden : 2 * (x t + γ t) ≠ 0 := mul_ne_zero two_ne_zero hne
  have hδ : HasDerivAt (fun z ↦ riccatiResidual ω γ x z / (2 * (x z + γ z)))
      ((deriv (riccatiResidual ω γ x) t * (2 * (x t + γ t)) -
        riccatiResidual ω γ x t * (2 * deriv (fun z ↦ x z + γ z) t)) /
          (2 * (x t + γ t)) ^ 2) t :=
    hR.hasDerivAt.div (hsum.const_mul 2) hden
  have hnext : HasDerivAt (fun z ↦ x z - riccatiResidual ω γ x z / (2 * (x z + γ z)))
      (deriv x t -
        (deriv (riccatiResidual ω γ x) t * (2 * (x t + γ t)) -
          riccatiResidual ω γ x t * (2 * deriv (fun z ↦ x z + γ z) t)) /
          (2 * (x t + γ t)) ^ 2) t :=
    hx.hasDerivAt.sub hδ
  rw [riccatiResidual_apply, hnext.deriv]
  simp only [riccatiResidual_apply]
  field_simp [hne]
  ring

/-- Residual update identity specialized to `riccatiIter ω γ sign (j + 1)`. -/
theorem riccatiResidual_riccatiIter_succ (ω γ : ℂ → ℂ) (sign : ℂ) (j : ℕ) {t : ℂ}
    (hx : DifferentiableAt ℂ (riccatiIter ω γ sign j) t) (hγ : DifferentiableAt ℂ γ t)
    (hR : DifferentiableAt ℂ (riccatiResidual ω γ (riccatiIter ω γ sign j)) t)
    (hne : riccatiIter ω γ sign j t + γ t ≠ 0) :
    riccatiResidual ω γ (riccatiIter ω γ sign (j + 1)) t =
      (1 / (2 * (riccatiIter ω γ sign j t + γ t))) *
        ((deriv (fun z ↦ riccatiIter ω γ sign j z + γ z) t /
          (riccatiIter ω γ sign j t + γ t)) *
          riccatiResidual ω γ (riccatiIter ω γ sign j) t -
          deriv (riccatiResidual ω γ (riccatiIter ω γ sign j)) t) +
        (riccatiResidual ω γ (riccatiIter ω γ sign j) t /
          (2 * (riccatiIter ω γ sign j t + γ t))) ^ 2 := by
  have hfun : riccatiIter ω γ sign (j + 1) =
      fun z ↦ riccatiIter ω γ sign j z -
        riccatiResidual ω γ (riccatiIter ω γ sign j) z /
          (2 * (riccatiIter ω γ sign j z + γ z)) :=
    funext (riccatiIter_succ ω γ sign j)
  rw [hfun]
  exact riccatiResidual_step_eq ω γ (riccatiIter ω γ sign j) hx hγ hR hne

/-- Complex differentiability of `riccatiResidual ω γ x` propagates on any open domain `U ⊆ ℂ`. -/
theorem differentiableOn_riccatiResidual {ω γ x : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ x U) :
    DifferentiableOn ℂ (riccatiResidual ω γ x) U := by
  have hx' : DifferentiableOn ℂ (deriv x) U := hx.deriv hU
  have h1 : DifferentiableOn ℂ (fun z ↦ deriv x z + (x z) ^ 2) U := hx'.add (hx.pow 2)
  have h2 : DifferentiableOn ℂ (fun z ↦ 2 * γ z * x z) U := ((hγ.const_mul 2).mul hx)
  have h3 : DifferentiableOn ℂ (fun z ↦ (ω z) ^ 2) U := hω.pow 2
  have hfun : riccatiResidual ω γ x =
      fun z ↦ deriv x z + (x z) ^ 2 + 2 * γ z * x z + (ω z) ^ 2 :=
    funext (riccatiResidual_apply ω γ x)
  rw [hfun]
  exact (h1.add h2).add h3

/-- Complex differentiability of `riccatiIter ω γ sign (j + 1)` on an open domain `U ⊆ ℂ`
whenever `ω, γ, x_j` are differentiable on `U` and `x_j + γ` is nonvanishing on `U`. -/
theorem differentiableOn_riccatiIter_succ {ω γ : ℂ → ℂ} {sign : ℂ} {j : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ (riccatiIter ω γ sign j) U)
    (hne : ∀ z ∈ U, riccatiIter ω γ sign j z + γ z ≠ 0) :
    DifferentiableOn ℂ (riccatiIter ω γ sign (j + 1)) U := by
  have hR : DifferentiableOn ℂ (riccatiResidual ω γ (riccatiIter ω γ sign j)) U :=
    differentiableOn_riccatiResidual hU hω hγ hx
  have hden : DifferentiableOn ℂ (fun z ↦ 2 * (riccatiIter ω γ sign j z + γ z)) U :=
    (hx.add hγ).const_mul 2
  have hdiv : DifferentiableOn ℂ
      (fun z ↦ riccatiResidual ω γ (riccatiIter ω γ sign j) z /
        (2 * (riccatiIter ω γ sign j z + γ z))) U :=
    hR.div hden fun z hz ↦ mul_ne_zero two_ne_zero (hne z hz)
  have hfun : riccatiIter ω γ sign (j + 1) =
      fun z ↦ riccatiIter ω γ sign j z -
        riccatiResidual ω γ (riccatiIter ω γ sign j) z /
          (2 * (riccatiIter ω γ sign j z + γ z)) :=
    funext (riccatiIter_succ ω γ sign j)
  rw [hfun]
  exact hx.sub hdiv

/-- Open-domain form of the residual update identity: if `ω, γ, x_j` are complex differentiable on
an open set `U ⊆ ℂ` and `x_j + γ` is nonvanishing on `U`, then `R[x_{j+1}](t)` satisfies the
defect-correction residual recurrence at every `t ∈ U`. -/
theorem riccatiResidual_riccatiIter_succ_on {ω γ : ℂ → ℂ} {sign : ℂ} {j : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ (riccatiIter ω γ sign j) U)
    (hne : ∀ z ∈ U, riccatiIter ω γ sign j z + γ z ≠ 0) {t : ℂ} (ht : t ∈ U) :
    riccatiResidual ω γ (riccatiIter ω γ sign (j + 1)) t =
      (1 / (2 * (riccatiIter ω γ sign j t + γ t))) *
        ((deriv (fun z ↦ riccatiIter ω γ sign j z + γ z) t /
          (riccatiIter ω γ sign j t + γ t)) *
          riccatiResidual ω γ (riccatiIter ω γ sign j) t -
          deriv (riccatiResidual ω γ (riccatiIter ω γ sign j)) t) +
        (riccatiResidual ω γ (riccatiIter ω γ sign j) t /
          (2 * (riccatiIter ω γ sign j t + γ t))) ^ 2 :=
  riccatiResidual_riccatiIter_succ ω γ sign j
    (hx.differentiableAt (hU.mem_nhds ht))
    (hγ.differentiableAt (hU.mem_nhds ht))
    ((differentiableOn_riccatiResidual hU hω hγ hx).differentiableAt (hU.mem_nhds ht))
    (hne t ht)

/-- Real-variable pointwise form of the residual update identity. -/
theorem riccatiResidualReal_step_eq (ω γ : ℝ → ℝ) (x : ℝ → ℂ) {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hγ : DifferentiableAt ℝ γ t)
    (hR : DifferentiableAt ℝ (riccatiResidualReal ω γ x) t) (hne : x t + (γ t : ℂ) ≠ 0) :
    riccatiResidualReal ω γ
        (fun s ↦ x s - riccatiResidualReal ω γ x s / (2 * (x s + (γ s : ℂ)))) t =
      (1 / (2 * (x t + (γ t : ℂ)))) *
        ((deriv (fun s ↦ x s + (γ s : ℂ)) t / (x t + (γ t : ℂ))) *
          riccatiResidualReal ω γ x t -
          deriv (riccatiResidualReal ω γ x) t) +
        (riccatiResidualReal ω γ x t / (2 * (x t + (γ t : ℂ)))) ^ 2 := by
  have hγc : HasDerivAt (fun s : ℝ ↦ (γ s : ℂ)) ((deriv γ t : ℝ) : ℂ) t :=
    hγ.hasDerivAt.ofReal_comp
  have hsum : HasDerivAt (fun s ↦ x s + (γ s : ℂ)) (deriv (fun s ↦ x s + (γ s : ℂ)) t) t :=
    (hx.hasDerivAt.add hγc).differentiableAt.hasDerivAt
  have hden : 2 * (x t + (γ t : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hne
  have hδ : HasDerivAt (fun s ↦ riccatiResidualReal ω γ x s / (2 * (x s + (γ s : ℂ))))
      ((deriv (riccatiResidualReal ω γ x) t * (2 * (x t + (γ t : ℂ))) -
        riccatiResidualReal ω γ x t * (2 * deriv (fun s ↦ x s + (γ s : ℂ)) t)) /
          (2 * (x t + (γ t : ℂ))) ^ 2) t :=
    hR.hasDerivAt.div (hsum.const_mul 2) hden
  have hnext : HasDerivAt (fun s ↦ x s - riccatiResidualReal ω γ x s / (2 * (x s + (γ s : ℂ))))
      (deriv x t -
        (deriv (riccatiResidualReal ω γ x) t * (2 * (x t + (γ t : ℂ))) -
          riccatiResidualReal ω γ x t * (2 * deriv (fun s ↦ x s + (γ s : ℂ)) t)) /
          (2 * (x t + (γ t : ℂ))) ^ 2) t :=
    hx.hasDerivAt.sub hδ
  rw [riccatiResidualReal_apply, hnext.deriv]
  simp only [riccatiResidualReal_apply]
  field_simp [hne]
  ring

/-- Real-interval `ContDiffOn` form of the residual update identity on an open set `U ⊆ ℝ`:
if `ω, γ` are `C¹` on `U`, `x` is `C²` on `U`, and `x + γ ≠ 0` on `U`, then `R[x_next](t)` obeys
the residual update formula at every `t ∈ U`. -/
theorem riccatiResidualReal_step_contDiffOn {ω γ : ℝ → ℝ} {x : ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (hγ : ContDiffOn ℝ 1 γ U)
    (hx : ContDiffOn ℝ 2 x U) (hne : ∀ t ∈ U, x t + (γ t : ℂ) ≠ 0) {t : ℝ} (ht : t ∈ U) :
    riccatiResidualReal ω γ
        (fun s ↦ x s - riccatiResidualReal ω γ x s / (2 * (x s + (γ s : ℂ)))) t =
      (1 / (2 * (x t + (γ t : ℂ)))) *
        ((deriv (fun s ↦ x s + (γ s : ℂ)) t / (x t + (γ t : ℂ))) *
          riccatiResidualReal ω γ x t -
          deriv (riccatiResidualReal ω γ x) t) +
        (riccatiResidualReal ω γ x t / (2 * (x t + (γ t : ℂ)))) ^ 2 := by
  have hx' : ContDiffOn ℝ 1 (deriv x) U := hx.deriv_of_isOpen hU (by norm_num)
  have hωc : ContDiffOn ℝ 1 (fun s : ℝ ↦ (ω s : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hω
  have hγc : ContDiffOn ℝ 1 (fun s : ℝ ↦ (γ s : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hγ
  have hx1 : ContDiffOn ℝ 1 x U := hx.of_le (by norm_num)
  have hR_cd : ContDiffOn ℝ 1 (riccatiResidualReal ω γ x) U := by
    have h1 : ContDiffOn ℝ 1 (fun s ↦ deriv x s + (x s) ^ 2) U := hx'.add (hx1.pow 2)
    have h2 : ContDiffOn ℝ 1 (fun s ↦ 2 * (γ s : ℂ) * x s) U :=
      ((contDiffOn_const (c := (2 : ℂ))).mul hγc).mul hx1
    have h3 : ContDiffOn ℝ 1 (fun s ↦ (ω s : ℂ) ^ 2) U := hωc.pow 2
    have hfun : riccatiResidualReal ω γ x =
        fun s ↦ deriv x s + (x s) ^ 2 + 2 * (γ s : ℂ) * x s + (ω s : ℂ) ^ 2 :=
      funext (riccatiResidualReal_apply ω γ x)
    rw [hfun]
    exact (h1.add h2).add h3
  exact riccatiResidualReal_step_eq ω γ x
    ((hx1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht))
    ((hγ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht))
    ((hR_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht))
    (hne t ht)

/-- Telescoping sum identity for `riccatiIter`:
`x_j(z) + γ(z) = sign * i * ω(z) + γ(z) - ∑ l ∈ range j, R[x_l](z) / (2 * (x_l(z) + γ(z)))`.
Instantiating at `j + 1` gives the sum over `l = 0, …, j`. -/
theorem riccatiIter_add_eq (ω γ : ℂ → ℂ) (sign : ℂ) (j : ℕ) (z : ℂ) :
    riccatiIter ω γ sign j z + γ z =
      sign * Complex.I * ω z + γ z -
        ∑ l ∈ Finset.range j,
          riccatiResidual ω γ (riccatiIter ω γ sign l) z /
            (2 * (riccatiIter ω γ sign l z + γ z)) := by
  induction j with
  | zero =>
      simp [riccatiIter_zero]
  | succ j ih =>
      rw [riccatiIter_succ, Finset.sum_range_succ]
      linear_combination ih

/-! ### 5. Phase-Integral Ansatz and Relative ODE Residual -/

/-- Phase-integral exponential ansatz `uFrom x t₀ t = exp (∫ σ in t₀..t, x σ)`. -/
noncomputable def uFrom (x : ℝ → ℂ) (t₀ t : ℝ) : ℂ :=
  Complex.exp (∫ σ in t₀..t, x σ)

/-- Explicit defining formula for `uFrom`. -/
theorem uFrom_def (x : ℝ → ℂ) (t₀ t : ℝ) :
    uFrom x t₀ t = Complex.exp (∫ σ in t₀..t, x σ) := rfl

/-- Evaluation lemma for `uFrom`. -/
@[simp, grind =]
theorem uFrom_apply (x : ℝ → ℂ) (t₀ t : ℝ) :
    uFrom x t₀ t = Complex.exp (∫ σ in t₀..t, x σ) := rfl

/-- Value of `uFrom x t₀` at its anchor point `t₀`: `uFrom x t₀ t₀ = 1`. -/
theorem uFrom_self (x : ℝ → ℂ) (t₀ : ℝ) : uFrom x t₀ t₀ = 1 := by
  simp [uFrom_apply]

/-- Nonvanishing of `uFrom x t₀ t` everywhere on `ℝ`. -/
theorem uFrom_ne_zero (x : ℝ → ℂ) (t₀ t : ℝ) : uFrom x t₀ t ≠ 0 :=
  Complex.exp_ne_zero _

private theorem eventually_hasDerivAt_integral_uFrom (x : ℝ → ℂ) (t₀ t : ℝ)
    (hx_int : IntervalIntegrable x volume t₀ t) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (fun τ ↦ ∫ σ in t₀..τ, x σ) (x s) s := by
  obtain ⟨U, hU_mem, hU_open, htU⟩ := mem_nhds_iff.mp hx_nhds
  rcases Metric.isOpen_iff.mp hU_open t htU with ⟨r, hr, hball⟩
  have hcont_ball : ContinuousOn x (Metric.ball t r) :=
    continuousOn_of_forall_continuousAt fun s hs ↦ hU_mem (hball hs)
  have hmeas_ball : ∀ s ∈ Metric.ball t r, StronglyMeasurableAtFilter x (𝓝 s) :=
    hcont_ball.stronglyMeasurableAtFilter Metric.isOpen_ball
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hr) fun s hs ↦ ?_
  have hs_ioo : s ∈ Set.Ioo (t - r) (t + r) := by rwa [← Real.ball_eq_Ioo]
  have ht_ioo : t ∈ Set.Ioo (t - r) (t + r) := by
    rw [← Real.ball_eq_Ioo]
    exact Metric.mem_ball_self hr
  have hsub : Set.uIcc t s ⊆ Metric.ball t r := by
    intro y hy
    rw [Real.ball_eq_Ioo]
    rw [Set.mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le ht_ioo.1 h1, lt_of_le_of_lt h2 hs_ioo.2⟩
    · exact ⟨lt_of_lt_of_le hs_ioo.1 h1, lt_of_le_of_lt h2 ht_ioo.2⟩
  have hint_ts : IntervalIntegrable x volume t s := (hcont_ball.mono hsub).intervalIntegrable
  have hint_t₀s : IntervalIntegrable x volume t₀ s := hx_int.trans hint_ts
  exact intervalIntegral.integral_hasDerivAt_right hint_t₀s (hmeas_ball s hs) (hU_mem (hball hs))

/-- First derivative of `uFrom x t₀` at `t` when `x` is interval integrable on `t₀..t` and
continuous in a neighborhood of `t`. -/
theorem hasDerivAt_uFrom (x : ℝ → ℂ) {t₀ t : ℝ}
    (hx_int : IntervalIntegrable x volume t₀ t) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s) :
    HasDerivAt (uFrom x t₀) (x t * uFrom x t₀ t) t := by
  have hz := (eventually_hasDerivAt_integral_uFrom x t₀ t hx_int hx_nhds).self_of_nhds
  simpa only [uFrom, mul_comm] using! hz.cexp

/-- First derivative of `uFrom x t₀` at the anchor `t₀` when `x` is continuous near `t₀`. -/
theorem hasDerivAt_uFrom_self (x : ℝ → ℂ) {t₀ : ℝ} (hx_nhds : ∀ᶠ s in 𝓝 t₀, ContinuousAt x s) :
    HasDerivAt (uFrom x t₀) (x t₀) t₀ := by
  simpa only [uFrom_self, mul_one] using
    hasDerivAt_uFrom x (IntervalIntegrable.refl (a := t₀) (f := x) (μ := volume)) hx_nhds

/-- Derivative within a closed interval `[t₀, t₁]` of `uFrom x t₀` when `x` is continuous on
`[t₀, t₁]`. -/
theorem hasDerivWithinAt_uFrom_Icc {x : ℝ → ℂ} {t₀ t₁ t : ℝ} (hlt : t₀ < t₁)
    (hx_cont : ContinuousOn x (Set.Icc t₀ t₁)) (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt (uFrom x t₀) (x t * uFrom x t₀ t) (Set.Icc t₀ t₁) t := by
  have : Fact (t ∈ Set.Icc t₀ t₁) := ⟨ht⟩
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt.le) ht
  have hint : IntervalIntegrable x volume t₀ t := (hx_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter x (𝓝[Set.Icc t₀ t₁] t) :=
    hx_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hlim : Tendsto x (𝓝[Set.Icc t₀ t₁] t) (𝓝 (x t)) := hx_cont.continuousWithinAt ht
  have hz : HasDerivWithinAt (fun τ ↦ ∫ σ in t₀..τ, x σ) (x t) (Set.Icc t₀ t₁) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hlim
  simpa only [uFrom, mul_comm] using! hz.cexp

/-- Exact product identity between the second-order ODE residual of `uFrom x t₀` and the Riccati
residual of `x`. -/
theorem odeResidualReal_uFrom_eq (ω γ : ℝ → ℝ) (x : ℝ → ℂ) {t₀ t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc t₀ t)) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s)
    (hx_diff : DifferentiableAt ℝ x t) :
    odeResidualReal ω γ (uFrom x t₀) t = uFrom x t₀ t * riccatiResidualReal ω γ x t := by
  have hz := eventually_hasDerivAt_integral_uFrom x t₀ t hx_cont.intervalIntegrable hx_nhds
  simpa only [uFrom_apply] using! odeResidualReal_cexp_eq ω γ (fun τ ↦ ∫ σ in t₀..τ, x σ) x hz
    hx_diff

/-- General-anchor relative residual identity:
`odeResidualReal ω γ (uFrom x t₀) t / uFrom x t₀ t = riccatiResidualReal ω γ x t`. -/
theorem odeResidualReal_uFrom_div_eq (ω γ : ℝ → ℝ) (x : ℝ → ℂ) {t₀ t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc t₀ t)) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s)
    (hx_diff : DifferentiableAt ℝ x t) :
    odeResidualReal ω γ (uFrom x t₀) t / uFrom x t₀ t = riccatiResidualReal ω γ x t := by
  rw [odeResidualReal_uFrom_eq ω γ x hx_cont hx_nhds hx_diff,
    mul_div_cancel_left₀ _ (uFrom_ne_zero x t₀ t)]

/-- Relative residual identity anchored at `0`: for `u_k(t) = exp (∫ σ in 0..t, x_k σ)`,
`odeResidualReal ω γ u_k t / u_k t = riccatiResidualReal ω γ x_k t`. -/
theorem odeResidualReal_uFrom_zero_div_eq (ω γ : ℝ → ℝ) (x : ℝ → ℂ) {t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc 0 t)) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s)
    (hx_diff : DifferentiableAt ℝ x t) :
    odeResidualReal ω γ (uFrom x 0) t / uFrom x 0 t = riccatiResidualReal ω γ x t :=
  odeResidualReal_uFrom_div_eq ω γ x hx_cont hx_nhds hx_diff

/-! ### 6. Interval Matching and 2x2 Cauchy-Data Linear System -/

/-- Explicit Cramer formula for `A₊` solving `A₊ + A₋ = u₀` and
`x₊(t₀) * A₊ + x₋(t₀) * A₋ = u'₀`. -/
noncomputable def matchCoeffPlus (xPlus0 xMinus0 u₀ u'₀ : ℂ) : ℂ :=
  (u'₀ - xMinus0 * u₀) / (xPlus0 - xMinus0)

/-- Explicit defining formula for `matchCoeffPlus`. -/
theorem matchCoeffPlus_def (xPlus0 xMinus0 u₀ u'₀ : ℂ) :
    matchCoeffPlus xPlus0 xMinus0 u₀ u'₀ = (u'₀ - xMinus0 * u₀) / (xPlus0 - xMinus0) := rfl

/-- Evaluation lemma for `matchCoeffPlus`. -/
@[simp, grind =]
theorem matchCoeffPlus_apply (xPlus0 xMinus0 u₀ u'₀ : ℂ) :
    matchCoeffPlus xPlus0 xMinus0 u₀ u'₀ = (u'₀ - xMinus0 * u₀) / (xPlus0 - xMinus0) := rfl

/-- Explicit Cramer formula for `A₋` solving `A₊ + A₋ = u₀` and
`x₊(t₀) * A₊ + x₋(t₀) * A₋ = u'₀`. -/
noncomputable def matchCoeffMinus (xPlus0 xMinus0 u₀ u'₀ : ℂ) : ℂ :=
  (xPlus0 * u₀ - u'₀) / (xPlus0 - xMinus0)

/-- Explicit defining formula for `matchCoeffMinus`. -/
theorem matchCoeffMinus_def (xPlus0 xMinus0 u₀ u'₀ : ℂ) :
    matchCoeffMinus xPlus0 xMinus0 u₀ u'₀ = (xPlus0 * u₀ - u'₀) / (xPlus0 - xMinus0) := rfl

/-- Evaluation lemma for `matchCoeffMinus`. -/
@[simp, grind =]
theorem matchCoeffMinus_apply (xPlus0 xMinus0 u₀ u'₀ : ℂ) :
    matchCoeffMinus xPlus0 xMinus0 u₀ u'₀ = (xPlus0 * u₀ - u'₀) / (xPlus0 - xMinus0) := rfl

/-- The Cramer coefficients satisfy `A₊ + A₋ = u₀` whenever `x₊(t₀) ≠ x₋(t₀)`. -/
theorem matchCoeffPlus_add_matchCoeffMinus {xPlus0 xMinus0 : ℂ} (hne : xPlus0 ≠ xMinus0)
    (u₀ u'₀ : ℂ) :
    matchCoeffPlus xPlus0 xMinus0 u₀ u'₀ + matchCoeffMinus xPlus0 xMinus0 u₀ u'₀ = u₀ := by
  have hsub : xPlus0 - xMinus0 ≠ 0 := sub_ne_zero.mpr hne
  rw [matchCoeffPlus_apply, matchCoeffMinus_apply]
  field_simp [hsub]
  ring

/-- The Cramer coefficients satisfy `x₊(t₀) * A₊ + x₋(t₀) * A₋ = u'₀` whenever
`x₊(t₀) ≠ x₋(t₀)`. -/
theorem matchCoeff_linear_deriv_eq {xPlus0 xMinus0 : ℂ} (hne : xPlus0 ≠ xMinus0) (u₀ u'₀ : ℂ) :
    xPlus0 * matchCoeffPlus xPlus0 xMinus0 u₀ u'₀ +
      xMinus0 * matchCoeffMinus xPlus0 xMinus0 u₀ u'₀ = u'₀ := by
  have hsub : xPlus0 - xMinus0 ≠ 0 := sub_ne_zero.mpr hne
  rw [matchCoeffPlus_apply, matchCoeffMinus_apply]
  field_simp [hsub]
  ring

/-- Uniqueness of the `2 × 2` Cauchy-data matching coefficients whenever `x₊(t₀) ≠ x₋(t₀)`. -/
theorem matchCoeffs_unique {xPlus0 xMinus0 u₀ u'₀ APlus AMinus : ℂ} (hne : xPlus0 ≠ xMinus0)
    (h0 : APlus + AMinus = u₀) (h1 : xPlus0 * APlus + xMinus0 * AMinus = u'₀) :
    APlus = matchCoeffPlus xPlus0 xMinus0 u₀ u'₀ ∧
      AMinus = matchCoeffMinus xPlus0 xMinus0 u₀ u'₀ := by
  have hsub : xPlus0 - xMinus0 ≠ 0 := sub_ne_zero.mpr hne
  rw [matchCoeffPlus_apply, matchCoeffMinus_apply]
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hsub
    rw [mul_div_cancel₀ _ hsub]
    linear_combination h1 - xMinus0 * h0
  · apply mul_left_cancel₀ hsub
    rw [mul_div_cancel₀ _ hsub]
    linear_combination xPlus0 * h0 - h1

/-- Existence and uniqueness of `(A₊, A₋) : ℂ × ℂ` solving the `2 × 2` Cauchy-data system when
`x₊(t₀) ≠ x₋(t₀)`. -/
theorem existsUnique_matchCoeffs {xPlus0 xMinus0 : ℂ} (hne : xPlus0 ≠ xMinus0) (u₀ u'₀ : ℂ) :
    ∃! p : ℂ × ℂ, p.1 + p.2 = u₀ ∧ xPlus0 * p.1 + xMinus0 * p.2 = u'₀ := by
  refine ⟨(matchCoeffPlus xPlus0 xMinus0 u₀ u'₀, matchCoeffMinus xPlus0 xMinus0 u₀ u'₀),
    ⟨matchCoeffPlus_add_matchCoeffMinus hne u₀ u'₀, matchCoeff_linear_deriv_eq hne u₀ u'₀⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨h0, h1⟩
  rcases matchCoeffs_unique hne h0 h1 with ⟨rfl, rfl⟩
  rfl

/-- Linearity of `odeResidualReal` for a linear combination `A₊ * u₁ + A₋ * u₂`. -/
theorem odeResidualReal_linear_comb (ω γ : ℝ → ℝ) (APlus AMinus : ℂ) (u₁ u₂ : ℝ → ℂ) {t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u₁ s) (hu₁' : DifferentiableAt ℝ (deriv u₁) t)
    (hu₂ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u₂ s) (hu₂' : DifferentiableAt ℝ (deriv u₂) t) :
    odeResidualReal ω γ (fun s ↦ APlus * u₁ s + AMinus * u₂ s) t =
      APlus * odeResidualReal ω γ u₁ t + AMinus * odeResidualReal ω γ u₂ t := by
  have hd_near : deriv (fun s ↦ APlus * u₁ s + AMinus * u₂ s) =ᶠ[𝓝 t]
      fun s ↦ APlus * deriv u₁ s + AMinus * deriv u₂ s := by
    filter_upwards [hu₁, hu₂] with s hs₁ hs₂
    exact ((hs₁.hasDerivAt.const_mul APlus).add (hs₂.hasDerivAt.const_mul AMinus)).deriv
  have hd_t : HasDerivAt (fun s ↦ APlus * u₁ s + AMinus * u₂ s)
      (APlus * deriv u₁ t + AMinus * deriv u₂ t) t :=
    (hu₁.self_of_nhds.hasDerivAt.const_mul APlus).add
      (hu₂.self_of_nhds.hasDerivAt.const_mul AMinus)
  have hd2_t : HasDerivAt (fun s ↦ APlus * deriv u₁ s + AMinus * deriv u₂ s)
      (APlus * deriv (deriv u₁) t + AMinus * deriv (deriv u₂) t) t :=
    (hu₁'.hasDerivAt.const_mul APlus).add (hu₂'.hasDerivAt.const_mul AMinus)
  rw [odeResidualReal_apply, odeResidualReal_apply, odeResidualReal_apply,
    hd_near.deriv_eq, hd_t.deriv, hd2_t.deriv]
  ring

/-- The matched combination `u(t) = A₊ * u₊(t) + A₋ * u₋(t)` matches `u(t₀) = u₀` whenever
`x₊(t₀) ≠ x₋(t₀)`. -/
theorem matchedSolution_at_start (xPlus xMinus : ℝ → ℂ) (t₀ : ℝ) (u₀ u'₀ : ℂ)
    (hne : xPlus t₀ ≠ xMinus t₀) :
    matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xPlus t₀ t₀ +
      matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xMinus t₀ t₀ = u₀ := by
  rw [uFrom_self, uFrom_self, mul_one, mul_one]
  exact matchCoeffPlus_add_matchCoeffMinus hne u₀ u'₀

/-- The matched combination `u(t) = A₊ * u₊(t) + A₋ * u₋(t)` matches `u'(t₀) = u'₀` whenever
`x₊, x₋` are continuous near `t₀` and `x₊(t₀) ≠ x₋(t₀)`. -/
theorem deriv_matchedSolution_at_start (xPlus xMinus : ℝ → ℂ) (t₀ : ℝ) (u₀ u'₀ : ℂ)
    (hxPlus : ∀ᶠ s in 𝓝 t₀, ContinuousAt xPlus s)
    (hxMinus : ∀ᶠ s in 𝓝 t₀, ContinuousAt xMinus s)
    (hne : xPlus t₀ ≠ xMinus t₀) :
    deriv (fun s ↦
      matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xPlus t₀ s +
      matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xMinus t₀ s) t₀ = u'₀ := by
  have hp := hasDerivAt_uFrom_self xPlus hxPlus
  have hm := hasDerivAt_uFrom_self xMinus hxMinus
  have hcomb : HasDerivAt (fun s ↦
      matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xPlus t₀ s +
      matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ * uFrom xMinus t₀ s)
      (matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ * xPlus t₀ +
        matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ * xMinus t₀) t₀ :=
    (hp.const_mul _).add (hm.const_mul _)
  rw [hcomb.deriv]
  calc
    matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ * xPlus t₀ +
        matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ * xMinus t₀
      = xPlus t₀ * matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀ +
          xMinus t₀ * matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀ := by ring
    _ = u'₀ := matchCoeff_linear_deriv_eq hne u₀ u'₀

private theorem eventually_diff_and_deriv_diff_uFrom (x : ℝ → ℂ) {t₀ t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc t₀ t)) (hx_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt x s)
    (hx_diff : DifferentiableAt ℝ x t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (uFrom x t₀) s) ∧
      DifferentiableAt ℝ (deriv (uFrom x t₀)) t := by
  have hz := eventually_hasDerivAt_integral_uFrom x t₀ t hx_cont.intervalIntegrable hx_nhds
  have hu_nhds : ∀ᶠ s in 𝓝 t, HasDerivAt (uFrom x t₀) (x s * uFrom x t₀ s) s :=
    hz.mono fun s hs ↦ by simpa only [uFrom, mul_comm] using! hs.cexp
  refine ⟨hu_nhds.mono fun s hs ↦ hs.differentiableAt, ?_⟩
  have heq : deriv (uFrom x t₀) =ᶠ[𝓝 t] fun s ↦ x s * uFrom x t₀ s :=
    hu_nhds.mono fun s hs ↦ hs.deriv
  have hu_diff : DifferentiableAt ℝ (uFrom x t₀) t := hu_nhds.self_of_nhds.differentiableAt
  exact (hx_diff.mul hu_diff).congr_of_eventuallyEq heq

/-- ODE residual of a linear combination `u(t) = A₊ * u₊(t) + A₋ * u₋(t)` of phase-integral
solutions in terms of the Riccati residuals of `x₊` and `x₋`. -/
theorem odeResidualReal_matchedSolution (ω γ : ℝ → ℝ) (APlus AMinus : ℂ)
    (xPlus xMinus : ℝ → ℂ) {t₀ t : ℝ}
    (hxPlus_cont : ContinuousOn xPlus (Set.uIcc t₀ t))
    (hxPlus_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt xPlus s)
    (hxPlus_diff : DifferentiableAt ℝ xPlus t)
    (hxMinus_cont : ContinuousOn xMinus (Set.uIcc t₀ t))
    (hxMinus_nhds : ∀ᶠ s in 𝓝 t, ContinuousAt xMinus s)
    (hxMinus_diff : DifferentiableAt ℝ xMinus t) :
    odeResidualReal ω γ (fun s ↦ APlus * uFrom xPlus t₀ s + AMinus * uFrom xMinus t₀ s) t =
      APlus * uFrom xPlus t₀ t * riccatiResidualReal ω γ xPlus t +
        AMinus * uFrom xMinus t₀ t * riccatiResidualReal ω γ xMinus t := by
  obtain ⟨hp1, hp2⟩ :=
    eventually_diff_and_deriv_diff_uFrom xPlus hxPlus_cont hxPlus_nhds hxPlus_diff
  obtain ⟨hm1, hm2⟩ :=
    eventually_diff_and_deriv_diff_uFrom xMinus hxMinus_cont hxMinus_nhds hxMinus_diff
  rw [odeResidualReal_linear_comb ω γ APlus AMinus (uFrom xPlus t₀) (uFrom xMinus t₀)
    hp1 hp2 hm1 hm2]
  rw [odeResidualReal_uFrom_eq ω γ xPlus hxPlus_cont hxPlus_nhds hxPlus_diff,
    odeResidualReal_uFrom_eq ω γ xMinus hxMinus_cont hxMinus_nhds hxMinus_diff]
  ring

/-- Complete interval-matching summary on `[t₀, t₁]`: given `x₊, x₋` continuous on `[t₀, t₁]`
and in a neighborhood of `t₀`, with `x₊(t₀) ≠ x₋(t₀)`, the phase-integral solutions
`u₊ = uFrom x₊ t₀` and `u₋ = uFrom x₋ t₀` satisfy `u₊(t₀) = u₋(t₀) = 1`, `u'₊(t₀) = x₊(t₀)`,
`u'₋(t₀) = x₋(t₀)`, the unique coefficients `(A₊, A₋)` produce `u(t) = A₊ u₊(t) + A₋ u₋(t)`
matching `(u₀, u'₀)` at `t₀`, and at every `t ∈ (t₀, t₁)` where `x₊, x₋` are differentiable,
`odeResidualReal ω γ u t = A₊ u₊(t) R[x₊](t) + A₋ u₋(t) R[x₋](t)`. -/
theorem matchedSolution_on_Icc (ω γ : ℝ → ℝ) (xPlus xMinus : ℝ → ℂ) {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁)
    (hxPlus_cont : ContinuousOn xPlus (Set.Icc t₀ t₁))
    (hxPlus_t₀ : ∀ᶠ s in 𝓝 t₀, ContinuousAt xPlus s)
    (hxMinus_cont : ContinuousOn xMinus (Set.Icc t₀ t₁))
    (hxMinus_t₀ : ∀ᶠ s in 𝓝 t₀, ContinuousAt xMinus s)
    (hne : xPlus t₀ ≠ xMinus t₀) (u₀ u'₀ : ℂ) :
    let APlus := matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀
    let AMinus := matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀
    let uPlus := uFrom xPlus t₀
    let uMinus := uFrom xMinus t₀
    let u := fun s ↦ APlus * uPlus s + AMinus * uMinus s
    uPlus t₀ = 1 ∧ uMinus t₀ = 1 ∧ deriv uPlus t₀ = xPlus t₀ ∧ deriv uMinus t₀ = xMinus t₀ ∧
      (∃! p : ℂ × ℂ, p.1 + p.2 = u₀ ∧ xPlus t₀ * p.1 + xMinus t₀ * p.2 = u'₀) ∧
      u t₀ = u₀ ∧ deriv u t₀ = u'₀ ∧
      ∀ t ∈ Set.Ioo t₀ t₁, DifferentiableAt ℝ xPlus t → DifferentiableAt ℝ xMinus t →
        odeResidualReal ω γ u t =
          APlus * uPlus t * riccatiResidualReal ω γ xPlus t +
            AMinus * uMinus t * riccatiResidualReal ω γ xMinus t := by
  refine ⟨uFrom_self xPlus t₀, uFrom_self xMinus t₀,
    (hasDerivAt_uFrom_self xPlus hxPlus_t₀).deriv,
    (hasDerivAt_uFrom_self xMinus hxMinus_t₀).deriv,
    existsUnique_matchCoeffs hne u₀ u'₀,
    matchedSolution_at_start xPlus xMinus t₀ u₀ u'₀ hne,
    deriv_matchedSolution_at_start xPlus xMinus t₀ u₀ u'₀ hxPlus_t₀ hxMinus_t₀ hne, ?_⟩
  intro t ht hxPlus_diff hxMinus_diff
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt.le) (Set.Ioo_subset_Icc_self ht)
  have hnhdsPlus : ∀ᶠ s in 𝓝 t, ContinuousAt xPlus s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      hxPlus_cont.continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Icc_self)
  have hnhdsMinus : ∀ᶠ s in 𝓝 t, ContinuousAt xMinus s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      hxMinus_cont.continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Icc_self)
  exact odeResidualReal_matchedSolution ω γ
    (matchCoeffPlus (xPlus t₀) (xMinus t₀) u₀ u'₀)
    (matchCoeffMinus (xPlus t₀) (xMinus t₀) u₀ u'₀)
    xPlus xMinus (hxPlus_cont.mono hsub) hnhdsPlus hxPlus_diff
    (hxMinus_cont.mono hsub) hnhdsMinus hxMinus_diff

end Papers.arxiv_2212_06924

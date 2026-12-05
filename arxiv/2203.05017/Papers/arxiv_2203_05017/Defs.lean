module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forced Asymmetric Duffing Oscillator: Steady-State Equations and Cardano Form

This module formalizes Sections 1 and 2 of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing
oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

We define the forced asymmetric Duffing differential equation on `ℝ → ℝ` (`IsAsymDuffingSol`),
the steady-state harmonic ansatz (`steadyStateAnsatz`), the harmonic-balance system `(1a)`–`(1c)`
(`HarmonicBalanceEqs`), the implicit amplitude-frequency equations `(1d)`–`(1e)`
(`ImplicitSteadyState`), the degree-`9` elimination polynomial `f(Ω, A₀; γ, ζ, F, F₀)`
(`steadyPolyA0`, `steadyFn`), and Cardano's explicit branch `A₀(A₁)` and implicit equation
`g(Ω, A₁; γ, ζ, F, F₀)` (`cardanoY`, `cardanoA0`, `steadyFnA1`), establishing the exact algebraic
equivalences connecting them.

## Main declarations

* `Papers.arxiv_2203_05017.IsAsymDuffingSol`, `Papers.arxiv_2203_05017.asymDuffingResidual`:
  the forced asymmetric Duffing ODE `y'' + 2 ζ y' + γ y^3 = F₀ + F cos(Ω t)`.
* `Papers.arxiv_2203_05017.steadyStateAnsatz`, `Papers.arxiv_2203_05017.HarmonicBalanceEqs`:
  the steady-state ansatz `A₀ + A₁ cos(Ω t + θ)` and harmonic-balance equations `(1a)`–`(1c)`,
  with exact Fourier residual `Papers.arxiv_2203_05017.asymDuffingResidual_steadyStateAnsatz`.
* `Papers.arxiv_2203_05017.eq1d`, `Papers.arxiv_2203_05017.eq1e`,
  `Papers.arxiv_2203_05017.ImplicitSteadyState`:
  phase-eliminated implicit system `(1d)`–`(1e)` and equivalence
  `Papers.arxiv_2203_05017.exists_harmonicBalanceEqs_iff_implicitSteadyState`.
* `Papers.arxiv_2203_05017.steadyPolyA0`, `Papers.arxiv_2203_05017.steadyFn`:
  degree-`9` polynomial `f(Ω, A₀; γ, ζ, F, F₀)` (`A0`, Table 1), factored identity
  `Papers.arxiv_2203_05017.steadyFn_eq_factored`, and elimination equivalence
  `Papers.arxiv_2203_05017.exists_implicitSteadyState_iff_steadyFn_eq_zero`.
* `Papers.arxiv_2203_05017.cardanoY`, `Papers.arxiv_2203_05017.cardanoA0`,
  `Papers.arxiv_2203_05017.steadyFnA1`:
  Cardano cubic root `(A1-a)` and implicit equation `g(Ω, A₁)` `(A1-b)` with equivalence
  `Papers.arxiv_2203_05017.steadyFnA1_eq_zero_iff`.
* `Papers.arxiv_2203_05017.table1PrintedPolyA0`,
  `Papers.arxiv_2203_05017.erratum_table1_c5_counterexample`:
  refutation of the printed Table 1 coefficient block omitting `c₅`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Section 1, : `Papers.arxiv_2203_05017.IsAsymDuffingSol`,
    `Papers.arxiv_2203_05017.asymDuffingResidual`.
  - Section 2, , :
    `Papers.arxiv_2203_05017.steadyStateAnsatz`, `Papers.arxiv_2203_05017.HarmonicBalanceEqs`,
    `Papers.arxiv_2203_05017.asymDuffingResidual_steadyStateAnsatz`,
    `Papers.arxiv_2203_05017.harmonicBalanceEqs_iff_truncated_residual_zero`.
  - Section 2, : `Papers.arxiv_2203_05017.eq1d`, `Papers.arxiv_2203_05017.eq1e`,
    `Papers.arxiv_2203_05017.ImplicitSteadyState`,
    `Papers.arxiv_2203_05017.exists_harmonicBalanceEqs_iff_implicitSteadyState`.
  - Section 2, , Table 1: `Papers.arxiv_2203_05017.steadyPolyA0`,
    `Papers.arxiv_2203_05017.steadyFn`, `Papers.arxiv_2203_05017.steadyFn_eq_factored`,
    `Papers.arxiv_2203_05017.exists_implicitSteadyState_iff_steadyFn_eq_zero`.
  - Section 2, , : `Papers.arxiv_2203_05017.cardanoY`,
    `Papers.arxiv_2203_05017.cardanoA0`, `Papers.arxiv_2203_05017.cardanoA0_eq_paper_formula`,
    `Papers.arxiv_2203_05017.steadyFnA1`, `Papers.arxiv_2203_05017.steadyFnA1_eq_zero_iff`.

## Formalization Notes

* Table 1 (, lines 154–155): prints `c₆ = -15 γ² F₀` twice and omits
  `c₅ = 4 γ Ω⁴ + 16 γ ζ² Ω²`; witnessed on a positive-parameter steady-state solution by
  `Papers.arxiv_2203_05017.erratum_table1_c5_counterexample`.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Differential Equation and Steady-State Ansatz -/

/-- Classical `C²`-like global solution predicate for the forced asymmetric Duffing equation
`y''(t) + 2 ζ y'(t) + γ y(t)^3 = F₀ + F cos(Ω t)` on `ℝ`. -/
def IsAsymDuffingSol (ζ γ F₀ F Ω : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
    (∀ t, HasDerivAt y' (-2 * ζ * y' t - γ * y t ^ 3 + F₀ + F * Real.cos (Ω * t)) t)

/-- Definitional expansion of `Papers.arxiv_2203_05017.IsAsymDuffingSol`. -/
theorem isAsymDuffingSol_def (ζ γ F₀ F Ω : ℝ) (y : ℝ → ℝ) :
    IsAsymDuffingSol ζ γ F₀ F Ω y =
      (∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
        (∀ t, HasDerivAt y' (-2 * ζ * y' t - γ * y t ^ 3 + F₀ + F * Real.cos (Ω * t)) t)) := by rfl

@[simp, grind =]
theorem isAsymDuffingSol_iff (ζ γ F₀ F Ω : ℝ) (y : ℝ → ℝ) :
    IsAsymDuffingSol ζ γ F₀ F Ω y ↔
      ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
        (∀ t, HasDerivAt y' (-2 * ζ * y' t - γ * y t ^ 3 + F₀ + F * Real.cos (Ω * t)) t) := by
  rfl

/-- Pointwise differential residual `y''(t) + 2 ζ y'(t) + γ y(t)^3 - (F₀ + F cos(Ω t))`. -/
noncomputable def asymDuffingResidual (ζ γ F₀ F Ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + 2 * ζ * deriv y t + γ * y t ^ 3 - (F₀ + F * Real.cos (Ω * t))

/-- Definitional expansion of `Papers.arxiv_2203_05017.asymDuffingResidual`. -/
theorem asymDuffingResidual_def (ζ γ F₀ F Ω : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    asymDuffingResidual ζ γ F₀ F Ω y t =
      deriv (deriv y) t + 2 * ζ * deriv y t + γ * y t ^ 3 - (F₀ + F * Real.cos (Ω * t)) := by
  rfl

/-- A twice-differentiable function satisfies `IsAsymDuffingSol` if and only if its differential
residual vanishes everywhere. -/
theorem isAsymDuffingSol_iff_forall_asymDuffingResidual {ζ γ F₀ F Ω : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t, DifferentiableAt ℝ y t) (hy' : ∀ t, DifferentiableAt ℝ (deriv y) t) :
    IsAsymDuffingSol ζ γ F₀ F Ω y ↔ ∀ t, asymDuffingResidual ζ γ F₀ F Ω y t = 0 := by
  constructor
  · rintro ⟨y', h1, h2⟩ t
    have hderiv_eq : deriv y = y' := funext fun s ↦ (h1 s).deriv
    rw [asymDuffingResidual_def, hderiv_eq, (h2 t).deriv]
    ring
  · intro hres
    refine ⟨deriv y, fun t ↦ (hy t).hasDerivAt, fun t ↦ ?_⟩
    have hres_t := hres t
    rw [asymDuffingResidual_def] at hres_t
    have hval : deriv (deriv y) t =
        -2 * ζ * deriv y t - γ * y t ^ 3 + F₀ + F * Real.cos (Ω * t) := by
      linarith
    rw [← hval]
    exact (hy' t).hasDerivAt

/-- First-harmonic steady-state ansatz `y(t) = A₀ + A₁ cos(Ω t + θ)`. -/
noncomputable def steadyStateAnsatz (A₀ A₁ Ω θ t : ℝ) : ℝ :=
  A₀ + A₁ * Real.cos (Ω * t + θ)

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyStateAnsatz`. -/
theorem steadyStateAnsatz_def (A₀ A₁ Ω θ t : ℝ) :
    steadyStateAnsatz A₀ A₁ Ω θ t = A₀ + A₁ * Real.cos (Ω * t + θ) := by rfl

/-- First time derivative of `Papers.arxiv_2203_05017.steadyStateAnsatz`. -/
theorem hasDerivAt_steadyStateAnsatz (A₀ A₁ Ω θ t : ℝ) :
    HasDerivAt (steadyStateAnsatz A₀ A₁ Ω θ) (-A₁ * Ω * Real.sin (Ω * t + θ)) t := by
  have harg : HasDerivAt (fun s ↦ Ω * s + θ) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const θ
  have hcos : HasDerivAt (fun s ↦ Real.cos (Ω * s + θ)) (-Real.sin (Ω * t + θ) * Ω) t :=
    harg.cos
  have hmul := (hasDerivAt_const t A₀).add (hcos.const_mul A₁)
  refine hmul.congr_deriv ?_
  ring

/-- Second time derivative of `Papers.arxiv_2203_05017.steadyStateAnsatz`. -/
theorem hasDerivAt_deriv_steadyStateAnsatz (A₀ A₁ Ω θ t : ℝ) :
    HasDerivAt (deriv (steadyStateAnsatz A₀ A₁ Ω θ))
      (-A₁ * Ω ^ 2 * Real.cos (Ω * t + θ)) t := by
  have hfun : deriv (steadyStateAnsatz A₀ A₁ Ω θ) =
      fun s ↦ -A₁ * Ω * Real.sin (Ω * s + θ) :=
    funext fun s ↦ (hasDerivAt_steadyStateAnsatz A₀ A₁ Ω θ s).deriv
  rw [hfun]
  have harg : HasDerivAt (fun s ↦ Ω * s + θ) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const θ
  have hsin : HasDerivAt (fun s ↦ Real.sin (Ω * s + θ)) (Real.cos (Ω * t + θ) * Ω) t :=
    harg.sin
  refine (hsin.const_mul (-A₁ * Ω)).congr_deriv ?_
  ring

/-! ### 2. Harmonic-Balance System `(1a)`–`(1c)` and Projection Identity -/

/-- Harmonic-balance equations `(1a)`–`(1c)` for the steady-state ansatz
`y(t) = A₀ + A₁ cos(Ω t + θ)`. -/
def HarmonicBalanceEqs (Ω A₀ A₁ θ γ ζ F F₀ : ℝ) : Prop :=
  (-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 - F * Real.cos θ = 0) ∧
    (-2 * ζ * A₁ * Ω - F * Real.sin θ = 0) ∧
    (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0)

/-- Definitional expansion of `Papers.arxiv_2203_05017.HarmonicBalanceEqs`. -/
theorem harmonicBalanceEqs_def (Ω A₀ A₁ θ γ ζ F F₀ : ℝ) :
    HarmonicBalanceEqs Ω A₀ A₁ θ γ ζ F F₀ =
      ((-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 - F * Real.cos θ = 0) ∧
        (-2 * ζ * A₁ * Ω - F * Real.sin θ = 0) ∧
        (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0)) := by rfl

@[simp, grind =]
theorem harmonicBalanceEqs_iff (Ω A₀ A₁ θ γ ζ F F₀ : ℝ) :
    HarmonicBalanceEqs Ω A₀ A₁ θ γ ζ F F₀ ↔
      (-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 - F * Real.cos θ = 0) ∧
        (-2 * ζ * A₁ * Ω - F * Real.sin θ = 0) ∧
        (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0) := by
  rfl

/-- Exact trigonometric expansion of the Duffing differential residual evaluated on the ansatz
`A₀ + A₁ cos(Ω t + θ)`, separating the constant, first-harmonic cosine/sine, second-harmonic,
and third-harmonic modes. -/
theorem asymDuffingResidual_steadyStateAnsatz (Ω A₀ A₁ θ γ ζ F F₀ t : ℝ) :
    asymDuffingResidual ζ γ F₀ F Ω (steadyStateAnsatz A₀ A₁ Ω θ) t =
      (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀) +
        (-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 - F * Real.cos θ) *
          Real.cos (Ω * t + θ) +
        (-2 * ζ * A₁ * Ω - F * Real.sin θ) * Real.sin (Ω * t + θ) +
        (3 / 2) * γ * A₀ * A₁ ^ 2 * Real.cos (2 * (Ω * t + θ)) +
        (1 / 4) * γ * A₁ ^ 3 * Real.cos (3 * (Ω * t + θ)) := by
  rw [asymDuffingResidual_def, (hasDerivAt_deriv_steadyStateAnsatz A₀ A₁ Ω θ t).deriv,
    (hasDerivAt_steadyStateAnsatz A₀ A₁ Ω θ t).deriv, steadyStateAnsatz_def]
  set α := Ω * t + θ
  have hcos_ot : Real.cos (Ω * t) =
      Real.cos α * Real.cos θ + Real.sin α * Real.sin θ := by
    have harg : Ω * t = α - θ := by simp [α]
    rw [harg, Real.cos_sub]
  have hcos_sq : Real.cos α ^ 2 = (1 + Real.cos (2 * α)) / 2 := by
    have h := Real.cos_two_mul α
    linarith
  have hcos_cube : Real.cos α ^ 3 = (3 * Real.cos α + Real.cos (3 * α)) / 4 := by
    have h3 := Real.cos_three_mul α
    linarith
  rw [hcos_ot]
  linear_combination
    (3 * γ * A₀ * A₁ ^ 2) * hcos_sq + (γ * A₁ ^ 3) * hcos_cube

/-- When the cubic nonlinearity vanishes (`γ = 0`), the harmonic-balance equations yield an exact
solution of the forced damped oscillator ODE. -/
theorem isAsymDuffingSol_steadyStateAnsatz_of_linear {Ω A₀ A₁ θ ζ F F₀ : ℝ}
    (hHB : HarmonicBalanceEqs Ω A₀ A₁ θ 0 ζ F F₀) :
    IsAsymDuffingSol ζ 0 F₀ F Ω (steadyStateAnsatz A₀ A₁ Ω θ) := by
  rw [isAsymDuffingSol_iff_forall_asymDuffingResidual
    (fun t ↦ (hasDerivAt_steadyStateAnsatz A₀ A₁ Ω θ t).differentiableAt)
    (fun t ↦ (hasDerivAt_deriv_steadyStateAnsatz A₀ A₁ Ω θ t).differentiableAt)]
  intro t
  rw [asymDuffingResidual_steadyStateAnsatz]
  rcases hHB with ⟨h1a, h1b, h1c⟩
  rw [h1a, h1b, h1c]
  ring

/-- For any nonzero frequency `Ω ≠ 0`, the first-harmonic truncation of the Duffing residual
vanishes identically in `t` if and only if the harmonic-balance equations `(1a)`–`(1c)` hold. -/
theorem harmonicBalanceEqs_iff_truncated_residual_zero {Ω A₀ A₁ θ γ ζ F F₀ : ℝ}
    (hΩ : Ω ≠ 0) :
    HarmonicBalanceEqs Ω A₀ A₁ θ γ ζ F F₀ ↔
      ∀ t : ℝ,
        (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀) +
          (-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 - F * Real.cos θ) *
            Real.cos (Ω * t + θ) +
          (-2 * ζ * A₁ * Ω - F * Real.sin θ) * Real.sin (Ω * t + θ) = 0 := by
  constructor
  · rintro ⟨h1a, h1b, h1c⟩ t
    rw [h1a, h1b, h1c]
    ring
  · intro h
    have h0 := h (-θ / Ω)
    have hpi2 := h ((Real.pi / 2 - θ) / Ω)
    have hpi := h ((Real.pi - θ) / Ω)
    have ha0 : Ω * (-θ / Ω) + θ = 0 := by field_simp [hΩ]; ring
    have ha1 : Ω * ((Real.pi / 2 - θ) / Ω) + θ = Real.pi / 2 := by field_simp [hΩ]; ring
    have ha2 : Ω * ((Real.pi - θ) / Ω) + θ = Real.pi := by field_simp [hΩ]; ring
    rw [ha0, Real.cos_zero, Real.sin_zero] at h0
    rw [ha1, Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi2
    rw [ha2, Real.cos_pi, Real.sin_pi] at hpi
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### 3. Implicit System `(1d)`–`(1e)` and Phase Elimination -/

/-- Phase-eliminated amplitude-frequency equation `(1d)`. -/
def eq1d (Ω A₀ A₁ γ ζ F : ℝ) : Prop :=
  A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
    4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 = F ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.eq1d`. -/
theorem eq1d_def (Ω A₀ A₁ γ ζ F : ℝ) :
    eq1d Ω A₀ A₁ γ ζ F =
      (A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
        4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 = F ^ 2) := by rfl

@[simp, grind =]
theorem eq1d_iff (Ω A₀ A₁ γ ζ F : ℝ) :
    eq1d Ω A₀ A₁ γ ζ F ↔
      A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
        4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 = F ^ 2 := by
  rfl

/-- Constant-shift equation `(1e)` (identical to `(1c)`). -/
def eq1e (A₀ A₁ γ F₀ : ℝ) : Prop :=
  γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0

/-- Definitional expansion of `Papers.arxiv_2203_05017.eq1e`. -/
theorem eq1e_def (A₀ A₁ γ F₀ : ℝ) :
    eq1e A₀ A₁ γ F₀ = (γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0) := by rfl

@[simp, grind =]
theorem eq1e_iff (A₀ A₁ γ F₀ : ℝ) :
    eq1e A₀ A₁ γ F₀ ↔ γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ = 0 := by
  rfl

/-- Combined implicit steady-state system `(1d)`–`(1e)` for `(Ω, A₀, A₁)`. -/
def ImplicitSteadyState (Ω A₀ A₁ γ ζ F F₀ : ℝ) : Prop :=
  eq1d Ω A₀ A₁ γ ζ F ∧ eq1e A₀ A₁ γ F₀

/-- Definitional expansion of `Papers.arxiv_2203_05017.ImplicitSteadyState`. -/
theorem implicitSteadyState_def (Ω A₀ A₁ γ ζ F F₀ : ℝ) :
    ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ =
      (eq1d Ω A₀ A₁ γ ζ F ∧ eq1e A₀ A₁ γ F₀) := by rfl

@[simp, grind =]
theorem implicitSteadyState_iff (Ω A₀ A₁ γ ζ F F₀ : ℝ) :
    ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ ↔
      eq1d Ω A₀ A₁ γ ζ F ∧ eq1e A₀ A₁ γ F₀ := by
  rfl

private lemma exists_angle_cos_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hle : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y]
  have hx1 : -1 ≤ x := (abs_le.mp hle).1
  have hx2 : x ≤ 1 := (abs_le.mp hle).2
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_sq, Real.cos_arccos hx1 hx2]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hy | hy
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, hy⟩
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, hy, neg_neg]

/-- Equivalence between the existence of a phase angle `θ` solving `(1a)`–`(1c)` and the
phase-eliminated system `(1d)`–`(1e)`. -/
theorem exists_harmonicBalanceEqs_iff_implicitSteadyState (Ω A₀ A₁ γ ζ F F₀ : ℝ) :
    (∃ θ : ℝ, HarmonicBalanceEqs Ω A₀ A₁ θ γ ζ F F₀) ↔
      ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ := by
  constructor
  · rintro ⟨θ, h1a, h1b, h1c⟩
    refine ⟨?_, h1c⟩
    rw [eq1d_def]
    have hcos : F * Real.cos θ =
        -A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3 := by linarith
    have hsin : F * Real.sin θ = -2 * ζ * A₁ * Ω := by linarith
    have htrig := Real.cos_sq_add_sin_sq θ
    calc
      A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
          4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2
          = (-A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3) ^ 2 +
              (-2 * ζ * A₁ * Ω) ^ 2 := by ring
      _ = (F * Real.cos θ) ^ 2 + (F * Real.sin θ) ^ 2 := by rw [hcos, hsin]
      _ = F ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = F ^ 2 := by rw [htrig, mul_one]
  · rintro ⟨h1d, h1e⟩
    rw [eq1d_def] at h1d
    set xTerm := -A₁ * Ω ^ 2 + 3 * γ * A₀ ^ 2 * A₁ + (3 / 4) * γ * A₁ ^ 3
    set yTerm := -2 * ζ * A₁ * Ω
    have hXY : xTerm ^ 2 + yTerm ^ 2 = F ^ 2 := by
      have hid : xTerm ^ 2 + yTerm ^ 2 =
          A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
            4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 := by
        simp only [xTerm, yTerm]
        ring
      rw [hid, h1d]
    by_cases hF : F = 0
    · refine ⟨0, ?_, ?_, h1e⟩
      · have hX0 : xTerm = 0 := by nlinarith [hXY, sq_nonneg yTerm]
        simpa [xTerm, hF] using hX0
      · have hY0 : yTerm = 0 := by nlinarith [hXY, sq_nonneg xTerm]
        simpa [yTerm, hF] using hY0
    · have hunit : (xTerm / F) ^ 2 + (yTerm / F) ^ 2 = 1 := by
        field_simp [hF]
        exact hXY
      obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq hunit
      refine ⟨θ, ?_, ?_, h1e⟩
      · have hFc : F * Real.cos θ = xTerm := by rw [hcos]; field_simp [hF]
        simp only [xTerm] at hFc
        linarith
      · have hFs : F * Real.sin θ = yTerm := by rw [hsin]; field_simp [hF]
        simp only [yTerm] at hFs
        linarith

/-! ### 4. Polynomial `f(Ω, A₀; γ, ζ, F, F₀)` (`(A0)` and Table 1) -/

/-- The degree-`9` polynomial `f(Ω, ·; γ, ζ, F, F₀)` in `A₀` from Eq. `(A0)` and Table 1 (with
the missing `c₅ = 4 γ Ω⁴ + 16 γ ζ² Ω²` coefficient restored). -/
noncomputable def steadyPolyA0 (Ω γ ζ F F₀ : ℝ) : Polynomial ℝ :=
  C (25 * γ ^ 3) * X ^ 9 +
    C (-20 * Ω ^ 2 * γ ^ 2) * X ^ 7 +
    C (-15 * γ ^ 2 * F₀) * X ^ 6 +
    C (4 * γ * Ω ^ 4 + 16 * γ * ζ ^ 2 * Ω ^ 2) * X ^ 5 +
    C (16 * Ω ^ 2 * γ * F₀) * X ^ 4 +
    C (-9 * γ * F₀ ^ 2 + 6 * γ * F ^ 2) * X ^ 3 +
    C (-4 * F₀ * Ω ^ 4 - 16 * ζ ^ 2 * Ω ^ 2 * F₀) * X ^ 2 +
    C (4 * Ω ^ 2 * F₀ ^ 2) * X +
    C (-F₀ ^ 3)

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyPolyA0`. -/
theorem steadyPolyA0_def (Ω γ ζ F F₀ : ℝ) :
    steadyPolyA0 Ω γ ζ F F₀ =
      C (25 * γ ^ 3) * X ^ 9 +
        C (-20 * Ω ^ 2 * γ ^ 2) * X ^ 7 +
        C (-15 * γ ^ 2 * F₀) * X ^ 6 +
        C (4 * γ * Ω ^ 4 + 16 * γ * ζ ^ 2 * Ω ^ 2) * X ^ 5 +
        C (16 * Ω ^ 2 * γ * F₀) * X ^ 4 +
        C (-9 * γ * F₀ ^ 2 + 6 * γ * F ^ 2) * X ^ 3 +
        C (-4 * F₀ * Ω ^ 4 - 16 * ζ ^ 2 * Ω ^ 2 * F₀) * X ^ 2 +
        C (4 * Ω ^ 2 * F₀ ^ 2) * X +
        C (-F₀ ^ 3) := by
  rfl

/-- Evaluation of `steadyPolyA0 Ω γ ζ F F₀` at `A₀`, denoted `f(Ω, A₀; γ, ζ, F, F₀)` in `(A0)`. -/
noncomputable def steadyFn (Ω A₀ γ ζ F F₀ : ℝ) : ℝ :=
  (steadyPolyA0 Ω γ ζ F F₀).eval A₀

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyFn`. -/
theorem steadyFn_def (Ω A₀ γ ζ F F₀ : ℝ) :
    steadyFn Ω A₀ γ ζ F F₀ = (steadyPolyA0 Ω γ ζ F F₀).eval A₀ := by
  rfl

/-- Exact factored representation of `f(Ω, A₀; γ, ζ, F, F₀)`:
`f = (γ A₀^3 - F₀) ((5 γ A₀^3 - 2 A₀ Ω^2 + F₀)^2 + 16 Ω^2 ζ^2 A₀^2) + 6 γ F^2 A₀^3`. -/
theorem steadyFn_eq_factored (Ω A₀ γ ζ F F₀ : ℝ) :
    steadyFn Ω A₀ γ ζ F F₀ =
      (γ * A₀ ^ 3 - F₀) *
        ((5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2) +
        6 * γ * F ^ 2 * A₀ ^ 3 := by
  rw [steadyFn_def, steadyPolyA0_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Coefficient `c₀ = -F₀³` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_zero (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 0 = -F₀ ^ 3 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₁ = 4 Ω² F₀²` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_one (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 1 = 4 * Ω ^ 2 * F₀ ^ 2 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₂ = -4 F₀ Ω⁴ - 16 ζ² Ω² F₀` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_two (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 2 = -4 * F₀ * Ω ^ 4 - 16 * ζ ^ 2 * Ω ^ 2 * F₀ := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₃ = -9 γ F₀² + 6 γ F²` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_three (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 3 = -9 * γ * F₀ ^ 2 + 6 * γ * F ^ 2 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₄ = 16 Ω² γ F₀` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_four (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 4 = 16 * Ω ^ 2 * γ * F₀ := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₅ = 4 γ Ω⁴ + 16 γ ζ² Ω²` of `steadyPolyA0` (restoring the omitted Table 1
entry). -/
theorem coeff_steadyPolyA0_five (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 5 = 4 * γ * Ω ^ 4 + 16 * γ * ζ ^ 2 * Ω ^ 2 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₆ = -15 γ² F₀` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_six (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 6 = -15 * γ ^ 2 * F₀ := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₇ = -20 Ω² γ²` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_seven (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 7 = -20 * Ω ^ 2 * γ ^ 2 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₈ = 0` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_eight (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 8 = 0 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Coefficient `c₉ = 25 γ³` of `steadyPolyA0` matching Table 1. -/
theorem coeff_steadyPolyA0_nine (Ω γ ζ F F₀ : ℝ) :
    (steadyPolyA0 Ω γ ζ F F₀).coeff 9 = 25 * γ ^ 3 := by
  simp only [steadyPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num

/-- Exact elimination identity relating `(1d)`–`(1e)` to `f(Ω, A₀; γ, ζ, F, F₀)`:
when `eq1e A₀ A₁ γ F₀` holds, clearing denominators yields
`steadyFn Ω A₀ γ ζ F F₀ = 6 γ A₀^3 (F^2 - lhs(1d))`. -/
theorem steadyFn_eq_of_eq1e {Ω A₀ A₁ γ ζ F F₀ : ℝ} (h1e : eq1e A₀ A₁ γ F₀) :
    steadyFn Ω A₀ γ ζ F F₀ =
      6 * γ * A₀ ^ 3 *
        (F ^ 2 - (A₁ ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2) ^ 2 +
          4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2)) := by
  rw [eq1e_def] at h1e
  have hF0 : F₀ = γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 := by linarith
  rw [steadyFn_eq_factored, hF0]
  ring

/-- Every solution of the implicit system `(1d)`–`(1e)` satisfies `f(Ω, A₀; γ, ζ, F, F₀) = 0`. -/
theorem steadyFn_eq_zero_of_implicitSteadyState {Ω A₀ A₁ γ ζ F F₀ : ℝ}
    (h : ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀) :
    steadyFn Ω A₀ γ ζ F F₀ = 0 := by
  rw [steadyFn_eq_of_eq1e h.2, h.1, sub_self, mul_zero]

/-- Conditional converse: when `γ ≠ 0`, `A₀ ≠ 0`, and `(F₀ - γ A₀^3) / (γ A₀) ≥ 0`, there exists
a real amplitude `A₁` solving `(1d)`–`(1e)` if and only if `f(Ω, A₀; γ, ζ, F, F₀) = 0`. -/
theorem exists_implicitSteadyState_iff_steadyFn_eq_zero {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hA0 : A₀ ≠ 0) (hnonneg : 0 ≤ (F₀ - γ * A₀ ^ 3) / (γ * A₀)) :
    (∃ A₁ : ℝ, ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀) ↔ steadyFn Ω A₀ γ ζ F F₀ = 0 := by
  constructor
  · rintro ⟨A₁, h⟩
    exact steadyFn_eq_zero_of_implicitSteadyState h
  · intro hf
    set s := 2 * (F₀ - γ * A₀ ^ 3) / (3 * γ * A₀)
    have hs_nonneg : 0 ≤ s := by
      have : s = (2 / 3) * ((F₀ - γ * A₀ ^ 3) / (γ * A₀)) := by simp only [s]; ring
      rw [this]
      positivity
    have hA1sq : √s ^ 2 = s := Real.sq_sqrt hs_nonneg
    have h1e : eq1e A₀ (√s) γ F₀ := by
      rw [eq1e_def, hA1sq]
      simp only [s]
      field_simp [hγ, hA0]
      ring
    refine ⟨√s, ?_, h1e⟩
    have hmul := steadyFn_eq_of_eq1e (Ω := Ω) (ζ := ζ) (F := F) h1e
    rw [hf] at hmul
    have h6 : 6 * γ * A₀ ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 3 hA0)
    have hsub : F ^ 2 - (√s ^ 2 * (-Ω ^ 2 + 3 * γ * A₀ ^ 2 + (3 / 4) * γ * √s ^ 2) ^ 2 +
        4 * Ω ^ 2 * ζ ^ 2 * √s ^ 2) = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_left h6
    rw [eq1d_def]
    linarith

/-- Literal polynomial formed from the printed coefficients in Table 1 (`Duffing1-2-3-v6b.tex`,
lines 150–156), where `c₆` is listed twice and `c₅` is omitted (taken as `0`). -/
noncomputable def table1PrintedPolyA0 (Ω γ ζ F F₀ : ℝ) : Polynomial ℝ :=
  C (25 * γ ^ 3) * X ^ 9 +
    C (-20 * Ω ^ 2 * γ ^ 2) * X ^ 7 +
    C (-15 * γ ^ 2 * F₀) * X ^ 6 +
    C (16 * Ω ^ 2 * γ * F₀) * X ^ 4 +
    C (-9 * γ * F₀ ^ 2 + 6 * γ * F ^ 2) * X ^ 3 +
    C (-4 * F₀ * Ω ^ 4 - 16 * ζ ^ 2 * Ω ^ 2 * F₀) * X ^ 2 +
    C (4 * Ω ^ 2 * F₀ ^ 2) * X +
    C (-F₀ ^ 3)

/-- Definitional expansion of `Papers.arxiv_2203_05017.table1PrintedPolyA0`. -/
theorem table1PrintedPolyA0_def (Ω γ ζ F F₀ : ℝ) :
    table1PrintedPolyA0 Ω γ ζ F F₀ =
      C (25 * γ ^ 3) * X ^ 9 +
        C (-20 * Ω ^ 2 * γ ^ 2) * X ^ 7 +
        C (-15 * γ ^ 2 * F₀) * X ^ 6 +
        C (16 * Ω ^ 2 * γ * F₀) * X ^ 4 +
        C (-9 * γ * F₀ ^ 2 + 6 * γ * F ^ 2) * X ^ 3 +
        C (-4 * F₀ * Ω ^ 4 - 16 * ζ ^ 2 * Ω ^ 2 * F₀) * X ^ 2 +
        C (4 * Ω ^ 2 * F₀ ^ 2) * X +
        C (-F₀ ^ 3) := by
  rfl

/-- Erratum witness for Table 1 (`Duffing1-2-3-v6b.tex`, lines 154–155): at the positive-parameter
steady-state solution `(Ω, A₀, A₁, γ, ζ, F, F₀) = (1, 1, 2, 1, 6, 26, 7)` of `(1d)`–`(1e)`,
the true eliminated polynomial satisfies `steadyFn 1 1 1 6 26 7 = 0`, whereas omitting
`c₅ = 4 γ Ω⁴ + 16 γ ζ² Ω²` in Table 1 gives `(table1PrintedPolyA0 1 1 6 26 7).eval 1 = -580 ≠ 0`. -/
theorem erratum_table1_c5_counterexample :
    ImplicitSteadyState 1 1 2 1 6 26 7 ∧
      steadyFn 1 1 1 6 26 7 = 0 ∧
      (table1PrintedPolyA0 1 1 6 26 7).eval 1 = -580 ∧
      (table1PrintedPolyA0 1 1 6 26 7).eval 1 ≠ 0 := by
  have himp : ImplicitSteadyState 1 1 2 1 6 26 7 := by
    rw [implicitSteadyState_iff, eq1d_def, eq1e_def]
    constructor <;> norm_num
  have htrue : steadyFn 1 1 1 6 26 7 = 0 :=
    steadyFn_eq_zero_of_implicitSteadyState himp
  have hprint : (table1PrintedPolyA0 1 1 6 26 7).eval 1 = -580 := by
    rw [table1PrintedPolyA0_def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
  exact ⟨himp, htrue, hprint, by linarith⟩

/-! ### 5. Cardano Solution `(A1-a)` and Implicit Equation `(A1-b)` -/

/-- Auxiliary Cardano cube-root expression `Y(A₁; γ, F₀)` from Eq. `(A1-a)`. -/
noncomputable def cardanoY (A₁ γ F₀ : ℝ) : ℝ :=
  Real.signedCbrt (√((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2)) + F₀ / (2 * γ))

/-- Definitional expansion of `Papers.arxiv_2203_05017.cardanoY`. -/
theorem cardanoY_def (A₁ γ F₀ : ℝ) :
    cardanoY A₁ γ F₀ =
      Real.signedCbrt (√((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2)) + F₀ / (2 * γ)) := by
  rfl

/-- Strict positivity of `cardanoY A₁ γ F₀` whenever `A₁ ≠ 0` or `0 < F₀ / γ`. -/
theorem cardanoY_pos {A₁ γ F₀ : ℝ} (h : A₁ ≠ 0 ∨ 0 < F₀ / γ) :
    0 < cardanoY A₁ γ F₀ := by
  rw [cardanoY_def, Real.signedCbrt_pos_iff]
  rcases h with hA1 | hdiv
  · have hA1_6 : 0 < (1 / 8 : ℝ) * A₁ ^ 6 := by
      have : 0 < A₁ ^ 6 := Even.pow_pos (by decide : Even 6) hA1
      positivity
    have hlt_sq : (-(F₀ / (2 * γ))) ^ 2 < (1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2) := by
      have : (-(F₀ / (2 * γ))) ^ 2 = F₀ ^ 2 / (4 * γ ^ 2) := by ring
      linarith
    have hlt : -(F₀ / (2 * γ)) < √((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2)) := by
      by_cases hneg : -(F₀ / (2 * γ)) ≤ 0
      · have hs : 0 < √((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2)) :=
          Real.sqrt_pos.mpr (by positivity)
        linarith
      · push Not at hneg
        exact (Real.lt_sqrt hneg.le).mpr hlt_sq
    linarith
  · have hhalf : 0 < F₀ / (2 * γ) := by
      have : F₀ / (2 * γ) = (1 / 2) * (F₀ / γ) := by ring
      rw [this]
      positivity
    have hs : 0 ≤ √((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2)) := Real.sqrt_nonneg _
    linarith

/-- Unique real root `A₀(A₁; γ, F₀)` of the depressed cubic `(1e)`, expressed via
`Real.cardanoRoot` so it remains total and smooth even when `cardanoY A₁ γ F₀ = 0`. -/
noncomputable def cardanoA0 (A₁ γ F₀ : ℝ) : ℝ :=
  Real.cardanoRoot ((3 / 2) * A₁ ^ 2) (-F₀ / γ)

/-- Definitional expansion of `Papers.arxiv_2203_05017.cardanoA0`. -/
theorem cardanoA0_def (A₁ γ F₀ : ℝ) :
    cardanoA0 A₁ γ F₀ = Real.cardanoRoot ((3 / 2) * A₁ ^ 2) (-F₀ / γ) := by
  rfl

/-- Connection between `cardanoA0` and the paper's explicit Eq. `(A1-a)` formula
`A₀ = -A₁^2 / (2 Y) + Y` whenever `Y ≠ 0` (in particular whenever `A₁ ≠ 0` or `0 < F₀ / γ`). -/
theorem cardanoA0_eq_paper_formula {A₁ γ F₀ : ℝ} (hY : cardanoY A₁ γ F₀ ≠ 0) :
    cardanoA0 A₁ γ F₀ = -(A₁ ^ 2) / (2 * cardanoY A₁ γ F₀) + cardanoY A₁ γ F₀ := by
  rw [cardanoA0_def, Real.cardanoRoot_def]
  have hR : Real.depressedCubicRadicand ((3 / 2) * A₁ ^ 2) (-F₀ / γ) =
      (1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2) := by
    rw [Real.depressedCubicRadicand_def]
    ring
  have hq : -(-F₀ / γ) / 2 = F₀ / (2 * γ) := by ring
  set s := √((1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2))
  set u := Real.signedCbrt (s + F₀ / (2 * γ))
  set v := Real.signedCbrt (F₀ / (2 * γ) - s)
  have hu_eq : u = cardanoY A₁ γ F₀ := by rfl
  have hs_nonneg : 0 ≤ (1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2) := by positivity
  have hs2 : s ^ 2 = (1 / 8) * A₁ ^ 6 + F₀ ^ 2 / (4 * γ ^ 2) := Real.sq_sqrt hs_nonneg
  have huv_prod : (s + F₀ / (2 * γ)) * (F₀ / (2 * γ) - s) = (-(A₁ ^ 2) / 2) ^ 3 := by
    calc
      (s + F₀ / (2 * γ)) * (F₀ / (2 * γ) - s) = F₀ ^ 2 / (4 * γ ^ 2) - s ^ 2 := by ring
      _ = -(1 / 8) * A₁ ^ 6 := by rw [hs2]; ring
      _ = (-(A₁ ^ 2) / 2) ^ 3 := by ring
  have huv : u * v = -(A₁ ^ 2) / 2 := by
    rw [← Real.signedCbrt_mul, huv_prod, Real.signedCbrt_cube]
  have hv : v = -(A₁ ^ 2) / (2 * u) := by
    have hu_ne : u ≠ 0 := hu_eq ▸ hY
    field_simp [hu_ne]
    linarith [huv]
  have h1 : -(-F₀ / γ) / 2 + √(Real.depressedCubicRadicand ((3 / 2) * A₁ ^ 2) (-F₀ / γ)) =
      s + F₀ / (2 * γ) := by
    rw [hR, hq]
    ring
  have h2 : -(-F₀ / γ) / 2 - √(Real.depressedCubicRadicand ((3 / 2) * A₁ ^ 2) (-F₀ / γ)) =
      F₀ / (2 * γ) - s := by
    rw [hR, hq]
  rw [h1, h2]
  change u + v = -(A₁ ^ 2) / (2 * cardanoY A₁ γ F₀) + cardanoY A₁ γ F₀
  rw [hv, hu_eq]
  ring

/-- For `γ ≠ 0`, the cubic equation `(1e)` holds if and only if `A₀ = cardanoA0 A₁ γ F₀`. -/
theorem eq1e_iff_eq_cardanoA0 {A₀ A₁ γ F₀ : ℝ} (hγ : γ ≠ 0) :
    eq1e A₀ A₁ γ F₀ ↔ A₀ = cardanoA0 A₁ γ F₀ := by
  have hp : 0 ≤ (3 / 2) * A₁ ^ 2 := by positivity
  have hdep : eq1e A₀ A₁ γ F₀ ↔
      Real.depressedCubic ((3 / 2) * A₁ ^ 2) (-F₀ / γ) A₀ = 0 := by
    rw [eq1e_def, Real.depressedCubic_def]
    constructor <;> intro h
    · have hid : γ * (A₀ ^ 3 + (3 / 2) * A₁ ^ 2 * A₀ + (-F₀ / γ)) =
          γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ := by
        field_simp [hγ]
        ring
      rw [h] at hid
      exact (mul_eq_zero.mp hid).resolve_left hγ
    · have hid : γ * A₀ ^ 3 + (3 / 2) * γ * A₀ * A₁ ^ 2 - F₀ =
          γ * (A₀ ^ 3 + (3 / 2) * A₁ ^ 2 * A₀ + (-F₀ / γ)) := by
        field_simp [hγ]
        ring
      rw [hid, h, mul_zero]
  rw [hdep, Real.depressedCubic_eq_zero_iff_eq_cardanoRoot hp (-F₀ / γ) A₀, cardanoA0_def]

/-- For `γ ≠ 0`, the cubic equation `(1e)` has a unique real root `A₀ = cardanoA0 A₁ γ F₀`. -/
theorem existsUnique_eq1e {A₁ γ F₀ : ℝ} (hγ : γ ≠ 0) :
    ∃! A₀ : ℝ, eq1e A₀ A₁ γ F₀ :=
  ⟨cardanoA0 A₁ γ F₀, (eq1e_iff_eq_cardanoA0 hγ).mpr rfl,
    fun _ h ↦ (eq1e_iff_eq_cardanoA0 hγ).mp h⟩

/-- Whenever `γ ≠ 0`, any complex root `z` of `(1e)` other than the unique real root
`cardanoA0 A₁ γ F₀` has nonzero imaginary part. -/
theorem eq1e_complex_roots_nonreal {A₁ γ F₀ : ℝ} (hγ : γ ≠ 0)
    {z : ℂ} (hz : (γ : ℂ) * z ^ 3 + (3 / 2 : ℂ) * γ * z * A₁ ^ 2 - F₀ = 0)
    (hzr : z ≠ cardanoA0 A₁ γ F₀) : z.im ≠ 0 := by
  intro him
  set x : ℝ := z.re
  have hzx : z = (x : ℂ) := Complex.ext rfl him
  rw [hzx] at hz hzr
  have hreal : eq1e x A₁ γ F₀ := by
    rw [eq1e_def]
    have hc : ((γ * x ^ 3 + (3 / 2) * γ * x * A₁ ^ 2 - F₀ : ℝ) : ℂ) = 0 := by
      push_cast
      simpa using hz
    exact Complex.ofReal_eq_zero.mp hc
  have hxeq := (eq1e_iff_eq_cardanoA0 hγ).mp hreal
  exact hzr (congrArg Complex.ofReal hxeq)

/-- Implicit amplitude-frequency function `g(Ω, A₁; γ, ζ, F, F₀)` from Eq. `(A1-b)`. -/
noncomputable def steadyFnA1 (Ω A₁ γ ζ F F₀ : ℝ) : ℝ :=
  A₁ ^ 2 * (3 * γ * cardanoA0 A₁ γ F₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2 - Ω ^ 2) ^ 2 +
    4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 - F ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.steadyFnA1`. -/
theorem steadyFnA1_def (Ω A₁ γ ζ F F₀ : ℝ) :
    steadyFnA1 Ω A₁ γ ζ F F₀ =
      A₁ ^ 2 * (3 * γ * cardanoA0 A₁ γ F₀ ^ 2 + (3 / 4) * γ * A₁ ^ 2 - Ω ^ 2) ^ 2 +
        4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 - F ^ 2 := by
  rfl

/-- Unconditional agreement of `steadyFnA1` with the literal substitution of
`-A₁^2 / (2 Y) + Y` from Eq. `(A1-a)` into Eq. `(A1-b)` (for `A₁ = 0` the outer `A₁^2` factor
kills `A₀^2`, and for `A₁ ≠ 0` we have `cardanoY A₁ γ F₀ > 0`). -/
theorem steadyFnA1_eq_paper_formula (Ω A₁ γ ζ F F₀ : ℝ) :
    steadyFnA1 Ω A₁ γ ζ F F₀ =
      A₁ ^ 2 *
          (3 * γ * (-(A₁ ^ 2) / (2 * cardanoY A₁ γ F₀) + cardanoY A₁ γ F₀) ^ 2 +
            (3 / 4) * γ * A₁ ^ 2 - Ω ^ 2) ^ 2 +
        4 * Ω ^ 2 * ζ ^ 2 * A₁ ^ 2 - F ^ 2 := by
  rcases eq_or_ne A₁ 0 with rfl | hA1
  · rw [steadyFnA1_def]
    ring
  · rw [steadyFnA1_def, cardanoA0_eq_paper_formula (cardanoY_pos (Or.inl hA1)).ne']

/-- For `γ ≠ 0`, `g(Ω, A₁; γ, ζ, F, F₀) = 0` holds if and only if there exists `A₀` such that
`(Ω, A₀, A₁)` satisfies `(1d)`–`(1e)`. -/
theorem steadyFnA1_eq_zero_iff {Ω A₁ γ ζ F F₀ : ℝ} (hγ : γ ≠ 0) :
    steadyFnA1 Ω A₁ γ ζ F F₀ = 0 ↔ ∃ A₀ : ℝ, ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ := by
  constructor
  · intro hg
    refine ⟨cardanoA0 A₁ γ F₀, ?_, (eq1e_iff_eq_cardanoA0 hγ).mpr rfl⟩
    rw [eq1d_def]
    rw [steadyFnA1_def] at hg
    linarith
  · rintro ⟨A₀, h1d, h1e⟩
    have hA0 : A₀ = cardanoA0 A₁ γ F₀ := (eq1e_iff_eq_cardanoA0 hγ).mp h1e
    rw [steadyFnA1_def, ← hA0]
    rw [eq1d_def] at h1d
    linarith

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Rational non-vacuity witness with all parameters nonzero (`γ = 1, ζ = 6, F = 26, F₀ = 7`),
simultaneously satisfying `ImplicitSteadyState`, `HarmonicBalanceEqs`, `steadyFn = 0`, and
`steadyFnA1 = 0`. -/
theorem steadyState_nonvacuous_witness :
    ImplicitSteadyState 1 1 2 1 6 26 7 ∧
      (∃ θ : ℝ, HarmonicBalanceEqs 1 1 2 θ 1 6 26 7) ∧
      steadyFn 1 1 1 6 26 7 = 0 ∧
      steadyFnA1 1 2 1 6 26 7 = 0 := by
  have himp : ImplicitSteadyState 1 1 2 1 6 26 7 := by
    rw [implicitSteadyState_iff, eq1d_def, eq1e_def]
    constructor <;> norm_num
  have hhb : ∃ θ : ℝ, HarmonicBalanceEqs 1 1 2 θ 1 6 26 7 :=
    (exists_harmonicBalanceEqs_iff_implicitSteadyState 1 1 2 1 6 26 7).mpr himp
  have hf : steadyFn 1 1 1 6 26 7 = 0 :=
    steadyFn_eq_zero_of_implicitSteadyState himp
  have hg : steadyFnA1 1 2 1 6 26 7 = 0 :=
    (steadyFnA1_eq_zero_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr ⟨1, himp⟩
  exact ⟨himp, hhb, hf, hg⟩

end Papers.arxiv_2203_05017

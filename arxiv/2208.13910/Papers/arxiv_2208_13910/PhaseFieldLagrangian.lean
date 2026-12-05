module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13910.PhaseFieldSpaceTime
public import Papers.arxiv_2208_13910.ReactionTerms
public import Papers.arxiv_2208_13910.SigmoidReaction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Phase Field State System, Cost Functional, Lagrangian, and First Variations

Formalization of the phase field optimal control problem, strong-form state operators, cost
functional, Lagrangian, and directional first variations from Section 3 of Wodecki et al.
(`PF-Adjoint1.tex`, `arXiv:2208.13910v1`).

## Main declarations

* `Papers.arxiv_2208_13910.stateOp1`..`stateOp6`, `IsPhaseFieldStateSolution`: strong-form state
  residual operators and PDE/IC/BC solution
  predicate (–).
* `Papers.arxiv_2208_13910.phaseFieldCost`, `Papers.arxiv_2208_13910.phaseFieldLagrangian`,
  `phaseFieldLagrangian_eq_phaseFieldCost_of_solution`: cost functional and Lagrangian.
* `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv`,
  `Papers.arxiv_2208_13910.hasDerivAt_phaseFieldLagrangian_state`,
  `Papers.arxiv_2208_13910.hasDerivAt_phaseFieldLagrangian_state_linear`,
  `Papers.arxiv_2208_13910.hasDerivAt_phaseFieldLagrangian_state_sigmoid`: directional state
  derivatives for general `C¹`, `linearReaction`, and `sigmoidReaction`.
* `Papers.arxiv_2208_13910.phaseFieldLagrangianControlDeriv`,
  `Papers.arxiv_2208_13910.hasDerivAt_phaseFieldLagrangian_control`: directional control
  derivative.

## Source correspondence

* –,
  , :
  `phaseFieldCost`, `stateOp1`..`stateOp6`, `IsPhaseFieldStateSolution`, `phaseFieldLagrangian`,
  `phaseFieldLagrangian_eq_phaseFieldCost_of_solution`.
* , :
  `phaseFieldLagrangianStateDeriv`, `hasDerivAt_phaseFieldLagrangian_state_linear`,
  `hasDerivAt_phaseFieldLagrangian_state_sigmoid`, `phaseFieldLagrangianControlDeriv`,
  `hasDerivAt_phaseFieldLagrangian_control`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2208_13910

section StateOperators

variable {n : ℕ}

/-- First state residual operator:
`e¹(y, ytilde) = y_t - Δy - H ytilde_t`. -/
def stateOp1 (H : ℝ) (y y_t ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := y_t t x - Laplacian.laplacian (y t) x - H * ytilde_t t x

lemma stateOp1_def (H : ℝ) (y y_t ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp1 H y y_t ytilde_t =
      fun t x ↦ y_t t x - Laplacian.laplacian (y t) x - H * ytilde_t t x := by rfl

@[simp, grind =] lemma stateOp1_apply (H : ℝ) (y y_t ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : stateOp1 H y y_t ytilde_t t x =
      y_t t x - Laplacian.laplacian (y t) x - H * ytilde_t t x := by rfl

/-- Second state residual operator:
`e²(y) = y|_{t=0} - y_ini`. -/
def stateOp2 (y_ini : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := y 0 x - y_ini x

lemma stateOp2_def (y_ini : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp2 y_ini y = fun x ↦ y 0 x - y_ini x := by rfl

@[simp, grind =] lemma stateOp2_apply (y_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stateOp2 y_ini y x = y 0 x - y_ini x := by rfl

/-- Third state residual operator:
`e³(y, u) = y|_{∂Ω} - u`. -/
def stateOp3 (y u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := y t x - u t x

lemma stateOp3_def (y u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp3 y u = fun t x ↦ y t x - u t x := by rfl

@[simp, grind =] lemma stateOp3_apply (y u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : stateOp3 y u t x = y t x - u t x := by rfl

/-- Fourth state residual operator:
`e⁴(y, ytilde) = γ ξ² ytilde_t - ξ² Δytilde - f₀(y, ytilde)`. -/
def stateOp4 (γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ) (y ytilde ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * Laplacian.laplacian (ytilde t) x - f₀ (y t x) (ytilde t x)

lemma stateOp4_def (γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y ytilde ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp4 γ ξ f₀ y ytilde ytilde_t = fun t x ↦ γ * ξ ^ 2 * ytilde_t t x -
      ξ ^ 2 * Laplacian.laplacian (ytilde t) x - f₀ (y t x) (ytilde t x) := by rfl

@[simp, grind =] lemma stateOp4_apply (γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y ytilde ytilde_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stateOp4 γ ξ f₀ y ytilde ytilde_t t x = γ * ξ ^ 2 * ytilde_t t x -
      ξ ^ 2 * Laplacian.laplacian (ytilde t) x - f₀ (y t x) (ytilde t x) := by rfl

/-- Fifth state residual operator:
`e⁵(ytilde) = ytilde|_{t=0} - ytilde_ini`. -/
def stateOp5 (ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ytilde 0 x - ytilde_ini x

lemma stateOp5_def (ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp5 ytilde_ini ytilde = fun x ↦ ytilde 0 x - ytilde_ini x := by rfl

@[simp, grind =] lemma stateOp5_apply (ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stateOp5 ytilde_ini ytilde x = ytilde 0 x - ytilde_ini x := by rfl

/-- Sixth state residual operator:
`e⁶(ytilde) = ytilde|_{∂Ω} - ytilde_bc`. -/
def stateOp6 (ytilde ytilde_bc : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ytilde t x - ytilde_bc t x

lemma stateOp6_def (ytilde ytilde_bc : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateOp6 ytilde ytilde_bc = fun t x ↦ ytilde t x - ytilde_bc t x := by rfl

@[simp, grind =] lemma stateOp6_apply (ytilde ytilde_bc : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stateOp6 ytilde ytilde_bc t x = ytilde t x - ytilde_bc t x := by rfl

/-- Strong-form solution predicate for the six coupled heat and Allen–Cahn PDE, initial, and
boundary equations (–). -/
def IsPhaseFieldStateSolution (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc y y_t ytilde ytilde_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, stateOp1 H y y_t ytilde_t t x = 0) ∧
    (∀ x ∈ Ω, stateOp2 y_ini y x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, stateOp3 y u t x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, stateOp4 γ ξ f₀ y ytilde ytilde_t t x = 0) ∧
    (∀ x ∈ Ω, stateOp5 ytilde_ini ytilde x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, stateOp6 ytilde ytilde_bc t x = 0)

lemma isPhaseFieldStateSolution_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc y y_t ytilde ytilde_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPhaseFieldStateSolution T Ω H γ ξ f₀ y_ini ytilde_ini ytilde_bc y y_t ytilde ytilde_t u ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, stateOp1 H y y_t ytilde_t t x = 0) ∧
        (∀ x ∈ Ω, stateOp2 y_ini y x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, stateOp3 y u t x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, stateOp4 γ ξ f₀ y ytilde ytilde_t t x = 0) ∧
        (∀ x ∈ Ω, stateOp5 ytilde_ini ytilde x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, stateOp6 ytilde ytilde_bc t x = 0) := Iff.rfl

/-- Characterization of `IsPhaseFieldStateSolution` directly in terms of the six strong-form
PDE, initial, and boundary equations (–). -/
theorem isPhaseFieldStateSolution_iff_pdes (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc y y_t ytilde ytilde_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPhaseFieldStateSolution T Ω H γ ξ f₀ y_ini ytilde_ini ytilde_bc y y_t ytilde ytilde_t u ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, y_t t x = Laplacian.laplacian (y t) x + H * ytilde_t t x) ∧
        (∀ x ∈ Ω, y 0 x = y_ini x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, y t x = u t x) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, γ * ξ ^ 2 * ytilde_t t x =
          ξ ^ 2 * Laplacian.laplacian (ytilde t) x + f₀ (y t x) (ytilde t x)) ∧
        (∀ x ∈ Ω, ytilde 0 x = ytilde_ini x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ytilde t x = ytilde_bc t x) := by
  simp only [isPhaseFieldStateSolution_iff, stateOp1_apply, stateOp2_apply, stateOp3_apply,
    stateOp4_apply, stateOp5_apply, stateOp6_apply, sub_eq_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨?_, h2, h3, ?_, h5, h6⟩ <;>
    exact fun t ht x hx ↦ by linarith [h1 t ht x hx, h4 t ht x hx]

end StateOperators

section CostAndLagrangian

variable {n : ℕ}

/-- Phase field cost functional:
`J(y, ytilde, u) = (1/2) ∫_Ω |ytilde(T, x) - ytilde_f(x)|^2 dx + (α/2) ∫_0^T ∫_{∂Ω} |u|^2 dS dt`.
-/
def phaseFieldCost (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ) (ytilde u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) +
    (α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, (u t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)

lemma phaseFieldCost_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldCost T Ω α ytilde_f = fun ytilde u ↦
      (1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, (u t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

@[simp, grind =] lemma phaseFieldCost_apply (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ) (ytilde u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldCost T Ω α ytilde_f ytilde u =
      (1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, (u t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

/-- Strong-form phase field Lagrangian for an arbitrary reaction term
`f₀ : ℝ → ℝ → ℝ`, formed from `phaseFieldCost` and the six `stateOp1..stateOp6` pairings. -/
def phaseFieldLagrangian (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α H γ ξ : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc y y_t ytilde ytilde_t u p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  phaseFieldCost T Ω α ytilde_f ytilde u +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp1 H y y_t ytilde_t t x * p₁ t x) +
    (∫ x in Ω, stateOp2 y_ini y x * p₂ x) +
    (∫ t in (0 : ℝ)..T, ∫ x, stateOp3 y u t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp4 γ ξ f₀ y ytilde ytilde_t t x * q₁ t x) +
    (∫ x in Ω, stateOp5 ytilde_ini ytilde x * q₂ x) + (∫ t in (0 : ℝ)..T, ∫ x,
      stateOp6 ytilde ytilde_bc t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω))

lemma phaseFieldLagrangian_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α H γ ξ : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangian T Ω α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc =
      fun y y_t ytilde ytilde_t u p₁ p₂ p₃ q₁ q₂ q₃ ↦ phaseFieldCost T Ω α ytilde_f ytilde u +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp1 H y y_t ytilde_t t x * p₁ t x) +
        (∫ x in Ω, stateOp2 y_ini y x * p₂ x) +
        (∫ t in (0 : ℝ)..T, ∫ x, stateOp3 y u t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp4 γ ξ f₀ y ytilde ytilde_t t x * q₁ t x) +
        (∫ x in Ω, stateOp5 ytilde_ini ytilde x * q₂ x) + (∫ t in (0 : ℝ)..T, ∫ x,
          stateOp6 ytilde ytilde_bc t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by rfl

lemma phaseFieldLagrangian_apply (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α H γ ξ : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde_bc y y_t ytilde ytilde_t u p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangian T Ω α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc
        y y_t ytilde ytilde_t u p₁ p₂ p₃ q₁ q₂ q₃ =
      ((1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, (u t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (y_t t x - Laplacian.laplacian (y t) x - H * ytilde_t t x) * p₁ t x) +
        (∫ x in Ω, (y 0 x - y_ini x) * p₂ x) +
        (∫ t in (0 : ℝ)..T, ∫ x, (y t x - u t x) * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * ytilde_t t x -
          ξ ^ 2 * Laplacian.laplacian (ytilde t) x - f₀ (y t x) (ytilde t x)) * q₁ t x) +
        (∫ x in Ω, (ytilde 0 x - ytilde_ini x) * q₂ x) + (∫ t in (0 : ℝ)..T, ∫ x,
          (ytilde t x - ytilde_bc t x) * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by rfl

/-- Whenever `(y, y_t, ytilde, ytilde_t)` satisfies `IsPhaseFieldStateSolution`,
`phaseFieldLagrangian` evaluates to `phaseFieldCost` for every adjoint tuple. -/
theorem phaseFieldLagrangian_eq_phaseFieldCost_of_solution {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α H γ ξ : ℝ} {f₀ : ℝ → ℝ → ℝ}
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPhaseFieldStateSolution T Ω H γ ξ f₀ y_ini ytilde_ini ytilde_bc
      y y_t ytilde ytilde_t u)
    (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (p₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangian T Ω α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc
      y y_t ytilde ytilde_t u p₁ p₂ p₃ q₁ q₂ q₃ = phaseFieldCost T Ω α ytilde_f ytilde u := by
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := (isPhaseFieldStateSolution_iff T Ω H γ ξ f₀
    y_ini ytilde_ini ytilde_bc y y_t ytilde ytilde_t u).mp hsol
  rw [phaseFieldLagrangian_def]; dsimp only
  rw [intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ setIntegral_eq_zero_of_forall_eq_zero
      fun x hx ↦ mul_eq_zero_of_left (he1 t ht x hx) _,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ mul_eq_zero_of_left (he2 x hx) _,
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ integral_eq_zero_of_ae (by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      exact mul_eq_zero_of_left (he3 t (Ioo_subset_Icc_self ht) x hx) _),
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ setIntegral_eq_zero_of_forall_eq_zero
      fun x hx ↦ mul_eq_zero_of_left (he4 t ht x hx) _,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ mul_eq_zero_of_left (he5 x hx) _,
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ integral_eq_zero_of_ae (by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      exact mul_eq_zero_of_left (he6 t (Ioo_subset_Icc_self ht) x hx) _)]
  ring

/-- Whenever `(y, y_t, ytilde, ytilde_t)` satisfies all six strong-form phase field PDE, IC, and
BC equations (–), `phaseFieldLagrangian` equals
`phaseFieldCost` for every adjoint tuple `(p₁, p₂, p₃, q₁, q₂, q₃)`. -/
theorem phaseFieldLagrangian_eq_phaseFieldCost {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α H γ ξ : ℝ} {f₀ : ℝ → ℝ → ℝ}
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (he1 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, y_t t x = Laplacian.laplacian (y t) x + H * ytilde_t t x)
    (he2 : ∀ x ∈ Ω, y 0 x = y_ini x)
    (he3 : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, y t x = u t x)
    (he4 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      γ * ξ ^ 2 * ytilde_t t x = ξ ^ 2 * Laplacian.laplacian (ytilde t) x + f₀ (y t x) (ytilde t x))
    (he5 : ∀ x ∈ Ω, ytilde 0 x = ytilde_ini x)
    (he6 : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ytilde t x = ytilde_bc t x)
    (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (p₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangian T Ω α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc
      y y_t ytilde ytilde_t u p₁ p₂ p₃ q₁ q₂ q₃ = phaseFieldCost T Ω α ytilde_f ytilde u :=
  phaseFieldLagrangian_eq_phaseFieldCost_of_solution hT
    ((isPhaseFieldStateSolution_iff_pdes T Ω H γ ξ f₀ y_ini ytilde_ini ytilde_bc
      y y_t ytilde ytilde_t u).mpr ⟨he1, he2, he3, he4, he5, he6⟩) p₁ p₂ p₃ q₁ q₂ q₃

end CostAndLagrangian

section FirstVariations

variable {n : ℕ}

/-- Directional Fréchet derivative `L_{(y, ytilde)}(y, ytilde, u, λ)[(v, vhat)]` parameterized
by the negated reaction partial derivatives
`r_y = -∂_y f₀(y, ytilde)` and `r_tilde = -∂_{ytilde} f₀(y, ytilde)`. -/
def phaseFieldLagrangianStateDeriv (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₃ v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x) * p₁ t x) +
    (∫ x in Ω, v 0 x * p₂ x) +
    (∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * Laplacian.laplacian (vhat t) x +
      r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) +
    (∫ x in Ω, vhat 0 x * q₂ x) +
    (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω))

lemma phaseFieldLagrangianStateDeriv_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₂ p₃ q₁ q₂ q₃ =
      fun (v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) ↦
        (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x) * p₁ t x) +
          (∫ x in Ω, v 0 x * p₂ x) +
          (∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
            ξ ^ 2 * Laplacian.laplacian (vhat t) x + r_tilde t x * vhat t x +
            r_y t x * v t x) * q₁ t x) + (∫ x in Ω, vhat 0 x * q₂ x) +
          (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by rfl

@[simp, grind =] lemma phaseFieldLagrangianStateDeriv_apply
    (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₃ v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t =
      (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x) * p₁ t x) +
        (∫ x in Ω, v 0 x * p₂ x) +
        (∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
          ξ ^ 2 * Laplacian.laplacian (vhat t) x + r_tilde t x * vhat t x +
          r_y t x * v t x) * q₁ t x) + (∫ x in Ω, vhat 0 x * q₂ x) +
        (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by rfl

/-- Directional control derivative `L_u(y, ytilde, u, λ)[s]`:
`α ∫_0^T ∫_{∂Ω} u s dS dt - ∫_0^T ∫_{∂Ω} p₃ s dS dt`. -/
def phaseFieldLagrangianControlDeriv (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (u p₃ s : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  α * (∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) -
    ∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)

lemma phaseFieldLagrangianControlDeriv_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (u p₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangianControlDeriv T Ω α u p₃ = fun s ↦
      α * (∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        ∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

@[simp, grind =] lemma phaseFieldLagrangianControlDeriv_apply (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) (u p₃ s : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    phaseFieldLagrangianControlDeriv T Ω α u p₃ s =
      α * (∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        ∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

private lemma integrable_surface_continuous (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (TauCeti.PDE.surfaceMeasure Ω) := by
  have := TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hi : IntegrableOn f (frontier Ω) (TauCeti.PDE.surfaceMeasure Ω) := hf.integrableOn_compact
    (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.PDE.ae_surfaceMeasure_frontier Ω)] at hi

private lemma intervalIntegral_add_space {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ closure Ω))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ closure Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x + g t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, g t x := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_add
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf))
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg))]
  exact intervalIntegral.integral_add (intervalIntegrable_space_of_continuous hT hΩ hf)
    (intervalIntegrable_space_of_continuous hT hΩ hg)

private lemma intervalIntegral_add_surface (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ frontier Ω))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ frontier Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x, f t x + g t x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ t in (0 : ℝ)..T, ∫ x, f t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ t in (0 : ℝ)..T, ∫ x, g t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_add
    (integrable_surface_continuous hn hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf))
    (integrable_surface_continuous hn hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg))]
  exact intervalIntegral.integral_add (intervalIntegrable_surface_of_continuous hn hT hΩ hf)
    (intervalIntegrable_surface_of_continuous hn hT hΩ hg)

private lemma hasDerivAt_affine (a b τ : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b τ := by
  simpa only [one_mul] using ((hasDerivAt_id' τ).mul_const b).const_add a

private lemma hasDerivAt_quad_const (a b c : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ a + b * τ + c * τ ^ 2) b 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ a + b * τ) b 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add a
  have h2 : HasDerivAt (fun τ : ℝ ↦ c * τ ^ 2) (c * (2 * (0 : ℝ))) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)).const_mul c
  refine (h1.fun_add h2).congr_deriv ?_; ring

private lemma laplacian_add_smul {y v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContDiff ℝ 2 y) (hv : ContDiff ℝ 2 v) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun x' ↦ y x' + τ * v x') x =
      Laplacian.laplacian y x + τ * Laplacian.laplacian v x := by
  have h1 := (hy.contDiffAt (x := x)).laplacian_add ((hv.const_smul τ).contDiffAt (x := x))
  have h2 : Laplacian.laplacian (fun x' ↦ τ • v x') x = τ * Laplacian.laplacian v x :=
    InnerProductSpace.laplacian_smul τ (hv.contDiffAt (x := x))
  change Laplacian.laplacian (y + fun x' ↦ τ • v x') x = _; rw [h1, h2]

private lemma hasDerivAt_domain_ic {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {y y_ini v p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContinuousOn y (closure Ω)) (hy_ini : ContinuousOn y_ini (closure Ω))
    (hv : ContinuousOn v (closure Ω)) (hp : ContinuousOn p (closure Ω)) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x in Ω, (y x + τ * v x - y_ini x) * p x)
      (∫ x in Ω, v x * p x) 0 := by
  have hA : IntegrableOn (fun x ↦ (y x - y_ini x) * p x) Ω :=
    integrableOn_continuous_domain hΩ ((hy.sub hy_ini).mul hp)
  have hB : IntegrableOn (fun x ↦ v x * p x) Ω := integrableOn_continuous_domain hΩ (hv.mul hp)
  have heq : (fun τ : ℝ ↦ ∫ x in Ω, (y x + τ * v x - y_ini x) * p x) =
      fun τ ↦ (∫ x in Ω, (y x - y_ini x) * p x) + τ * ∫ x in Ω, v x * p x := funext fun τ ↦ by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
      show (y x + τ * v x - y_ini x) * p x = (y x - y_ini x) * p x + τ * (v x * p x) by ring,
      integral_add hA (hB.const_mul τ), integral_const_mul]
  rw [heq]; exact hasDerivAt_affine _ _ 0

private lemma hasDerivAt_surface_affine (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {A B : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ frontier Ω))
    (hB : ContinuousOn (Function.uncurry B) (Icc 0 T ×ˢ frontier Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x, (A t x + τ * B t x) ∂(TauCeti.PDE.surfaceMeasure Ω))
      (∫ t in (0 : ℝ)..T, ∫ x, B t x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
  have heq : (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x,
      (A t x + τ * B t x) ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      fun τ ↦ (∫ t in (0 : ℝ)..T, ∫ x, A t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        τ * (∫ t in (0 : ℝ)..T, ∫ x, B t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := funext fun τ ↦ by
    have hτB : ContinuousOn (Function.uncurry fun t x ↦ τ * B t x) (Icc 0 T ×ˢ frontier Ω) :=
      continuousOn_const.mul hB
    rw [intervalIntegral_add_surface hn hT hΩ hA hτB]
    simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]; exact hasDerivAt_affine _ _ 0

private lemma hasDerivAt_surface_bc (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {y v u p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ frontier Ω))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ frontier Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hp : ContinuousOn (Function.uncurry p) (Icc 0 T ×ˢ frontier Ω)) :
    HasDerivAt (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x,
        (y t x + τ * v t x - u t x) * p t x ∂(TauCeti.PDE.surfaceMeasure Ω))
      (∫ t in (0 : ℝ)..T, ∫ x, v t x * p t x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
  have hA : ContinuousOn (Function.uncurry fun t x ↦ (y t x - u t x) * p t x)
      (Icc 0 T ×ˢ frontier Ω) := (hy.sub hu).mul hp
  have hB : ContinuousOn (Function.uncurry fun t x ↦ v t x * p t x)
      (Icc 0 T ×ˢ frontier Ω) := hv.mul hp
  have hlin := hasDerivAt_surface_affine hn hT hΩ hA hB
  have heq : (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x,
      ((y t x - u t x) * p t x + τ * (v t x * p t x)) ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      fun τ ↦ ∫ t in (0 : ℝ)..T, ∫ x,
        (y t x + τ * v t x - u t x) * p t x ∂(TauCeti.PDE.surfaceMeasure Ω) := funext fun τ ↦
    intervalIntegral.integral_congr fun _ _ ↦ integral_congr_ae <| Eventually.of_forall fun _ ↦
      by ring
  rwa [heq] at hlin

private lemma hasDerivAt_linear_pde_residual {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (c₁ c₂ c₃ : ℝ) {y y_t v v_t w_t u_t p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hv : IsSpaceTimeC2 T Ω v v_t)
    (hw_t : ContinuousOn (Function.uncurry w_t) (Icc 0 T ×ˢ closure Ω))
    (hu_t : ContinuousOn (Function.uncurry u_t) (Icc 0 T ×ˢ closure Ω))
    (hp : ContinuousOn (Function.uncurry p) (Icc 0 T ×ˢ closure Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (c₁ * (y_t t x + τ * v_t t x) -
          c₂ * Laplacian.laplacian (fun x' ↦ y t x' + τ * v t x') x -
          c₃ * (w_t t x + τ * u_t t x)) * p t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (c₁ * v_t t x - c₂ * Laplacian.laplacian (v t) x - c₃ * u_t t x) * p t x) 0 := by
  have hA : ContinuousOn (Function.uncurry fun t x ↦ (c₁ * y_t t x -
      c₂ * Laplacian.laplacian (y t) x - c₃ * w_t t x) * p t x) (Icc 0 T ×ˢ closure Ω) :=
    (((continuousOn_const.mul hy.continuousOn_dt).sub
      (continuousOn_const.mul hy.continuousOn_laplacian)).sub (continuousOn_const.mul hw_t)).mul hp
  have hB : ContinuousOn (Function.uncurry fun t x ↦ (c₁ * v_t t x -
      c₂ * Laplacian.laplacian (v t) x - c₃ * u_t t x) * p t x) (Icc 0 T ×ˢ closure Ω) :=
    (((continuousOn_const.mul hv.continuousOn_dt).sub
      (continuousOn_const.mul hv.continuousOn_laplacian)).sub (continuousOn_const.mul hu_t)).mul hp
  have heq : (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω, (c₁ * (y_t t x + τ * v_t t x) -
      c₂ * Laplacian.laplacian (fun x' ↦ y t x' + τ * v t x') x -
      c₃ * (w_t t x + τ * u_t t x)) * p t x) =
      fun τ ↦ (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (c₁ * y_t t x - c₂ * Laplacian.laplacian (y t) x - c₃ * w_t t x) * p t x) +
        τ * ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (c₁ * v_t t x - c₂ * Laplacian.laplacian (v t) x - c₃ * u_t t x) * p t x := funext
      fun τ ↦ by
    have hτB : ContinuousOn (Function.uncurry fun t x ↦ τ * ((c₁ * v_t t x -
        c₂ * Laplacian.laplacian (v t) x - c₃ * u_t t x) * p t x)) (Icc 0 T ×ˢ closure Ω) :=
      continuousOn_const.mul hB
    have hpt : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (c₁ * (y_t t x + τ * v_t t x) -
        c₂ * Laplacian.laplacian (fun x' ↦ y t x' + τ * v t x') x -
        c₃ * (w_t t x + τ * u_t t x)) * p t x) =
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (c₁ * y_t t x - c₂ * Laplacian.laplacian (y t) x - c₃ * w_t t x) * p t x +
          τ * ((c₁ * v_t t x - c₂ * Laplacian.laplacian (v t) x - c₃ * u_t t x) * p t x) :=
      intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
        fun x _ ↦ by
          have ht_m := Set.uIcc_of_le hT ▸ ht
          rw [laplacian_add_smul (hy.contDiff_space ht_m) (hv.contDiff_space ht_m) τ x]; ring
    rw [hpt, intervalIntegral_add_space hT hΩ hA hτB]
    simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]; exact hasDerivAt_affine _ _ 0

private lemma hasDerivAt_reactionIntegral {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {y v ytilde vhat q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hvhat : ContinuousOn (Function.uncurry vhat) (Icc 0 T ×ˢ closure Ω))
    (hq₁ : ContinuousOn (Function.uncurry q₁) (Icc 0 T ×ˢ closure Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (-f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (-(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x))) * q₁ t x) 0 := by
  let μ_st := (volume.restrict (Ioc 0 T)).prod (volume.restrict Ω)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let fτ τ t x := (-f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x
  let f'τ (τ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (-(fderiv ℝ f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x) (v t x, vhat t x))) * q₁ t x
  let F : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun τ ↦ Function.uncurry (fτ τ)
  let F' : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun τ ↦ Function.uncurry (f'τ τ)
  have hF_int : ∀ τ : ℝ, Integrable (F τ) μ_st := fun τ ↦ integrableOn_spaceTime_continuous hΩ
    (f := fτ τ) (((hf₀.continuous.continuousOn.comp ((hy.add (continuousOn_const.mul hv)).prodMk
      (hyt.add (continuousOn_const.mul hvhat))) (mapsTo_univ _ _)).neg).mul hq₁)
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Icc (-1 : ℝ) 1 ×ˢ (Icc 0 T ×ˢ closure Ω)) := by
    let proj {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ closure Ω)) :
        ContinuousOn (fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) ↦ g z.2.1 z.2.2)
          (Icc (-1 : ℝ) 1 ×ˢ (Icc 0 T ×ˢ closure Ω)) :=
      hg.comp continuousOn_snd fun _ hz ↦ hz.2
    have hK := ((proj hy).add (continuousOn_fst.mul (proj hv))).prodMk
      ((proj hyt).add (continuousOn_fst.mul (proj hvhat)))
    exact ((((hf₀.continuous_fderiv (by norm_num)).continuousOn.comp hK
      (mapsTo_univ _ _)).clm_apply ((proj hv).prodMk (proj hvhat))).neg).mul (proj hq₁)
  have hF'_int0 := integrableOn_spaceTime_continuous hΩ (f := f'τ 0) (hF'_cont.comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
    fun _ hp ↦ ⟨⟨by norm_num, by norm_num⟩, hp⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod hΩ.isCompact_closure))
    |>.exists_bound_of_continuousOn hF'_cont
  have h_bound : ∀ᵐ p ∂μ_st, ∀ τ ∈ Ioo (-1 : ℝ) 1, ‖F' τ p‖ ≤ B := by
    have hmem : (Ioc 0 T ×ˢ Ω) ∈ ae μ_st := by
      dsimp only [μ_st]; rw [Measure.prod_restrict, mem_ae_iff,
        Measure.restrict_apply' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet),
        compl_inter_self, measure_empty]
    filter_upwards [hmem] with p hp τ hτ
    exact hB (τ, p) ⟨Ioo_subset_Icc_self hτ, Ioc_subset_Icc_self hp.1, subset_closure hp.2⟩
  have h_diff : ∀ᵐ p ∂μ_st, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ F s p) (F' τ p) τ := by
    filter_upwards with p τ _
    have hline : HasDerivAt (fun s ↦ (y p.1 p.2 + s * v p.1 p.2,
          ytilde p.1 p.2 + s * vhat p.1 p.2)) (v p.1 p.2, vhat p.1 p.2) τ :=
      (hasDerivAt_affine (y p.1 p.2) (v p.1 p.2) τ).prodMk
        (hasDerivAt_affine (ytilde p.1 p.2) (vhat p.1 p.2) τ)
    exact ((((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ
      hline).neg).mul_const (q₁ p.1 p.2)).congr_deriv
      (by dsimp only [F', f'τ]; simp only [neg_mul]; rfl)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := μ_st)
    (bound := fun _ ↦ B) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun τ ↦ (hF_int τ).aestronglyMeasurable) (hF_int 0)
    hF'_int0.aestronglyMeasurable h_bound (integrable_const B) h_diff).2
  have heq : (fun τ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω, fτ τ t x) = fun τ ↦ ∫ p, F τ p ∂μ_st :=
    funext fun τ ↦ by rw [intervalIntegral.integral_of_le hT]; exact integral_integral (hF_int τ)
  have hderiv_eq : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (-(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x))) * q₁ t x) = ∫ p, F' 0 p ∂μ_st := by
    have hcongr : (∫ t in Ioc (0 : ℝ) T, ∫ x in Ω,
        (-(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x))) * q₁ t x) =
        ∫ t in Ioc (0 : ℝ) T, ∫ x in Ω, F' 0 (t, x) :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
          simp only [F', f'τ, Function.uncurry_apply_pair, zero_mul, add_zero]
    rw [intervalIntegral.integral_of_le hT, hcongr]; exact integral_integral hF'_int0
  rw [heq, hderiv_eq]; exact hd

private lemma neg_fderiv_eq_of_hasDerivAt {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {a b da db d : ℝ} (hd : HasDerivAt (fun τ : ℝ ↦ -f₀ (a + τ * da, b + τ * db)) d 0) :
    -(fderiv ℝ f₀ (a, b) (da, db)) = d := by
  have hline : HasDerivAt (fun τ : ℝ ↦ (a + τ * da, b + τ * db)) (da, db) 0 :=
    (hasDerivAt_affine a da 0).prodMk (hasDerivAt_affine b db 0)
  have hf : HasFDerivAt f₀ (fderiv ℝ f₀ (a, b)) (a + (0 : ℝ) * da, b + (0 : ℝ) * db) := by
    simpa only [zero_mul, add_zero] using (hf₀.differentiable (by norm_num) (a, b)).hasFDerivAt
  exact (hf.comp_hasDerivAt 0 hline).neg.unique hd

/-- **Directional state variation of `phaseFieldLagrangian` for a `C¹` reaction term**: if
`f₀ : ℝ × ℝ → ℝ` is `C¹`, `(y, y_t)`, `(ytilde, ytilde_t)`, `(v, v_t)`, `(vhat, vhat_t)` are
`IsSpaceTimeC2 T Ω`, and `y_ini, ytilde_ini, ytilde_f, ytilde_bc, u, p₁..q₃` are continuous on
the relevant spatial or space-time sets, then `τ ↦ L(y + τ v, ytilde + τ vhat, u, λ)` is
differentiable at `τ = 0` with derivative `phaseFieldLagrangianStateDeriv`. -/
theorem hasDerivAt_phaseFieldLagrangian_state (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {α H γ ξ : ℝ} {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t v v_t vhat vhat_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {q₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hyt : IsSpaceTimeC2 T Ω ytilde ytilde_t)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hy_ini : ContinuousOn y_ini (closure Ω)) (hyt_ini : ContinuousOn ytilde_ini (closure Ω))
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt_bc : ContinuousOn (Function.uncurry ytilde_bc) (Icc 0 T ×ˢ frontier Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hp₁ : ContinuousOn (Function.uncurry p₁) (Icc 0 T ×ˢ closure Ω))
    (hp₂ : ContinuousOn p₂ (closure Ω))
    (hp₃ : ContinuousOn (Function.uncurry p₃) (Icc 0 T ×ˢ frontier Ω))
    (hq₁ : ContinuousOn (Function.uncurry q₁) (Icc 0 T ×ˢ closure Ω))
    (hq₂ : ContinuousOn q₂ (closure Ω))
    (hq₃ : ContinuousOn (Function.uncurry q₃) (Icc 0 T ×ˢ frontier Ω))
    {r_y r_tilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      -(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x)) =
        r_tilde t x * vhat t x + r_y t x * v t x) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldLagrangian T Ω α H γ ξ (fun a b ↦ f₀ (a, b))
        y_ini ytilde_ini ytilde_f ytilde_bc
        (fun t x ↦ y t x + τ * v t x) (fun t x ↦ y_t t x + τ * v_t t x)
        (fun t x ↦ ytilde t x + τ * vhat t x) (fun t x ↦ ytilde_t t x + τ * vhat_t t x)
        u p₁ p₂ p₃ q₁ q₂ q₃)
      (phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t) 0 := by
  have hT_mem : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  have hcost : HasDerivAt
      (fun τ : ℝ ↦ phaseFieldCost T Ω α ytilde_f (fun t x ↦ ytilde t x + τ * vhat t x) u)
      (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) 0 := by
    have hd_c := (continuousOn_fst_slice T hT_mem hyt.continuousOn_val).sub hyt_f
    have hv_c := continuousOn_fst_slice T hT_mem hvhat.continuousOn_val
    have hi0 : IntegrableOn (fun x ↦ (ytilde T x - ytilde_f x) ^ 2) Ω :=
      integrableOn_continuous_domain hΩ (hd_c.pow 2)
    have hi1 : IntegrableOn (fun x ↦ (ytilde T x - ytilde_f x) * vhat T x) Ω :=
      integrableOn_continuous_domain hΩ (hd_c.mul hv_c)
    have hi2 : IntegrableOn (fun x ↦ vhat T x ^ 2) Ω :=
      integrableOn_continuous_domain hΩ (hv_c.pow 2)
    have heq : (fun τ : ℝ ↦
        phaseFieldCost T Ω α ytilde_f (fun t x ↦ ytilde t x + τ * vhat t x) u) =
        fun τ ↦ ((1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) + (α / 2) *
          ∫ t in (0 : ℝ)..T, ∫ x, (u t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) * τ +
          ((1 / 2 : ℝ) * ∫ x in Ω, vhat T x ^ 2) * τ ^ 2 := funext fun τ ↦ by
      simp only [phaseFieldCost_apply]
      have hi1m : IntegrableOn (fun x ↦ (2 * τ) * ((ytilde T x - ytilde_f x) * vhat T x)) Ω :=
        hi1.const_mul (2 * τ)
      have hi01 : IntegrableOn (fun x ↦ (ytilde T x - ytilde_f x) ^ 2 +
          (2 * τ) * ((ytilde T x - ytilde_f x) * vhat T x)) Ω := hi0.add hi1m
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
          show (ytilde T x + τ * vhat T x - ytilde_f x) ^ 2 = ((ytilde T x - ytilde_f x) ^ 2 +
            (2 * τ) * ((ytilde T x - ytilde_f x) * vhat T x)) + τ ^ 2 * vhat T x ^ 2 by ring,
        integral_add hi01 (hi2.const_mul (τ ^ 2)), integral_add hi0 hi1m,
        integral_const_mul, integral_const_mul]; ring
    rw [heq]; exact hasDerivAt_quad_const _ _ _
  have hlhs_1 : HasDerivAt (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω, ((y_t t x + τ * v_t t x) -
        Laplacian.laplacian (fun x' ↦ y t x' + τ * v t x') x -
        H * (ytilde_t t x + τ * vhat_t t x)) * p₁ t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x) * p₁ t x) 0 := by
    simpa only [one_mul] using hasDerivAt_linear_pde_residual hT hΩ 1 1 H hy hv
      hyt.continuousOn_dt hvhat.continuousOn_dt hp₁
  have hlhs_2 := hasDerivAt_domain_ic hΩ (continuousOn_fst_slice 0 h0_mem hy.continuousOn_val)
    hy_ini (continuousOn_fst_slice 0 h0_mem hv.continuousOn_val) hp₂
  have hlhs_3 := hasDerivAt_surface_bc hn hT hΩ hy.continuousOn_val_frontier
    hv.continuousOn_val_frontier hu hp₃
  have h0_c : ContinuousOn (Function.uncurry (0 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ))
      (Icc 0 T ×ˢ closure Ω) := continuousOn_const
  have hlhs_4_lin : HasDerivAt (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
          ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x) * q₁ t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * Laplacian.laplacian (vhat t) x) * q₁ t x) 0 := by
    simpa only [zero_mul, sub_zero] using
      hasDerivAt_linear_pde_residual hT hΩ (γ * ξ ^ 2) (ξ ^ 2) 0 hyt hvhat h0_c h0_c hq₁
  have hlhs_4_rxn := hasDerivAt_reactionIntegral hT hΩ hf₀
    hy.continuousOn_val hv.continuousOn_val hyt.continuousOn_val hvhat.continuousOn_val hq₁
  have hlhs_4 : HasDerivAt (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
          ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x -
          f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
        ξ ^ 2 * Laplacian.laplacian (vhat t) x + r_tilde t x * vhat t x + r_y t x * v t x) *
        q₁ t x) 0 := by
    have heq_fn : (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
          ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x -
          f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x) =
        fun τ ↦ (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
          ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x) * q₁ t x) +
          ∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (-f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x := funext fun τ ↦ by
      have hyt_τ := hyt.add (hvhat.smul τ)
      have hA : ContinuousOn (Function.uncurry fun t x ↦
          (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
            ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x) * q₁ t x)
          (Icc 0 T ×ˢ closure Ω) := ((continuousOn_const.mul hyt_τ.continuousOn_dt).sub
        (continuousOn_const.mul hyt_τ.continuousOn_laplacian)).mul hq₁
      have hB : ContinuousOn (Function.uncurry fun t x ↦
          (-f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x)
          (Icc 0 T ×ˢ closure Ω) := ((hf₀.continuous.continuousOn.comp ((hy.continuousOn_val.add
        (continuousOn_const.mul hv.continuousOn_val)).prodMk (hyt.continuousOn_val.add
        (continuousOn_const.mul hvhat.continuousOn_val))) (mapsTo_univ _ _)).neg).mul hq₁
      have hcongr : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
            ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x -
            f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x) =
          ∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (γ * ξ ^ 2 * (ytilde_t t x + τ * vhat_t t x) -
              ξ ^ 2 * Laplacian.laplacian (fun x' ↦ ytilde t x' + τ * vhat t x') x) * q₁ t x +
            (-f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) * q₁ t x :=
        intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
          fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral_add_space hT hΩ hA hB]
    have hderiv_eq : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
          ξ ^ 2 * Laplacian.laplacian (vhat t) x) * q₁ t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (-(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x))) * q₁ t x) =
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
          ξ ^ 2 * Laplacian.laplacian (vhat t) x + r_tilde t x * vhat t x + r_y t x * v t x) *
          q₁ t x := by
      have hA : ContinuousOn (Function.uncurry fun t x ↦ (γ * ξ ^ 2 * vhat_t t x -
          ξ ^ 2 * Laplacian.laplacian (vhat t) x) * q₁ t x) (Icc 0 T ×ˢ closure Ω) :=
        ((continuousOn_const.mul hvhat.continuousOn_dt).sub
          (continuousOn_const.mul hvhat.continuousOn_laplacian)).mul hq₁
      have hB : ContinuousOn (Function.uncurry fun t x ↦
          (-(fderiv ℝ f₀ (y t x, ytilde t x) (v t x, vhat t x))) * q₁ t x)
          (Icc 0 T ×ˢ closure Ω) := (((hf₀.continuous_fderiv (by norm_num)).continuousOn.comp
        (hy.continuousOn_val.prodMk hyt.continuousOn_val) (mapsTo_univ _ _)).clm_apply
        (hv.continuousOn_val.prodMk hvhat.continuousOn_val)).neg.mul hq₁
      rw [← intervalIntegral_add_space hT hΩ hA hB]
      refine intervalIntegral.integral_congr fun t ht ↦
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
      rw [hr t (Set.uIcc_of_le hT ▸ ht) x hx]; ring
    rw [heq_fn, ← hderiv_eq]; exact hlhs_4_lin.fun_add hlhs_4_rxn
  have hlhs_5 := hasDerivAt_domain_ic hΩ (continuousOn_fst_slice 0 h0_mem hyt.continuousOn_val)
    hyt_ini (continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val) hq₂
  have hlhs_6 := hasDerivAt_surface_bc hn hT hΩ hyt.continuousOn_val_frontier
    hvhat.continuousOn_val_frontier hyt_bc hq₃
  have hsum := (((((hcost.fun_add hlhs_1).fun_add hlhs_2).fun_add hlhs_3).fun_add hlhs_4).fun_add
    hlhs_5).fun_add hlhs_6
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · rw [phaseFieldLagrangian_def]; dsimp only
    simp only [stateOp1_apply, stateOp2_apply, stateOp3_apply, stateOp4_apply, stateOp5_apply,
      stateOp6_apply]
  · simp only [phaseFieldLagrangianStateDeriv_apply]

/-- Directional state variation of `phaseFieldLagrangian` specialized to the linear reaction term
`linearReaction β ξ y_mt`, yielding `r_y = β ξ` and
`r_tilde = 3 ytilde² - 3 ytilde + 1/2`. -/
theorem hasDerivAt_phaseFieldLagrangian_state_linear (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {α H γ β ξ y_mt : ℝ} {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t v v_t vhat vhat_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {q₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hyt : IsSpaceTimeC2 T Ω ytilde ytilde_t)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hy_ini : ContinuousOn y_ini (closure Ω)) (hyt_ini : ContinuousOn ytilde_ini (closure Ω))
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt_bc : ContinuousOn (Function.uncurry ytilde_bc) (Icc 0 T ×ˢ frontier Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hp₁ : ContinuousOn (Function.uncurry p₁) (Icc 0 T ×ˢ closure Ω))
    (hp₂ : ContinuousOn p₂ (closure Ω))
    (hp₃ : ContinuousOn (Function.uncurry p₃) (Icc 0 T ×ˢ frontier Ω))
    (hq₁ : ContinuousOn (Function.uncurry q₁) (Icc 0 T ×ˢ closure Ω))
    (hq₂ : ContinuousOn q₂ (closure Ω))
    (hq₃ : ContinuousOn (Function.uncurry q₃) (Icc 0 T ×ˢ frontier Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldLagrangian T Ω α H γ ξ (linearReaction β ξ y_mt)
        y_ini ytilde_ini ytilde_f ytilde_bc
        (fun t x ↦ y t x + τ * v t x) (fun t x ↦ y_t t x + τ * v_t t x)
        (fun t x ↦ ytilde t x + τ * vhat t x) (fun t x ↦ ytilde_t t x + τ * vhat_t t x)
        u p₁ p₂ p₃ q₁ q₂ q₃)
      (phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
        (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t) 0 := by
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ linearReaction β ξ y_mt p.1 p.2
  have hf₀ : ContDiff ℝ 1 f₀ := by
    have heq : f₀ = fun p : ℝ × ℝ ↦ p.2 * (1 - p.2) * (p.2 - 1 / 2) - β * ξ * (p.1 - y_mt) := by
      ext ⟨a, b⟩; simp only [f₀, linearReaction_apply]
    rw [heq]; exact ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).mul
      (contDiff_snd.sub contDiff_const)).sub (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  refine hasDerivAt_phaseFieldLagrangian_state hn hT hΩ hf₀ hy hyt hv hvhat
    hy_ini hyt_ini hyt_f hyt_bc hu hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ fun t _ x _ ↦ ?_
  refine neg_fderiv_eq_of_hasDerivAt hf₀ ?_
  rw [show (fun τ : ℝ ↦ -f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) =
      fun τ ↦ -(doubleWellCubic (ytilde t x + τ * vhat t x)) +
        β * ξ * (y t x + τ * v t x - y_mt) from funext fun _ ↦ by
      simp only [f₀, linearReaction_apply, doubleWellCubic_apply]; ring]
  have hc := ((hasDerivAt_doubleWellCubic (ytilde t x + (0 : ℝ) * vhat t x)).comp (0 : ℝ)
    (hasDerivAt_affine (ytilde t x) (vhat t x) 0)).neg
  have h2 := ((hasDerivAt_affine (y t x) (v t x) 0).sub_const y_mt).const_mul (β * ξ)
  refine (hc.fun_add h2).congr_deriv ?_; simp only [zero_mul, add_zero]; ring

/-- Directional state variation of `phaseFieldLagrangian` specialized to the sigmoid-limited
reaction term `sigmoidReaction β ξ y_mt ε₀ ε₁`, yielding
`r_y = β ξ (ytilde - ytilde²) Σ(ytilde)` and `r_tilde = sigmoidReactionTildeNegDeriv`. -/
theorem hasDerivAt_phaseFieldLagrangian_state_sigmoid (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {α H γ β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t v v_t vhat vhat_t u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {q₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hyt : IsSpaceTimeC2 T Ω ytilde ytilde_t)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hy_ini : ContinuousOn y_ini (closure Ω)) (hyt_ini : ContinuousOn ytilde_ini (closure Ω))
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt_bc : ContinuousOn (Function.uncurry ytilde_bc) (Icc 0 T ×ˢ frontier Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hp₁ : ContinuousOn (Function.uncurry p₁) (Icc 0 T ×ˢ closure Ω))
    (hp₂ : ContinuousOn p₂ (closure Ω))
    (hp₃ : ContinuousOn (Function.uncurry p₃) (Icc 0 T ×ˢ frontier Ω))
    (hq₁ : ContinuousOn (Function.uncurry q₁) (Icc 0 T ×ˢ closure Ω))
    (hq₂ : ContinuousOn q₂ (closure Ω))
    (hq₃ : ContinuousOn (Function.uncurry q₃) (Icc 0 T ×ˢ frontier Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldLagrangian T Ω α H γ ξ
        (sigmoidReaction β ξ y_mt ε₀ ε₁) y_ini ytilde_ini ytilde_f ytilde_bc
        (fun t x ↦ y t x + τ * v t x) (fun t x ↦ y_t t x + τ * v_t t x)
        (fun t x ↦ ytilde t x + τ * vhat t x) (fun t x ↦ ytilde_t t x + τ * vhat_t t x)
        u p₁ p₂ p₃ q₁ q₂ q₃)
      (phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
        (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
        (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t) 0 := by
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ sigmoidReaction β ξ y_mt ε₀ ε₁ p.1 p.2
  have hf₀ : ContDiff ℝ 1 f₀ := by
    have heq : f₀ = fun p : ℝ × ℝ ↦ 2 * p.2 * (1 - p.2) *
        (p.2 - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ p.2 * (y_mt - p.1)) := by
      ext ⟨a, b⟩; simp only [f₀, sigmoidReaction_apply]
    rw [heq]; exact (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).mul
      ((contDiff_snd.sub contDiff_const).add ((contDiff_const.mul ((contDiff_one_sigmoidLimiter
      hε).comp contDiff_snd)).mul (contDiff_const.sub contDiff_fst))))
  refine hasDerivAt_phaseFieldLagrangian_state hn hT hΩ hf₀ hy hyt hv hvhat
    hy_ini hyt_ini hyt_f hyt_bc hu hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ fun t _ x _ ↦ ?_
  refine neg_fderiv_eq_of_hasDerivAt hf₀ ?_
  rw [show (fun τ : ℝ ↦ -f₀ (y t x + τ * v t x, ytilde t x + τ * vhat t x)) = fun τ ↦
      -(2 * doubleWellCubic (ytilde t x + τ * vhat t x)) + β * ξ * ((ytilde t x + τ * vhat t x -
        (ytilde t x + τ * vhat t x) ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x + τ * vhat t x)) *
        (y t x + τ * v t x - y_mt) from funext fun _ ↦ by
      simp only [f₀, sigmoidReaction_eq_expanded]; ring]
  have hyt_lin := hasDerivAt_affine (ytilde t x) (vhat t x) 0
  have hy_lin := (hasDerivAt_affine (y t x) (v t x) 0).sub_const y_mt
  have hcub := (((hasDerivAt_doubleWellCubic (ytilde t x + (0 : ℝ) * vhat t x)).comp (0 : ℝ)
    hyt_lin).const_mul 2).neg
  have hpoly : HasDerivAt (fun τ : ℝ ↦ (ytilde t x + τ * vhat t x) -
      (ytilde t x + τ * vhat t x) ^ 2) (vhat t x - 2 * ytilde t x * vhat t x) 0 := by
    simpa [zero_mul, add_zero] using hyt_lin.fun_sub
      ((hasDerivAt_pow 2 (ytilde t x + (0 : ℝ) * vhat t x)).comp (0 : ℝ) hyt_lin)
  have hsig_τ := (hasDerivAt_sigmoidLimiter hε (ytilde t x + (0 : ℝ) * vhat t x)).comp (0 : ℝ)
    hyt_lin
  refine (hcub.fun_add (((hpoly.mul hsig_τ).const_mul (β * ξ)).mul hy_lin)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, zero_mul, add_zero,
    sigmoidReactionTildeNegDeriv_apply]; ring

/-- Directional control derivative of `phaseFieldLagrangian` at `(y, ytilde, u, λ)` in direction
`s`, yielding `phaseFieldLagrangianControlDeriv`. -/
theorem hasDerivAt_phaseFieldLagrangian_control (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {α H γ ξ : ℝ} {f₀ : ℝ → ℝ → ℝ} {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc y y_t ytilde ytilde_t u s p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ frontier Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hs : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ frontier Ω))
    (hp₃ : ContinuousOn (Function.uncurry p₃) (Icc 0 T ×ˢ frontier Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldLagrangian T Ω α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc
        y y_t ytilde ytilde_t (fun t x ↦ u t x + τ * s t x) p₁ p₂ p₃ q₁ q₂ q₃)
      (phaseFieldLagrangianControlDeriv T Ω α u p₃ s) 0 := by
  have hcost_u : HasDerivAt (fun τ : ℝ ↦ (α / 2) * ∫ t in (0 : ℝ)..T,
        ∫ x, (u t x + τ * s t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω))
      (α * ∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
    have hu2 : ContinuousOn (Function.uncurry fun t x ↦ u t x ^ 2) (Icc 0 T ×ˢ frontier Ω) :=
      hu.pow 2
    have heq : (fun τ : ℝ ↦ (α / 2) * ∫ t in (0 : ℝ)..T,
        ∫ x, (u t x + τ * s t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        fun τ ↦ (α / 2) * (∫ t in (0 : ℝ)..T, ∫ x, u t x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          (α * ∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) * τ +
          ((α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, s t x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) *
            τ ^ 2 := funext fun τ ↦ by
      have hτus : ContinuousOn (Function.uncurry fun t x ↦ (2 * τ) * (u t x * s t x))
          (Icc 0 T ×ˢ frontier Ω) := continuousOn_const.mul (hu.mul hs)
      have hA : ContinuousOn (Function.uncurry fun t x ↦ u t x ^ 2 + (2 * τ) * (u t x * s t x))
          (Icc 0 T ×ˢ frontier Ω) := hu2.add hτus
      have hB : ContinuousOn (Function.uncurry fun t x ↦ τ ^ 2 * s t x ^ 2)
          (Icc 0 T ×ˢ frontier Ω) := continuousOn_const.mul (hs.pow 2)
      rw [intervalIntegral.integral_congr fun _ _ ↦ integral_congr_ae <| Eventually.of_forall
          fun x ↦ show (u _ x + τ * s _ x) ^ 2 = (u _ x ^ 2 + (2 * τ) * (u _ x * s _ x)) +
            τ ^ 2 * s _ x ^ 2 by ring,
        intervalIntegral_add_surface hn hT hΩ hA hB, intervalIntegral_add_surface hn hT hΩ hu2 hτus]
      simp only [integral_const_mul, intervalIntegral.integral_const_mul]; ring
    rw [heq]; exact hasDerivAt_quad_const _ _ _
  have hbc_u : HasDerivAt (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x,
        (y t x - (u t x + τ * s t x)) * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω))
      (-∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
    have hA : ContinuousOn (Function.uncurry fun t x ↦ (y t x - u t x) * p₃ t x)
        (Icc 0 T ×ˢ frontier Ω) := (hy.sub hu).mul hp₃
    have hB : ContinuousOn (Function.uncurry fun t x ↦ -(p₃ t x * s t x))
        (Icc 0 T ×ˢ frontier Ω) := (hp₃.mul hs).neg
    have hlin := hasDerivAt_surface_affine hn hT hΩ hA hB
    rw [show (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x, ((y t x - u t x) * p₃ t x +
          τ * (-(p₃ t x * s t x))) ∂(TauCeti.PDE.surfaceMeasure Ω)) = fun τ : ℝ ↦
        ∫ t in (0 : ℝ)..T, ∫ x, (y t x - (u t x + τ * s t x)) * p₃ t x
          ∂(TauCeti.PDE.surfaceMeasure Ω) from funext fun _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ integral_congr_ae <| Eventually.of_forall fun _ ↦
          by ring] at hlin
    simpa only [integral_neg, intervalIntegral.integral_neg] using hlin
  have hlag_eq : (fun τ : ℝ ↦ phaseFieldLagrangian T Ω α H γ ξ
        f₀ y_ini ytilde_ini ytilde_f ytilde_bc
        y y_t ytilde ytilde_t (fun t x ↦ u t x + τ * s t x) p₁ p₂ p₃ q₁ q₂ q₃) =
      fun τ ↦ ((1 / 2 : ℝ) * (∫ x in Ω, (ytilde T x - ytilde_f x) ^ 2) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp1 H y y_t ytilde_t t x * p₁ t x) +
          (∫ x in Ω, stateOp2 y_ini y x * p₂ x) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, stateOp4 γ ξ f₀ y ytilde ytilde_t t x * q₁ t x) +
          (∫ x in Ω, stateOp5 ytilde_ini ytilde x * q₂ x) + (∫ t in (0 : ℝ)..T, ∫ x,
            stateOp6 ytilde ytilde_bc t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω))) +
        ((α / 2) * ∫ t in (0 : ℝ)..T, ∫ x, (u t x + τ * s t x) ^ 2
          ∂(TauCeti.PDE.surfaceMeasure Ω)) + (∫ t in (0 : ℝ)..T, ∫ x,
          (y t x - (u t x + τ * s t x)) * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    ext τ; rw [phaseFieldLagrangian_def]; dsimp only
    simp only [phaseFieldCost_apply, stateOp3_apply]; ring
  rw [hlag_eq]; refine ((hcost_u.const_add _).fun_add hbc_u).congr_deriv ?_
  rw [phaseFieldLagrangianControlDeriv_apply]; ring

end FirstVariations

end Papers.arxiv_2208_13910

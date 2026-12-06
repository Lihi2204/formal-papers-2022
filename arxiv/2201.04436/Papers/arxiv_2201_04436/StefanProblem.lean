module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María F. Natale,
José A. Semitiel, and Domingo A. Tarzia, "Explicit solution for non-classical one-phase Stefan
problem with variable thermal coefficients and two different heat source terms",
arXiv:2201.04436 (v1), https://arxiv.org/abs/2201.04436. Original paper copyright (c) 2022
Julieta Bollati, María F. Natale, José A. Semitiel, and Domingo A. Tarzia, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonlinear One-Phase Stefan Problem, Similarity Reduction, and Kirchhoff–Erf Calculus

Foundational moving-boundary partial differential equation, similarity transformation, power-law
Kirchhoff bijection, Gaussian error-function integral identities, and integrating-factor boundary
value reduction for the doubly nonlinear one-phase Stefan problem studied by Bollati, Natale,
Semitiel, and Tarzia (`arXiv:2201.04436v1`).

## Main declarations

- **Moving-boundary PDE and variable thermal coefficients**:
  - `PDE.partialT`, `PDE.partialX`: temporal and spatial partial derivatives of $\theta(x, t)$.
  - `PDE.thermalConductivity`, `PDE.specificHeat`: temperature-dependent power-law thermal
    conductivity $k(\theta)$ and specific heat $c(\theta)$.
  - `PDE.thermalDiffusivity`, `PDE.stefanNumber`: reference diffusivity
    $a = \sqrt{k_0 / (\rho c_0)}$ and Stefan number $\mathrm{Ste} = c_0 (\theta_0 - \theta_f) / l$.
  - `PDE.stefanDomain`, `PDE.IsOnePhaseStefanSol`: liquid domain $0 < x < s(t)$, $t > 0$ and
    classical solution predicate for the nonlinear one-phase Stefan problem.
- **Similarity transformation and PDE–ODE equivalence**:
  - `PDE.similarityEta`, `PDE.similarityFreeBoundary`, `PDE.similarityTemp`: Boltzmann similarity
    coordinate $\eta = x / (2 a \sqrt{t})$, square-root free boundary $s(t) = 2 a \lambda \sqrt{t}$,
    and temperature field $\theta(x, t) = (\theta_0 - \theta_f) y(\eta) + \theta_f$.
  - `PDE.reducedFlux`, `PDE.IsReducedStefanODESol`: nonlinear dimensionless flux
    $(1 + \delta y^p) y'$ and reduced boundary-value problem on $[0, \lambda]$.
  - `PDE.isOnePhaseStefanSol_similarity_iff`: exact equivalence between similarity solutions of the
    one-phase Stefan PDE and solutions of the reduced nonlinear ODE boundary-value problem.
- **Power-law Kirchhoff bijection**:
  - `PDE.kirchhoffPhi`, `PDE.kirchhoffPhiInv`: nonlinear bijection
    $\Phi(x) = x + \frac{\delta}{p + 1} x^{p + 1}$ on $[0, \infty)$ and its inverse $\Phi^{-1}$,
    together with monotonicity, $C^1[0, \infty)$, $C^\infty(0, \infty)$, natural-exponent
    $C^\infty[0, \infty)$ smoothness, and the closed-form quadratic inverse at $p = 1$.
- **Gaussian / error-function calculus and first-integral reduction**:
  - `PDE.integral_exp_neg_sq`, `PDE.integral_exp_neg_sq_interval`, `PDE.integral_erf`,
    `PDE.erf_fubini_identity`: Gaussian and error-function primitives and iterated-integral
    Fubini identity, with $C^1$ and $C^\infty$ regularity of the error-function convolution.
  - `PDE.IsReducedStefanODESol.flux_eq_of_derivWithin_zero`,
    `PDE.IsReducedStefanODESol.one_add_mul_derivWithin_zero`,
    `PDE.IsReducedStefanODESol.characteristic_eq`, `PDE.IsReducedStefanODESol.kirchhoffPhi_eq`,
    `PDE.isReducedStefanODESol_iff_kirchhoffPhi_eq`: bidirectional equivalence between the reduced
    second-order ODE problem and the coupled characteristic-root / Kirchhoff integral system.

## Source correspondence

- Equations (1.1)–(1.5): `PDE.stefanDomain`, `PDE.IsOnePhaseStefanSol`.
- Equations (1.6)–(1.7): `PDE.thermalConductivity`, `PDE.specificHeat`,
  `PDE.thermalDiffusivity`, `PDE.stefanNumber`.
- Equations (1.8)–(1.10), (2.1)–(2.6), and (3.1)–(3.6): `PDE.similarityEta`,
  `PDE.similarityFreeBoundary`, `PDE.similarityTemp`, `PDE.reducedFlux`,
  `PDE.IsReducedStefanODESol`, `PDE.isOnePhaseStefanSol_similarity_iff`,
  `PDE.isReducedStefanODESol_iff_kirchhoffPhi_eq`.
- Equation (2.14): `PDE.kirchhoffPhi`, `PDE.kirchhoffPhiInv`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2201_04436.PDE

/-! ### 1. Partial derivatives, variable thermal coefficients, and one-phase Stefan PDE -/

/-- Temporal partial derivative $\frac{\partial \theta}{\partial t}(x, t)$ of a space-time field. -/
@[expose] def partialT (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun τ ↦ θ x τ) t
theorem partialT_def (θ : ℝ → ℝ → ℝ) (x t : ℝ) : partialT θ x t = deriv (fun τ ↦ θ x τ) t := rfl
@[simp, grind =]
theorem partialT_apply (θ : ℝ → ℝ → ℝ) (x t : ℝ) : partialT θ x t = deriv (fun τ ↦ θ x τ) t := rfl

/-- Spatial partial derivative $\frac{\partial \theta}{\partial x}(x, t)$ of a space-time field. -/
@[expose] def partialX (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun ξ ↦ θ ξ t) x
theorem partialX_def (θ : ℝ → ℝ → ℝ) (x t : ℝ) : partialX θ x t = deriv (fun ξ ↦ θ ξ t) x := rfl
@[simp, grind =]
theorem partialX_apply (θ : ℝ → ℝ → ℝ) (x t : ℝ) : partialX θ x t = deriv (fun ξ ↦ θ ξ t) x := rfl

/-- Temperature-dependent thermal conductivity
$k(\theta) = k_0 (1 + \delta ((\theta - \theta_f) / (\theta_0 - \theta_f))^p)$. -/
@[expose]
def thermalConductivity (k₀ θf θ₀ δ p θ : ℝ) : ℝ := k₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p)
theorem thermalConductivity_def (k₀ θf θ₀ δ p θ : ℝ) :
    thermalConductivity k₀ θf θ₀ δ p θ = k₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p) := rfl
@[simp, grind =]
theorem thermalConductivity_apply (k₀ θf θ₀ δ p θ : ℝ) :
    thermalConductivity k₀ θf θ₀ δ p θ = k₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p) := rfl

/-- At the phase-change temperature $\theta_f$, `thermalConductivity` equals $k_0$ when $p > 0$. -/
theorem thermalConductivity_at_phaseChange {k₀ θf θ₀ δ p : ℝ} (hp : 0 < p) :
    thermalConductivity k₀ θf θ₀ δ p θf = k₀ := by
  rw [thermalConductivity_def, sub_self, zero_div, Real.zero_rpow hp.ne', mul_zero, add_zero,
    mul_one]

/-- At $\theta_0 > \theta_f$, `thermalConductivity` equals $k_0 (1 + \delta)$. -/
theorem thermalConductivity_at_boundary {k₀ θf θ₀ δ p : ℝ} (hθ : θf < θ₀) :
    thermalConductivity k₀ θf θ₀ δ p θ₀ = k₀ * (1 + δ) := by
  rw [thermalConductivity_def, div_self (sub_ne_zero.mpr hθ.ne'), Real.one_rpow, mul_one]

/-- Temperature-dependent specific heat
$c(\theta) = c_0 (1 + \delta ((\theta - \theta_f) / (\theta_0 - \theta_f))^p)$. -/
@[expose] def specificHeat (c₀ θf θ₀ δ p θ : ℝ) : ℝ := c₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p)
theorem specificHeat_def (c₀ θf θ₀ δ p θ : ℝ) :
    specificHeat c₀ θf θ₀ δ p θ = c₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p) := rfl
@[simp, grind =]
theorem specificHeat_apply (c₀ θf θ₀ δ p θ : ℝ) :
    specificHeat c₀ θf θ₀ δ p θ = c₀ * (1 + δ * ((θ - θf) / (θ₀ - θf)) ^ p) := rfl

/-- At the phase-change temperature $\theta_f$, `specificHeat` equals $c_0$ when $p > 0$. -/
theorem specificHeat_at_phaseChange {c₀ θf θ₀ δ p : ℝ} (hp : 0 < p) :
    specificHeat c₀ θf θ₀ δ p θf = c₀ := by
  rw [specificHeat_def, sub_self, zero_div, Real.zero_rpow hp.ne', mul_zero, add_zero, mul_one]

/-- At $\theta_0 > \theta_f$, `specificHeat` equals $c_0 (1 + \delta)$. -/
theorem specificHeat_at_boundary {c₀ θf θ₀ δ p : ℝ} (hθ : θf < θ₀) :
    specificHeat c₀ θf θ₀ δ p θ₀ = c₀ * (1 + δ) := by
  rw [specificHeat_def, div_self (sub_ne_zero.mpr hθ.ne'), Real.one_rpow, mul_one]

/-- Reference thermal diffusivity $a = \sqrt{k_0 / (\rho c_0)}$. -/
@[expose] def thermalDiffusivity (k₀ ρ c₀ : ℝ) : ℝ := Real.sqrt (k₀ / (ρ * c₀))
theorem thermalDiffusivity_def (k₀ ρ c₀ : ℝ) :
    thermalDiffusivity k₀ ρ c₀ = Real.sqrt (k₀ / (ρ * c₀)) := rfl
@[simp, grind =]
theorem thermalDiffusivity_apply (k₀ ρ c₀ : ℝ) :
    thermalDiffusivity k₀ ρ c₀ = Real.sqrt (k₀ / (ρ * c₀)) := rfl

/-- Positivity of `thermalDiffusivity` for positive $k_0$, $\rho$, and $c_0$. -/
theorem thermalDiffusivity_pos {k₀ ρ c₀ : ℝ} (hk₀ : 0 < k₀) (hρ : 0 < ρ) (hc₀ : 0 < c₀) :
    0 < thermalDiffusivity k₀ ρ c₀ := Real.sqrt_pos.mpr (by positivity)

/-- Square identity $a^2 = k_0 / (\rho c_0)$ for nonnegative parameters. -/
theorem sq_thermalDiffusivity {k₀ ρ c₀ : ℝ} (hk₀ : 0 ≤ k₀) (hρ : 0 ≤ ρ) (hc₀ : 0 ≤ c₀) :
    thermalDiffusivity k₀ ρ c₀ ^ 2 = k₀ / (ρ * c₀) :=
  Real.sq_sqrt (div_nonneg hk₀ (mul_nonneg hρ hc₀))

/-- Dimensionless Stefan number $\mathrm{Ste} = c_0 (\theta_0 - \theta_f) / l$. -/
@[expose] def stefanNumber (c₀ l θf θ₀ : ℝ) : ℝ := c₀ * (θ₀ - θf) / l
theorem stefanNumber_def (c₀ l θf θ₀ : ℝ) : stefanNumber c₀ l θf θ₀ = c₀ * (θ₀ - θf) / l := rfl
@[simp, grind =]
theorem stefanNumber_apply (c₀ l θf θ₀ : ℝ) : stefanNumber c₀ l θf θ₀ = c₀ * (θ₀ - θf) / l := rfl

/-- Positivity of `stefanNumber` when $c_0 > 0$, $l > 0$, and $\theta_f < \theta_0$. -/
theorem stefanNumber_pos {c₀ l θf θ₀ : ℝ} (hc₀ : 0 < c₀) (hl : 0 < l) (hθ : θf < θ₀) :
    0 < stefanNumber c₀ l θf θ₀ := by
  rw [stefanNumber_def]; have : 0 < θ₀ - θf := sub_pos.mpr hθ; positivity

/-- Open space-time liquid region $\{(x, t) \in \mathbb{R}^2 \mid t > 0,\ 0 < x < s(t)\}$. -/
@[expose]
def stefanDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ 0 < q.1 ∧ q.1 < s q.2}
theorem stefanDomain_def (s : ℝ → ℝ) :
    stefanDomain s = {q : ℝ × ℝ | 0 < q.2 ∧ 0 < q.1 ∧ q.1 < s q.2} := rfl
@[simp, grind =]
theorem mem_stefanDomain_iff {s : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ stefanDomain s ↔ 0 < q.2 ∧ 0 < q.1 ∧ q.1 < s q.2 := Iff.rfl

/-- Classical solution predicate for the nonlinear one-phase Stefan problem on $0 \le x \le s(t)$,
$t > 0$, with Dirichlet condition $\theta(0, t) = \theta_0$, interface temperature
$\theta(s(t), t) = \theta_f$, one-sided Stefan flux balance
$k_0 \partial_x^- \theta(s(t), t) = -\rho l \dot{s}(t)$, initial interface $s(0) = 0$, liquid-phase
temperature bound $\theta_f \le \theta(x, t)$, and heat source $H(x, t)$. -/
@[expose] def IsOnePhaseStefanSol (ρ l k₀ c₀ θf θ₀ δ p : ℝ) (H θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  s 0 = 0 ∧ (∀ t > 0, 0 < s t ∧ DifferentiableAt ℝ s t) ∧
  (∀ t > 0, θ 0 t = θ₀) ∧ (∀ t > 0, θ (s t) t = θf) ∧
  (∀ t > 0, DifferentiableWithinAt ℝ (fun x ↦ θ x t) (Set.Iic (s t)) (s t) ∧
    k₀ * derivWithin (fun x ↦ θ x t) (Set.Iic (s t)) (s t) = -ρ * l * deriv s t) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), θf ≤ θ x t ∧
    DifferentiableAt ℝ (fun τ ↦ θ x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ θ ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x ∧
    ρ * specificHeat c₀ θf θ₀ δ p (θ x t) * partialT θ x t =
      deriv (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x - H x t)
theorem isOnePhaseStefanSol_def (ρ l k₀ c₀ θf θ₀ δ p : ℝ) (H θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s ↔
      s 0 = 0 ∧ (∀ t > 0, 0 < s t ∧ DifferentiableAt ℝ s t) ∧
      (∀ t > 0, θ 0 t = θ₀) ∧ (∀ t > 0, θ (s t) t = θf) ∧
      (∀ t > 0, DifferentiableWithinAt ℝ (fun x ↦ θ x t) (Set.Iic (s t)) (s t) ∧
        k₀ * derivWithin (fun x ↦ θ x t) (Set.Iic (s t)) (s t) = -ρ * l * deriv s t) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), θf ≤ θ x t ∧
        DifferentiableAt ℝ (fun τ ↦ θ x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ θ ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x ∧
        ρ * specificHeat c₀ θf θ₀ δ p (θ x t) * partialT θ x t =
          deriv (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x - H x t) :=
  Iff.rfl
@[simp, grind =]
theorem isOnePhaseStefanSol_iff (ρ l k₀ c₀ θf θ₀ δ p : ℝ) (H θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s ↔
      s 0 = 0 ∧ (∀ t > 0, 0 < s t ∧ DifferentiableAt ℝ s t) ∧
      (∀ t > 0, θ 0 t = θ₀) ∧ (∀ t > 0, θ (s t) t = θf) ∧
      (∀ t > 0, DifferentiableWithinAt ℝ (fun x ↦ θ x t) (Set.Iic (s t)) (s t) ∧
        k₀ * derivWithin (fun x ↦ θ x t) (Set.Iic (s t)) (s t) = -ρ * l * deriv s t) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), θf ≤ θ x t ∧
        DifferentiableAt ℝ (fun τ ↦ θ x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ θ ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x ∧
        ρ * specificHeat c₀ θf θ₀ δ p (θ x t) * partialT θ x t =
          deriv (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x - H x t) :=
  Iff.rfl

namespace IsOnePhaseStefanSol
variable {ρ l k₀ c₀ θf θ₀ δ p : ℝ} {H θ : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

/-- Initial free-boundary condition $s(0) = 0$. -/
theorem freeBoundary_zero (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s) : s 0 = 0 := h.1
/-- Positivity $s(t) > 0$ of the moving boundary for $t > 0$. -/
theorem freeBoundary_pos (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) : 0 < s t := (h.2.1 t ht).1
/-- Differentiability of the free boundary $s$ at $t > 0$. -/
theorem differentiableAt_freeBoundary (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ s t := (h.2.1 t ht).2
/-- Dirichlet boundary condition $\theta(0, t) = \theta_0$ on the fixed face $x = 0$. -/
theorem fixedFace_temp (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) : θ 0 t = θ₀ := h.2.2.1 t ht
/-- Phase-change temperature condition $\theta(s(t), t) = \theta_f$ at the moving interface. -/
theorem interface_temp (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) : θ (s t) t = θf := h.2.2.2.1 t ht
/-- One-sided spatial differentiability of $\theta(\cdot, t)$ on $(-\infty, s(t)]$ at $s(t)$. -/
theorem differentiableWithinAt_interface (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) :
    DifferentiableWithinAt ℝ (fun x ↦ θ x t) (Set.Iic (s t)) (s t) := (h.2.2.2.2.1 t ht).1
/-- Stefan interface flux balance $k_0 \partial_x^- \theta(s(t), t) = -\rho l \dot{s}(t)$. -/
theorem stefan_condition (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) :
    k₀ * derivWithin (fun x ↦ θ x t) (Set.Iic (s t)) (s t) = -ρ * l * deriv s t :=
  (h.2.2.2.2.1 t ht).2

/-- Two-sided form of the Stefan condition when $x \mapsto \theta(x, t)$ is differentiable at
$s(t)$. -/
theorem stefan_condition_of_differentiableAt (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t : ℝ} (ht : 0 < t) (hd : DifferentiableAt ℝ (fun x ↦ θ x t) (s t)) :
    k₀ * partialX θ (s t) t = -ρ * l * deriv s t := by
  rw [partialX_def, ← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (s t))]
  exact h.stefan_condition ht

/-- Liquid-phase lower bound $\theta_f \le \theta(x, t)$ for $t > 0$ and $0 < x < s(t)$. -/
theorem phaseChange_le_temp (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 (s t)) : θf ≤ θ x t := (h.2.2.2.2.2 t ht x hx).1
/-- Interior temporal differentiability of $\theta(x, \cdot)$ at $(x, t)$. -/
theorem differentiableAt_time (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 (s t)) :
    DifferentiableAt ℝ (fun τ ↦ θ x τ) t := (h.2.2.2.2.2 t ht x hx).2.1
/-- Interior spatial differentiability of $\theta(\cdot, t)$ at $(x, t)$. -/
theorem differentiableAt_space (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 (s t)) :
    DifferentiableAt ℝ (fun ξ ↦ θ ξ t) x := (h.2.2.2.2.2 t ht x hx).2.2.1
/-- Interior spatial differentiability of the flux $k(\theta) \partial_x \theta$ at $(x, t)$. -/
theorem differentiableAt_flux (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 (s t)) :
    DifferentiableAt ℝ (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x :=
  (h.2.2.2.2.2 t ht x hx).2.2.2.1
/-- Interior nonlinear heat conduction equation
$\rho c(\theta) \partial_t \theta = \partial_x (k(\theta) \partial_x \theta) - H(x, t)$. -/
theorem heat_eq (h : IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 (s t)) :
    ρ * specificHeat c₀ θf θ₀ δ p (θ x t) * partialT θ x t =
      deriv (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x - H x t :=
  (h.2.2.2.2.2 t ht x hx).2.2.2.2
end IsOnePhaseStefanSol

/-! ### 2. Similarity transformation, reduced ODE, and bidirectional PDE–ODE equivalence -/

/-- Boltzmann similarity variable $\eta(x, t) = \frac{x}{2 a \sqrt{t}}$. -/
@[expose] def similarityEta (a x t : ℝ) : ℝ := x / (2 * a * Real.sqrt t)
theorem similarityEta_def (a x t : ℝ) : similarityEta a x t = x / (2 * a * Real.sqrt t) := rfl
@[simp, grind =]
theorem similarityEta_apply (a x t : ℝ) : similarityEta a x t = x / (2 * a * Real.sqrt t) := rfl

/-- At the fixed face $x = 0$, the similarity variable vanishes. -/
theorem similarityEta_zero_left (a t : ℝ) : similarityEta a 0 t = 0 := by simp

/-- At $x = 2 a \lambda \sqrt{t}$ ($a > 0$, $t > 0$), `similarityEta` evaluates to $\lambda$. -/
theorem similarityEta_mul_sqrt {a lam t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    similarityEta a (2 * a * lam * Real.sqrt t) t = lam := by
  have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht; rw [similarityEta_def]; field_simp

/-- Spatial derivative of `similarityEta`: $\partial_x \eta(x, t) = \frac{1}{2 a \sqrt{t}}$. -/
theorem hasDerivAt_similarityEta_x (a x t : ℝ) :
    HasDerivAt (fun ξ ↦ similarityEta a ξ t) (1 / (2 * a * Real.sqrt t)) x := by
  simpa [similarityEta_def, one_div] using (hasDerivAt_id x).div_const (2 * a * Real.sqrt t)

/-- Spatial `deriv` formula for `similarityEta`. -/
theorem deriv_similarityEta_x (a x t : ℝ) :
    deriv (fun ξ ↦ similarityEta a ξ t) x = 1 / (2 * a * Real.sqrt t) :=
  (hasDerivAt_similarityEta_x a x t).deriv

/-- Temporal derivative of `similarityEta` for $t > 0$:
$\partial_t \eta(x, t) = -\frac{\eta(x, t)}{2 t}$. -/
theorem hasDerivAt_similarityEta_t {a x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ similarityEta a x τ) (-(similarityEta a x t / (2 * t))) t := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 := ((hasDerivAt_sqrt ht.ne').inv hsqrt_ne).const_mul (x / (2 * a))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp; ring
  · rw [Real.sq_sqrt ht.le, similarityEta_def]; field_simp

/-- Temporal `deriv` formula for `similarityEta` when $t > 0$. -/
theorem deriv_similarityEta_t {a x t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ similarityEta a x τ) t = -(similarityEta a x t / (2 * t)) :=
  (hasDerivAt_similarityEta_t ht).deriv

/-- Similarity free boundary $s(t) = 2 a \lambda \sqrt{t}$. -/
@[expose] def similarityFreeBoundary (a lam t : ℝ) : ℝ := 2 * a * lam * Real.sqrt t
theorem similarityFreeBoundary_def (a lam t : ℝ) :
    similarityFreeBoundary a lam t = 2 * a * lam * Real.sqrt t := rfl
@[simp, grind =]
theorem similarityFreeBoundary_apply (a lam t : ℝ) :
    similarityFreeBoundary a lam t = 2 * a * lam * Real.sqrt t := rfl

/-- The similarity free boundary starts at $s(0) = 0$. -/
theorem similarityFreeBoundary_zero (a lam : ℝ) : similarityFreeBoundary a lam 0 = 0 := by simp

/-- Positivity of `similarityFreeBoundary` for $a > 0$, $\lambda > 0$, and $t > 0$. -/
theorem similarityFreeBoundary_pos {a lam t : ℝ} (ha : 0 < a) (hlam : 0 < lam) (ht : 0 < t) :
    0 < similarityFreeBoundary a lam t := by
  rw [similarityFreeBoundary_def]; have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht; positivity

/-- Time derivative of `similarityFreeBoundary` for $t > 0$:
$\dot{s}(t) = \frac{a \lambda}{\sqrt{t}}$. -/
theorem hasDerivAt_similarityFreeBoundary {a lam t : ℝ} (ht : 0 < t) :
    HasDerivAt (similarityFreeBoundary a lam) (a * lam / Real.sqrt t) t := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ((hasDerivAt_sqrt ht.ne').const_mul (2 * a * lam)).congr_deriv ?_; field_simp

/-- Time `deriv` formula for `similarityFreeBoundary` when $t > 0$. -/
theorem deriv_similarityFreeBoundary {a lam t : ℝ} (ht : 0 < t) :
    deriv (similarityFreeBoundary a lam) t = a * lam / Real.sqrt t :=
  (hasDerivAt_similarityFreeBoundary ht).deriv

/-- Evaluating `similarityEta` on `similarityFreeBoundary` yields $\lambda$ for $a > 0$, $t > 0$. -/
theorem similarityEta_similarityFreeBoundary {a lam t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    similarityEta a (similarityFreeBoundary a lam t) t = lam := similarityEta_mul_sqrt ha ht

/-- For $a, t > 0$, $x \in (0, 2 a \lambda \sqrt{t}) \leftrightarrow \eta \in (0, \lambda)$. -/
theorem mem_Ioo_similarityEta_iff {a lam x t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    similarityEta a x t ∈ Set.Ioo 0 lam ↔ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t) := by
  have hden : 0 < 2 * a * Real.sqrt t := by
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht; positivity
  rw [similarityEta_def, similarityFreeBoundary_def, Set.mem_Ioo, Set.mem_Ioo,
    div_pos_iff_of_pos_right hden, div_lt_iff₀ hden]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- For $a, t > 0$, $x \in [0, 2 a \lambda \sqrt{t}] \leftrightarrow \eta \in [0, \lambda]$. -/
theorem mem_Icc_similarityEta_iff {a lam x t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    similarityEta a x t ∈ Set.Icc 0 lam ↔ x ∈ Set.Icc 0 (similarityFreeBoundary a lam t) := by
  have hden : 0 < 2 * a * Real.sqrt t := by
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht; positivity
  rw [similarityEta_def, similarityFreeBoundary_def, Set.mem_Icc, Set.mem_Icc,
    div_nonneg_iff, div_le_iff₀ hden]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim And.left fun ⟨_, h'⟩ ↦ by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, hden.le⟩, by linarith⟩⟩

/-- Similarity temperature field
$\theta(x, t) = (\theta_0 - \theta_f) y\left(\frac{x}{2 a \sqrt{t}}\right) + \theta_f$. -/
@[expose] def similarityTemp (θf θ₀ a : ℝ) (y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (θ₀ - θf) * y (similarityEta a x t) + θf
theorem similarityTemp_def (θf θ₀ a : ℝ) (y : ℝ → ℝ) (x t : ℝ) :
    similarityTemp θf θ₀ a y x t = (θ₀ - θf) * y (similarityEta a x t) + θf := rfl
@[simp, grind =]
theorem similarityTemp_apply (θf θ₀ a : ℝ) (y : ℝ → ℝ) (x t : ℝ) :
    similarityTemp θf θ₀ a y x t = (θ₀ - θf) * y (similarityEta a x t) + θf := rfl

/-- When $y(0) = 1$, `similarityTemp` satisfies $\theta(0, t) = \theta_0$. -/
theorem similarityTemp_zero_left {θf θ₀ a : ℝ} {y : ℝ → ℝ} (hy0 : y 0 = 1) (t : ℝ) :
    similarityTemp θf θ₀ a y 0 t = θ₀ := by
  rw [similarityTemp_def, similarityEta_zero_left, hy0, mul_one, sub_add_cancel]

/-- For $y(\lambda) = 0$ and $a, t > 0$, `similarityTemp` satisfies $\theta(s(t), t) = \theta_f$. -/
theorem similarityTemp_freeBoundary {θf θ₀ a lam t : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hylam : y lam = 0) :
    similarityTemp θf θ₀ a y (similarityFreeBoundary a lam t) t = θf := by
  rw [similarityTemp_def, similarityEta_similarityFreeBoundary ha ht, hylam, mul_zero, zero_add]

/-- Right-hand spatial derivative of `similarityTemp` at $x = 0$ on $[0, \infty)$ when $y$ is
differentiable within $[0, \lambda]$ at $0$. -/
theorem hasDerivWithinAt_similarityTemp_zero {θf θ₀ a lam t : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam) (hy : DifferentiableWithinAt ℝ y (Set.Icc 0 lam) 0) :
    HasDerivWithinAt (fun x ↦ similarityTemp θf θ₀ a y x t)
      ((θ₀ - θf) / (2 * a * Real.sqrt t) * derivWithin y (Set.Icc 0 lam) 0) (Set.Ici 0) 0 := by
  let s := similarityFreeBoundary a lam t
  have hs : 0 < s := similarityFreeBoundary_pos ha hlam ht
  have hmaps : Set.MapsTo (fun x ↦ similarityEta a x t) (Set.Icc 0 s) (Set.Icc 0 lam) :=
    fun x hx ↦ (mem_Icc_similarityEta_iff ha ht).mpr hx
  have hy0 : HasDerivWithinAt y (derivWithin y (Set.Icc 0 lam) 0)
      (Set.Icc 0 lam) (similarityEta a 0 t) := by
    rw [similarityEta_zero_left]; exact hy.hasDerivWithinAt
  have hscale := ((hy0.comp 0 ((hasDerivAt_similarityEta_x a 0 t).hasDerivWithinAt) hmaps).const_mul
    (θ₀ - θf)).add_const θf
  have hset := nhdsWithin_eq_iff_eventuallyEqSet.mp (nhdsWithin_Icc_eq_nhdsGE hs)
  refine (hscale.congr_set hset).congr_deriv ?_; ring

/-- Right-hand `derivWithin` formula for `similarityTemp` at $x = 0$ on $[0, \infty)$. -/
theorem derivWithin_similarityTemp_zero {θf θ₀ a lam t : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam) (hy : DifferentiableWithinAt ℝ y (Set.Icc 0 lam) 0) :
    derivWithin (fun x ↦ similarityTemp θf θ₀ a y x t) (Set.Ici 0) 0 =
      (θ₀ - θf) / (2 * a * Real.sqrt t) * derivWithin y (Set.Icc 0 lam) 0 :=
  (hasDerivWithinAt_similarityTemp_zero ha ht hlam hy).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Left-hand spatial derivative of `similarityTemp` at $x = s(t)$ on $(-\infty, s(t)]$ when $y$ is
differentiable within $[0, \lambda]$ at $\lambda$. -/
theorem hasDerivWithinAt_similarityTemp_freeBoundary {θf θ₀ a lam t : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam)
    (hy : DifferentiableWithinAt ℝ y (Set.Icc 0 lam) lam) :
    HasDerivWithinAt (fun x ↦ similarityTemp θf θ₀ a y x t)
      ((θ₀ - θf) / (2 * a * Real.sqrt t) * derivWithin y (Set.Icc 0 lam) lam)
      (Set.Iic (similarityFreeBoundary a lam t)) (similarityFreeBoundary a lam t) := by
  let s := similarityFreeBoundary a lam t
  have hs : 0 < s := similarityFreeBoundary_pos ha hlam ht
  have hmaps : Set.MapsTo (fun x ↦ similarityEta a x t) (Set.Icc 0 s) (Set.Icc 0 lam) :=
    fun x hx ↦ (mem_Icc_similarityEta_iff ha ht).mpr hx
  have hylam : HasDerivWithinAt y (derivWithin y (Set.Icc 0 lam) lam)
      (Set.Icc 0 lam) (similarityEta a s t) := by
    rw [similarityEta_similarityFreeBoundary ha ht]; exact hy.hasDerivWithinAt
  have hscale := ((hylam.comp s ((hasDerivAt_similarityEta_x a s t).hasDerivWithinAt)
    hmaps).const_mul (θ₀ - θf)).add_const θf
  have hset := nhdsWithin_eq_iff_eventuallyEqSet.mp (nhdsWithin_Icc_eq_nhdsLE hs)
  refine (hscale.congr_set hset).congr_deriv ?_; ring

/-- Left-hand `derivWithin` formula for `similarityTemp` at $x = s(t)$ on $(-\infty, s(t)]$. -/
theorem derivWithin_similarityTemp_freeBoundary {θf θ₀ a lam t : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam)
    (hy : DifferentiableWithinAt ℝ y (Set.Icc 0 lam) lam) :
    derivWithin (fun x ↦ similarityTemp θf θ₀ a y x t)
      (Set.Iic (similarityFreeBoundary a lam t)) (similarityFreeBoundary a lam t) =
      (θ₀ - θf) / (2 * a * Real.sqrt t) * derivWithin y (Set.Icc 0 lam) lam :=
  (hasDerivWithinAt_similarityTemp_freeBoundary ha ht hlam hy).derivWithin
    (uniqueDiffWithinAt_Iic _)

/-- Interior spatial derivative of `similarityTemp` when $y$ is differentiable at $\eta(x, t)$. -/
theorem hasDerivAt_similarityTemp_x {θf θ₀ a x t : ℝ} {y : ℝ → ℝ}
    (hy : DifferentiableAt ℝ y (similarityEta a x t)) :
    HasDerivAt (fun ξ ↦ similarityTemp θf θ₀ a y ξ t)
      ((θ₀ - θf) / (2 * a * Real.sqrt t) * deriv y (similarityEta a x t)) x := by
  refine (((hy.hasDerivAt.comp x (hasDerivAt_similarityEta_x a x t)).const_mul
    (θ₀ - θf)).add_const θf).congr_deriv ?_; ring

/-- Interior temporal derivative of `similarityTemp` for $t > 0$ when $y$ is differentiable at
$\eta(x, t)$. -/
theorem hasDerivAt_similarityTemp_t {θf θ₀ a x t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hy : DifferentiableAt ℝ y (similarityEta a x t)) :
    HasDerivAt (fun τ ↦ similarityTemp θf θ₀ a y x τ)
      (-((θ₀ - θf) / (2 * t)) * similarityEta a x t * deriv y (similarityEta a x t)) t := by
  refine (((hy.hasDerivAt.comp t (hasDerivAt_similarityEta_t ht)).const_mul
    (θ₀ - θf)).add_const θf).congr_deriv ?_; ring

/-- Dimensionless nonlinear reduced heat flux $v(\eta) = (1 + \delta y(\eta)^p) y'(\eta)$. -/
@[expose] def reducedFlux (δ p : ℝ) (y : ℝ → ℝ) (η : ℝ) : ℝ := (1 + δ * y η ^ p) * deriv y η
theorem reducedFlux_def (δ p : ℝ) (y : ℝ → ℝ) (η : ℝ) :
    reducedFlux δ p y η = (1 + δ * y η ^ p) * deriv y η := rfl
@[simp, grind =]
theorem reducedFlux_apply (δ p : ℝ) (y : ℝ → ℝ) (η : ℝ) :
    reducedFlux δ p y η = (1 + δ * y η ^ p) * deriv y η := rfl

/-- Classical solution predicate for the reduced nonlinear boundary-value ODE problem on
$[0, \lambda]$: $2 \eta ((1 + \delta y^p) y') + ((1 + \delta y^p) y')' = \mathrm{rhs}(\eta)$ on
$(0, \lambda)$, $y(0) = 1$, $y(\lambda) = 0$, $y'(\lambda) = -2\lambda / \mathrm{Ste}$, with
$y \ge 0$ and $y \in C^1([0, \lambda])$. -/
@[expose] def IsReducedStefanODESol (δ p Ste lam : ℝ) (rhs y : ℝ → ℝ) : Prop :=
  0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧ (∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) ∧
  (∀ η ∈ Set.Ioo 0 lam, DifferentiableAt ℝ (reducedFlux δ p y) η ∧
    2 * η * reducedFlux δ p y η + deriv (reducedFlux δ p y) η = rhs η) ∧
  y 0 = 1 ∧ y lam = 0 ∧ derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste)
theorem isReducedStefanODESol_def (δ p Ste lam : ℝ) (rhs y : ℝ → ℝ) :
    IsReducedStefanODESol δ p Ste lam rhs y ↔
      0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧ (∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) ∧
      (∀ η ∈ Set.Ioo 0 lam, DifferentiableAt ℝ (reducedFlux δ p y) η ∧
        2 * η * reducedFlux δ p y η + deriv (reducedFlux δ p y) η = rhs η) ∧
      y 0 = 1 ∧ y lam = 0 ∧ derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste) := Iff.rfl
@[simp, grind =]
theorem isReducedStefanODESol_iff (δ p Ste lam : ℝ) (rhs y : ℝ → ℝ) :
    IsReducedStefanODESol δ p Ste lam rhs y ↔
      0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧ (∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) ∧
      (∀ η ∈ Set.Ioo 0 lam, DifferentiableAt ℝ (reducedFlux δ p y) η ∧
        2 * η * reducedFlux δ p y η + deriv (reducedFlux δ p y) η = rhs η) ∧
      y 0 = 1 ∧ y lam = 0 ∧ derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste) := Iff.rfl

namespace IsReducedStefanODESol
variable {δ p Ste lam : ℝ} {rhs rhs₁ rhs₂ y y₁ y₂ : ℝ → ℝ}

/-- Positivity $\lambda > 0$ of the similarity free-boundary parameter. -/
theorem lam_pos (h : IsReducedStefanODESol δ p Ste lam rhs y) : 0 < lam := h.1
/-- $C^1$ regularity of $y$ on $[0, \lambda]$. -/
theorem contDiffOn (h : IsReducedStefanODESol δ p Ste lam rhs y) :
    ContDiffOn ℝ 1 y (Set.Icc 0 lam) := h.2.1
/-- Nonnegativity $y(\eta) \ge 0$ on $[0, \lambda]$. -/
theorem nonneg (h : IsReducedStefanODESol δ p Ste lam rhs y) {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    0 ≤ y η := h.2.2.1 η hη
/-- Differentiability of `reducedFlux δ p y` at interior points $\eta \in (0, \lambda)$. -/
theorem differentiableAt_reducedFlux (h : IsReducedStefanODESol δ p Ste lam rhs y)
    {η : ℝ} (hη : η ∈ Set.Ioo 0 lam) : DifferentiableAt ℝ (reducedFlux δ p y) η :=
  (h.2.2.2.1 η hη).1
/-- Interior second-order ODE $2 \eta v(\eta) + v'(\eta) = \mathrm{rhs}(\eta)$ on $(0, \lambda)$. -/
theorem ode (h : IsReducedStefanODESol δ p Ste lam rhs y) {η : ℝ} (hη : η ∈ Set.Ioo 0 lam) :
    2 * η * reducedFlux δ p y η + deriv (reducedFlux δ p y) η = rhs η := (h.2.2.2.1 η hη).2
/-- Boundary value $y(0) = 1$ corresponding to the fixed face $x = 0$. -/
theorem eval_zero (h : IsReducedStefanODESol δ p Ste lam rhs y) : y 0 = 1 := h.2.2.2.2.1
/-- Boundary value $y(\lambda) = 0$ corresponding to the moving interface $x = s(t)$. -/
theorem eval_lam (h : IsReducedStefanODESol δ p Ste lam rhs y) : y lam = 0 := h.2.2.2.2.2.1
/-- Dimensionless Stefan slope condition $y'(\lambda) = -2\lambda / \mathrm{Ste}$. -/
theorem derivWithin_lam (h : IsReducedStefanODESol δ p Ste lam rhs y) :
    derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste) := h.2.2.2.2.2.2

/-- Congruence of `IsReducedStefanODESol` under `Set.EqOn` of $y$ on $[0, \lambda]$ and of `rhs`
on $(0, \lambda)$. -/
theorem congr (h : IsReducedStefanODESol δ p Ste lam rhs₁ y₁)
    (hrhs : Set.EqOn rhs₁ rhs₂ (Set.Ioo 0 lam)) (hy : Set.EqOn y₁ y₂ (Set.Icc 0 lam)) :
    IsReducedStefanODESol δ p Ste lam rhs₂ y₂ := by
  have hlam : 0 < lam := h.lam_pos
  have hflux_eq : Set.EqOn (reducedFlux δ p y₁) (reducedFlux δ p y₂) (Set.Ioo 0 lam) := by
    intro ξ hξ
    have hnhds : y₁ =ᶠ[𝓝 ξ] y₂ := Filter.eventuallyEq_of_mem (Icc_mem_nhds hξ.1 hξ.2) hy
    rw [reducedFlux_def, reducedFlux_def, hy (Set.Ioo_subset_Icc_self hξ), hnhds.deriv_eq]
  refine ⟨hlam, h.contDiffOn.congr hy.symm, fun η hη ↦ hy hη ▸ h.nonneg hη, ?_,
    hy (left_mem_Icc.mpr hlam.le) ▸ h.eval_zero, hy (right_mem_Icc.mpr hlam.le) ▸ h.eval_lam, ?_⟩
  · intro η hη
    have hflux_nhds := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hη.1 hη.2) hflux_eq
    refine ⟨(h.differentiableAt_reducedFlux hη).congr_of_eventuallyEq hflux_nhds.symm, ?_⟩
    rw [← hflux_eq hη, ← hflux_nhds.deriv_eq, ← hrhs hη]; exact h.ode hη
  · rw [derivWithin_congr hy.symm (hy.symm (right_mem_Icc.mpr hlam.le))]; exact h.derivWithin_lam
end IsReducedStefanODESol

/-- Equivalence of `IsReducedStefanODESol` under `Set.EqOn` of `rhs` on $(0, \lambda)$ and of $y$
on $[0, \lambda]$. -/
theorem isReducedStefanODESol_congr {δ p Ste lam : ℝ} {rhs₁ rhs₂ y₁ y₂ : ℝ → ℝ}
    (hrhs : Set.EqOn rhs₁ rhs₂ (Set.Ioo 0 lam)) (hy : Set.EqOn y₁ y₂ (Set.Icc 0 lam)) :
    IsReducedStefanODESol δ p Ste lam rhs₁ y₁ ↔ IsReducedStefanODESol δ p Ste lam rhs₂ y₂ :=
  ⟨fun h ↦ h.congr hrhs hy, fun h ↦ h.congr hrhs.symm hy.symm⟩

/-- Bidirectional similarity reduction theorem: for $\rho, l, k_0, c_0 > 0$, $\theta_f < \theta_0$,
$\lambda > 0$, $y \in C^1([0, \lambda])$, and any heat source satisfying
$H(x, t) = \frac{\rho c_0 (\theta_0 - \theta_f)}{4 t} \mathrm{rhs}(\eta(x, t))$ on the liquid
region, the similarity pair $(\theta, s)$ solves the one-phase Stefan PDE problem if and only if
$y$ solves the reduced ODE boundary-value problem on $[0, \lambda]$. -/
theorem isOnePhaseStefanSol_similarity_iff
    {ρ l k₀ c₀ θf θ₀ δ p lam : ℝ} {H : ℝ → ℝ → ℝ} {rhs y : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hlam : 0 < lam) (hy : ContDiffOn ℝ 1 y (Set.Icc 0 lam))
    (hH : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary (thermalDiffusivity k₀ ρ c₀) lam t),
      H x t = (ρ * c₀ * (θ₀ - θf) / (4 * t)) *
        rhs (similarityEta (thermalDiffusivity k₀ ρ c₀) x t)) :
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H
      (similarityTemp θf θ₀ (thermalDiffusivity k₀ ρ c₀) y)
      (similarityFreeBoundary (thermalDiffusivity k₀ ρ c₀) lam) ↔
    IsReducedStefanODESol δ p (stefanNumber c₀ l θf θ₀) lam rhs y := by
  set a := thermalDiffusivity k₀ ρ c₀
  set Ste := stefanNumber c₀ l θf θ₀
  have ha : 0 < a := thermalDiffusivity_pos hk₀ hρ hc₀
  have hk_eq : k₀ = ρ * c₀ * a ^ 2 := by
    rw [sq_thermalDiffusivity hk₀.le hρ.le hc₀.le]; field_simp
  have hθ_sub : 0 < θ₀ - θf := sub_pos.mpr hθ
  have hy_diffOn : DifferentiableOn ℝ y (Set.Icc 0 lam) := hy.differentiableOn one_ne_zero
  have hy_diffAt : ∀ {η : ℝ}, η ∈ Set.Ioo 0 lam → DifferentiableAt ℝ y η := fun hη ↦
    (hy_diffOn _ (Set.Ioo_subset_Icc_self hη)).differentiableAt (Icc_mem_nhds hη.1 hη.2)
  have hflux_eq : ∀ {t : ℝ}, 0 < t → ∀ ξ ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
      thermalConductivity k₀ θf θ₀ δ p (similarityTemp θf θ₀ a y ξ t) *
        partialX (similarityTemp θf θ₀ a y) ξ t =
      (k₀ * (θ₀ - θf) / (2 * a * Real.sqrt t)) * reducedFlux δ p y (similarityEta a ξ t) := by
    intro t ht ξ hξ
    have hdξ := hasDerivAt_similarityTemp_x (θf := θf) (θ₀ := θ₀)
      (hy_diffAt ((mem_Ioo_similarityEta_iff ha ht).mpr hξ))
    rw [partialX_def, hdξ.deriv, thermalConductivity_def, similarityTemp_def, add_sub_cancel_right,
      mul_div_cancel_left₀ _ hθ_sub.ne', reducedFlux_def]; ring
  have hx_eta_one : ∀ ζ : ℝ, similarityEta a (2 * a * ζ) 1 = ζ := fun ζ ↦ by
    rw [similarityEta_def, Real.sqrt_one]; field_simp [ha.ne']
  constructor
  · intro hsol
    have hy0 : y 0 = 1 := by
      have h0 := hsol.fixedFace_temp zero_lt_one
      rw [similarityTemp_def, similarityEta_zero_left] at h0
      exact mul_left_cancel₀ hθ_sub.ne' (by linarith)
    have hylam : y lam = 0 := by
      have h1 := hsol.interface_temp zero_lt_one
      rw [similarityTemp_def, similarityEta_similarityFreeBoundary ha zero_lt_one] at h1
      exact mul_left_cancel₀ hθ_sub.ne' (by linarith)
    have hydlam : derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste) := by
      have hst := hsol.stefan_condition zero_lt_one
      rw [derivWithin_similarityTemp_freeBoundary ha zero_lt_one hlam
          (hy_diffOn lam (right_mem_Icc.mpr hlam.le)),
        deriv_similarityFreeBoundary zero_lt_one, Real.sqrt_one, hk_eq] at hst
      change derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / (c₀ * (θ₀ - θf) / l))
      field_simp [ha.ne', hc₀.ne', hρ.ne', hl.ne', hθ_sub.ne'] at hst ⊢; linarith
    have hy_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ y η := by
      intro η hη
      rcases eq_or_lt_of_le hη.1 with rfl | hη0
      · simp [hy0]
      · rcases eq_or_lt_of_le hη.2 with rfl | hηlam
        · simp [hylam]
        · have hx_mem : 2 * a * η ∈ Set.Ioo 0 (similarityFreeBoundary a lam 1) := by
            rw [← mem_Ioo_similarityEta_iff ha zero_lt_one, hx_eta_one]; exact ⟨hη0, hηlam⟩
          have hge := hsol.phaseChange_le_temp zero_lt_one hx_mem
          rw [similarityTemp_def, hx_eta_one] at hge
          exact nonneg_of_mul_nonneg_right (by linarith) hθ_sub
    refine ⟨hlam, hy, hy_nonneg, ?_, hy0, hylam, hydlam⟩
    intro η hη
    let x := 2 * a * η
    have hx_eta : similarityEta a x 1 = η := hx_eta_one η
    have hx_mem : x ∈ Set.Ioo 0 (similarityFreeBoundary a lam 1) := by
      rw [← mem_Ioo_similarityEta_iff ha zero_lt_one, hx_eta]; exact hη
    have hflux_nhds := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_mem.1 hx_mem.2)
      (hflux_eq zero_lt_one)
    have hflux_diff_x :=
      (hsol.differentiableAt_flux zero_lt_one hx_mem).congr_of_eventuallyEq hflux_nhds.symm
    have hconst_ne : k₀ * (θ₀ - θf) / (2 * a * Real.sqrt 1) ≠ 0 := by
      rw [Real.sqrt_one]; positivity
    have hcomp_diff : DifferentiableAt ℝ (fun ξ ↦ reducedFlux δ p y (similarityEta a ξ 1)) x :=
      (hflux_diff_x.const_mul (k₀ * (θ₀ - θf) / (2 * a * Real.sqrt 1))⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ ↦ by dsimp; rw [inv_mul_cancel_left₀ hconst_ne])
    have hflux_diff_η : DifferentiableAt ℝ (reducedFlux δ p y) η :=
      (hcomp_diff.comp η (differentiableAt_id.const_mul (2 * a))).congr_of_eventuallyEq
        (Eventually.of_forall fun ζ ↦ congrArg (reducedFlux δ p y) (hx_eta_one ζ).symm)
    refine ⟨hflux_diff_η, ?_⟩
    have hpde := hsol.heat_eq zero_lt_one hx_mem
    rw [hH 1 zero_lt_one x hx_mem, hflux_nhds.deriv_eq] at hpde
    have hd_flux : HasDerivAt
        (fun ξ ↦ (k₀ * (θ₀ - θf) / (2 * a * Real.sqrt 1)) *
          reducedFlux δ p y (similarityEta a ξ 1))
        ((k₀ * (θ₀ - θf) / (2 * a * Real.sqrt 1)) *
          (deriv (reducedFlux δ p y) η * (1 / (2 * a * Real.sqrt 1)))) x := by
      have h1 : HasDerivAt (reducedFlux δ p y) (deriv (reducedFlux δ p y) η)
          (similarityEta a x 1) := hx_eta.symm ▸ hflux_diff_η.hasDerivAt
      exact (h1.comp x (hasDerivAt_similarityEta_x a x 1)).const_mul _
    have hd_t := hasDerivAt_similarityTemp_t (θf := θf) (θ₀ := θ₀) zero_lt_one
      (hx_eta.symm ▸ hy_diffAt hη)
    rw [hd_flux.deriv, partialT_def, hd_t.deriv, specificHeat_def, similarityTemp_def,
      add_sub_cancel_right, mul_div_cancel_left₀ _ hθ_sub.ne', hx_eta, Real.sqrt_one, hk_eq] at hpde
    rw [reducedFlux_def]
    field_simp [ha.ne', hρ.ne', hc₀.ne', hθ_sub.ne'] at hpde
    norm_num at hpde; linarith
  · intro hode
    refine ⟨similarityFreeBoundary_zero a lam,
      fun t ht ↦ ⟨similarityFreeBoundary_pos ha hlam ht,
        (hasDerivAt_similarityFreeBoundary ht).differentiableAt⟩,
      fun t _ ↦ similarityTemp_zero_left hode.eval_zero t,
      fun t ht ↦ similarityTemp_freeBoundary ha ht hode.eval_lam, ?_, ?_⟩
    · intro t ht
      have hdw := hasDerivWithinAt_similarityTemp_freeBoundary (θf := θf) (θ₀ := θ₀)
        ha ht hlam (hy_diffOn lam (right_mem_Icc.mpr hlam.le))
      refine ⟨hdw.differentiableWithinAt, ?_⟩
      rw [hdw.derivWithin (uniqueDiffWithinAt_Iic _), hode.derivWithin_lam,
        deriv_similarityFreeBoundary ht, hk_eq]
      change ρ * c₀ * a ^ 2 *
          ((θ₀ - θf) / (2 * a * Real.sqrt t) * -(2 * lam / (c₀ * (θ₀ - θf) / l))) =
        -ρ * l * (a * lam / Real.sqrt t)
      have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [ha.ne', hc₀.ne', hl.ne', hθ_sub.ne']
    · intro t ht x hx
      have hη : similarityEta a x t ∈ Set.Ioo 0 lam := (mem_Ioo_similarityEta_iff ha ht).mpr hx
      have htemp_ge : θf ≤ similarityTemp θf θ₀ a y x t := by
        rw [similarityTemp_def]
        linarith [mul_nonneg hθ_sub.le (hode.nonneg (Set.Ioo_subset_Icc_self hη))]
      have hd_t := hasDerivAt_similarityTemp_t (θf := θf) (θ₀ := θ₀) ht (hy_diffAt hη)
      have hd_x := hasDerivAt_similarityTemp_x (θf := θf) (θ₀ := θ₀) (hy_diffAt hη)
      have hflux_nhds := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) (hflux_eq ht)
      have hd_flux := (((hode.differentiableAt_reducedFlux hη).hasDerivAt.comp x
        (hasDerivAt_similarityEta_x a x t)).const_mul _).congr_of_eventuallyEq hflux_nhds
      refine ⟨htemp_ge, hd_t.differentiableAt, hd_x.differentiableAt, hd_flux.differentiableAt, ?_⟩
      rw [partialT_def, hd_t.deriv, hd_flux.deriv, hH t ht x hx, specificHeat_def,
        similarityTemp_def, add_sub_cancel_right, mul_div_cancel_left₀ _ hθ_sub.ne',
        ← hode.ode hη, reducedFlux_def, hk_eq]
      have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [ha.ne', ht.ne']; rw [Real.sq_sqrt ht.le]; ring

/-! ### 3. Nonlinear Kirchhoff / power-law bijection $\Phi$ and its inverse $\Phi^{-1}$ -/

/-- Nonlinear Kirchhoff / power-law function $\Phi(x) = x + \frac{\delta}{p + 1} x^{p + 1}$. -/
@[expose] def kirchhoffPhi (δ p x : ℝ) : ℝ := x + (δ / (p + 1)) * x ^ (p + 1)
theorem kirchhoffPhi_def (δ p x : ℝ) : kirchhoffPhi δ p x = x + (δ / (p + 1)) * x ^ (p + 1) := rfl
@[simp, grind =]
theorem kirchhoffPhi_apply (δ p x : ℝ) : kirchhoffPhi δ p x = x + (δ / (p + 1)) * x ^ (p + 1) := rfl
/-- Factored form $\Phi(x) = x \left(1 + \frac{\delta}{p + 1} x^p\right)$ for $p > 0$, $x \ge 0$. -/
theorem kirchhoffPhi_eq_mul {δ p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    kirchhoffPhi δ p x = x * (1 + (δ / (p + 1)) * x ^ p) := by
  rw [kirchhoffPhi_def, Real.rpow_add_one' hx (by positivity)]; ring
/-- Value of `kirchhoffPhi` at $0$ when $p > 0$: $\Phi(0) = 0$. -/
theorem kirchhoffPhi_zero {δ p : ℝ} (hp : 0 < p) : kirchhoffPhi δ p 0 = 0 := by
  rw [kirchhoffPhi_def, Real.zero_rpow (by positivity), mul_zero, add_zero]
/-- Value of `kirchhoffPhi` at $1$: $\Phi(1) = 1 + \frac{\delta}{p + 1}$. -/
theorem kirchhoffPhi_one (δ p : ℝ) : kirchhoffPhi δ p 1 = 1 + δ / (p + 1) := by
  rw [kirchhoffPhi_def, Real.one_rpow, mul_one]
/-- Strict derivative of `kirchhoffPhi` for $p > 0$: $\Phi'(x) = 1 + \delta x^p$. -/
theorem hasStrictDerivAt_kirchhoffPhi {δ p x : ℝ} (hp : 0 < p) :
    HasStrictDerivAt (kirchhoffPhi δ p) (1 + δ * x ^ p) x := by
  have hp_ne : p + 1 ≠ 0 := by positivity
  have hpow := (Real.hasStrictDerivAt_rpow_const (x := x) (p := p + 1)
    (Or.inr (by linarith))).const_mul (δ / (p + 1))
  refine ((hasStrictDerivAt_id x).add hpow).congr_deriv ?_
  rw [add_sub_cancel_right]; field_simp [hp_ne]
/-- Derivative of `kirchhoffPhi` for $p > 0$: $\Phi'(x) = 1 + \delta x^p$. -/
theorem hasDerivAt_kirchhoffPhi {δ p x : ℝ} (hp : 0 < p) :
    HasDerivAt (kirchhoffPhi δ p) (1 + δ * x ^ p) x :=
  (hasStrictDerivAt_kirchhoffPhi hp).hasDerivAt
/-- Smoothness `ContDiffAt ℝ ∞` of `kirchhoffPhi` at every positive point $x > 0$. -/
theorem contDiffAt_kirchhoffPhi {δ p x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (kirchhoffPhi δ p) x :=
  contDiffAt_id.add (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne'))
/-- Global $C^\infty$ smoothness of `kirchhoffPhi` when $p = m$ is a natural number. -/
theorem contDiff_kirchhoffPhi_nat (δ : ℝ) (m : ℕ) : ContDiff ℝ ∞ (kirchhoffPhi δ (m : ℝ)) := by
  have hfun : kirchhoffPhi δ (m : ℝ) = fun x ↦ x + (δ / ((m : ℝ) + 1)) * x ^ (m + 1) := by
    ext x; rw [kirchhoffPhi_def, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  rw [hfun]; fun_prop
/-- Continuity of `kirchhoffPhi` on $[0, \infty)$ for $p > 0$. -/
theorem continuousOn_kirchhoffPhi {δ p : ℝ} (hp : 0 < p) :
    ContinuousOn (kirchhoffPhi δ p) (Set.Ici 0) :=
  fun x _ ↦ (hasDerivAt_kirchhoffPhi (x := x) hp).continuousAt.continuousWithinAt
/-- Strict monotonicity of `kirchhoffPhi` on $[0, \infty)$ when $\delta \ge 0$ and $p > 0$. -/
theorem strictMonoOn_kirchhoffPhi {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    StrictMonoOn (kirchhoffPhi δ p) (Set.Ici 0) := by
  intro x hx y _ hxy; rw [kirchhoffPhi_def, kirchhoffPhi_def]
  exact add_lt_add_of_lt_of_le hxy (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hxy.le (by positivity)) (div_nonneg hδ (by positivity)))

private lemma le_kirchhoffPhi {δ p x : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hx : 0 ≤ x) :
    x ≤ kirchhoffPhi δ p x := by
  rw [kirchhoffPhi_def]
  linarith [mul_nonneg (div_nonneg hδ (by positivity : 0 < p + 1).le)
    (Real.rpow_nonneg hx (p + 1))]
private lemma exists_kirchhoffPhi_eq {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 ≤ z) :
    ∃ x ∈ Set.Icc 0 z, kirchhoffPhi δ p x = z := by
  refine intermediate_value_Icc hz ((continuousOn_kirchhoffPhi hp).mono Set.Icc_subset_Ici_self) ?_
  rw [kirchhoffPhi_zero hp]; exact ⟨hz, le_kirchhoffPhi hδ hp hz⟩

/-- Inverse $\Phi^{-1}$ of `kirchhoffPhi` on $[0, \infty)$, extended by $0$ outside the domain
$\delta \ge 0$, $p > 0$, $z > 0$. -/
@[expose] def kirchhoffPhiInv (δ p z : ℝ) : ℝ :=
  if 0 ≤ δ ∧ 0 < p ∧ 0 < z then sInf {x : ℝ | 0 ≤ x ∧ z ≤ kirchhoffPhi δ p x} else 0
theorem kirchhoffPhiInv_def (δ p z : ℝ) :
    kirchhoffPhiInv δ p z =
      if 0 ≤ δ ∧ 0 < p ∧ 0 < z then sInf {x : ℝ | 0 ≤ x ∧ z ≤ kirchhoffPhi δ p x} else 0 := rfl

/-- For $z \le 0$, `kirchhoffPhiInv` takes the value $0$. -/
theorem kirchhoffPhiInv_of_nonpos {δ p z : ℝ} (hz : z ≤ 0) : kirchhoffPhiInv δ p z = 0 := by
  rw [kirchhoffPhiInv_def]; split_ifs with h
  · linarith [h.2.2]
  · rfl

/-- At $z = 0$, `kirchhoffPhiInv` vanishes. -/
@[simp, grind =]
theorem kirchhoffPhiInv_zero (δ p : ℝ) : kirchhoffPhiInv δ p 0 = 0 :=
  kirchhoffPhiInv_of_nonpos le_rfl

/-- Nonnegativity of `kirchhoffPhiInv` for all parameters and arguments. -/
theorem kirchhoffPhiInv_nonneg (δ p z : ℝ) : 0 ≤ kirchhoffPhiInv δ p z := by
  rw [kirchhoffPhiInv_def]; split_ifs with h
  · exact le_csInf ⟨z, h.2.2.le, le_kirchhoffPhi h.1 h.2.1 h.2.2.le⟩ fun _ hx ↦ hx.1
  · exact le_rfl

/-- Left-inverse law $\Phi^{-1}(\Phi(x)) = x$ for $\delta \ge 0$, $p > 0$, and $x \ge 0$. -/
theorem kirchhoffPhiInv_kirchhoffPhi {δ p x : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hx : 0 ≤ x) :
    kirchhoffPhiInv δ p (kirchhoffPhi δ p x) = x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [kirchhoffPhi_zero hp, kirchhoffPhiInv_zero]
  · have hz_pos : 0 < kirchhoffPhi δ p x := by
      rw [← kirchhoffPhi_zero (δ := δ) hp]
      exact strictMonoOn_kirchhoffPhi hδ hp (le_rfl : (0 : ℝ) ≤ 0) hx hx_pos
    have hcond : 0 ≤ δ ∧ 0 < p ∧ 0 < kirchhoffPhi δ p x := ⟨hδ, hp, hz_pos⟩
    rw [kirchhoffPhiInv_def]; split_ifs
    have hset : {y : ℝ | 0 ≤ y ∧ kirchhoffPhi δ p x ≤ kirchhoffPhi δ p y} = Set.Ici x := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      exact ⟨fun ⟨hy, hle⟩ ↦ (strictMonoOn_kirchhoffPhi hδ hp).le_iff_le hx hy |>.mp hle,
        fun hxy ↦ ⟨hx.trans hxy,
          (strictMonoOn_kirchhoffPhi hδ hp).monotoneOn hx (hx.trans hxy) hxy⟩⟩
    rw [hset, csInf_Ici]

/-- Right-inverse law $\Phi(\Phi^{-1}(z)) = z$ for $\delta \ge 0$, $p > 0$, and $z \ge 0$. -/
theorem kirchhoffPhi_kirchhoffPhiInv {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 ≤ z) :
    kirchhoffPhi δ p (kirchhoffPhiInv δ p z) = z := by
  obtain ⟨x, hx, rfl⟩ := exists_kirchhoffPhi_eq hδ hp hz
  rw [kirchhoffPhiInv_kirchhoffPhi hδ hp hx.1]
/-- Equivalence $\Phi(x) = z \leftrightarrow x = \Phi^{-1}(z)$ on $[0, \infty)$ for $\delta \ge 0$
and $p > 0$. -/
theorem kirchhoffPhi_eq_iff {δ p x z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    kirchhoffPhi δ p x = z ↔ x = kirchhoffPhiInv δ p z :=
  ⟨fun h ↦ h ▸ (kirchhoffPhiInv_kirchhoffPhi hδ hp hx).symm,
    fun h ↦ h ▸ kirchhoffPhi_kirchhoffPhiInv hδ hp hz⟩
/-- Evaluation $\Phi^{-1}(1 + \delta / (p + 1)) = 1$ for $\delta \ge 0$ and $p > 0$. -/
theorem kirchhoffPhiInv_one_add {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    kirchhoffPhiInv δ p (1 + δ / (p + 1)) = 1 := by
  rw [← kirchhoffPhi_one δ p, kirchhoffPhiInv_kirchhoffPhi hδ hp zero_le_one]
/-- Strict monotonicity of `kirchhoffPhiInv` on $[0, \infty)$ for $\delta \ge 0$ and $p > 0$. -/
theorem strictMonoOn_kirchhoffPhiInv {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    StrictMonoOn (kirchhoffPhiInv δ p) (Set.Ici 0) := by
  intro a ha b hb hab; by_contra! hle
  have hmono := (strictMonoOn_kirchhoffPhi hδ hp).monotoneOn
    (kirchhoffPhiInv_nonneg δ p b) (kirchhoffPhiInv_nonneg δ p a) hle
  rw [kirchhoffPhi_kirchhoffPhiInv hδ hp hb, kirchhoffPhi_kirchhoffPhiInv hδ hp ha] at hmono
  linarith
/-- Global monotonicity of `kirchhoffPhiInv` on $\mathbb{R}$ for $\delta \ge 0$ and $p > 0$. -/
theorem monotone_kirchhoffPhiInv {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    Monotone (kirchhoffPhiInv δ p) := by
  intro a b hab; by_cases ha : 0 ≤ a
  · exact (strictMonoOn_kirchhoffPhiInv hδ hp).monotoneOn ha (ha.trans hab) hab
  · rw [kirchhoffPhiInv_of_nonpos (le_of_not_ge ha)]; exact kirchhoffPhiInv_nonneg δ p b
/-- Positivity characterization $\Phi^{-1}(z) > 0 \leftrightarrow z > 0$ for $\delta \ge 0$,
$p > 0$. -/
theorem kirchhoffPhiInv_pos_iff {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    0 < kirchhoffPhiInv δ p z ↔ 0 < z := by
  by_cases hz : 0 < z
  · refine ⟨fun _ ↦ hz, fun _ ↦ ?_⟩
    rw [← kirchhoffPhiInv_zero δ p]
    exact strictMonoOn_kirchhoffPhiInv hδ hp (le_rfl : (0 : ℝ) ≤ 0) hz.le hz
  · rw [kirchhoffPhiInv_of_nonpos (not_lt.mp hz)]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hz⟩
/-- Upper-bound characterization $\Phi^{-1}(z) \le 1 \leftrightarrow z \le 1 + \delta / (p + 1)$
for $\delta \ge 0$ and $p > 0$. -/
theorem kirchhoffPhiInv_le_one_iff {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    kirchhoffPhiInv δ p z ≤ 1 ↔ z ≤ 1 + δ / (p + 1) := by
  have h1_pos : 0 ≤ 1 + δ / (p + 1) := by
    have : 0 ≤ δ / (p + 1) := div_nonneg hδ (by positivity); linarith
  by_cases hz : 0 ≤ z
  · conv_lhs => rw [← kirchhoffPhiInv_one_add hδ hp]
    exact (strictMonoOn_kirchhoffPhiInv hδ hp).le_iff_le hz h1_pos
  · rw [kirchhoffPhiInv_of_nonpos (le_of_not_ge hz)]
    exact ⟨fun _ ↦ (le_of_not_ge hz).trans h1_pos, fun _ ↦ zero_le_one⟩
/-- Strict upper-bound characterization
$\Phi^{-1}(z) < 1 \leftrightarrow z < 1 + \delta / (p + 1)$ for $\delta \ge 0$ and $p > 0$. -/
theorem kirchhoffPhiInv_lt_one_iff {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    kirchhoffPhiInv δ p z < 1 ↔ z < 1 + δ / (p + 1) := by
  have h1_pos : 0 ≤ 1 + δ / (p + 1) := by
    have : 0 ≤ δ / (p + 1) := div_nonneg hδ (by positivity); linarith
  by_cases hz : 0 ≤ z
  · conv_lhs => rw [← kirchhoffPhiInv_one_add hδ hp]
    exact (strictMonoOn_kirchhoffPhiInv hδ hp).lt_iff_lt hz h1_pos
  · rw [kirchhoffPhiInv_of_nonpos (le_of_not_ge hz)]
    exact ⟨fun _ ↦ (lt_of_not_ge hz).trans_le h1_pos, fun _ ↦ zero_lt_one⟩

/-- Continuity of `kirchhoffPhiInv` on $[0, \infty)$ for $\delta \ge 0$ and $p > 0$. -/
theorem continuousOn_kirchhoffPhiInv {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    ContinuousOn (kirchhoffPhiInv δ p) (Set.Ici 0) := by
  have himg : kirchhoffPhi δ p '' Set.Ici 0 = Set.Ici 0 := by
    ext z; simp only [Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx.trans (le_kirchhoffPhi hδ hp hx),
      fun hz ↦ ⟨kirchhoffPhiInv δ p z, kirchhoffPhiInv_nonneg δ p z,
        kirchhoffPhi_kirchhoffPhiInv hδ hp hz⟩⟩
  let e : Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) :=
    ((strictMonoOn_kirchhoffPhi hδ hp).orderIso (kirchhoffPhi δ p) (Set.Ici 0)).trans
      (Set.orderIsoOfEq _ _ himg)
  rw [continuousOn_iff_continuous_domRestrict]
  have hcongr : Set.domRestrict (Set.Ici 0) (kirchhoffPhiInv δ p) = fun y ↦ (e.symm y : ℝ) := by
    ext ⟨z, hz⟩
    have hsymm := e.symm_apply_apply ⟨kirchhoffPhiInv δ p z, kirchhoffPhiInv_nonneg δ p z⟩
    have htarget : e ⟨kirchhoffPhiInv δ p z, kirchhoffPhiInv_nonneg δ p z⟩ = ⟨z, hz⟩ :=
      Subtype.ext (kirchhoffPhi_kirchhoffPhiInv hδ hp hz)
    rw [htarget] at hsymm; exact congrArg Subtype.val hsymm.symm
  rw [hcongr]; exact continuous_subtype_val.comp e.symm.continuous

/-- Global continuity of `kirchhoffPhiInv` on $\mathbb{R}$ for $\delta \ge 0$ and $p > 0$. -/
theorem continuous_kirchhoffPhiInv {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    Continuous (kirchhoffPhiInv δ p) := by
  have hle : ContinuousOn (kirchhoffPhiInv δ p) (Set.Iic 0) :=
    continuousOn_const.congr fun z hz ↦ kirchhoffPhiInv_of_nonpos hz
  have hge := continuousOn_kirchhoffPhiInv hδ hp
  rw [continuous_iff_continuousAt]; intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact hle.continuousAt (Iic_mem_nhds hz)
  · exact continuousAt_iff_continuous_left_right.mpr
      ⟨hle.continuousWithinAt (le_rfl : (0 : ℝ) ≤ 0), hge.continuousWithinAt (le_rfl : (0 : ℝ) ≤ 0)⟩
  · exact hge.continuousAt (Ici_mem_nhds hz)

/-- One-sided derivative of `kirchhoffPhiInv` on $[0, \infty)$ for $\delta \ge 0$, $p > 0$, and
$z \ge 0$: $(\Phi^{-1})'(z) = (1 + \delta \Phi^{-1}(z)^p)^{-1}$. -/
theorem hasDerivWithinAt_kirchhoffPhiInv {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 ≤ z) :
    HasDerivWithinAt (kirchhoffPhiInv δ p) ((1 + δ * kirchhoffPhiInv δ p z ^ p)⁻¹)
      (Set.Ici 0) z := by
  set x := kirchhoffPhiInv δ p z
  have hf'_pos : 0 < 1 + δ * x ^ p := by
    linarith [mul_nonneg hδ (Real.rpow_nonneg (kirchhoffPhiInv_nonneg δ p z) p)]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hf'_pos.ne')
  have hf : HasFDerivWithinAt (kirchhoffPhi δ p) (e : ℝ →L[ℝ] ℝ) (Set.Ici 0) x :=
    ((hasDerivAt_kirchhoffPhi hp).hasFDerivAt_equiv hf'_pos.ne').hasFDerivWithinAt
  have hg_tendsto : Tendsto (kirchhoffPhiInv δ p) (𝓝[Set.Ici 0] z) (𝓝[Set.Ici 0] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousOn_kirchhoffPhiInv hδ hp z hz).tendsto)
      (Eventually.of_forall fun y ↦ kirchhoffPhiInv_nonneg δ p y)
  have hfg : ∀ᶠ y in 𝓝[Set.Ici 0] z, kirchhoffPhi δ p (kirchhoffPhiInv δ p y) = y :=
    eventually_nhdsWithin_of_forall fun y hy ↦ kirchhoffPhi_kirchhoffPhiInv hδ hp hy
  simpa [e] using (hf.of_local_left_inverse hg_tendsto hz hfg).hasDerivWithinAt

/-- Strict derivative of `kirchhoffPhiInv` at $z > 0$ when $\delta \ge 0$ and $p > 0$. -/
theorem hasStrictDerivAt_kirchhoffPhiInv {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 < z) :
    HasStrictDerivAt (kirchhoffPhiInv δ p) ((1 + δ * kirchhoffPhiInv δ p z ^ p)⁻¹) z := by
  have hf'_pos : 0 < 1 + δ * kirchhoffPhiInv δ p z ^ p := by
    linarith [mul_nonneg hδ (Real.rpow_nonneg (kirchhoffPhiInv_nonneg δ p z) p)]
  refine (hasStrictDerivAt_kirchhoffPhi hp).of_local_left_inverse
    (continuous_kirchhoffPhiInv hδ hp).continuousAt hf'_pos.ne' ?_
  filter_upwards [Ici_mem_nhds hz] with y hy using kirchhoffPhi_kirchhoffPhiInv hδ hp hy

/-- Two-sided derivative of `kirchhoffPhiInv` at $z > 0$ for $\delta \ge 0$ and $p > 0$. -/
theorem hasDerivAt_kirchhoffPhiInv {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 < z) :
    HasDerivAt (kirchhoffPhiInv δ p) ((1 + δ * kirchhoffPhiInv δ p z ^ p)⁻¹) z :=
  (hasStrictDerivAt_kirchhoffPhiInv hδ hp hz).hasDerivAt

/-- $C^1$ regularity of `kirchhoffPhiInv` on $[0, \infty)$ for $\delta \ge 0$ and $p > 0$. -/
theorem contDiffOn_one_kirchhoffPhiInv {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    ContDiffOn ℝ 1 (kirchhoffPhiInv δ p) (Set.Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun z hz ↦ (hasDerivWithinAt_kirchhoffPhiInv hδ hp hz).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ (fun z hz ↦
    (hasDerivWithinAt_kirchhoffPhiInv hδ hp hz).derivWithin (uniqueDiffOn_Ici 0 z hz))
  have hpow : ContinuousOn (fun z ↦ kirchhoffPhiInv δ p z ^ p) (Set.Ici 0) :=
    (continuousOn_kirchhoffPhiInv hδ hp).rpow_const fun _ _ ↦ Or.inr hp.le
  refine ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul hpow)) fun z _ ↦ ?_
  dsimp; linarith [mul_nonneg hδ (Real.rpow_nonneg (kirchhoffPhiInv_nonneg δ p z) p)]

/-- Smoothness `ContDiffOn ℝ ∞` of `kirchhoffPhiInv` on $(0, \infty)$ for $\delta \ge 0$,
$p > 0$. -/
theorem contDiffOn_infty_kirchhoffPhiInv_Ioi {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    ContDiffOn ℝ ∞ (kirchhoffPhiInv δ p) (Set.Ioi 0) := by
  rw [contDiffOn_infty]; intro n; induction n with
  | zero =>
    exact contDiffOn_zero.mpr ((continuousOn_kirchhoffPhiInv hδ hp).mono Set.Ioi_subset_Ici_self)
  | succ k ih =>
    push_cast; rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz ↦
      (hasDerivAt_kirchhoffPhiInv hδ hp hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun z hz ↦ (hasDerivAt_kirchhoffPhiInv hδ hp hz).deriv)
    have hpow : ContDiffOn ℝ k (fun z ↦ kirchhoffPhiInv δ p z ^ p) (Set.Ioi 0) :=
      ih.rpow_const_of_ne fun z hz ↦ ((kirchhoffPhiInv_pos_iff hδ hp).mpr hz).ne'
    refine ContDiffOn.inv (contDiffOn_const.add (contDiffOn_const.mul hpow)) fun z _ ↦ ?_
    dsimp; linarith [mul_nonneg hδ (Real.rpow_nonneg (kirchhoffPhiInv_nonneg δ p z) p)]

/-- Pointwise $C^\infty$ smoothness of `kirchhoffPhiInv` at every $z > 0$ for $\delta \ge 0$ and
$p > 0$. -/
theorem contDiffAt_kirchhoffPhiInv {δ p z : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hz : 0 < z) :
    ContDiffAt ℝ ∞ (kirchhoffPhiInv δ p) z :=
  (contDiffOn_infty_kirchhoffPhiInv_Ioi hδ hp).contDiffAt (Ioi_mem_nhds hz)

/-- Smoothness `ContDiffOn ℝ ∞` of `kirchhoffPhiInv` up to the boundary $[0, \infty)$ when $p = m$
is a positive natural number and $\delta \ge 0$. -/
theorem contDiffOn_infty_kirchhoffPhiInv_nat {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (kirchhoffPhiInv δ (m : ℝ)) (Set.Ici 0) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [contDiffOn_infty]; intro n; induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_kirchhoffPhiInv hδ hp)
  | succ k ih =>
    push_cast; rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun z hz ↦ (hasDerivWithinAt_kirchhoffPhiInv hδ hp hz).differentiableWithinAt,
      by simp, ?_⟩
    have hder : Set.EqOn (derivWithin (kirchhoffPhiInv δ (m : ℝ)) (Set.Ici 0))
        (fun z ↦ (1 + δ * kirchhoffPhiInv δ (m : ℝ) z ^ m)⁻¹) (Set.Ici 0) := fun z hz ↦ by
      rw [(hasDerivWithinAt_kirchhoffPhiInv hδ hp hz).derivWithin (uniqueDiffOn_Ici 0 z hz),
        Real.rpow_natCast]
    refine ContDiffOn.congr ?_ hder
    refine ContDiffOn.inv (contDiffOn_const.add (contDiffOn_const.mul (ih.pow m))) fun z _ ↦ ?_
    dsimp; linarith [mul_nonneg hδ (pow_nonneg (kirchhoffPhiInv_nonneg δ (m : ℝ) z) m)]

/-- Closed-form quadratic inverse at $p = 1$ for $\delta > 0$ and $z \ge 0$:
$\Phi^{-1}(z) = \frac{\sqrt{1 + 2 \delta z} - 1}{\delta}$. -/
theorem kirchhoffPhiInv_one_eq_sqrt {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) :
    kirchhoffPhiInv δ 1 z = (Real.sqrt (1 + 2 * δ * z) - 1) / δ := by
  set x := (Real.sqrt (1 + 2 * δ * z) - 1) / δ
  have hrad : 1 ≤ 1 + 2 * δ * z := by linarith [mul_nonneg hδ.le hz]
  have hx : 0 ≤ x := by
    have h1 : 1 ≤ Real.sqrt (1 + 2 * δ * z) := by simpa using Real.sqrt_le_sqrt hrad
    exact div_nonneg (by linarith) hδ.le
  symm; rw [← kirchhoffPhi_eq_iff hδ.le zero_lt_one hx hz, kirchhoffPhi_def]
  have hpow : x ^ ((1 : ℝ) + 1) = x ^ 2 := by norm_num
  rw [hpow]
  have hsq : Real.sqrt (1 + 2 * δ * z) ^ 2 = 1 + 2 * δ * z := Real.sq_sqrt (by linarith)
  dsimp [x]; field_simp [hδ.ne']; nlinarith

/-! ### 4. Gaussian / error-function integrals and Fubini convolution calculus -/

/-- Global $C^\infty$ smoothness of the error function `TauCeti.Real.erf`. -/
theorem contDiff_erf : ContDiff ℝ ∞ TauCeti.Real.erf := by
  rw [← contDiffOn_univ, contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ]
  refine ⟨TauCeti.Real.differentiable_erf.differentiableOn, ?_⟩
  rw [TauCeti.Real.deriv_erf, contDiffOn_univ]; fun_prop

/-- Gaussian integral from $0$ to $\eta$ in terms of `TauCeti.Real.erf`:
$\int_0^\eta e^{-z^2}\,dz = \frac{\sqrt{\pi}}{2} \mathrm{erf}(\eta)$. -/
theorem integral_exp_neg_sq (η : ℝ) :
    ∫ z in (0 : ℝ)..η, Real.exp (-z ^ 2) = (Real.sqrt Real.pi / 2) * TauCeti.Real.erf η := by
  rw [TauCeti.Real.erf_def]; have : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp

/-- Gaussian integral on $[a, b]$ in terms of `TauCeti.Real.erf`:
$\int_a^b e^{-z^2}\,dz = \frac{\sqrt{\pi}}{2} (\mathrm{erf}(b) - \mathrm{erf}(a))$. -/
theorem integral_exp_neg_sq_interval (a b : ℝ) :
    ∫ z in a..b, Real.exp (-z ^ 2) =
      (Real.sqrt Real.pi / 2) * (TauCeti.Real.erf b - TauCeti.Real.erf a) := by
  have hcont : Continuous (fun z : ℝ ↦ Real.exp (-z ^ 2)) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
  rw [integral_exp_neg_sq, integral_exp_neg_sq] at h; linarith

/-- Antiderivative of `TauCeti.Real.erf` on $[0, x]$:
$\int_0^x \mathrm{erf}(\xi)\,d\xi = x\,\mathrm{erf}(x) + \frac{e^{-x^2} - 1}{\sqrt{\pi}}$. -/
theorem integral_erf (x : ℝ) :
    ∫ ξ in (0 : ℝ)..x, TauCeti.Real.erf ξ =
      x * TauCeti.Real.erf x + (Real.exp (-x ^ 2) - 1) / Real.sqrt Real.pi := by
  let F : ℝ → ℝ := fun ξ ↦
    ξ * TauCeti.Real.erf ξ + (Real.exp (-ξ ^ 2) - 1) / Real.sqrt Real.pi
  have hderiv : ∀ ξ ∈ Set.uIcc 0 x, HasDerivAt F (TauCeti.Real.erf ξ) ξ := by
    intro ξ _
    have h1 := (hasDerivAt_id ξ).mul (TauCeti.Real.hasDerivAt_erf ξ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Real.exp (-ξ ^ 2) * (-(2 * ξ))) ξ := by
      simpa using ((hasDerivAt_pow 2 ξ).neg).exp
    refine (h1.add ((hexp.sub_const 1).div_const (Real.sqrt Real.pi))).congr_deriv ?_
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    dsimp; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (TauCeti.Real.continuous_erf.intervalIntegrable 0 x)]
  simp [F]

/-- Fubini identity equating the error-function convolution of an integrable function $g$ on
$[0, \eta]$ ($\eta \ge 0$) with the Gaussian-weighted iterated primitive:
$\frac{\sqrt{\pi}}{2} \int_0^\eta g(\xi) (\mathrm{erf}(\eta) - \mathrm{erf}(\xi))\,d\xi =
\int_0^\eta e^{-z^2} \left(\int_0^z g(\xi)\,d\xi\right) dz$. -/
theorem erf_fubini_identity {g : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 η) :
    (Real.sqrt Real.pi / 2) *
      (∫ ξ in (0 : ℝ)..η, g ξ * (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) =
    ∫ z in (0 : ℝ)..η, Real.exp (-z ^ 2) * (∫ ξ in (0 : ℝ)..z, g ξ) := by
  let I := Set.Ioc (0 : ℝ) η
  let μ := MeasureTheory.volume.restrict I
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let k : ℝ → ℝ → ℝ := fun z ξ ↦ T.indicator (fun p ↦ Real.exp (-p.1 ^ 2) * g p.2) (z, ξ)
  have hT_meas : MeasurableSet T := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hexp_int : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2)) μ :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2)).integrableOn_Ioc
      (μ := MeasureTheory.volume)
  have hg_int : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hη).mp hg
  have hK_int : Integrable (Function.uncurry k) (μ.prod μ) :=
    (hexp_int.mul_prod hg_int).indicator hT_meas
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ ξ, (∫ z, k z ξ ∂μ) ∂μ) =
      (Real.sqrt Real.pi / 2) *
        (∫ ξ in (0 : ℝ)..η, g ξ * (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) := by
    rw [intervalIntegral.integral_of_le hη, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    have hind : ∀ z, k z ξ = (Set.Ioi ξ).indicator (fun z ↦ Real.exp (-z ^ 2) * g ξ) z :=
      fun z ↦ by simp only [k, T, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
    simp_rw [hind]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hset : Set.Ioi ξ ∩ I = Set.Ioc ξ η := by
      ext z; simp only [I, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hξ.1.trans h1, h2⟩⟩
    rw [hset]; simp_rw [mul_comm (Real.exp (-_ ^ 2)) (g ξ)]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hξ.2,
      integral_exp_neg_sq_interval]; ring
  have hrhs : (∫ z, (∫ ξ, k z ξ ∂μ) ∂μ) =
      ∫ z in (0 : ℝ)..η, Real.exp (-z ^ 2) * (∫ ξ in (0 : ℝ)..z, g ξ) := by
    rw [intervalIntegral.integral_of_le hη]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have hind : ∀ ξ, k z ξ = (Set.Iio z).indicator (fun ξ ↦ Real.exp (-z ^ 2) * g ξ) ξ :=
      fun ξ ↦ by simp only [k, T, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio]
    simp_rw [hind]
    rw [MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hset : Set.Iio z ∩ I = Set.Ioo 0 z := by
      ext ξ; simp only [I, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hz.2⟩⟩
    rw [hset, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.1.le]
  rw [← hlhs, ← hrhs, hswap]

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) :
    ContinuousOn (fun z ↦ ∫ ξ in (0 : ℝ)..z, g ξ) (Set.Icc 0 lam) := by
  have hint : IntegrableOn g (Set.uIcc 0 lam) MeasureTheory.volume := by
    rw [Set.uIcc_of_le hlam, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam).mp hg
  simpa only [Set.uIcc_of_le hlam] using intervalIntegral.continuousOn_primitive_interval hint

private lemma intervalIntegrable_sub_Icc {g : ℝ → ℝ} {lam η : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) (hη : η ∈ Set.Icc 0 lam) :
    IntervalIntegrable g MeasureTheory.volume 0 η :=
  hg.mono_set (by
    rw [Set.uIcc_of_le hη.1, Set.uIcc_of_le (hη.1.trans hη.2)]
    exact Set.Icc_subset_Icc_right hη.2)

private lemma erf_conv_eq_primitive {g : ℝ → ℝ} {lam : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    ∫ ξ in (0 : ℝ)..η, g ξ * (TauCeti.Real.erf η - TauCeti.Real.erf ξ) =
      ∫ z in (0 : ℝ)..η, (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) *
        (∫ ξ in (0 : ℝ)..z, g ξ) := by
  have hfub := erf_fubini_identity hη.1 (intervalIntegrable_sub_Icc hg hη)
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  simp_rw [mul_assoc (2 / Real.sqrt Real.pi)]
  rw [intervalIntegral.integral_const_mul, ← hfub]; field_simp

/-- One-sided derivative on $[0, \lambda]$ of the error-function convolution
$u \mapsto \int_0^u g(\xi) (\mathrm{erf}(u) - \mathrm{erf}(\xi))\,d\xi$ for any integrable $g$. -/
theorem hasDerivWithinAt_erf_conv {g : ℝ → ℝ} {lam η : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) (hη : η ∈ Set.Icc 0 lam) :
    HasDerivWithinAt
      (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ * (TauCeti.Real.erf u - TauCeti.Real.erf ξ))
      ((2 / Real.sqrt Real.pi) * Real.exp (-η ^ 2) * ∫ ξ in (0 : ℝ)..η, g ξ)
      (Set.Icc 0 lam) η := by
  let w : ℝ → ℝ := fun z ↦
    (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * ∫ ξ in (0 : ℝ)..z, g ξ
  have hw_cont : ContinuousOn w (Set.Icc 0 lam) :=
    ((by fun_prop : Continuous fun z : ℝ ↦
      (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2)).continuousOn).mul
      (continuousOn_primitive_Icc (hη.1.trans hη.2) hg)
  have hw_int : IntervalIntegrable w MeasureTheory.volume 0 η :=
    (hw_cont.mono (Set.Icc_subset_Icc_right hη.2)).intervalIntegrable_of_Icc hη.1
  have hw_meas : StronglyMeasurableAtFilter w (𝓝[Set.Icc 0 lam] η) :=
    hw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc η
  let _ : Fact (η ∈ Set.Icc 0 lam) := ⟨hη⟩
  have hprim_deriv : HasDerivWithinAt (fun u ↦ ∫ z in (0 : ℝ)..u, w z) (w η) (Set.Icc 0 lam) η :=
    intervalIntegral.integral_hasDerivWithinAt_right hw_int hw_meas (hw_cont η hη)
  exact hprim_deriv.congr (fun u hu ↦ erf_conv_eq_primitive hg hu) (erf_conv_eq_primitive hg hη)

/-- Strict interior derivative on $(0, \lambda)$ of the error-function convolution
$u \mapsto \int_0^u g(\xi) (\mathrm{erf}(u) - \mathrm{erf}(\xi))\,d\xi$ for any integrable $g$. -/
theorem hasStrictDerivAt_erf_conv {g : ℝ → ℝ} {lam η : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) (hη : η ∈ Set.Ioo 0 lam) :
    HasStrictDerivAt
      (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ * (TauCeti.Real.erf u - TauCeti.Real.erf ξ))
      ((2 / Real.sqrt Real.pi) * Real.exp (-η ^ 2) * ∫ ξ in (0 : ℝ)..η, g ξ) η := by
  have hlam : 0 ≤ lam := (hη.1.trans hη.2).le
  let w : ℝ → ℝ := fun z ↦
    (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * ∫ ξ in (0 : ℝ)..z, g ξ
  have hw_cont : ContinuousOn w (Set.Icc 0 lam) :=
    ((by fun_prop : Continuous fun z : ℝ ↦
      (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2)).continuousOn).mul
      (continuousOn_primitive_Icc hlam hg)
  have hw_int : IntervalIntegrable w MeasureTheory.volume 0 η :=
    (hw_cont.mono (Set.Icc_subset_Icc_right hη.2.le)).intervalIntegrable_of_Icc hη.1.le
  have hw_int_on : IntegrableOn w (Set.Ioc 0 lam) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam).mp (hw_cont.intervalIntegrable_of_Icc hlam)
  have hw_meas : StronglyMeasurableAtFilter w (𝓝 η) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hw_int_on.aestronglyMeasurable
      (Ioc_mem_nhds hη.1 hη.2)
  have hprim_deriv : HasStrictDerivAt (fun u ↦ ∫ z in (0 : ℝ)..u, w z) (w η) η :=
    intervalIntegral.integral_hasStrictDerivAt_right hw_int hw_meas
      (hw_cont.continuousAt (Icc_mem_nhds hη.1 hη.2))
  refine hprim_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hη.1 hη.2] with u hu using (erf_conv_eq_primitive hg hu).symm

/-- $C^1$ regularity on $[0, \lambda]$ ($\lambda > 0$) of the error-function convolution of any
integrable $g$. -/
theorem contDiffOn_one_erf_conv {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) :
    ContDiffOn ℝ 1
      (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ * (TauCeti.Real.erf u - TauCeti.Real.erf ξ))
      (Set.Icc 0 lam) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlam)]
  refine ⟨fun η hη ↦ (hasDerivWithinAt_erf_conv hg hη).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ (fun η hη ↦
    (hasDerivWithinAt_erf_conv hg hη).derivWithin (uniqueDiffOn_Icc hlam η hη))
  exact ((by fun_prop : Continuous fun η : ℝ ↦
    (2 / Real.sqrt Real.pi) * Real.exp (-η ^ 2)).continuousOn).mul
    (continuousOn_primitive_Icc hlam.le hg)

private lemma contDiffOn_infty_primitive_Icc {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 lam)) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (Set.Icc 0 lam) := by
  have hg_deriv : ∀ η ∈ Set.Icc 0 lam,
      HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g η) (Set.Icc 0 lam) η := by
    intro η hη
    have hint : IntervalIntegrable g MeasureTheory.volume 0 η :=
      (hg.continuousOn.mono (Set.Icc_subset_Icc_right hη.2)).intervalIntegrable_of_Icc hη.1
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Icc 0 lam] η) :=
      hg.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc η
    let _ : Fact (η ∈ Set.Icc 0 lam) := ⟨hη⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hg.continuousOn η hη)
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hlam)]
  exact ⟨fun η hη ↦ (hg_deriv η hη).differentiableWithinAt,
    hg.congr fun η hη ↦ (hg_deriv η hη).derivWithin (uniqueDiffOn_Icc hlam η hη)⟩

/-- $C^\infty$ regularity on $[0, \lambda]$ ($\lambda > 0$) of the error-function convolution when
$g \in C^\infty([0, \lambda])$. -/
theorem contDiffOn_infty_erf_conv {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 lam)) :
    ContDiffOn ℝ ∞
      (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ * (TauCeti.Real.erf u - TauCeti.Real.erf ξ))
      (Set.Icc 0 lam) := by
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 lam :=
    hg.continuousOn.intervalIntegrable_of_Icc hlam.le
  have hw : ContDiffOn ℝ ∞
      (fun z ↦ (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * ∫ ξ in (0 : ℝ)..z, g ξ)
      (Set.Icc 0 lam) :=
    ((by fun_prop : ContDiff ℝ ∞ fun z : ℝ ↦
      (2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2)).contDiffOn).mul
      (contDiffOn_infty_primitive_Icc hlam hg)
  exact (contDiffOn_infty_primitive_Icc hlam hw).congr fun u hu ↦ erf_conv_eq_primitive hg_int hu

/-! ### 5. General integrating-factor and Kirchhoff integral-equation reduction -/

private lemma integral_sub_erf_eq {g : ℝ → ℝ} {lam : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 lam) :
    (∫ ξ in (0 : ℝ)..lam, g ξ * (TauCeti.Real.erf lam - TauCeti.Real.erf ξ)) =
      TauCeti.Real.erf lam * (∫ ξ in (0 : ℝ)..lam, g ξ) -
        ∫ ξ in (0 : ℝ)..lam, g ξ * TauCeti.Real.erf ξ := by
  have hint_erf : IntervalIntegrable (fun ξ ↦ g ξ * TauCeti.Real.erf ξ)
      MeasureTheory.volume 0 lam := by
    simpa [mul_comm] using hg.continuousOn_mul TauCeti.Real.continuous_erf.continuousOn
  have heq : (fun ξ ↦ g ξ * (TauCeti.Real.erf lam - TauCeti.Real.erf ξ)) =
      fun ξ ↦ TauCeti.Real.erf lam * g ξ - g ξ * TauCeti.Real.erf ξ := by ext ξ; ring
  rw [heq, intervalIntegral.integral_sub (hg.const_mul _) hint_erf,
    intervalIntegral.integral_const_mul]

private lemma sub_eq_integral_of_hasDerivAt_Ioo {F f : ℝ → ℝ} {lam η : ℝ}
    (hF : ContinuousOn F (Set.Icc 0 lam)) (hη : η ∈ Set.Icc 0 lam)
    (hint : IntervalIntegrable f MeasureTheory.volume 0 η)
    (hderiv : ∀ ξ ∈ Set.Ioo 0 η, HasDerivAt F (f ξ) ξ) :
    F η - F 0 = ∫ ξ in (0 : ℝ)..η, f ξ := by
  rcases eq_or_lt_of_le hη.1 with rfl | hη_pos
  · simp
  · symm
    have hsub := hF.mono (Set.Icc_subset_Icc_right hη.2)
    have hleft : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hη_pos]
      exact (hsub 0 (left_mem_Icc.mpr hη_pos.le)).mono Set.Ioo_subset_Icc_self
    have hright : Tendsto F (𝓝[<] η) (𝓝 (F η)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hη_pos]
      exact (hsub η (right_mem_Icc.mpr hη_pos.le)).mono Set.Ioo_subset_Icc_self
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hη_pos hderiv hint hleft hright

namespace IsReducedStefanODESol

variable {δ p Ste lam : ℝ} {rhs y : ℝ → ℝ}

/-- First-integral identity on $[0, \lambda]$ obtained by multiplying $2 \eta v + v' = \mathrm{rhs}$
by $e^{\eta^2}$:
$(1 + \delta y(\eta)^p) y'(\eta) = e^{-\eta^2} \left((1 + \delta) y'(0) +
\int_0^\eta \mathrm{rhs}(\xi) e^{\xi^2}\,d\xi\right)$. -/
theorem flux_eq_of_derivWithin_zero (h : IsReducedStefanODESol δ p Ste lam rhs y) (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    (1 + δ * y η ^ p) * derivWithin y (Set.Icc 0 lam) η =
      Real.exp (-η ^ 2) *
        ((1 + δ) * derivWithin y (Set.Icc 0 lam) 0 +
          ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2)) := by
  let F : ℝ → ℝ := fun z ↦
    Real.exp (z ^ 2) * ((1 + δ * y z ^ p) * derivWithin y (Set.Icc 0 lam) z)
  have hF0 : F 0 = (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 := by simp [F, h.eval_zero]
  have hF_cont : ContinuousOn F (Set.Icc 0 lam) :=
    ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).continuousOn).mul
      ((continuousOn_const.add (continuousOn_const.mul
        (h.contDiffOn.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le))).mul
        (h.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc h.lam_pos) le_rfl))
  have hF_diff := sub_eq_integral_of_hasDerivAt_Ioo hF_cont hη
    (intervalIntegrable_sub_Icc hint hη) fun ξ hξ ↦ by
      have hξ_lam : ξ ∈ Set.Ioo 0 lam := ⟨hξ.1, hξ.2.trans_le hη.2⟩
      have hflux_eq :
          (fun z ↦ (1 + δ * y z ^ p) * derivWithin y (Set.Icc 0 lam) z) =ᶠ[𝓝 ξ]
          reducedFlux δ p y := by
        filter_upwards [Ioo_mem_nhds hξ_lam.1 hξ_lam.2] with z hz
        rw [reducedFlux_def, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
      have hv := (h.differentiableAt_reducedFlux hξ_lam).hasDerivAt.congr_of_eventuallyEq hflux_eq
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 2)) (Real.exp (ξ ^ 2) * (2 * ξ)) ξ := by
        simpa using (hasDerivAt_pow 2 ξ).exp
      refine (hexp.mul hv).congr_deriv ?_
      have hpt : (1 + δ * y ξ ^ p) * derivWithin y (Set.Icc 0 lam) ξ = reducedFlux δ p y ξ :=
        hflux_eq.self_of_nhds
      rw [hpt, ← h.ode hξ_lam]; ring
  have hFη : F η = (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 +
      ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) := by linarith [hF_diff, hF0]
  calc
    (1 + δ * y η ^ p) * derivWithin y (Set.Icc 0 lam) η
      = Real.exp (-η ^ 2) * F η := by simp [F, ← mul_assoc, ← Real.exp_add]
    _ = Real.exp (-η ^ 2) * ((1 + δ) * derivWithin y (Set.Icc 0 lam) 0 +
          ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2)) := by rw [hFη]

/-- Relation between the initial slope $y'(0)$ and the interface parameter $\lambda$:
$(1 + \delta) y'(0) = -\frac{2\lambda}{\mathrm{Ste}} e^{\lambda^2} -
\int_0^\lambda \mathrm{rhs}(\xi) e^{\xi^2}\,d\xi$. -/
theorem one_add_mul_derivWithin_zero (h : IsReducedStefanODESol δ p Ste lam rhs y) (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 =
      -(2 * lam / Ste) * Real.exp (lam ^ 2) -
        ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2) := by
  have hflux := h.flux_eq_of_derivWithin_zero hp hint (right_mem_Icc.mpr h.lam_pos.le)
  rw [h.eval_lam, Real.zero_rpow hp.ne', mul_zero, add_zero, one_mul, h.derivWithin_lam] at hflux
  have hmul := congrArg (fun u ↦ Real.exp (lam ^ 2) * u) hflux
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  linarith

/-- Integrated Kirchhoff identity on $[0, \lambda]$ expressed in terms of $y'(0)$. -/
theorem kirchhoffPhi_eq_of_derivWithin_zero (h : IsReducedStefanODESol δ p Ste lam rhs y)
    (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    kirchhoffPhi δ p (y η) = 1 + δ / (p + 1) +
      (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 * (Real.sqrt Real.pi / 2) * TauCeti.Real.erf η +
      (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) *
        (TauCeti.Real.erf η - TauCeti.Real.erf ξ) := by
  let v : ℝ → ℝ := fun z ↦ (1 + δ * y z ^ p) * derivWithin y (Set.Icc 0 lam) z
  have hv_cont : ContinuousOn v (Set.Icc 0 lam) :=
    (continuousOn_const.add (continuousOn_const.mul
      (h.contDiffOn.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le))).mul
      (h.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc h.lam_pos) le_rfl)
  have hphi_cont : ContinuousOn (fun z ↦ kirchhoffPhi δ p (y z)) (Set.Icc 0 lam) :=
    (continuousOn_kirchhoffPhi hp).comp h.contDiffOn.continuousOn fun _ hz ↦ h.nonneg hz
  have hv_int := (hv_cont.mono (Set.Icc_subset_Icc_right hη.2)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hη.1
  have hphi_int := sub_eq_integral_of_hasDerivAt_Ioo hphi_cont hη hv_int fun z hz ↦ by
    have hz_lam : z ∈ Set.Ioo 0 lam := ⟨hz.1, hz.2.trans_le hη.2⟩
    have hy_diff : DifferentiableAt ℝ y z := (h.contDiffOn.differentiableOn one_ne_zero z
      (Set.Ioo_subset_Icc_self hz_lam)).differentiableAt (Icc_mem_nhds hz_lam.1 hz_lam.2)
    refine ((hasDerivAt_kirchhoffPhi (δ := δ) hp).comp z hy_diff.hasDerivAt).congr_deriv ?_
    simp [v, derivWithin_of_mem_nhds (Icc_mem_nhds hz_lam.1 hz_lam.2)]
  have hv_split : ∫ z in (0 : ℝ)..η, v z =
      (1 + δ) * derivWithin y (Set.Icc 0 lam) 0 * (∫ z in (0 : ℝ)..η, Real.exp (-z ^ 2)) +
      ∫ z in (0 : ℝ)..η, Real.exp (-z ^ 2) * (∫ ξ in (0 : ℝ)..z, rhs ξ * Real.exp (ξ ^ 2)) := by
    have heq : Set.EqOn v
        (fun z ↦ ((1 + δ) * derivWithin y (Set.Icc 0 lam) 0) * Real.exp (-z ^ 2) +
          Real.exp (-z ^ 2) * ∫ ξ in (0 : ℝ)..z, rhs ξ * Real.exp (ξ ^ 2)) (Set.uIcc 0 η) := by
      rw [Set.uIcc_of_le hη.1]; intro z hz; dsimp [v]
      rw [h.flux_eq_of_derivWithin_zero hp hint ⟨hz.1, hz.2.trans hη.2⟩]; ring
    have hint1 : IntervalIntegrable
        (fun z ↦ ((1 + δ) * derivWithin y (Set.Icc 0 lam) 0) * Real.exp (-z ^ 2))
        MeasureTheory.volume 0 η :=
      ((by fun_prop : Continuous fun z : ℝ ↦
        ((1 + δ) * derivWithin y (Set.Icc 0 lam) 0) * Real.exp (-z ^ 2))).intervalIntegrable 0 η
    have hint2 : IntervalIntegrable
        (fun z ↦ Real.exp (-z ^ 2) * ∫ ξ in (0 : ℝ)..z, rhs ξ * Real.exp (ξ ^ 2))
        MeasureTheory.volume 0 η :=
      (((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2)).continuousOn.mul
        (continuousOn_primitive_Icc h.lam_pos.le hint)).mono
        (Set.Icc_subset_Icc_right hη.2)).intervalIntegrable_of_Icc hη.1
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
  rw [h.eval_zero, kirchhoffPhi_one, hv_split, integral_exp_neg_sq,
    ← erf_fubini_identity hη.1 (intervalIntegrable_sub_Icc hint hη)] at hphi_int
  linarith

/-- Eliminated Kirchhoff integral equation for $y(\eta)$ on $[0, \lambda]$ after substituting the
boundary slope $y'(0)$. -/
theorem kirchhoffPhi_eq (h : IsReducedStefanODESol δ p Ste lam rhs y) (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    kirchhoffPhi δ p (y η) = 1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) *
      ((2 * lam / Ste) * Real.exp (lam ^ 2) + ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2)) +
      (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) *
        (TauCeti.Real.erf η - TauCeti.Real.erf ξ) := by
  rw [h.kirchhoffPhi_eq_of_derivWithin_zero hp hint hη, h.one_add_mul_derivWithin_zero hp hint]
  ring

/-- Characteristic equation satisfied by the similarity parameter $\lambda > 0$:
$\frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\lambda) e^{\lambda^2} +
\frac{\sqrt{\pi}}{2} \int_0^\lambda \mathrm{rhs}(\xi) e^{\xi^2} \mathrm{erf}(\xi)\,d\xi =
1 + \frac{\delta}{p + 1}$. -/
theorem characteristic_eq (h : IsReducedStefanODESol δ p Ste lam rhs y) (hp : 0 < p)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam) :
    (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf lam * Real.exp (lam ^ 2) +
      (Real.sqrt Real.pi / 2) *
        (∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
      1 + δ / (p + 1) := by
  have hphi := h.kirchhoffPhi_eq hp hint (right_mem_Icc.mpr h.lam_pos.le)
  rw [h.eval_lam, kirchhoffPhi_zero hp, integral_sub_erf_eq hint] at hphi
  ring_nf at hphi ⊢; linarith

end IsReducedStefanODESol

/-- Converse integrating-factor theorem: if $\delta \ge 0$, $p > 0$, $\lambda > 0$,
$y \in C^1([0, \lambda])$ with $y \ge 0$, $\mathrm{rhs}$ is continuous on $(0, \lambda)$ with
$\xi \mapsto \mathrm{rhs}(\xi) e^{\xi^2}$ integrable on $[0, \lambda]$, and $(\lambda, y)$ satisfies
the characteristic and Kirchhoff integral equations, then $y$ solves `IsReducedStefanODESol`. -/
theorem isReducedStefanODESol_of_kirchhoffPhi_eq {δ p Ste lam : ℝ} {rhs y : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hlam : 0 < lam)
    (hy_reg : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) (hy_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ y η)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    (hrhs_cont : ContinuousOn rhs (Set.Ioo 0 lam))
    (hchar : (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf lam * Real.exp (lam ^ 2) +
      (Real.sqrt Real.pi / 2) *
        (∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
      1 + δ / (p + 1))
    (hphi : ∀ η ∈ Set.Icc 0 lam, kirchhoffPhi δ p (y η) =
      1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) *
        ((2 * lam / Ste) * Real.exp (lam ^ 2) + ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2)) +
        (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) *
          (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) :
    IsReducedStefanODESol δ p Ste lam rhs y := by
  let C := (2 * lam / Ste) * Real.exp (lam ^ 2) + ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2)
  let Ψ : ℝ → ℝ := fun η ↦ 1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) * C +
    (Real.sqrt Real.pi / 2) *
      ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf ξ)
  have hy0 : y 0 = 1 := by
    have h0 := hphi 0 (left_mem_Icc.mpr hlam.le)
    simp only [TauCeti.Real.erf_zero, mul_zero, zero_div, zero_mul, sub_zero,
      intervalIntegral.integral_same, add_zero, ← kirchhoffPhi_one δ p] at h0
    have hinv := congrArg (kirchhoffPhiInv δ p) h0
    rwa [kirchhoffPhiInv_kirchhoffPhi hδ hp (hy_nonneg 0 (left_mem_Icc.mpr hlam.le)),
      kirchhoffPhiInv_kirchhoffPhi hδ hp zero_le_one] at hinv
  have hylam : y lam = 0 := by
    have h1 := hphi lam (right_mem_Icc.mpr hlam.le); rw [integral_sub_erf_eq hint] at h1
    have hzero : kirchhoffPhi δ p (y lam) = 0 := by
      rw [kirchhoffPhi_def] at h1 ⊢; ring_nf at h1 hchar ⊢; linarith
    have hinv := congrArg (kirchhoffPhiInv δ p) hzero
    rwa [kirchhoffPhiInv_kirchhoffPhi hδ hp (hy_nonneg lam (right_mem_Icc.mpr hlam.le)),
      kirchhoffPhiInv_zero] at hinv
  have hΨ_deriv : ∀ η ∈ Set.Icc 0 lam, HasDerivWithinAt Ψ
      (Real.exp (-η ^ 2) * (-C + ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2)))
      (Set.Icc 0 lam) η := by
    intro η hη
    have herf : HasDerivWithinAt
        (fun u ↦ 1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf u / 2) * C)
        (-(Real.exp (-η ^ 2) * C)) (Set.Icc 0 lam) η := by
      have h1 := (((TauCeti.Real.hasDerivAt_erf η).const_mul (Real.sqrt Real.pi)).div_const
        2).mul_const C
      refine ((hasDerivAt_const η (1 + δ / (p + 1))).sub h1).hasDerivWithinAt.congr_deriv ?_
      have : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp; ring
    have hconv := (hasDerivWithinAt_erf_conv hint hη).const_mul (Real.sqrt Real.pi / 2)
    refine (herf.add hconv).congr_deriv ?_
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  have hydlam : derivWithin y (Set.Icc 0 lam) lam = -(2 * lam / Ste) := by
    have hlam_mem : lam ∈ Set.Icc 0 lam := right_mem_Icc.mpr hlam.le
    have hlhs_dw := (hasDerivAt_kirchhoffPhi (δ := δ) hp).comp_hasDerivWithinAt lam
      (hy_reg.differentiableOn one_ne_zero lam hlam_mem).hasDerivWithinAt
    have hrhs_dw := (hΨ_deriv lam hlam_mem).congr (fun η hη ↦ hphi η hη) (hphi lam hlam_mem)
    have heq := (uniqueDiffOn_Icc hlam lam hlam_mem).eq_deriv _ hlhs_dw hrhs_dw
    rw [hylam, Real.zero_rpow hp.ne', mul_zero, add_zero, one_mul] at heq
    have hcancel : -C + ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2) =
        -(2 * lam / Ste) * Real.exp (lam ^ 2) := by dsimp [C]; ring
    rw [hcancel, ← mul_assoc] at heq
    have hexp : Real.exp (-lam ^ 2) * -(2 * lam / Ste) * Real.exp (lam ^ 2) =
        -(2 * lam / Ste) * (Real.exp (-lam ^ 2) * Real.exp (lam ^ 2)) := by ring
    rwa [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at heq
  have hflux_eq : ∀ z ∈ Set.Ioo 0 lam, reducedFlux δ p y z =
      Real.exp (-z ^ 2) * (-C + ∫ ξ in (0 : ℝ)..z, rhs ξ * Real.exp (ξ ^ 2)) := by
    intro z hz; have hz_mem : z ∈ Set.Icc 0 lam := Set.Ioo_subset_Icc_self hz
    have hy_diff : DifferentiableAt ℝ y z :=
      (hy_reg.differentiableOn one_ne_zero z hz_mem).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    have hlhs := (hasDerivAt_kirchhoffPhi (δ := δ) hp).comp_hasDerivWithinAt z
      (hy_diff.hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 lam))
    have hrhs := (hΨ_deriv z hz_mem).congr (fun η hη ↦ hphi η hη) (hphi z hz_mem)
    simpa only [reducedFlux_def] using (uniqueDiffOn_Icc hlam z hz_mem).eq_deriv _ hlhs hrhs
  refine ⟨hlam, hy_reg, hy_nonneg, ?_, hy0, hylam, hydlam⟩
  intro η hη; let g : ℝ → ℝ := fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)
  have hg_int_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam.le).mp hint
  have hg_int_η := intervalIntegrable_sub_Icc hint (Set.Ioo_subset_Icc_self hη)
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 η) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg_int_on.aestronglyMeasurable
      (Ioc_mem_nhds hη.1 hη.2)
  have hg_contAt : ContinuousAt g η := (hrhs_cont.continuousAt (Ioo_mem_nhds hη.1 hη.2)).mul
    ((by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (ξ ^ 2)).continuousAt)
  have hprim_deriv : HasDerivAt (fun z ↦ -C + ∫ ξ in (0 : ℝ)..z, g ξ) (g η) η := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hg_int_η hg_meas hg_contAt).const_add
      (-C)
  have hexp_deriv : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2))
      (Real.exp (-η ^ 2) * (-(2 * η))) η := by simpa using ((hasDerivAt_pow 2 η).neg).exp
  have hv_deriv := (hexp_deriv.mul hprim_deriv).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hη.1 hη.2) fun z hz ↦ hflux_eq z hz)
  refine ⟨hv_deriv.differentiableAt, ?_⟩
  rw [hv_deriv.deriv, hflux_eq η hη]; dsimp [g]
  have hexp_cancel : Real.exp (-η ^ 2) * (rhs η * Real.exp (η ^ 2)) = rhs η := by
    rw [show Real.exp (-η ^ 2) * (rhs η * Real.exp (η ^ 2)) =
      rhs η * (Real.exp (-η ^ 2) * Real.exp (η ^ 2)) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith [hexp_cancel]

/-- Bidirectional equivalence between `IsReducedStefanODESol` and the coupled characteristic-root
and Kirchhoff integral equations when $\delta \ge 0$, $p > 0$, $\lambda > 0$,
$y \in C^1([0, \lambda])$ with $y \ge 0$, $\mathrm{rhs}$ is continuous on $(0, \lambda)$, and
$\xi \mapsto \mathrm{rhs}(\xi) e^{\xi^2}$ is integrable on $[0, \lambda]$. -/
theorem isReducedStefanODESol_iff_kirchhoffPhi_eq {δ p Ste lam : ℝ} {rhs y : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hlam : 0 < lam)
    (hy_reg : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) (hy_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ y η)
    (hint : IntervalIntegrable (fun ξ ↦ rhs ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam)
    (hrhs_cont : ContinuousOn rhs (Set.Ioo 0 lam)) :
    IsReducedStefanODESol δ p Ste lam rhs y ↔
      ((Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf lam * Real.exp (lam ^ 2) +
        (Real.sqrt Real.pi / 2) *
          (∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
        1 + δ / (p + 1)) ∧
      (∀ η ∈ Set.Icc 0 lam, kirchhoffPhi δ p (y η) =
        1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) *
          ((2 * lam / Ste) * Real.exp (lam ^ 2) + ∫ ξ in (0 : ℝ)..lam, rhs ξ * Real.exp (ξ ^ 2)) +
          (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η, rhs ξ * Real.exp (ξ ^ 2) *
            (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) :=
  ⟨fun h ↦ ⟨h.characteristic_eq hp hint, fun _ hη ↦ h.kirchhoffPhi_eq hp hint hη⟩,
    fun ⟨hchar, hphi⟩ ↦ isReducedStefanODESol_of_kirchhoffPhi_eq hδ hp hlam hy_reg hy_nonneg hint
      hrhs_cont hchar hphi⟩

end Papers.arxiv_2201_04436.PDE

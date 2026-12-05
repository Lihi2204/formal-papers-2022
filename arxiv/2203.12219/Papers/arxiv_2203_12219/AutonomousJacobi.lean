/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "New nonlocal constants
   and first integrals for nonlinear Jacobi-type equations", arXiv:2203.12219,
   https://arxiv.org/abs/2203.12219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12219.NonlocalConstants

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Autonomous Jacobi Equations, Nonlocal Constants, and Painlevé–Gambier Applications

Formalizes Section 2 and Subsection 2.1 of
`arXiv:2203.12219`:
1. The autonomous Jacobi ODE and its Euler–Lagrange formulation via
   `\mathcal{L}(x, \dot{x}) = \frac{1}{2} e^{\varphi(x)} \dot{x}^2 + \delta_2(x)`.
2. The nonlocal constants `I_\pm` from the perturbed family `x_\varepsilon^\pm`
   (–) and direct constancy along autonomous Jacobi trajectories.
3. **Theorem 2**: the autonomous first integral
   `\mathcal{I} = \frac{1}{2} \dot{x}^2 e^{\varphi(x)} - \delta_2(x)` and `\mathcal{I} =
   \frac{1}{2} I_+ I_-`.
4. **Subsection 2.1**: autonomous Painlevé–Gambier equations, parameter triples for XVIII, XXI,
and XXII, and concrete trajectory witnesses.

## Source correspondence

* `Scomparin_Nonlocal_constants_Painleve.tex` (`arXiv:2203.12219`):
  * , , : `isAutonomousJacobiSol`,
    `autonomousJacobiLagrangian`, `eulerLagrange1D_autonomousJacobiLagrangian`,
    `isEulerLagrangeSol_autonomousJacobiLagrangian_iff`.
  * –: `autonomousJacobiPerturbation`,
    `nonlocalConstant_autonomousJacobiPerturbation_eq`, `autonomousNonlocalConstant`,
    `autonomousNonlocalConstant_const`.
  * , , , :
    `autonomousJacobi_riccati_of_sq_eq`, `autonomousFirstIntegral`,
    `autonomousFirstIntegral_eq_half_mul`, `autonomousFirstIntegral_const`.
  * –: `isPainleveGambierAutSol`, `pgAutGamma`,
    `pgAutNonlocalConstant`, `pgAutNonlocalConstant_const`, `pgAutFirstIntegral`,
    `pgAutFirstIntegral_const`, `pgParamsXVIII`, `pgParamsXXI`, `pgParamsXXII`,
    `pgXVIII_powerTrajectory_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2203_12219

/-! ### 1. Autonomous Jacobi Equation and Lagrangian -/

/-- A trajectory `x : ℝ → ℝ` solves the autonomous Jacobi equation
`\ddot{x} + \frac{1}{2} \varphi'(x) \dot{x}^2 + B(x) = 0` on `s : Set ℝ`. -/
def isAutonomousJacobiSol (φ B : ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv (deriv x) t + (1 / 2) * deriv φ (x t) * (deriv x t) ^ 2 + B (x t) = 0

/-- Definitional unfolding of `isAutonomousJacobiSol`. -/
theorem isAutonomousJacobiSol_def (φ B : ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isAutonomousJacobiSol φ B x s ↔
      ∀ t ∈ s, deriv (deriv x) t + (1 / 2) * deriv φ (x t) * (deriv x t) ^ 2 + B (x t) = 0 :=
  Iff.rfl

/-- The autonomous Jacobi Lagrangian `\mathcal{L}(v, q, t) = \frac{1}{2} e^{\varphi(q)} v^2 +
\delta_2(q)`. -/
noncomputable def autonomousJacobiLagrangian (φ δ₂ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, _) ↦ (1 / 2) * Real.exp (φ q) * v ^ 2 + δ₂ q

/-- Definitional unfolding of `autonomousJacobiLagrangian`. -/
theorem autonomousJacobiLagrangian_def (φ δ₂ : ℝ → ℝ) :
    autonomousJacobiLagrangian φ δ₂ = fun (v, q, _) ↦ (1 / 2) * Real.exp (φ q) * v ^ 2 + δ₂ q :=
  rfl

/-- Pointwise evaluation of `autonomousJacobiLagrangian`. -/
@[simp]
theorem autonomousJacobiLagrangian_apply (φ δ₂ : ℝ → ℝ) (v q t : ℝ) :
    autonomousJacobiLagrangian φ δ₂ (v, q, t) = (1 / 2) * Real.exp (φ q) * v ^ 2 + δ₂ q :=
  rfl

/-- Velocity derivative `\partial_{\dot{x}} \mathcal{L} = e^{\varphi(q)} v`. -/
theorem lagrangianVelDeriv_autonomousJacobiLagrangian (φ δ₂ : ℝ → ℝ) (v q t : ℝ) :
    TauCeti.lagrangianVelDeriv (autonomousJacobiLagrangian φ δ₂) v q t = Real.exp (φ q) * v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v) v := by
    convert (hasDerivAt_id v).pow 2 using 1
    · ext w; simp
    · simp [mul_comm]
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2) * Real.exp (φ q) * w ^ 2 + δ₂ q)
      (Real.exp (φ q) * v) v := by
    convert (hsq.const_mul ((1 / 2) * Real.exp (φ q))).add_const (δ₂ q) using 1; ring
  exact hd.deriv

/-- Canonical momentum `p(t) = e^{\varphi(x(t))} \dot{x}(t)`. -/
theorem lagrangianMomentum_autonomousJacobiLagrangian (φ δ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    TauCeti.lagrangianMomentum (autonomousJacobiLagrangian φ δ₂) x t =
      Real.exp (φ (x t)) * deriv x t := by
  rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_autonomousJacobiLagrangian]

/-- Position derivative `\partial_x \mathcal{L} = \frac{1}{2} \varphi'(q) e^{\varphi(q)} v^2 +
\delta_2'(q)`. -/
theorem lagrangianPosDeriv_autonomousJacobiLagrangian {φ δ₂ : ℝ → ℝ} {q : ℝ}
    (hφ : DifferentiableAt ℝ φ q) (hδ₂ : DifferentiableAt ℝ δ₂ q) (v t : ℝ) :
    TauCeti.lagrangianPosDeriv (autonomousJacobiLagrangian φ δ₂) v q t =
      (1 / 2) * deriv φ q * Real.exp (φ q) * v ^ 2 + deriv δ₂ q := by
  rw [TauCeti.lagrangianPosDeriv_def]
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (φ y)) (Real.exp (φ q) * deriv φ q) q :=
    (Real.hasDerivAt_exp (φ q)).comp q hφ.hasDerivAt
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Real.exp (φ y) * v ^ 2 + δ₂ y)
      ((1 / 2) * deriv φ q * Real.exp (φ q) * v ^ 2 + deriv δ₂ q) q := by
    convert ((hexp.const_mul (1 / 2)).mul_const (v ^ 2)).add hδ₂.hasDerivAt using 1; ring
  exact hd.deriv

/-- Euler–Lagrange operator under `\delta_2'(x(t)) = -e^{\varphi(x(t))} B(x(t))`. -/
theorem eulerLagrange1D_autonomousJacobiLagrangian {φ δ₂ B x : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t)) (hδ₂ : DifferentiableAt ℝ δ₂ (x t))
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hconstr : deriv δ₂ (x t) = -Real.exp (φ (x t)) * B (x t)) :
    TauCeti.eulerLagrange1D (autonomousJacobiLagrangian φ δ₂) x t =
      Real.exp (φ (x t)) *
        (deriv (deriv x) t + (1 / 2) * deriv φ (x t) * (deriv x t) ^ 2 + B (x t)) := by
  rw [TauCeti.eulerLagrange1D_def, lagrangianPosDeriv_autonomousJacobiLagrangian hφ hδ₂, hconstr,
    show TauCeti.lagrangianMomentum (autonomousJacobiLagrangian φ δ₂) x =
      fun τ ↦ Real.exp (φ (x τ)) * deriv x τ from
        funext (lagrangianMomentum_autonomousJacobiLagrangian φ δ₂ x)]
  have hcomp : HasDerivAt (fun τ ↦ Real.exp (φ (x τ)))
      (Real.exp (φ (x t)) * (deriv φ (x t) * deriv x t)) t :=
    (Real.hasDerivAt_exp _).comp t (hφ.hasDerivAt.comp t hx.hasDerivAt)
  have hprod : HasDerivAt (fun τ ↦ Real.exp (φ (x τ)) * deriv x τ)
      (Real.exp (φ (x t)) * (deriv φ (x t) * deriv x t) * deriv x t +
        Real.exp (φ (x t)) * deriv (deriv x) t) t := hcomp.mul hdx.hasDerivAt
  rw [hprod.deriv]
  ring

/-- Equivalence between Euler–Lagrange trajectories of `autonomousJacobiLagrangian φ δ₂` and
solutions of `isAutonomousJacobiSol φ B x s`. -/
theorem isEulerLagrangeSol_autonomousJacobiLagrangian_iff {φ δ₂ B x : ℝ → ℝ} {s : Set ℝ}
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ (x t))
    (hδ₂ : ∀ t ∈ s, DifferentiableAt ℝ δ₂ (x t))
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t)
    (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t)
    (hconstr : ∀ t ∈ s, deriv δ₂ (x t) = -Real.exp (φ (x t)) * B (x t)) :
    isEulerLagrangeSol (autonomousJacobiLagrangian φ δ₂) x s ↔ isAutonomousJacobiSol φ B x s := by
  rw [isEulerLagrangeSol_def, isAutonomousJacobiSol_def]
  refine forall₂_congr fun t ht ↦ ?_
  rw [eulerLagrange1D_autonomousJacobiLagrangian (hφ t ht) (hδ₂ t ht) (hx t ht) (hdx t ht)
    (hconstr t ht), mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]

/-! ### 2. Nonlocal Constants `I_\pm` (–) -/

/-- The autonomous Jacobi nonlocal constant `I_\pm` with `sgn = ±1`. -/
noncomputable def autonomousNonlocalConstant
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (deriv x t + sgn * Bbar (x t)) * Real.exp (φ (x t) / 2) *
    Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)))

/-- Definitional unfolding of `autonomousNonlocalConstant`. -/
theorem autonomousNonlocalConstant_def
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    autonomousNonlocalConstant sgn φ Bbar x t₀ t =
      (deriv x t + sgn * Bbar (x t)) * Real.exp (φ (x t) / 2) *
        Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))) :=
  rfl

/-- Evaluation of `autonomousNonlocalConstant` at `t = t₀`. -/
@[simp]
theorem autonomousNonlocalConstant_self
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ : ℝ) :
    autonomousNonlocalConstant sgn φ Bbar x t₀ t₀ =
      (deriv x t₀ + sgn * Bbar (x t₀)) * Real.exp (φ (x t₀) / 2) := by
  simp [autonomousNonlocalConstant_def]

/-- Constancy of `autonomousNonlocalConstant` along any autonomous Jacobi
solution under the Riccati constraint. -/
theorem autonomousNonlocalConstant_const
    {sgn : ℝ} {φ Bbar B x : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hsgn : sgn ^ 2 = 1) (hsol : isAutonomousJacobiSol φ B x s)
    (hriccati : ∀ t ∈ s,
      Bbar (x t) * ((1 / 2) * deriv φ (x t) * Bbar (x t) + deriv Bbar (x t)) = -B (x t))
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ (x t))
    (hBbar : ∀ t ∈ s, DifferentiableAt ℝ Bbar (x t))
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t)
    (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t)
    (hg_cont : ContinuousOn
      (fun t ↦ (1 / 2) * deriv φ (x t) * Bbar (x t) + deriv Bbar (x t)) s) :
    isConstOn (autonomousNonlocalConstant sgn φ Bbar x t₀) s := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * deriv φ (x t) * Bbar (x t) + deriv Bbar (x t)
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hint : IntervalIntegrable g volume t₀ t :=
    (hg_cont.mono (hpre.convex.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  have hJ : HasDerivAt (fun u ↦ ∫ τ in t₀..u, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      ⟨s, hs.mem_nhds ht, hg_cont.aestronglyMeasurable hs.measurableSet⟩
      (hg_cont.continuousAt (hs.mem_nhds ht))
  have hE : HasDerivAt (fun u ↦ Real.exp (-sgn * ∫ τ in t₀..u, g τ))
      (Real.exp (-sgn * ∫ τ in t₀..t, g τ) * (-sgn * g t)) t :=
    (Real.hasDerivAt_exp _).comp t (hJ.const_mul (-sgn))
  have hφhalf : HasDerivAt (fun u ↦ Real.exp (φ (x u) / 2))
      (Real.exp (φ (x t) / 2) * (deriv φ (x t) * deriv x t / 2)) t :=
    (Real.hasDerivAt_exp _).comp t
      (((hφ t ht).hasDerivAt.comp t (hx t ht).hasDerivAt).div_const 2)
  have hlin : HasDerivAt (fun u ↦ deriv x u + sgn * Bbar (x u))
      (deriv (deriv x) t + sgn * (deriv Bbar (x t) * deriv x t)) t :=
    (hdx t ht).hasDerivAt.add
      (((hBbar t ht).hasDerivAt.comp t (hx t ht).hasDerivAt).const_mul sgn)
  have hA : HasDerivAt (fun u ↦ (deriv x u + sgn * Bbar (x u)) * Real.exp (φ (x u) / 2))
      ((deriv (deriv x) t + sgn * (deriv Bbar (x t) * deriv x t)) * Real.exp (φ (x t) / 2) +
        (deriv x t + sgn * Bbar (x t)) *
          (Real.exp (φ (x t) / 2) * (deriv φ (x t) * deriv x t / 2))) t :=
    hlin.mul hφhalf
  convert hA.mul hE using 1
  · rfl
  · have hric := hriccati t ht
    have heq := hsol t ht
    dsimp only [g] at hric ⊢
    have h1 : sgn ^ 2 * (Bbar (x t) * ((1 / 2) * deriv φ (x t) * Bbar (x t) + deriv Bbar (x t))) =
        -B (x t) := by rw [hsgn, one_mul, hric]
    symm
    linear_combination Real.exp (φ (x t) / 2) *
      Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))) *
      (heq - h1)

/-- The perturbed motion family `x_\varepsilon^\pm`. -/
noncomputable def autonomousJacobiPerturbation
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ ε t : ℝ) : ℝ :=
  x t + ε * Real.exp (-φ (x t) / 2) *
    Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)))

/-- Definitional unfolding of `autonomousJacobiPerturbation`. -/
theorem autonomousJacobiPerturbation_def
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ ε t : ℝ) :
    autonomousJacobiPerturbation sgn φ Bbar x t₀ ε t =
      x t + ε * Real.exp (-φ (x t) / 2) *
        Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))) :=
  rfl

/-- At `\varepsilon = 0`, `autonomousJacobiPerturbation` reduces to `x`. -/
@[simp]
theorem autonomousJacobiPerturbation_zero
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ : ℝ) :
    autonomousJacobiPerturbation sgn φ Bbar x t₀ 0 = x := by
  ext t; simp [autonomousJacobiPerturbation_def]

/-- Infinitesimal displacement `\partial_\varepsilon x_\varepsilon^\pm(t)|_{\varepsilon=0}` of
`autonomousJacobiPerturbation`. -/
theorem perturbationDisp_autonomousJacobiPerturbation
    (sgn : ℝ) (φ Bbar : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    perturbationDisp (autonomousJacobiPerturbation sgn φ Bbar x t₀) t =
      Real.exp (-φ (x t) / 2) *
        Real.exp (-sgn *
          ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))) := by
  rw [perturbationDisp_def]
  set c : ℝ := Real.exp (-φ (x t) / 2) *
    Real.exp (-sgn * ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)))
  have hfn : (fun ε : ℝ ↦ autonomousJacobiPerturbation sgn φ Bbar x t₀ ε t) =
      fun ε : ℝ ↦ x t + ε * c :=
    funext fun ε ↦ by simp [autonomousJacobiPerturbation_def, c, mul_assoc]
  rw [hfn]
  simp

/-- Derivation of `I_\pm` from Theorem 1: `nonlocalConstant` on `autonomousJacobiLagrangian φ
δ₂` along
`autonomousJacobiPerturbation` equals `autonomousNonlocalConstant sgn φ Bbar x t₀ t` up to
`sgn * Bbar (x t₀) * Real.exp (φ (x t₀) / 2)`. -/
theorem nonlocalConstant_autonomousJacobiPerturbation_eq
    {sgn : ℝ} {φ δ₂ Bbar B x : ℝ → ℝ} {s : Set ℝ} {t₀ t : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hsgn : sgn ^ 2 = 1)
    (hconstr : ∀ τ ∈ s, deriv δ₂ (x τ) = -Real.exp (φ (x τ)) * B (x τ))
    (hriccati : ∀ τ ∈ s,
      Bbar (x τ) * ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)) = -B (x τ))
    (hφ : ∀ τ ∈ s, DifferentiableAt ℝ φ (x τ))
    (hδ₂ : ∀ τ ∈ s, DifferentiableAt ℝ δ₂ (x τ))
    (hBbar : ∀ τ ∈ s, DifferentiableAt ℝ Bbar (x τ))
    (hx : ∀ τ ∈ s, DifferentiableAt ℝ x τ)
    (hdx : ∀ τ ∈ s, DifferentiableAt ℝ (deriv x) τ)
    (hg_cont : ContinuousOn
      (fun τ ↦ (1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)) s) :
    nonlocalConstant (autonomousJacobiLagrangian φ δ₂) x
        (autonomousJacobiPerturbation sgn φ Bbar x t₀) t₀ t =
      autonomousNonlocalConstant sgn φ Bbar x t₀ t -
        sgn * Bbar (x t₀) * Real.exp (φ (x t₀) / 2) := by
  let g : ℝ → ℝ := fun τ ↦ (1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ)
  let E : ℝ → ℝ := fun τ ↦ Real.exp (-sgn * ∫ r in t₀..τ, g r)
  let η : ℝ → ℝ := fun τ ↦ Real.exp (-φ (x τ) / 2) * E τ
  have hE_deriv : ∀ τ ∈ s, HasDerivAt E (E τ * (-sgn * g τ)) τ := by
    intro τ hτ
    have hint : IntervalIntegrable g volume t₀ τ :=
      (hg_cont.mono (hpre.convex.ordConnected.uIcc_subset ht₀ hτ)).intervalIntegrable
    have hJ : HasDerivAt (fun u ↦ ∫ r in t₀..u, g r) (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right hint
        ⟨s, hs.mem_nhds hτ, hg_cont.aestronglyMeasurable hs.measurableSet⟩
        (hg_cont.continuousAt (hs.mem_nhds hτ))
    exact (Real.hasDerivAt_exp _).comp τ (hJ.const_mul (-sgn))
  have hη_deriv : ∀ τ ∈ s,
      HasDerivAt η (Real.exp (-φ (x τ) / 2) * (-(deriv φ (x τ) * deriv x τ) / 2) * E τ +
        Real.exp (-φ (x τ) / 2) * (E τ * (-sgn * g τ))) τ := fun τ hτ ↦
    ((Real.hasDerivAt_exp _).comp τ
      ((((hφ τ hτ).hasDerivAt.comp τ (hx τ hτ).hasDerivAt).neg).div_const 2)).mul
      (hE_deriv τ hτ)
  have haff : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := fun a b ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hL_var : ∀ τ ∈ s,
      perturbationLagrangianDeriv (autonomousJacobiLagrangian φ δ₂)
        (autonomousJacobiPerturbation sgn φ Bbar x t₀) τ =
      Real.exp (φ (x τ) / 2) * E τ * (-sgn * g τ * deriv x τ - B (x τ)) := by
    intro τ hτ
    have hpert_eq : ∀ ε : ℝ, autonomousJacobiPerturbation sgn φ Bbar x t₀ ε =
        fun u ↦ x u + ε * η u := fun ε ↦
      funext fun u ↦ by simp [autonomousJacobiPerturbation_def, η, E, g, mul_assoc]
    have hpert_deriv : ∀ ε : ℝ,
        deriv (autonomousJacobiPerturbation sgn φ Bbar x t₀ ε) τ = deriv x τ + ε * deriv η τ := by
      intro ε; rw [hpert_eq ε]
      exact ((hx τ hτ).hasDerivAt.add
        ((hη_deriv τ hτ).differentiableAt.hasDerivAt.const_mul ε)).deriv
    have hL_diff : DifferentiableAt ℝ (autonomousJacobiLagrangian φ δ₂) (deriv x τ, x τ, τ) := by
      have hq : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (deriv x τ, x τ, τ) :=
        differentiableAt_fst.comp (deriv x τ, x τ, τ) differentiableAt_snd
      exact ((((hφ τ hτ).exp.comp (deriv x τ, x τ, τ) hq).const_mul (1 / 2)).mul
        (differentiableAt_fst.pow 2)).add ((hδ₂ τ hτ).comp (deriv x τ, x τ, τ) hq)
    have hx_eps : DifferentiableAt ℝ
        (fun ε ↦ autonomousJacobiPerturbation sgn φ Bbar x t₀ ε τ) 0 :=
      (haff (x τ) (η τ)).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun ε ↦ by dsimp only; rw [hpert_eq ε])
    have hv_eps : DifferentiableAt ℝ
        (fun ε ↦ deriv (autonomousJacobiPerturbation sgn φ Bbar x t₀ ε) τ) 0 :=
      (haff (deriv x τ) (deriv η τ)).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall hpert_deriv)
    have hvel_disp : perturbationVelDisp (autonomousJacobiPerturbation sgn φ Bbar x t₀) τ =
        deriv η τ := by
      rw [perturbationVelDisp_def,
        show (fun ε : ℝ ↦ deriv (autonomousJacobiPerturbation sgn φ Bbar x t₀ ε) τ) =
          fun ε : ℝ ↦ deriv x τ + ε * deriv η τ from funext hpert_deriv,
        (haff (deriv x τ) (deriv η τ)).deriv]
    rw [perturbationLagrangianDeriv_eq (autonomousJacobiPerturbation_zero sgn φ Bbar x t₀)
      hL_diff hx_eps hv_eps, lagrangianPosDeriv_autonomousJacobiLagrangian (hφ τ hτ) (hδ₂ τ hτ),
      lagrangianVelDeriv_autonomousJacobiLagrangian, perturbationDisp_autonomousJacobiPerturbation,
      hvel_disp, hconstr τ hτ, (hη_deriv τ hτ).deriv]
    have hexp_split : Real.exp (φ (x τ)) * Real.exp (-φ (x τ) / 2) = Real.exp (φ (x τ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (-sgn * g τ * deriv x τ - B (x τ)) * E τ * hexp_split
  have hprim : ∀ τ ∈ uIcc t₀ t,
      HasDerivAt (fun u ↦ -sgn * Bbar (x u) * Real.exp (φ (x u) / 2) * E u)
        (Real.exp (φ (x τ) / 2) * E τ * (-sgn * g τ * deriv x τ - B (x τ))) τ := by
    intro τ hτ
    have hτs : τ ∈ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht hτ
    have hB_d : HasDerivAt (fun u ↦ -sgn * Bbar (x u)) (-sgn * (deriv Bbar (x τ) * deriv x τ)) τ :=
      ((hBbar τ hτs).hasDerivAt.comp τ (hx τ hτs).hasDerivAt).const_mul (-sgn)
    have hφ_d : HasDerivAt (fun u ↦ Real.exp (φ (x u) / 2))
        (Real.exp (φ (x τ) / 2) * (deriv φ (x τ) * deriv x τ / 2)) τ :=
      (Real.hasDerivAt_exp _).comp τ
        (((hφ τ hτs).hasDerivAt.comp τ (hx τ hτs).hasDerivAt).div_const 2)
    convert (hB_d.mul hφ_d).mul (hE_deriv τ hτs) using 1
    dsimp only [Pi.mul_apply]
    have hric := hriccati τ hτs
    dsimp only [g] at hric ⊢
    have h1 : sgn ^ 2 * (Bbar (x τ) * ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))) =
        -B (x τ) := by rw [hsgn, one_mul, hric]
    linear_combination Real.exp (φ (x τ) / 2) * E τ * (-h1)
  have hint_cont : ContinuousOn
      (fun τ ↦ Real.exp (φ (x τ) / 2) * E τ * (-sgn * g τ * deriv x τ - B (x τ))) (uIcc t₀ t) := by
    have hsub : uIcc t₀ t ⊆ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht
    have hφ_cont : ContinuousOn (fun τ ↦ φ (x τ)) (uIcc t₀ t) := fun τ hτ ↦
      ((hφ τ (hsub hτ)).continuousAt.comp (hx τ (hsub hτ)).continuousAt).continuousWithinAt
    have hBbar_cont : ContinuousOn (fun τ ↦ Bbar (x τ)) (uIcc t₀ t) := fun τ hτ ↦
      ((hBbar τ (hsub hτ)).continuousAt.comp (hx τ (hsub hτ)).continuousAt).continuousWithinAt
    refine ContinuousOn.congr (f := fun τ ↦
      Real.exp (φ (x τ) / 2) * E τ * (-sgn * g τ * deriv x τ + Bbar (x τ) * g τ))
      (((Real.continuous_exp.comp_continuousOn (hφ_cont.div_const 2)).mul
        (fun τ hτ ↦ (hE_deriv τ (hsub hτ)).differentiableAt.continuousAt.continuousWithinAt)).mul
        (((continuousOn_const.mul (hg_cont.mono hsub)).mul
          (fun τ hτ ↦ (hdx τ (hsub hτ)).continuousAt.continuousWithinAt)).add
          (hBbar_cont.mul (hg_cont.mono hsub)))) fun τ hτ ↦ ?_
    have hric := hriccati τ (hsub hτ)
    dsimp only [g] at hric ⊢
    linear_combination Real.exp (φ (x τ) / 2) * E τ * (-hric)
  have hint_eq : (∫ τ in t₀..t, perturbationLagrangianDeriv (autonomousJacobiLagrangian φ δ₂)
      (autonomousJacobiPerturbation sgn φ Bbar x t₀) τ) =
      ∫ τ in t₀..t, Real.exp (φ (x τ) / 2) * E τ * (-sgn * g τ * deriv x τ - B (x τ)) :=
    intervalIntegral.integral_congr fun τ hτ ↦
      hL_var τ (hpre.convex.ordConnected.uIcc_subset ht₀ ht hτ)
  have hE0 : E t₀ = 1 := by simp [E]
  rw [nonlocalConstant_def, lagrangianVelDeriv_autonomousJacobiLagrangian,
    perturbationDisp_autonomousJacobiPerturbation, hint_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont.intervalIntegrable,
    autonomousNonlocalConstant_def, hE0]
  have hexp_pos : Real.exp (φ (x t)) * Real.exp (-φ (x t) / 2) = Real.exp (φ (x t) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [E, g]
  linear_combination deriv x t *
    Real.exp (-sgn * ∫ r in t₀..t, ((1 / 2) * deriv φ (x r) * Bbar (x r) + deriv Bbar (x r))) *
    hexp_pos

/-! ### 3. Theorem 2 -/

/-- The autonomous Jacobi first integral
`\mathcal{I}(t) = \frac{1}{2} \dot{x}(t)^2 e^{\varphi(x(t))} - \delta_2(x(t))`. -/
noncomputable def autonomousFirstIntegral (φ δ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (x t)) - δ₂ (x t)

/-- Definitional unfolding of `autonomousFirstIntegral`. -/
theorem autonomousFirstIntegral_def (φ δ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    autonomousFirstIntegral φ δ₂ x t = (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (x t)) - δ₂ (x t) :=
  rfl

/-- Derivation of the Riccati constraint from
`\bar{B}(q)^2 = 2 \delta_2(q) e^{-\varphi(q)}` and
`\delta_2'(q) = -e^{\varphi(q)} B(q)`. -/
theorem autonomousJacobi_riccati_of_sq_eq {φ δ₂ Bbar B : ℝ → ℝ} {U : Set ℝ} {q : ℝ}
    (hU : U ∈ 𝓝 q) (hφ : DifferentiableAt ℝ φ q)
    (hδ₂ : DifferentiableAt ℝ δ₂ q) (hBbar : DifferentiableAt ℝ Bbar q)
    (hconstr : deriv δ₂ q = -Real.exp (φ q) * B q)
    (hsq : ∀ u ∈ U, Bbar u ^ 2 = 2 * δ₂ u * Real.exp (-φ u)) :
    Bbar q * ((1 / 2) * deriv φ q * Bbar q + deriv Bbar q) = -B q := by
  have h1 : HasDerivAt (fun u ↦ Bbar u ^ 2) (2 * Bbar q * deriv Bbar q) q := by
    convert hBbar.hasDerivAt.pow 2 using 1; simp [mul_comm]
  have h2 : HasDerivAt (fun u ↦ 2 * δ₂ u * Real.exp (-φ u))
      (2 * deriv δ₂ q * Real.exp (-φ q) + 2 * δ₂ q * (Real.exp (-φ q) * (-deriv φ q))) q :=
    (hδ₂.hasDerivAt.const_mul 2).mul ((Real.hasDerivAt_exp _).comp q hφ.hasDerivAt.neg)
  have hderiv_eq : 2 * Bbar q * deriv Bbar q =
      2 * deriv δ₂ q * Real.exp (-φ q) + 2 * δ₂ q * (Real.exp (-φ q) * (-deriv φ q)) :=
    (h1.congr_of_eventuallyEq (eventually_of_mem hU fun u hu ↦ (hsq u hu).symm)).unique h2
  have hexp_cancel : Real.exp (φ q) * Real.exp (-φ q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hconstr] at hderiv_eq
  linear_combination
    (1 / 2) * hderiv_eq + (1 / 2) * deriv φ q * (hsq q (mem_of_mem_nhds hU)) - B q * hexp_cancel

/-- Factorization in Theorem 2:
`\mathcal{I}(t) = \frac{1}{2} I_+(t) I_-(t)` when
`\bar{B}(x(t))^2 = 2 \delta_2(x(t)) e^{-\varphi(x(t))}`. -/
theorem autonomousFirstIntegral_eq_half_mul
    {φ δ₂ Bbar x : ℝ → ℝ} {t₀ t : ℝ}
    (hsq : Bbar (x t) ^ 2 = 2 * δ₂ (x t) * Real.exp (-φ (x t))) :
    autonomousFirstIntegral φ δ₂ x t =
      (1 / 2) * autonomousNonlocalConstant 1 φ Bbar x t₀ t *
        autonomousNonlocalConstant (-1) φ Bbar x t₀ t := by
  rw [autonomousFirstIntegral_def, autonomousNonlocalConstant_def, autonomousNonlocalConstant_def]
  set J : ℝ := ∫ τ in t₀..t, ((1 / 2) * deriv φ (x τ) * Bbar (x τ) + deriv Bbar (x τ))
  have hJ : Real.exp (-1 * J) * Real.exp (-(-1) * J) = 1 := by
    rw [← Real.exp_add, show -1 * J + -(-1) * J = 0 by ring, Real.exp_zero]
  have hφ : Real.exp (φ (x t) / 2) * Real.exp (φ (x t) / 2) = Real.exp (φ (x t)) := by
    rw [← Real.exp_add, add_halves]
  have hφ_neg : Real.exp (-φ (x t)) * Real.exp (φ (x t)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (x t)) - δ₂ (x t)
      = (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (x t)) -
          δ₂ (x t) * (Real.exp (-φ (x t)) * Real.exp (φ (x t))) := by rw [hφ_neg, mul_one]
    _ = (1 / 2) * ((deriv x t) ^ 2 - Bbar (x t) ^ 2) *
          (Real.exp (φ (x t) / 2) * Real.exp (φ (x t) / 2)) *
          (Real.exp (-1 * J) * Real.exp (-(-1) * J)) := by rw [hsq, hφ, hJ]; ring
    _ = (1 / 2) * ((deriv x t + 1 * Bbar (x t)) * Real.exp (φ (x t) / 2) * Real.exp (-1 * J)) *
          ((deriv x t + -1 * Bbar (x t)) * Real.exp (φ (x t) / 2) * Real.exp (-(-1) * J)) := by
          ring

/-- **Theorem 2**: constancy of
`\mathcal{I}(t) = \frac{1}{2} \dot{x}(t)^2 e^{\varphi(x(t))} - \delta_2(x(t))` along an
autonomous Jacobi solution under `e^{\varphi(x)} B(x) = -\delta_2'(x)`. -/
theorem autonomousFirstIntegral_const
    {φ δ₂ B x : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s)
    (hsol : isAutonomousJacobiSol φ B x s)
    (hconstr : ∀ t ∈ s, Real.exp (φ (x t)) * B (x t) = -deriv δ₂ (x t))
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ (x t))
    (hδ₂ : ∀ t ∈ s, DifferentiableAt ℝ δ₂ (x t))
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t)
    (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t) :
    isConstOn (autonomousFirstIntegral φ δ₂ x) s := by
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hv2 : HasDerivAt (fun u ↦ (deriv x u) ^ 2) (2 * deriv x t * deriv (deriv x) t) t := by
    convert (hdx t ht).hasDerivAt.pow 2 using 1; simp [mul_comm]
  have hexp : HasDerivAt (fun u ↦ Real.exp (φ (x u)))
      (Real.exp (φ (x t)) * (deriv φ (x t) * deriv x t)) t :=
    (Real.hasDerivAt_exp _).comp t ((hφ t ht).hasDerivAt.comp t (hx t ht).hasDerivAt)
  convert ((hv2.const_mul (1 / 2)).mul hexp).sub
    ((hδ₂ t ht).hasDerivAt.comp t (hx t ht).hasDerivAt) using 1
  · rfl
  · symm
    linear_combination deriv x t * (Real.exp (φ (x t)) * (hsol t ht) - hconstr t ht)

/-! ### 4. Subsection 2.1: Autonomous Painlevé–Gambier Equations -/

/-- A positive trajectory `x : ℝ → ℝ` solves the autonomous Painlevé–Gambier equation
`\ddot{x} - \frac{1}{2} \alpha x^{-1} \dot{x}^2 + \beta x^n = 0`. -/
def isPainleveGambierAutSol (α β n : ℝ) (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, 0 < x t) ∧
    ∀ t ∈ s, deriv (deriv x) t - (1 / 2) * α * (x t)⁻¹ * (deriv x t) ^ 2 + β * (x t) ^ n = 0

/-- Definitional unfolding of `isPainleveGambierAutSol`. -/
theorem isPainleveGambierAutSol_def (α β n : ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isPainleveGambierAutSol α β n x s ↔
      (∀ t ∈ s, 0 < x t) ∧
        ∀ t ∈ s, deriv (deriv x) t - (1 / 2) * α * (x t)⁻¹ * (deriv x t) ^ 2 + β * (x t) ^ n = 0 :=
  Iff.rfl

/-- Equivalence between `isPainleveGambierAutSol` and
`isAutonomousJacobiSol` with `\varphi(q) = -\alpha \ln q` and
`B(q) = \beta q^n`. -/
theorem isPainleveGambierAutSol_iff_autonomousJacobiSol (α β n : ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isPainleveGambierAutSol α β n x s ↔
      (∀ t ∈ s, 0 < x t) ∧
        isAutonomousJacobiSol (fun q ↦ -α * Real.log q) (fun q ↦ β * q ^ n) x s := by
  rw [isPainleveGambierAutSol_def, isAutonomousJacobiSol_def]
  refine and_congr_right fun hpos ↦ forall₂_congr fun t ht ↦ ?_
  rw [((Real.hasDerivAt_log (hpos t ht).ne').const_mul (-α)).deriv]
  constructor <;> intro h <;> linear_combination h

/-- The Painlevé–Gambier exponent parameter `\gamma = 2 / (\alpha - n - 1)`. -/
noncomputable def pgAutGamma (α n : ℝ) : ℝ := 2 / (α - n - 1)

/-- Definitional unfolding of `pgAutGamma`. -/
theorem pgAutGamma_def (α n : ℝ) : pgAutGamma α n = 2 / (α - n - 1) := rfl

/-- Nonvanishing of `pgAutGamma α n` when `\alpha - n - 1 \ne 0`. -/
theorem pgAutGamma_ne_zero {α n : ℝ} (h : α - n - 1 ≠ 0) : pgAutGamma α n ≠ 0 :=
  div_ne_zero two_ne_zero h

/-- The Painlevé–Gambier nonlocal constant. -/
noncomputable def pgAutNonlocalConstant
    (sgn α β n : ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (deriv x t * (x t) ^ (-α / 2) +
      sgn * Real.sqrt (β * pgAutGamma α n) * (x t) ^ (-1 / pgAutGamma α n)) *
    Real.exp (-sgn * Real.sqrt (β / pgAutGamma α n) * ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2))

/-- Definitional unfolding of `pgAutNonlocalConstant`. -/
theorem pgAutNonlocalConstant_def
    (sgn α β n : ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    pgAutNonlocalConstant sgn α β n x t₀ t =
      (deriv x t * (x t) ^ (-α / 2) +
          sgn * Real.sqrt (β * pgAutGamma α n) * (x t) ^ (-1 / pgAutGamma α n)) *
        Real.exp (-sgn * Real.sqrt (β / pgAutGamma α n) * ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2)) :=
  rfl

/-- The Painlevé–Gambier first integral. -/
noncomputable def pgAutFirstIntegral (α β n : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t) ^ 2 * (x t) ^ (-α) - β * pgAutGamma α n * (x t) ^ (-2 / pgAutGamma α n)

/-- Definitional unfolding of `pgAutFirstIntegral`. -/
theorem pgAutFirstIntegral_def (α β n : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    pgAutFirstIntegral α β n x t =
      (deriv x t) ^ 2 * (x t) ^ (-α) - β * pgAutGamma α n * (x t) ^ (-2 / pgAutGamma α n) :=
  rfl

private theorem pgAut_sqrt_rel_of_gamma_neg
    {α β n : ℝ} (hγ : pgAutGamma α n < 0) (hβγ : 0 ≤ β * pgAutGamma α n) :
    Real.sqrt (β * pgAutGamma α n) * (-1 / pgAutGamma α n) = Real.sqrt (β / pgAutGamma α n) := by
  rw [show β / pgAutGamma α n = (β * pgAutGamma α n) * (-1 / pgAutGamma α n) ^ 2 by
      field_simp [hγ.ne],
    Real.sqrt_mul hβγ, Real.sqrt_sq (div_nonneg_of_nonpos (by norm_num) hγ.le), mul_comm]

private theorem pgAut_integrand_eq_of_gamma_neg
    {α β n q : ℝ} (hγ : pgAutGamma α n < 0) (hβγ : 0 ≤ β * pgAutGamma α n) (hq : 0 < q) :
    (1 / 2) * deriv (fun y ↦ -α * Real.log y) q *
        (Real.sqrt (β * pgAutGamma α n) * q ^ ((n + 1) / 2)) +
      deriv (fun y ↦ Real.sqrt (β * pgAutGamma α n) * y ^ ((n + 1) / 2)) q =
    Real.sqrt (β / pgAutGamma α n) * q ^ ((n - 1) / 2) := by
  have hαn : α - n - 1 ≠ 0 := fun h0 ↦ hγ.ne (by simp [pgAutGamma_def, h0])
  have hexp_gam : -1 / pgAutGamma α n = (n + 1) / 2 + -α / 2 := by
    rw [pgAutGamma_def]; field_simp [hαn]; ring
  have hpow1 : q⁻¹ * q ^ ((n + 1) / 2) = q ^ ((n - 1) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq]; congr 1; ring
  have hpow2 : q ^ ((n + 1) / 2 - 1) = q ^ ((n - 1) / 2) := by congr 1; ring
  rw [((Real.hasDerivAt_log hq.ne').const_mul (-α)).deriv,
    ((Real.hasDerivAt_rpow_const (Or.inl hq.ne')).const_mul _).deriv,
    ← pgAut_sqrt_rel_of_gamma_neg hγ hβγ]
  calc
    (1 / 2) * (-α * q⁻¹) * (Real.sqrt (β * pgAutGamma α n) * q ^ ((n + 1) / 2)) +
        Real.sqrt (β * pgAutGamma α n) * (((n + 1) / 2) * q ^ ((n + 1) / 2 - 1))
      = Real.sqrt (β * pgAutGamma α n) *
          ((-α / 2) * (q⁻¹ * q ^ ((n + 1) / 2)) + ((n + 1) / 2) * q ^ ((n + 1) / 2 - 1)) := by
          ring
    _ = Real.sqrt (β * pgAutGamma α n) * (-1 / pgAutGamma α n) * q ^ ((n - 1) / 2) := by
          rw [hpow1, hpow2, hexp_gam]; ring

/-- Identification of `pgAutNonlocalConstant` with `autonomousNonlocalConstant` when `\gamma <
0` and `0 \le \beta \gamma`. -/
theorem pgAutNonlocalConstant_eq_autonomousNonlocalConstant_of_gamma_neg
    {sgn α β n : ℝ} {x : ℝ → ℝ} {t₀ t : ℝ}
    (hγ : pgAutGamma α n < 0) (hβγ : 0 ≤ β * pgAutGamma α n)
    (hx : ∀ τ ∈ uIcc t₀ t, 0 < x τ) :
    pgAutNonlocalConstant sgn α β n x t₀ t =
      autonomousNonlocalConstant sgn (fun q ↦ -α * Real.log q)
        (fun q ↦ Real.sqrt (β * pgAutGamma α n) * q ^ ((n + 1) / 2)) x t₀ t := by
  have hαn : α - n - 1 ≠ 0 := fun h0 ↦ hγ.ne (by simp [pgAutGamma_def, h0])
  have hxt : 0 < x t := hx t right_mem_uIcc
  have hφ_exp : Real.exp ((-α * Real.log (x t)) / 2) = (x t) ^ (-α / 2) := by
    rw [show -α * Real.log (x t) / 2 = Real.log (x t) * (-α / 2) by ring, Real.rpow_def_of_pos hxt]
  have hexp_gam : -1 / pgAutGamma α n = (n + 1) / 2 + -α / 2 := by
    rw [pgAutGamma_def]; field_simp [hαn]; ring
  have hBbar_exp : Real.sqrt (β * pgAutGamma α n) * (x t) ^ ((n + 1) / 2) *
      Real.exp ((-α * Real.log (x t)) / 2) =
      Real.sqrt (β * pgAutGamma α n) * (x t) ^ (-1 / pgAutGamma α n) := by
    rw [hφ_exp, mul_assoc, ← Real.rpow_add hxt, ← hexp_gam]
  have hint_congr : (∫ τ in t₀..t,
      ((1 / 2) * deriv (fun q ↦ -α * Real.log q) (x τ) *
          (Real.sqrt (β * pgAutGamma α n) * (x τ) ^ ((n + 1) / 2)) +
        deriv (fun q ↦ Real.sqrt (β * pgAutGamma α n) * q ^ ((n + 1) / 2)) (x τ))) =
      Real.sqrt (β / pgAutGamma α n) * ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ hτ ↦
      pgAut_integrand_eq_of_gamma_neg hγ hβγ (hx τ hτ)
  rw [pgAutNonlocalConstant_def, autonomousNonlocalConstant_def, hint_congr, add_mul,
    mul_assoc sgn, ← hBbar_exp, hφ_exp]
  ring_nf

/-- Constancy of `pgAutNonlocalConstant` when `sgn ^ 2 = 1`, `\gamma < 0`,
and `0 \le \beta \gamma` (Painlevé–Gambier XVIII and XXI). -/
theorem pgAutNonlocalConstant_const
    {sgn α β n : ℝ} {x : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hsgn : sgn ^ 2 = 1) (hγ : pgAutGamma α n < 0) (hβγ : 0 ≤ β * pgAutGamma α n)
    (hsol : isPainleveGambierAutSol α β n x s)
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t)
    (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t)
    (hcont : ContinuousOn (fun t ↦ (x t) ^ ((n - 1) / 2)) s) :
    isConstOn (pgAutNonlocalConstant sgn α β n x t₀) s := by
  rcases (isPainleveGambierAutSol_iff_autonomousJacobiSol α β n x s).mp hsol with ⟨hpos, hjac⟩
  let φ : ℝ → ℝ := fun q ↦ -α * Real.log q
  let Bbar : ℝ → ℝ := fun q ↦ Real.sqrt (β * pgAutGamma α n) * q ^ ((n + 1) / 2)
  have hconst_aut : isConstOn (autonomousNonlocalConstant sgn φ Bbar x t₀) s := by
    refine autonomousNonlocalConstant_const hs hpre ht₀ hsgn hjac ?_ ?_ ?_ hx hdx ?_
    · intro t ht
      have hxt := hpos t ht
      dsimp only [φ, Bbar]
      rw [pgAut_integrand_eq_of_gamma_neg hγ hβγ hxt, ← pgAut_sqrt_rel_of_gamma_neg hγ hβγ]
      have hpow3 : (x t) ^ ((n + 1) / 2) * (x t) ^ ((n - 1) / 2) = (x t) ^ n := by
        rw [← Real.rpow_add hxt]; congr 1; ring
      calc
        Real.sqrt (β * pgAutGamma α n) * (x t) ^ ((n + 1) / 2) *
            (Real.sqrt (β * pgAutGamma α n) * (-1 / pgAutGamma α n) * (x t) ^ ((n - 1) / 2))
          = Real.sqrt (β * pgAutGamma α n) ^ 2 * (-1 / pgAutGamma α n) *
              ((x t) ^ ((n + 1) / 2) * (x t) ^ ((n - 1) / 2)) := by ring
        _ = (β * pgAutGamma α n) * (-1 / pgAutGamma α n) * (x t) ^ n := by
              rw [Real.sq_sqrt hβγ, hpow3]
        _ = -(β * (x t) ^ n) := by field_simp [hγ.ne]
    · exact fun t ht ↦ ((Real.hasDerivAt_log (hpos t ht).ne').const_mul (-α)).differentiableAt
    · exact fun t ht ↦
        ((Real.hasDerivAt_rpow_const (Or.inl (hpos t ht).ne')).const_mul _).differentiableAt
    · exact (hcont.const_smul (Real.sqrt (β / pgAutGamma α n))).congr fun t ht ↦
        pgAut_integrand_eq_of_gamma_neg hγ hβγ (hpos t ht)
  intro t₁ ht₁ t₂ ht₂
  rw [pgAutNonlocalConstant_eq_autonomousNonlocalConstant_of_gamma_neg (sgn := sgn) hγ hβγ
      (fun τ hτ ↦ hpos τ (hpre.convex.ordConnected.uIcc_subset ht₀ ht₁ hτ)),
    pgAutNonlocalConstant_eq_autonomousNonlocalConstant_of_gamma_neg (sgn := sgn) hγ hβγ
      (fun τ hτ ↦ hpos τ (hpre.convex.ordConnected.uIcc_subset ht₀ ht₂ hτ))]
  exact hconst_aut t₁ ht₁ t₂ ht₂

/-- Constancy of `pgAutFirstIntegral` along any Painlevé–Gambier solution
when `\alpha - n - 1 \ne 0` (Painlevé–Gambier XVIII, XXI, and XXII). -/
theorem pgAutFirstIntegral_const
    {α β n : ℝ} {x : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (hαn : α - n - 1 ≠ 0)
    (hsol : isPainleveGambierAutSol α β n x s)
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t)
    (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t) :
    isConstOn (pgAutFirstIntegral α β n x) s := by
  rcases (isPainleveGambierAutSol_iff_autonomousJacobiSol α β n x s).mp hsol with ⟨hpos, hjac⟩
  have hγ_ne : pgAutGamma α n ≠ 0 := pgAutGamma_ne_zero hαn
  let φ : ℝ → ℝ := fun q ↦ -α * Real.log q
  let δ₂ : ℝ → ℝ := fun q ↦ (1 / 2) * β * pgAutGamma α n * q ^ (-2 / pgAutGamma α n)
  have hconst_aut : isConstOn (autonomousFirstIntegral φ δ₂ x) s := by
    refine autonomousFirstIntegral_const hs hpre hjac ?_ ?_ ?_ hx hdx
    · intro t ht
      have hxt := hpos t ht
      have hexp : Real.exp (φ (x t)) = (x t) ^ (-α) := by
        dsimp only [φ]; rw [mul_comm, Real.rpow_def_of_pos hxt]
      have hdδ : deriv δ₂ (x t) = (1 / 2) * β * pgAutGamma α n *
          ((-2 / pgAutGamma α n) * (x t) ^ (-2 / pgAutGamma α n - 1)) :=
        ((Real.hasDerivAt_rpow_const (Or.inl hxt.ne')).const_mul _).deriv
      have hexp_pow : -2 / pgAutGamma α n - 1 = n - α := by
        rw [pgAutGamma_def]; field_simp [hαn]; ring
      have hcoeff : (1 / 2) * β * pgAutGamma α n * (-2 / pgAutGamma α n) = -β := by
        field_simp [hγ_ne]
      have hmul_pow : (x t) ^ (-α) * (β * (x t) ^ n) = β * (x t) ^ (n - α) := by
        rw [mul_comm ((x t) ^ (-α)), mul_assoc, ← Real.rpow_add hxt]; congr 2
      rw [hexp, hdδ, hexp_pow, hmul_pow]
      linear_combination (x t) ^ (n - α) * hcoeff
    · exact fun t ht ↦ ((Real.hasDerivAt_log (hpos t ht).ne').const_mul (-α)).differentiableAt
    · exact fun t ht ↦
        ((Real.hasDerivAt_rpow_const (Or.inl (hpos t ht).ne')).const_mul _).differentiableAt
  intro t₁ ht₁ t₂ ht₂
  have hrel : ∀ t ∈ s, pgAutFirstIntegral α β n x t = 2 * autonomousFirstIntegral φ δ₂ x t := by
    intro t ht
    have hexp_t : Real.exp (φ (x t)) = (x t) ^ (-α) := by
      dsimp only [φ]; rw [mul_comm, Real.rpow_def_of_pos (hpos t ht)]
    rw [pgAutFirstIntegral_def, autonomousFirstIntegral_def, hexp_t]
    dsimp only [δ₂]; ring
  rw [hrel t₁ ht₁, hrel t₂ ht₂, hconst_aut t₁ ht₁ t₂ ht₂]

/-! ### 5. Painlevé–Gambier XVIII, XXI, XXII Specializations -/

/-- Parameter triple `(1, -4, 2)` for Painlevé–Gambier XVIII. -/
noncomputable def pgParamsXVIII : ℝ × ℝ × ℝ := (1, -4, 2)
/-- Parameter triple `(3/2, -3, 2)` for Painlevé–Gambier XXI. -/
noncomputable def pgParamsXXI : ℝ × ℝ × ℝ := (3 / 2, -3, 2)
/-- Parameter triple `(3/2, 1, 0)` for Painlevé–Gambier XXII. -/
noncomputable def pgParamsXXII : ℝ × ℝ × ℝ := (3 / 2, 1, 0)

/-- Exponent `\gamma = -1` for Painlevé–Gambier XVIII. -/
@[simp] theorem pgAutGamma_XVIII : pgAutGamma 1 2 = -1 := by norm_num [pgAutGamma_def]
/-- Exponent `\gamma = -4/3` for Painlevé–Gambier XXI. -/
@[simp] theorem pgAutGamma_XXI : pgAutGamma (3 / 2) 2 = -4 / 3 := by norm_num [pgAutGamma_def]
/-- Exponent `\gamma = 4` for Painlevé–Gambier XXII. -/
@[simp] theorem pgAutGamma_XXII : pgAutGamma (3 / 2) 0 = 4 := by norm_num [pgAutGamma_def]

/-- Specialization to Painlevé–Gambier XVIII `(1, -4, 2)`. -/
theorem pgXVIII_nonlocalConstant_and_firstIntegral_const
    {sgn : ℝ} {x : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hsgn : sgn ^ 2 = 1) (hsol : isPainleveGambierAutSol 1 (-4) 2 x s)
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t) (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t)
    (hcont : ContinuousOn (fun t ↦ (x t) ^ (((2 : ℝ) - 1) / 2)) s) :
    isConstOn (pgAutNonlocalConstant sgn 1 (-4) 2 x t₀) s ∧
      isConstOn (pgAutFirstIntegral 1 (-4) 2 x) s :=
  ⟨pgAutNonlocalConstant_const hs hpre ht₀ hsgn (by norm_num) (by norm_num) hsol hx hdx hcont,
    pgAutFirstIntegral_const hs hpre (by norm_num) hsol hx hdx⟩

/-- Specialization to Painlevé–Gambier XXI `(3/2, -3, 2)`. -/
theorem pgXXI_nonlocalConstant_and_firstIntegral_const
    {sgn : ℝ} {x : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hsgn : sgn ^ 2 = 1) (hsol : isPainleveGambierAutSol (3 / 2) (-3) 2 x s)
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t) (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t)
    (hcont : ContinuousOn (fun t ↦ (x t) ^ (((2 : ℝ) - 1) / 2)) s) :
    isConstOn (pgAutNonlocalConstant sgn (3 / 2) (-3) 2 x t₀) s ∧
      isConstOn (pgAutFirstIntegral (3 / 2) (-3) 2 x) s :=
  ⟨pgAutNonlocalConstant_const hs hpre ht₀ hsgn (by norm_num) (by norm_num) hsol hx hdx hcont,
    pgAutFirstIntegral_const hs hpre (by norm_num) hsol hx hdx⟩

/-- Specialization to Painlevé–Gambier XXII `(3/2, 1, 0)`. -/
theorem pgXXII_firstIntegral_const
    {x : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s)
    (hsol : isPainleveGambierAutSol (3 / 2) 1 0 x s)
    (hx : ∀ t ∈ s, DifferentiableAt ℝ x t) (hdx : ∀ t ∈ s, DifferentiableAt ℝ (deriv x) t) :
    isConstOn (pgAutFirstIntegral (3 / 2) 1 0 x) s :=
  pgAutFirstIntegral_const hs hpre (by norm_num) hsol hx hdx

/-- Non-vacuity witness on Painlevé–Gambier XVIII `(\alpha, \beta, n) = (1, -4, 2)`:
`x(t) = t^{-2}` on `(0, \infty)` solves `\ddot{x} - \frac{1}{2} x^{-1} \dot{x}^2 - 4 x^2 = 0`,
and both `pgAutNonlocalConstant sgn 1 (-4) 2 x 1` (`sgn ^ 2 = 1`) and
`pgAutFirstIntegral 1 (-4) 2 x` are constant on `(0, \infty)`. -/
theorem pgXVIII_powerTrajectory_witness {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    let x : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ)
    isPainleveGambierAutSol 1 (-4) 2 x (Set.Ioi 0) ∧
      isConstOn (pgAutNonlocalConstant sgn 1 (-4) 2 x 1) (Set.Ioi 0) ∧
      isConstOn (pgAutFirstIntegral 1 (-4) 2 x) (Set.Ioi 0) := by
  intro x
  have hx_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), deriv x t = -2 * t ^ (-3 : ℝ) := fun t ht ↦ by
    convert (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv using 2; norm_num
  have hdx_hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv x) (6 * t ^ (-4 : ℝ)) t := by
    intro t ht
    have hd : HasDerivAt (fun u : ℝ ↦ -2 * u ^ (-3 : ℝ)) (6 * t ^ (-4 : ℝ)) t := by
      convert (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-2) using 1
      rw [show (-3 : ℝ) - 1 = -4 by norm_num]; ring
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hx_deriv)
  have hsol : isPainleveGambierAutSol 1 (-4) 2 x (Set.Ioi 0) := by
    refine ⟨fun t ht ↦ Real.rpow_pos_of_pos ht (-2), fun t ht ↦ ?_⟩
    rw [(hdx_hd t ht).deriv, hx_deriv t ht]
    dsimp only [x]
    have hmul : (t ^ (-2 : ℝ))⁻¹ * (-2 * t ^ (-3 : ℝ)) ^ 2 = 4 * t ^ (-4 : ℝ) := by
      calc (t ^ (-2 : ℝ))⁻¹ * (-2 * t ^ (-3 : ℝ)) ^ 2
          = 4 * (t ^ (-2 : ℝ))⁻¹ * (t ^ (-3 : ℝ) * t ^ (-3 : ℝ)) := by ring
        _ = 4 * (t ^ (2 : ℝ) * t ^ (-6 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← mul_assoc]
            norm_num
        _ = 4 * t ^ (-4 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
    rw [show (t ^ (-2 : ℝ)) ^ (2 : ℝ) = t ^ (-4 : ℝ) by rw [← Real.rpow_mul ht.le]; norm_num]
    linear_combination -(1 / 2) * hmul
  have hx_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ x t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).differentiableAt
  have hcont : ContinuousOn (fun t ↦ (x t) ^ (((2 : ℝ) - 1) / 2)) (Set.Ioi 0) :=
    ContinuousOn.rpow_const (fun t ht ↦ (hx_diff t ht).continuousAt.continuousWithinAt) fun t ht ↦
      Or.inl (Real.rpow_pos_of_pos ht (-2)).ne'
  have hpair := pgXVIII_nonlocalConstant_and_firstIntegral_const isOpen_Ioi isPreconnected_Ioi
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hsgn hsol hx_diff
    (fun t ht ↦ (hdx_hd t ht).differentiableAt) hcont
  exact ⟨hsol, hpair.1, hpair.2⟩

/-- Counterexample showing that the printed sign pairing `\mp \sqrt{\beta/\gamma}` in
`\eqref{eq:r1}` fails when `\gamma = 2/(\alpha - n - 1) > 0`: for Painlevé–Gambier XXII
`(\alpha, \beta, n) = (3/2, 1, 0)` (`\gamma = 4 > 0`), `x(t) = t^2` solves
`\ddot{x} - \frac{3}{4} x^{-1} \dot{x}^2 + 1 = 0` on `(0, \infty)`, yet
`pgAutNonlocalConstant 1 (3/2) 1 0 x 1 1 = 4 ≠ 2 = pgAutNonlocalConstant 1 (3/2) 1 0 x 1 2`. -/
theorem pgXXII_source_r1_ne_const :
    let x : ℝ → ℝ := fun t ↦ t ^ 2
    isPainleveGambierAutSol (3 / 2) 1 0 x (Set.Ioi 0) ∧
      pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 1 ≠
        pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 2 := by
  intro x
  have hdx : ∀ t : ℝ, deriv x t = 2 * t := fun t ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · ext u; simp
      · simp [mul_comm]
    exact hd.deriv
  have hddx : ∀ t : ℝ, deriv (deriv x) t = 2 := fun t ↦ by
    have heq : deriv x = fun u : ℝ ↦ 2 * u := funext hdx
    rw [heq]
    have hd : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      convert (hasDerivAt_id t).const_mul (2 : ℝ) using 1
      · ext u; simp
      · simp
    exact hd.deriv
  have hsol : isPainleveGambierAutSol (3 / 2) 1 0 x (Set.Ioi 0) := by
    refine ⟨fun t ht ↦ sq_pos_of_pos ht, fun t ht ↦ ?_⟩
    rw [hddx t, hdx t]
    dsimp only [x]
    rw [Real.rpow_zero]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  refine ⟨hsol, ?_⟩
  have hsqrt4 : Real.sqrt (1 * pgAutGamma (3 / 2) 0) = 2 := by
    rw [pgAutGamma_XXII, one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_quarter : Real.sqrt (1 / pgAutGamma (3 / 2) 0) = 1 / 2 := by
    rw [pgAutGamma_XXII, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hv1 : pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 1 = 4 := by
    rw [pgAutNonlocalConstant_def, hdx 1, hsqrt4, pgAutGamma_XXII, intervalIntegral.integral_same]
    dsimp only [x]
    norm_num
  have hint : (∫ τ in (1 : ℝ)..2, (x τ) ^ (((0 : ℝ) - 1) / 2)) = Real.log 2 := by
    have hcongr : (∫ τ in (1 : ℝ)..2, (x τ) ^ (((0 : ℝ) - 1) / 2)) =
        ∫ τ in (1 : ℝ)..2, τ⁻¹ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
      have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ.1
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτpos.le, ← Real.rpow_neg_one]
      congr 1
      norm_num
    have hprim : ∀ τ ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt Real.log τ⁻¹ τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
      exact Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hτ.1).ne'
    have hcont : ContinuousOn (fun τ : ℝ ↦ τ⁻¹) (Set.uIcc 1 2) :=
      continuousOn_inv₀.mono fun τ hτ h0 ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
        simp at h0
        linarith [hτ.1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont.intervalIntegrable,
      Real.log_one, sub_zero]
  have hv2 : pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 2 = 2 := by
    rw [pgAutNonlocalConstant_def, hdx 2, hsqrt4, hsqrt_quarter, pgAutGamma_XXII, hint]
    dsimp only [x]
    have hp1 : ((2 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ) / 2) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    have hp2 : ((2 : ℝ) ^ 2) ^ (-1 / (4 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    have hexp : Real.exp (-1 * (1 / 2) * Real.log 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    rw [hp1, hp2, hexp]
    have h2split : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; norm_num
    rw [h2split, Real.rpow_neg_one]
    have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_add zero_lt_two, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
        Real.rpow_neg_one]
      norm_num
    calc (2 * 2 * (2⁻¹ * (2 : ℝ) ^ (-(1 / 2 : ℝ))) + 1 * 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          (2 : ℝ) ^ (-(1 / 2 : ℝ))
        = 4 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 2 := by rw [hsq]; norm_num
  rw [hv1, hv2]
  norm_num

end Papers.arxiv_2203_12219

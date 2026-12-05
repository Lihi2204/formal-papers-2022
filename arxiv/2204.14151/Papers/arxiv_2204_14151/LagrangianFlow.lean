/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TwoComponentDP.WellPosedness
public import Papers.arxiv_2204_14151.Nonlinearities

import PaperLib.Analysis.PseudoParabolic.Resolvent1D
import PaperLib.Analysis.PseudoParabolic.Sobolev1D
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Two-Component Degasperis–Procesi Equations, Lagrangian Flow, and Duhamel Formula

This module formalizes the PDE formulations `\eqref{dp0}` and `\eqref{dp}`, their equivalence
and uniqueness on `[0, 1]`, the Lagrangian flow-map `\eqref{flow}`, the frequency-localized
Duhamel identity `\eqref{l6}`, and the auxiliary transport equation `\eqref{E}` in
`arXiv:2204.14151`:

1. **PDE formulations `\eqref{dp0}` and `\eqref{dp}`**: `IsTwoComponentDPSolutionOn` (momentum
   form `\eqref{dp0}` with `(k₁, k₂, k₃) = (1, 1, 1)` and `m = u - u_{xx}`),
   `IsTwoComponentDPHamiltonianSolutionOn` (nonlocal hyperbolic form `\eqref{dp}`), their exact
   equivalence `isTwoComponentDPSolutionOn_iff`, zero-solution non-vacuity witnesses, and
   unconditional uniqueness `eqOn_of_isTwoComponentDPSolutionOn` on `[0, 1]`.
2. **Lagrangian flow `\eqref{flow}` and transport differentiation**: `lagrangianFlow`, its
   bijectivity `lagrangianFlowEquiv`, supremum-norm invariance `iSup_norm_comp_lagrangianFlow`,
   and the general two-variable chain rule `hasDerivWithinAt_comp_flow` along `ψ`.
3. **Continuous dyadic block representatives and Duhamel formula `\eqref{l6}`**: `lpBlockEval`
   (Schwartz convolution representative of `Δ_k`), `lpCommutatorEval` (continuous representative
   of `[u, Δ_k] ∂_x v`), exact norm agreement `iSup_norm_lpBlockEval_eq_norm_block`, and the
   pointwise integral Duhamel identity `lpBlockEval_comp_lagrangianFlow_eq_integral`.
4. **Auxiliary transport equation `\eqref{E}`**: `hasDerivWithinAt_dpNonlinE`, proving
   `∂_t E(ρ) + u ∂_x E(ρ) = G(u, ρ)` in `H¹(ℝ)` along any solution `(u, ρ)` of `\eqref{dp}`.

## Main declarations

* `Papers.arxiv_2204_14151.IsTwoComponentDPSolutionOn`,
  `Papers.arxiv_2204_14151.IsTwoComponentDPHamiltonianSolutionOn`,
  `Papers.arxiv_2204_14151.isTwoComponentDPSolutionOn_iff`,
  `Papers.arxiv_2204_14151.eqOn_of_isTwoComponentDPHamiltonianSolutionOn`,
  `Papers.arxiv_2204_14151.eqOn_of_isTwoComponentDPSolutionOn`
* `Papers.arxiv_2204_14151.lagrangianFlow`, `Papers.arxiv_2204_14151.lagrangianFlowEquiv`,
  `Papers.arxiv_2204_14151.hasDerivWithinAt_comp_flow`
* `Papers.arxiv_2204_14151.lpBlockEval`, `Papers.arxiv_2204_14151.lpCommutatorEval`,
  `Papers.arxiv_2204_14151.lpBlockEval_comp_lagrangianFlow_eq_integral`
* `Papers.arxiv_2204_14151.hasDerivWithinAt_dpNonlinE`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 1 `\eqref{dp0}`–
  `\eqref{dp}`, Section 3.2 `\eqref{flow}`, `\eqref{vfl}`, `\eqref{l6}`, and `\eqref{E}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff Convolution ENNReal NNReal Real SchwartzMap

/-! ### 1. Two-Component Degasperis–Procesi Systems `\eqref{dp0}` and `\eqref{dp}` -/

/-- Momentum-form solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` of the two-component Degasperis–Procesi
equation with `(k₁, k₂, k₃) = (1, 1, 1)` and `m = u - u_{xx}`:
`∂_t m + 3 m u_x + m_x u + ρ ρ_x = 0` in `H⁰(ℝ)` and `∂_t ρ + u ρ_x + 2 u_x ρ = 0` in `H¹(ℝ)`,
with initial data `(u(0), ρ(0)) = (u₀, ρ₀)`. -/
abbrev IsTwoComponentDPSolutionOn (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) : Prop :=
  PDE.TwoComponentDP.IsSolutionOn (Icc 0 1) u₀ ρ₀ u ρ

/-- Nonlocal hyperbolic-form solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` of the two-component
Degasperis–Procesi system:
`∂_t u + u u_x = F(u) + E(ρ)` in `H²(ℝ)` and `∂_t ρ + u ρ_x = -2 u_x ρ` in `H¹(ℝ)`,
with initial data `(u(0), ρ(0)) = (u₀, ρ₀)`. -/
abbrev IsTwoComponentDPHamiltonianSolutionOn (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) : Prop :=
  PDE.TwoComponentDP.IsHamiltonianSolutionOn (Icc 0 1) u₀ ρ₀ u ρ

/-- **Exact equivalence of the momentum and nonlocal hyperbolic formulations**: for
`(u, ρ) ∈ C([0, 1]; H³ × H²)`, solving the momentum form with `(k₁, k₂, k₃) = (1, 1, 1)` is
equivalent to solving the nonlocal hyperbolic two-component Degasperis–Procesi system. -/
theorem isTwoComponentDPSolutionOn_iff (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) :
    IsTwoComponentDPSolutionOn u₀ ρ₀ u ρ ↔ IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ :=
  PDE.TwoComponentDP.isSolutionOn_iff (Icc 0 1) u₀ ρ₀ u ρ

/-- Non-vacuity witness: `(u, ρ) = (0, 0)` solves the nonlocal hyperbolic system on `[0, 1]`. -/
theorem isTwoComponentDPHamiltonianSolutionOn_zero :
    IsTwoComponentDPHamiltonianSolutionOn 0 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  PDE.TwoComponentDP.isHamiltonianSolutionOn_zero (Icc 0 1)

/-- Non-vacuity witness: `(u, ρ) = (0, 0)` solves the momentum-form system on `[0, 1]`. -/
theorem isTwoComponentDPSolutionOn_zero :
    IsTwoComponentDPSolutionOn 0 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  PDE.TwoComponentDP.isSolutionOn_zero (Icc 0 1)

/-- Unconditional uniqueness on `[0, 1]` for nonlocal hyperbolic-form solutions
`IsTwoComponentDPHamiltonianSolutionOn`. -/
theorem eqOn_of_isTwoComponentDPHamiltonianSolutionOn
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u₁ u₂ : ℝ → RealHk 3} {ρ₁ ρ₂ : ℝ → RealHk 2}
    (h₁ : IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u₁ ρ₁)
    (h₂ : IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u₂ ρ₂) :
    Set.EqOn u₁ u₂ (Icc 0 1) ∧ Set.EqOn ρ₁ ρ₂ (Icc 0 1) :=
  PDE.TwoComponentDP.eqOn_of_isHamiltonianSolutionOn_Icc zero_le_one h₁ h₂

/-- Unconditional uniqueness on `[0, 1]` for momentum-form solutions
`IsTwoComponentDPSolutionOn`. -/
theorem eqOn_of_isTwoComponentDPSolutionOn
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u₁ u₂ : ℝ → RealHk 3} {ρ₁ ρ₂ : ℝ → RealHk 2}
    (h₁ : IsTwoComponentDPSolutionOn u₀ ρ₀ u₁ ρ₁)
    (h₂ : IsTwoComponentDPSolutionOn u₀ ρ₀ u₂ ρ₂) :
    Set.EqOn u₁ u₂ (Icc 0 1) ∧ Set.EqOn ρ₁ ρ₂ (Icc 0 1) :=
  eqOn_of_isTwoComponentDPHamiltonianSolutionOn
    ((isTwoComponentDPSolutionOn_iff u₀ ρ₀ u₁ ρ₁).1 h₁)
    ((isTwoComponentDPSolutionOn_iff u₀ ρ₀ u₂ ρ₂).1 h₂)

/-! ### 2. General Two-Variable Chain Rule and Lagrangian Flow `\eqref{flow}` -/

/-- **Two-variable chain rule along a curve on `[0, 1]`**: if `γ : ℝ → ℝ` has derivative `v_γ`
within `[0, 1]` at `t`, `τ ↦ Φ τ (γ t)` has derivative `Φ_t` within `[0, 1]` at `t`, and `Φ τ` has
spatial derivative `Φ_x τ` jointly continuous on `[0, 1] × ℝ`, then
`d/dt [Φ(t, γ(t))] = Φ_t + v_γ • Φ_x(t, γ(t))` within `[0, 1]`. -/
theorem hasDerivWithinAt_comp_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ Φ_x : ℝ → ℝ → E} {γ : ℝ → ℝ} {t v_γ : ℝ} {Φ_t : E}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : HasDerivWithinAt γ v_γ (Icc 0 1) t)
    (hΦ_t : HasDerivWithinAt (fun τ ↦ Φ τ (γ t)) Φ_t (Icc 0 1) t)
    (hΦ_x : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, HasDerivAt (Φ τ) (Φ_x τ y) y)
    (hΦ_x_cont : ContinuousOn (Function.uncurry Φ_x) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    HasDerivWithinAt (fun τ ↦ Φ τ (γ τ)) (Φ_t + v_γ • Φ_x t (γ t)) (Icc 0 1) t :=
  PDE.TwoComponentDP.hasDerivWithinAt_comp_flow_Icc ht hγ hΦ_t hΦ_x hΦ_x_cont

/-- Joint continuity of `(t, x) ↦ TauCeti.wkpEval1D k hk (v t) x` on `[0, 1] × ℝ` for any
`v ∈ C([0, 1]; H^k(ℝ))` (`1 ≤ k`). -/
theorem continuousOn_wkpEval1D_uncurry {k : ℕ} (hk : 1 ≤ k) {v : ℝ → RealHk k}
    (hv : ContinuousOn v (Icc 0 1)) :
    ContinuousOn (Function.uncurry fun t x ↦ TauCeti.wkpEval1D k hk (v t) x)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
  PDE.TwoComponentDP.continuousOn_wkpEval1D_uncurry_Icc hk hv

/-- Global spatial Lipschitz bound for `TauCeti.wkpEval1D (k + 1) _ u` with constant
`lInftyNormHk hk (TauCeti.wkpDeriv1D k u)`. -/
theorem abs_wkpEval1D_sub_le {k : ℕ} (hk : 1 ≤ k) (u : RealHk (k + 1)) (x y : ℝ) :
    |TauCeti.wkpEval1D (k + 1) (by omega) u x - TauCeti.wkpEval1D (k + 1) (by omega) u y| ≤
      lInftyNormHk hk (TauCeti.wkpDeriv1D k u) * |x - y| :=
  PDE.TwoComponentDP.abs_wkpEval1D_sub_le hk u x y

/-- Uniform spatial Lipschitz constant on `[0, 1]` for `u ∈ C([0, 1]; H³(ℝ))`. -/
theorem exists_uniform_lip_wkpEval1D {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      ‖TauCeti.wkpEval1D 3 (by omega) (u t) x - TauCeti.wkpEval1D 3 (by omega) (u t) y‖ ≤
        K * ‖x - y‖ :=
  PDE.TwoComponentDP.exists_uniform_lip_wkpEval1D_Icc hu

/-- **Lagrangian flow-map** associated to `u : ℝ → RealHk 3` on `[0, 1]`:
`d/dt ψ(t, x) = u(t, ψ(t, x))`, `ψ(0, x) = x`. -/
abbrev lagrangianFlow (u : ℝ → RealHk 3) (t x : ℝ) : ℝ :=
  PDE.TwoComponentDP.lagrangianFlowOn 1 u t x

theorem lagrangianFlow_zero (u : ℝ → RealHk 3) (x : ℝ) : lagrangianFlow u 0 x = x :=
  PDE.TwoComponentDP.lagrangianFlowOn_zero zero_le_one u x

theorem continuousOn_lagrangianFlow {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1)) (x : ℝ) :
    ContinuousOn (fun t ↦ lagrangianFlow u t x) (Icc 0 1) :=
  PDE.TwoComponentDP.continuousOn_lagrangianFlowOn zero_le_one hu x

theorem hasDerivWithinAt_lagrangianFlow {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ lagrangianFlow u τ x)
      (TauCeti.wkpEval1D 3 (by omega) (u t) (lagrangianFlow u t x)) (Icc 0 1) t :=
  PDE.TwoComponentDP.hasDerivWithinAt_lagrangianFlowOn zero_le_one hu x ht

/-- For fixed `t ∈ [0, 1]`, the Lagrangian flow-map `x ↦ ψ(t, x)` is a bijection `ℝ ≃ ℝ`
(in fact a homeomorphism / `C¹` diffeomorphism). -/
abbrev lagrangianFlowEquiv {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ℝ ≃ ℝ :=
  PDE.TwoComponentDP.lagrangianFlowOnEquiv zero_le_one hu ht

theorem lagrangianFlowEquiv_apply {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    lagrangianFlowEquiv hu ht x = lagrangianFlow u t x :=
  PDE.TwoComponentDP.lagrangianFlowOnEquiv_apply zero_le_one hu ht x

/-- `L^∞` invariance under composition with the Lagrangian flow-map `ψ(t, ·)`. -/
theorem iSup_norm_comp_lagrangianFlow {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (g : ℝ → E) :
    (⨆ x : ℝ, ‖g (lagrangianFlow u t x)‖) = ⨆ y : ℝ, ‖g y‖ :=
  PDE.TwoComponentDP.iSup_norm_comp_lagrangianFlowOn zero_le_one hu ht g

/-- **Physical-space transport differentiation along `ψ`**: if `v ∈ C([0, 1]; H^{k+1}(ℝ))`
(`1 ≤ k`) has derivative `v'` within `[0, 1]` in `H^k(ℝ)`, then for every `x : ℝ` and
`t ∈ [0, 1]`,
`d/dt [v(t, ψ(t, x))] = v'(t, ψ(t, x)) + u(t, ψ(t, x)) · (∂_x v)(t, ψ(t, x))`. -/
theorem hasDerivWithinAt_wkpEval1D_comp_flow {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    {v : ℝ → RealHk (k + 1)} {v' : ℝ → RealHk k}
    (hv_c : ContinuousOn v (Icc 0 1))
    (hv_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder k (v τ)) (v' t) (Icc 0 1) t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ TauCeti.wkpEval1D (k + 1) (by omega) (v τ) (lagrangianFlow u τ x))
      (TauCeti.wkpEval1D k hk (v' t) (lagrangianFlow u t x) +
        TauCeti.wkpEval1D 3 (by omega) (u t) (lagrangianFlow u t x) *
          TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v t)) (lagrangianFlow u t x))
      (Icc 0 1) t :=
  PDE.TwoComponentDP.hasDerivWithinAt_wkpEval1D_comp_flow_Icc zero_le_one hk hu hv_c hv_d x ht

/-- **Physical-space Duhamel formula along `ψ`**: if `v ∈ C([0, 1]; H^{k+1}(ℝ))` solves
`∂_t v + u ∂_x v = P` in `H^k(ℝ)` on `[0, 1]` with `P ∈ C([0, 1]; H^k(ℝ))`, then
`v(t, ψ(t, x)) = v(0, x) + ∫ τ in 0..t, P(τ, ψ(τ, x))`. -/
theorem wkpEval1D_comp_lagrangianFlow_eq_integral {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    {v : ℝ → RealHk (k + 1)} {v' P : ℝ → RealHk k}
    (hv_c : ContinuousOn v (Icc 0 1)) (hP_c : ContinuousOn P (Icc 0 1))
    (hv_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder k (v τ)) (v' t) (Icc 0 1) t)
    (heq_pt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      TauCeti.wkpEval1D k hk (v' t) y +
        TauCeti.wkpEval1D 3 (by omega) (u t) y *
          TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v t)) y =
      TauCeti.wkpEval1D k hk (P t) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wkpEval1D (k + 1) (by omega) (v t) (lagrangianFlow u t x) =
      TauCeti.wkpEval1D (k + 1) (by omega) (v 0) x +
        ∫ τ in (0 : ℝ)..t, TauCeti.wkpEval1D k hk (P τ) (lagrangianFlow u τ x) :=
  PDE.TwoComponentDP.wkpEval1D_comp_lagrangianFlowOn_eq_integral
    zero_le_one hk hu hv_c hP_c hv_d heq_pt x ht

/-! ### 3. Continuous Dyadic Block Representative and Duhamel Formula `\eqref{l6}` -/

/-- The `k`-th inhomogeneous Littlewood–Paley frequency multiplier symbol as a Schwartz function. -/
def lpSymbol (k : ℕ) : 𝓢(ℝ, ℂ) :=
  ((paperChi.hasCompactSupport_inhomogeneousLittlewoodPaley k).comp_left
      Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (paperChi.contDiff_inhomogeneousLittlewoodPaley k))

/-- Spatial convolution kernel `K_k = 𝓕⁻ (ψ_k) ∈ 𝓢(ℝ, ℂ)` of the `k`-th dyadic block `Δ_k`. -/
def lpKernel (k : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpSymbol k)

theorem coe_lpSymbol (k : ℕ) :
    (lpSymbol k : ℝ → ℂ) = fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley k ξ : ℂ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- Continuous pointwise representative of the `k`-th dyadic block `(Δ_k v)(x)` for `v ∈ H¹(ℝ)`:
`(Δ_k v)(x) = ∫ y, K_k(y) · v(x - y) dy`. -/
def lpBlockEval (k : ℕ) (v : RealHk 1) (x : ℝ) : ℂ :=
  ∫ y : ℝ, lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v (x - y) : ℂ)

private lemma integrable_lpKernel_mul_wkpEval (k : ℕ) (v : RealHk 1) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v (x - y) : ℂ)) volume := by
  refine ((lpKernel k).integrable.norm.mul_const (lInftyNormHk le_rfl v)).mono' ?_ (.of_forall
    fun y ↦ ?_)
  · exact ((lpKernel k).continuous.mul (Complex.continuous_ofReal.comp
      ((TauCeti.wkpEval1D 1 le_rfl v).continuous.comp (continuous_const.sub continuous_id)))
      ).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_wkpEval1D_le_lInftyNormHk le_rfl v (x - y))
      (norm_nonneg _)

theorem norm_lpBlockEval_le (k : ℕ) (v : RealHk 1) (x : ℝ) :
    ‖lpBlockEval k v x‖ ≤ (∫ y : ℝ, ‖lpKernel k y‖) * lInftyNormHk le_rfl v := by
  dsimp only [lpBlockEval]
  calc ‖∫ y : ℝ, lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v (x - y) : ℂ)‖
      ≤ ∫ y : ℝ, ‖lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v (x - y) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, ‖lpKernel k y‖ * lInftyNormHk le_rfl v :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((lpKernel k).integrable.norm.mul_const _) (.of_forall fun y ↦ by
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (abs_wkpEval1D_le_lInftyNormHk le_rfl v (x - y))
              (norm_nonneg _))
    _ = (∫ y : ℝ, ‖lpKernel k y‖) * lInftyNormHk le_rfl v := integral_mul_const _ _

theorem lpBlockEval_add (k : ℕ) (v₁ v₂ : RealHk 1) (x : ℝ) :
    lpBlockEval k (v₁ + v₂) x = lpBlockEval k v₁ x + lpBlockEval k v₂ x := by
  dsimp only [lpBlockEval]
  have hrew : (fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl (v₁ + v₂) (x - y) : ℂ)) =
      fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v₁ (x - y) : ℂ) +
        lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v₂ (x - y) : ℂ) := by
    ext y; rw [map_add, _root_.add_apply, Complex.ofReal_add, mul_add]
  rw [hrew, integral_add (integrable_lpKernel_mul_wkpEval k v₁ x)
    (integrable_lpKernel_mul_wkpEval k v₂ x)]

theorem lpBlockEval_sub (k : ℕ) (v₁ v₂ : RealHk 1) (x : ℝ) :
    lpBlockEval k (v₁ - v₂) x = lpBlockEval k v₁ x - lpBlockEval k v₂ x := by
  dsimp only [lpBlockEval]
  have hrew : (fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl (v₁ - v₂) (x - y) : ℂ)) =
      fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v₁ (x - y) : ℂ) -
        lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v₂ (x - y) : ℂ) := by
    ext y
    rw [map_sub (TauCeti.wkpEval1D 1 le_rfl), _root_.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [hrew, integral_sub (integrable_lpKernel_mul_wkpEval k v₁ x)
    (integrable_lpKernel_mul_wkpEval k v₂ x)]

theorem lpBlockEval_smul (k : ℕ) (c : ℝ) (v : RealHk 1) (x : ℝ) :
    lpBlockEval k (c • v) x = c • lpBlockEval k v x := by
  dsimp only [lpBlockEval]
  have hrew : (fun y : ℝ ↦ lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl (c • v) (x - y) : ℂ)) =
      fun y : ℝ ↦ c • (lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl v (x - y) : ℂ)) := by
    ext y
    rw [map_smul, _root_.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring
  rw [hrew, integral_smul]

/-- Continuous `ℝ`-linear map `v ↦ (Δ_k v)(x)` from `RealHk 1` to `ℂ`. -/
def lpBlockEvalCLM (k : ℕ) (x : ℝ) : RealHk 1 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ lpBlockEval k v x
      map_add' := fun v₁ v₂ ↦ lpBlockEval_add k v₁ v₂ x
      map_smul' := fun c v ↦ lpBlockEval_smul k c v x }
    (∫ y : ℝ, ‖lpKernel k y‖) fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_lpBlockEval_le k v x).trans
        (mul_le_mul_of_nonneg_left (lInftyNormHk_le_norm le_rfl v)
          (integral_nonneg fun _ ↦ norm_nonneg _))

theorem continuous_lpBlockEval (k : ℕ) (v : RealHk 1) : Continuous (lpBlockEval k v) := by
  refine continuous_of_dominated
    (bound := fun y : ℝ ↦ ‖lpKernel k y‖ * lInftyNormHk le_rfl v)
    (fun x ↦ ((lpKernel k).continuous.mul (Complex.continuous_ofReal.comp
      ((TauCeti.wkpEval1D 1 le_rfl v).continuous.comp (continuous_const.sub continuous_id)))
      ).aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_wkpEval1D_le_lInftyNormHk le_rfl v (x - y))
        (norm_nonneg _))
    ((lpKernel k).integrable.norm.mul_const _)
    (.of_forall fun y ↦ continuous_const.mul (Complex.continuous_ofReal.comp
      ((TauCeti.wkpEval1D 1 le_rfl v).continuous.comp (continuous_id.sub continuous_const))))

theorem continuousOn_lpBlockEval_uncurry (k : ℕ) {v : ℝ → RealHk 1}
    (hv : ContinuousOn v (Icc 0 1)) :
    ContinuousOn (Function.uncurry fun t x ↦ lpBlockEval k (v t) x) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  set C_K : ℝ := ∫ y : ℝ, ‖lpKernel k y‖
  have hCK_nn : 0 ≤ C_K := integral_nonneg fun _ ↦ norm_nonneg _
  intro ⟨t, x⟩ ⟨ht, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hv t ht)
    (ε / (2 * (C_K + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.1 (continuous_lpBlockEval k (v t)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨τ, y⟩ ⟨hτ, _⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : ‖lpBlockEval k (v τ) y - lpBlockEval k (v t) y‖ < ε / 2 := by
    rw [← lpBlockEval_sub]
    calc ‖lpBlockEval k (v τ - v t) y‖
        ≤ C_K * lInftyNormHk le_rfl (v τ - v t) := norm_lpBlockEval_le k _ y
      _ ≤ (C_K + 1) * ‖v τ - v t‖ :=
          mul_le_mul (by linarith) (lInftyNormHk_le_norm le_rfl _) (lInftyNormHk_nonneg _ _)
            (by positivity)
      _ = (C_K + 1) * dist (v τ) (v t) := by rw [dist_eq_norm]
      _ < (C_K + 1) * (ε / (2 * (C_K + 1))) :=
          mul_lt_mul_of_pos_left (hδ₁ hτ (lt_of_lt_of_le hdist.1 (min_le_left _ _))) (by positivity)
      _ = ε / 2 := by field_simp [show C_K + 1 ≠ 0 by positivity]
  have h2 : ‖lpBlockEval k (v t) y - lpBlockEval k (v t) x‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₂ (lt_of_lt_of_le hdist.2 (min_le_right _ _))
  simp only [Function.uncurry, dist_eq_norm]
  calc ‖lpBlockEval k (v τ) y - lpBlockEval k (v t) x‖
      ≤ ‖lpBlockEval k (v τ) y - lpBlockEval k (v t) y‖ +
        ‖lpBlockEval k (v t) y - lpBlockEval k (v t) x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (lpBlockEval k (v τ) y - lpBlockEval k (v t) y)
          (lpBlockEval k (v t) y - lpBlockEval k (v t) x)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Spatial derivative of `lpBlockEval k v`: for `v : RealHk 2`,
`d/dx [(Δ_k v)(x)] = (Δ_k (∂_x v))(x)`. -/
theorem hasDerivAt_lpBlockEval (k : ℕ) (v : RealHk 2) (x₀ : ℝ) :
    HasDerivAt (lpBlockEval k (TauCeti.Wkp.lowerOrder 1 v))
      (lpBlockEval k (TauCeti.wkpDeriv1D 1 v) x₀) x₀ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x y ↦ lpKernel k y * (TauCeti.wkpEval1D 2 (by omega) v (x - y) : ℂ))
    (F' := fun x y ↦
      lpKernel k y * (TauCeti.wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 1 v) (x - y) : ℂ))
    (bound := fun y ↦ ‖lpKernel k y‖ * lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 v))
    (s := Set.univ) (x₀ := x₀) Filter.univ_mem
    (.of_forall fun x ↦ ((lpKernel k).continuous.mul (Complex.continuous_ofReal.comp
      ((TauCeti.wkpEval1D 2 (by omega) v).continuous.comp (continuous_const.sub continuous_id)))
      ).aestronglyMeasurable)
    (by
      have h1 := integrable_lpKernel_mul_wkpEval k (TauCeti.Wkp.lowerOrder 1 v) x₀
      simpa only [TauCeti.wkpEval1D_lowerOrder 1 le_rfl v] using h1)
    (((lpKernel k).continuous.mul (Complex.continuous_ofReal.comp
      ((TauCeti.wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 1 v)).continuous.comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (.of_forall fun y x _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_wkpEval1D_le_lInftyNormHk le_rfl _ (x - y))
        (norm_nonneg _))
    ((lpKernel k).integrable.norm.mul_const _)
    (.of_forall fun y x _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ TauCeti.wkpEval1D 2 (by omega) v (z - y))
          (TauCeti.wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 1 v) (x - y)) x := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (TauCeti.hasDerivAt_wkpEval1D 1 le_rfl v (x - y)).comp x
            ((hasDerivAt_id x).sub_const y)
      simpa only [mul_one] using (hd1.ofReal_comp).const_mul (lpKernel k y))
  have heq : lpBlockEval k (TauCeti.Wkp.lowerOrder 1 v) =
      fun x ↦ ∫ y : ℝ, lpKernel k y * (TauCeti.wkpEval1D 2 (by omega) v (x - y) : ℂ) := by
    ext x; dsimp only [lpBlockEval]; simp_rw [TauCeti.wkpEval1D_lowerOrder 1 le_rfl v]
  rw [heq]; exact h.2

/-- A continuous representative of an `L^∞(ℝ, ℂ)` element satisfies `‖g x‖ ≤ ‖f‖` everywhere and
`⨆ x, ‖g x‖ = ‖f‖`. -/
theorem norm_le_norm_lp_of_continuous_ae_eq {g : ℝ → ℂ} {f : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hg : Continuous g) (hae : g =ᵐ[volume] (f : ℝ → ℂ)) (x : ℝ) : ‖g x‖ ≤ ‖f‖ := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : ℝ | ‖f‖ < ‖g y‖} := isOpen_lt continuous_const hg.norm
  have hpos : 0 < volume {y : ℝ | ‖f‖ < ‖g y‖} := hopen.measure_pos volume ⟨x, hlt⟩
  have hbd : ∀ᵐ y ∂volume, ‖g y‖ ≤ ‖f‖ := by
    have hne : eLpNorm (f : ℝ → ℂ) (∞ : ℝ≥0∞) volume ≠ (∞ : ℝ≥0∞) := Lp.eLpNorm_ne_top f
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hne
    filter_upwards [hae, ae_le_eLpNormEssSup (f := (f : ℝ → ℂ)) (μ := volume)] with y hy1 hy2
    rw [hy1, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    have h1 := ENNReal.toReal_mono hne hy2
    simpa [toReal_eNorm] using h1
  have hzero : volume {y : ℝ | ‖f‖ < ‖g y‖} = 0 := by
    rw [ae_iff] at hbd
    exact measure_mono_null (fun y hy ↦ not_le.2 hy) hbd
  exact hpos.ne' hzero

theorem iSup_norm_eq_norm_lp_of_continuous_ae_eq {g : ℝ → ℂ}
    {f : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hg : Continuous g) (hae : g =ᵐ[volume] (f : ℝ → ℂ)) :
    (⨆ x : ℝ, ‖g x‖) = ‖f‖ := by
  refine le_antisymm (ciSup_le fun x ↦ norm_le_norm_lp_of_continuous_ae_eq hg hae x) ?_
  rw [Lp.norm_def]
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖) :=
    ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact norm_le_norm_lp_of_continuous_ae_eq hg hae x⟩
  have h1 : eLpNorm (f : ℝ → ℂ) (∞ : ℝ≥0∞) volume ≤ ENNReal.ofReal (⨆ x : ℝ, ‖g x‖) := by
    refine (eLpNorm_congr_ae hae.symm).trans_le ?_
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ le_ciSup hbdd x)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (Real.iSup_nonneg fun _ ↦ norm_nonneg _))

/-- `lpBlockEval k v` agrees a.e. with `(realHkToBesovInf 1 v).block k` (and with any `L^∞`
representative of `littlewoodPaleyBlock ℂ paperChi k (realHkToTempDist 1 v)`). -/
theorem lpBlockEval_ae_eq_block {p_idx : ℕ} (v : RealHk 1)
    {b : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hb : (b : 𝓢'(ℝ, ℂ)) = littlewoodPaleyBlock ℂ paperChi p_idx (realHkToTempDist 1 v)) :
    lpBlockEval p_idx v =ᵐ[volume] (b : ℝ → ℂ) := by
  obtain ⟨u₁, hu₁_dist, hu₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (lpSymbol p_idx)
      (realHkToLinfty le_rfl v) (q := (∞ : ℝ≥0∞)) (r := 1) le_rfl (by rw [inv_one, add_comm])
  have hEq : b = u₁ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, hb, littlewoodPaleyBlock_apply, ← coe_lpSymbol,
      ← toTempDist_realHkToLinfty le_rfl v, hu₁_dist]
  rw [hEq]
  filter_upwards [hu₁_ae] with x hx
  rw [hx, convolution_def]
  symm
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
    (coeFn_realHkToLinfty_ae le_rfl v)] with y hy
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, lpKernel, SchwartzMap.fourierInv_coe]
  rw [hy]

theorem iSup_norm_lpBlockEval_eq_norm_block (k : ℕ) (v : RealHk 1)
    {b : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hb : (b : 𝓢'(ℝ, ℂ)) = littlewoodPaleyBlock ℂ paperChi k (realHkToTempDist 1 v)) :
    (⨆ x : ℝ, ‖lpBlockEval k v x‖) = ‖b‖ :=
  iSup_norm_eq_norm_lp_of_continuous_ae_eq (continuous_lpBlockEval k v)
    (lpBlockEval_ae_eq_block v hb)

/-- Continuous pointwise commutator `[u, Δ_k] ∂_x v = u (Δ_k ∂_x v) - Δ_k (u ∂_x v)`. -/
def lpCommutatorEval (k : ℕ) (u : RealHk 3) (v : RealHk 2) (x : ℝ) : ℂ :=
  (TauCeti.wkpEval1D 3 (by omega) u x : ℂ) * lpBlockEval k (TauCeti.wkpDeriv1D 1 v) x -
    lpBlockEval k (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
      (TauCeti.wkpDeriv1D 1 v)) x

theorem continuous_lpCommutatorEval (k : ℕ) (u : RealHk 3) (v : RealHk 2) :
    Continuous (lpCommutatorEval k u v) :=
  ((Complex.continuous_ofReal.comp (TauCeti.wkpEval1D 3 (by omega) u).continuous).mul
      (continuous_lpBlockEval k (TauCeti.wkpDeriv1D 1 v))).sub
    (continuous_lpBlockEval k _)

theorem continuousOn_lpCommutatorEval_uncurry (k : ℕ) {u : ℝ → RealHk 3} {v : ℝ → RealHk 2}
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1)) :
    ContinuousOn (Function.uncurry fun t x ↦ lpCommutatorEval k (u t) (v t) x)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h1 : ContinuousOn (Function.uncurry fun t x ↦
      (TauCeti.wkpEval1D 3 (by omega) (u t) x : ℂ)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_wkpEval1D_uncurry (by omega) hu)
  have h2 : ContinuousOn (Function.uncurry fun t x ↦
      lpBlockEval k (TauCeti.wkpDeriv1D 1 (v t)) x) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_lpBlockEval_uncurry k ((TauCeti.wkpDeriv1D 1).continuous.comp_continuousOn hv)
  have hmul_c : ContinuousOn (fun t ↦
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
        (TauCeti.wkpDeriv1D 1 (v t))) (Icc 0 1) := by
    have hfn : (fun t ↦ wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
          (TauCeti.wkpDeriv1D 1 (v t))) =
        fun t ↦ wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrderL 2 (u t)))
          (TauCeti.wkpDeriv1D 1 (v t)) := by
      funext t; rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact continuous_wkpMulH1.comp_continuousOn
      ((((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        (TauCeti.Wkp.lowerOrderL 2).continuous).comp_continuousOn hu).prodMk
        ((TauCeti.wkpDeriv1D 1).continuous.comp_continuousOn hv))
  have h3 := continuousOn_lpBlockEval_uncurry k hmul_c
  exact (h1.mul h2).sub h3

/-- Pointwise bound `‖[u, Δ_k] ∂_x v (x)‖ ≤ ‖w‖` for any `L^∞` representative `w` of
`[Δ_k, u ∂_x] v` (with opposite sign `Δ_k (u ∂_x v) - u (Δ_k ∂_x v)`). -/
theorem norm_lpCommutatorEval_le (k : ℕ) (u : RealHk 3) (v : RealHk 2)
    {w : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hw : (w : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi k
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
            (realHkToLinfty (by omega) u)
            (realHkToLinfty le_rfl (TauCeti.wkpDeriv1D 1 v)) :
            Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
          (realHkToLinfty (by omega) u)
          ((realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 v)).block k) :
          Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ))) (x : ℝ) :
    ‖lpCommutatorEval k u v x‖ ≤ ‖w‖ := by
  have hae : lpCommutatorEval k u v =ᵐ[volume] (-w : Lp ℂ (∞ : ℝ≥0∞) volume) := by
    have hmul_eq : realHkToLinfty le_rfl
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
          (TauCeti.wkpDeriv1D 1 v)) =
        (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
          (realHkToLinfty (by omega) u) (realHkToLinfty le_rfl (TauCeti.wkpDeriv1D 1 v)) := by
      rw [realHkToLinfty_wkpMulH1, realHkToLinfty_lowerOrder, realHkToLinfty_lowerOrder]
    set g₁ : Lp ℂ (∞ : ℝ≥0∞) volume :=
      (realHkToBesovInf 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
        (TauCeti.wkpDeriv1D 1 v))).block k
    set g₂ : Lp ℂ (∞ : ℝ≥0∞) volume :=
      (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
        (realHkToLinfty (by omega) u)
        ((realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 v)).block k)
    have hw_eq : w = g₁ - g₂ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, hw, Lp.toTemperedDistribution_sub]
      congr 1
      dsimp only [g₁]
      rw [TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf,
        ← toTempDist_realHkToLinfty le_rfl, hmul_eq]
    have hg1_ae := lpBlockEval_ae_eq_block (p_idx := k)
      (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u)) (TauCeti.wkpDeriv1D 1 v))
      (b := g₁) (by rw [TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf])
    have hdv_ae := lpBlockEval_ae_eq_block (p_idx := k) (TauCeti.wkpDeriv1D 1 v)
      (b := (realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 v)).block k)
      (by rw [TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf])
    have hg2_ae : (g₂ : ℝ → ℂ) =ᵐ[volume]
        fun y ↦ (TauCeti.wkpEval1D 3 (by omega) u y : ℂ) *
          lpBlockEval k (TauCeti.wkpDeriv1D 1 v) y := by
      dsimp only [g₂]; rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := (∞ : ℝ≥0∞))
          (q := (∞ : ℝ≥0∞)) (r := (∞ : ℝ≥0∞)) (μ := volume) (realHkToLinfty (by omega) u)
          ((realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 v)).block k),
        coeFn_realHkToLinfty_ae (by omega) u, hdv_ae] with y h1 h2 h3
      rw [h1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h2, h3]
    filter_upwards [Lp.coeFn_neg w, hw_eq ▸ Lp.coeFn_sub g₁ g₂, hg1_ae, hg2_ae] with y hneg hsub
      h1 h2
    rw [hneg, Pi.neg_apply, hsub, Pi.sub_apply, ← h1, h2]
    dsimp only [lpCommutatorEval]; ring
  simpa only [norm_neg] using
    norm_le_norm_lp_of_continuous_ae_eq (continuous_lpCommutatorEval k u v) hae x

/-- **Frequency-localized Duhamel identity**:
for `v ∈ C([0, 1]; H²(ℝ))` and `P ∈ C([0, 1]; H¹(ℝ))` solving `∂_t v + u ∂_x v = P` in `H¹(ℝ)` on
`[0, 1]`, every dyadic block `Δ_k v` satisfies along the Lagrangian flow-map `ψ`:
`(Δ_k v)(t, ψ(t, x)) = (Δ_k v)(0, x) + ∫ τ in 0..t, ([u, Δ_k] ∂_x v)(τ, ψ(τ, x)) +
∫ τ in 0..t, (Δ_k P)(τ, ψ(τ, x))`. -/
theorem lpBlockEval_comp_lagrangianFlow_eq_integral (k : ℕ)
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 1))
    {v : ℝ → RealHk 2} {P : ℝ → RealHk 1}
    (hv_c : ContinuousOn v (Icc 0 1)) (hP_c : ContinuousOn P (Icc 0 1))
    (hPDE : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (v τ))
        (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
            (TauCeti.wkpDeriv1D 1 (v t)) + P t) (Icc 0 1) t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lpBlockEval k (TauCeti.Wkp.lowerOrder 1 (v t)) (lagrangianFlow u t x) =
      lpBlockEval k (TauCeti.Wkp.lowerOrder 1 (v 0)) x +
        (∫ τ in (0 : ℝ)..t, lpCommutatorEval k (u τ) (v τ) (lagrangianFlow u τ x)) +
        (∫ τ in (0 : ℝ)..t, lpBlockEval k (P τ) (lagrangianFlow u τ x)) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hv1_c : ContinuousOn (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (v τ)) (Icc 0 1) := by
    have hfn : (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (v τ)) =
        fun τ ↦ TauCeti.Wkp.lowerOrderL 1 (v τ) :=
      funext fun τ ↦ (TauCeti.Wkp.lowerOrderL_apply 1 (v τ)).symm
    rw [hfn]
    exact (TauCeti.Wkp.lowerOrderL 1).continuous.comp_continuousOn hv_c
  have hf_cont : ContinuousOn
      (fun τ ↦ lpBlockEval k (TauCeti.Wkp.lowerOrder 1 (v τ)) (lagrangianFlow u τ x)) (Icc 0 t) :=
    ((continuousOn_lpBlockEval_uncurry k hv1_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlow hu x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hR_cont : ContinuousOn
      (fun τ ↦ lpCommutatorEval k (u τ) (v τ) (lagrangianFlow u τ x)) (Icc 0 t) :=
    ((continuousOn_lpCommutatorEval_uncurry k hu hv_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlow hu x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hP_comp_cont : ContinuousOn
      (fun τ ↦ lpBlockEval k (P τ) (lagrangianFlow u τ x)) (Icc 0 t) :=
    ((continuousOn_lpBlockEval_uncurry k hP_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlow hu x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt
        (fun s ↦ lpBlockEval k (TauCeti.Wkp.lowerOrder 1 (v s)) (lagrangianFlow u s x))
        (lpCommutatorEval k (u τ) (v τ) (lagrangianFlow u τ x) +
          lpBlockEval k (P τ) (lagrangianFlow u τ x)) (Icc 0 1) τ := by
    have hΦ_t : HasDerivWithinAt
        (fun s ↦ lpBlockEval k (TauCeti.Wkp.lowerOrder 1 (v s)) (lagrangianFlow u τ x))
        (lpBlockEval k
          (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u τ)))
              (TauCeti.wkpDeriv1D 1 (v τ)) + P τ) (lagrangianFlow u τ x)) (Icc 0 1) τ := by
      have h1 := (lpBlockEvalCLM k (lagrangianFlow u τ x)).hasFDerivAt.comp_hasDerivWithinAt
        τ (hPDE τ hτ)
      exact h1
    have hΦ_x_cont : ContinuousOn
        (Function.uncurry fun s y ↦ lpBlockEval k (TauCeti.wkpDeriv1D 1 (v s)) y)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      continuousOn_lpBlockEval_uncurry k ((TauCeti.wkpDeriv1D 1).continuous.comp_continuousOn hv_c)
    have hch := hasDerivWithinAt_comp_flow hτ (hasDerivWithinAt_lagrangianFlow hu x hτ) hΦ_t
      (fun s _ y ↦ hasDerivAt_lpBlockEval k (v s) y) hΦ_x_cont
    have hrhs : lpBlockEval k
          (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u τ)))
              (TauCeti.wkpDeriv1D 1 (v τ)) + P τ) (lagrangianFlow u τ x) +
        TauCeti.wkpEval1D 3 (by omega) (u τ) (lagrangianFlow u τ x) •
          lpBlockEval k (TauCeti.wkpDeriv1D 1 (v τ)) (lagrangianFlow u τ x) =
        lpCommutatorEval k (u τ) (v τ) (lagrangianFlow u τ x) +
          lpBlockEval k (P τ) (lagrangianFlow u τ x) := by
      rw [lpBlockEval_add, ← neg_one_smul ℝ, lpBlockEval_smul, neg_one_smul, Complex.real_smul]
      dsimp only [lpCommutatorEval]; ring
    rwa [hrhs] at hch
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf_cont
    (fun τ hτ ↦ by
      have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      exact (hderiv τ (Ioo_subset_Icc_self hτ1)).hasDerivAt (Icc_mem_nhds hτ1.1 hτ1.2))
    ((hR_cont.add hP_comp_cont).intervalIntegrable_of_Icc ht.1)
  simp only [Pi.add_apply] at hftc
  rw [intervalIntegral.integral_add (hR_cont.intervalIntegrable_of_Icc ht.1)
    (hP_comp_cont.intervalIntegrable_of_Icc ht.1), lagrangianFlow_zero] at hftc
  rw [eq_add_of_sub_eq' hftc.symm, add_assoc]

/-! ### 4. Auxiliary Transport Equation `\eqref{E}` for `E(ρ)` -/

/-- **Auxiliary transport equation for `E(ρ)`**: along any nonlocal hyperbolic solution `(u, ρ)` on
`[0, 1]`, the nonlocal density term `E(ρ(t)) = -(1/2) ∂_x (1 - ∂_x²)⁻¹ (ρ(t)²)` satisfies
`∂_t E + u ∂_x E = G(u, ρ)` in `H¹(ℝ)`. -/
theorem hasDerivWithinAt_dpNonlinE {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
      (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
          (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ t)))) +
        TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u t) (ρ t)))
      (Icc 0 1) t := by
  let T : RealHk 1 →L[ℝ] RealHk 1 :=
    -(1 / 2 : ℝ) • ((TauCeti.Wkp.lowerOrderL 1).comp
      (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1))
  have hE_eq (τ : ℝ) :
      TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))) =
        T (wkpSqH1 (TauCeti.Wkp.lowerOrder 1 (ρ τ))) := by
    dsimp only [T]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, dpNonlinE_def]
    rw [TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply (k := 2), map_smul,
      ← TauCeti.Wkp.lowerOrderL_apply (k := 1), map_smul,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.helmholtzDerivResolvent1D_apply, TauCeti.helmholtzDerivResolvent1D_apply,
      TauCeti.lowerOrder_wkpDeriv1D, TauCeti.lowerOrder_helmholtzResolvent1D, lowerOrder_wkpSqH2]
  have hd_sq := hasDerivWithinAt_wkpSqH1 (hsol.2.2.2.2.2 t ht)
  have hcomp := T.hasFDerivAt.comp_hasDerivWithinAt t hd_sq
  have hfn : (fun τ ↦ T (wkpSqH1 (TauCeti.Wkp.lowerOrder 1 (ρ τ)))) =
      fun τ ↦ TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))) :=
    funext fun τ ↦ (hE_eq τ).symm
  rw [Function.comp_def, hfn] at hcomp
  convert hcomp using 1
  set u₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t))
  set ux₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u t))
  set ρ₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 (ρ t)
  set ρx₁ : RealHk 1 := TauCeti.wkpDeriv1D 1 (ρ t)
  set ρsq₁ : RealHk 1 := wkpSqH1 ρ₁
  have hT_eq_H0 (g : RealHk 1) :
      T g = -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0
        (TauCeti.Wkp.lowerOrder 0 g) := by
    dsimp only [T]
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.helmholtzDerivResolvent1D_apply,
      TauCeti.helmholtzDerivResolvent1D_apply, TauCeti.lowerOrder_wkpDeriv1D,
      TauCeti.lowerOrder_helmholtzResolvent1D]
  have halg0 : TauCeti.Wkp.lowerOrder 0
      ((2 : ℝ) • wkpMulH1 ρ₁ (-wkpMulH1 u₁ ρx₁ - (2 : ℝ) • wkpMulH1 ux₁ ρ₁)) =
      -TauCeti.wkpDeriv1D 0 (wkpMulH1 u₁ ρsq₁) -
        (3 : ℝ) • TauCeti.Wkp.lowerOrder 0 (wkpMulH1 ux₁ ρsq₁) := by
    rw [wkpDeriv1D_wkpMulH1 u₁ ρsq₁]
    have hdu₁ : TauCeti.wkpDeriv1D 0 u₁ = TauCeti.Wkp.lowerOrder 0 ux₁ := by
      dsimp only [u₁, ux₁]
      rw [← TauCeti.lowerOrder_wkpDeriv1D, ← TauCeti.lowerOrder_wkpDeriv1D]
    have hdρsq : TauCeti.wkpDeriv1D 0 ρsq₁ =
        (2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁) := by
      dsimp only [ρsq₁, ρ₁, ρx₁]
      rw [wkpDeriv1D_wkpSqH1, ← TauCeti.lowerOrder_wkpDeriv1D]
    rw [hdu₁, hdρsq]
    refine TauCeti.wkpValue1D_injective 0 (Lp.ext ?_)
    have h1 : (TauCeti.wkpValue1D 0 (TauCeti.Wkp.lowerOrder 0
        ((2 : ℝ) • wkpMulH1 ρ₁ (-wkpMulH1 u₁ ρx₁ - (2 : ℝ) • wkpMulH1 ux₁ ρ₁))) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ 2 * TauCeti.wkpEval1D 1 le_rfl ρ₁ x *
          (-(TauCeti.wkpEval1D 1 le_rfl u₁ x * TauCeti.wkpEval1D 1 le_rfl ρx₁ x) -
            2 * (TauCeti.wkpEval1D 1 le_rfl ux₁ x * TauCeti.wkpEval1D 1 le_rfl ρ₁ x)) := by
      rw [TauCeti.wkpValue1D_lowerOrder 0 _]
      filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl _] with x he
      rw [he, map_smul, _root_.smul_apply, smul_eq_mul, wkpEval1D_wkpMulH1, map_sub,
        _root_.sub_apply, map_neg, _root_.neg_apply, map_smul, _root_.smul_apply, smul_eq_mul,
        wkpEval1D_wkpMulH1, wkpEval1D_wkpMulH1]
      ring
    have h2 : (TauCeti.wkpValue1D 0
        (-(wkpMulH1H0 u₁ ((2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁)) +
          wkpMulH1H0 ρsq₁ (TauCeti.Wkp.lowerOrder 0 ux₁)) -
          (3 : ℝ) • TauCeti.Wkp.lowerOrder 0 (wkpMulH1 ux₁ ρsq₁)) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ -(TauCeti.wkpEval1D 1 le_rfl u₁ x *
            (2 * (TauCeti.wkpEval1D 1 le_rfl ρ₁ x * TauCeti.wkpEval1D 1 le_rfl ρx₁ x)) +
            (TauCeti.wkpEval1D 1 le_rfl ρ₁ x * TauCeti.wkpEval1D 1 le_rfl ρ₁ x) *
              TauCeti.wkpEval1D 1 le_rfl ux₁ x) -
          3 * (TauCeti.wkpEval1D 1 le_rfl ux₁ x *
            (TauCeti.wkpEval1D 1 le_rfl ρ₁ x * TauCeti.wkpEval1D 1 le_rfl ρ₁ x)) := by
      simp only [map_sub, map_neg, map_add, map_smul]
      rw [TauCeti.wkpValue1D_lowerOrder 0 (wkpMulH1 ux₁ ρsq₁)]
      filter_upwards [
        Lp.coeFn_sub
          (-(TauCeti.wkpValue1D 0 (wkpMulH1H0 u₁
              ((2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁))) +
            TauCeti.wkpValue1D 0 (wkpMulH1H0 ρsq₁ (TauCeti.Wkp.lowerOrder 0 ux₁))))
          ((3 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 ux₁ ρsq₁)),
        Lp.coeFn_neg (TauCeti.wkpValue1D 0 (wkpMulH1H0 u₁
            ((2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁))) +
          TauCeti.wkpValue1D 0 (wkpMulH1H0 ρsq₁ (TauCeti.Wkp.lowerOrder 0 ux₁))),
        Lp.coeFn_add (TauCeti.wkpValue1D 0 (wkpMulH1H0 u₁
            ((2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁))))
          (TauCeti.wkpValue1D 0 (wkpMulH1H0 ρsq₁ (TauCeti.Wkp.lowerOrder 0 ux₁))),
        Lp.coeFn_smul (3 : ℝ) (TauCeti.wkpValue1D 1 (wkpMulH1 ux₁ ρsq₁)),
        wkpValue1D_wkpMulH1H0_ae u₁ ((2 : ℝ) • wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁)),
        wkpValue1D_wkpMulH1H0_ae ρsq₁ (TauCeti.Wkp.lowerOrder 0 ux₁),
        Lp.coeFn_smul (2 : ℝ) (TauCeti.wkpValue1D 0 (wkpMulH1H0 ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁))),
        wkpValue1D_wkpMulH1H0_ae ρ₁ (TauCeti.Wkp.lowerOrder 0 ρx₁),
        TauCeti.wkpValue1D_lowerOrder 0 ρx₁ ▸ TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ρx₁,
        TauCeti.wkpValue1D_lowerOrder 0 ux₁ ▸ TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ux₁,
        TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpMulH1 ux₁ ρsq₁)]
        with x hs1 hn ha hsm3 hm1 hm2 hsm2 hm3 he1 he2 he3
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_smul] at *
      rw [hs1, hn, ha, hsm3, hm1, hm2, hsm2, hm3, he1, he2, he3, wkpEval1D_wkpMulH1,
        wkpEval1D_wkpSqH1]
      ring
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]; ring
  rw [hT_eq_H0, halg0, map_sub, map_neg, map_smul]
  have hterm1 : TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0
      (TauCeti.wkpDeriv1D 0 (wkpMulH1 u₁ ρsq₁)) =
      TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 1 (wkpMulH1 u₁ ρsq₁) - wkpMulH1 u₁ ρsq₁ := by
    have hcomm : TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0
        (TauCeti.wkpDeriv1D 0 (wkpMulH1 u₁ ρsq₁)) =
        TauCeti.wkpDeriv1D 1 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
          (wkpMulH1 u₁ ρsq₁)) := by
      rw [TauCeti.helmholtzDerivResolvent1D_apply, TauCeti.helmholtzDerivResolvent1D_apply,
        ← TauCeti.wkpDeriv1D_helmholtzResolvent1D]
    rw [hcomm]
    have hneg := neg_wkpDeriv1D_helmholtzDerivResolvent1D 1 (wkpMulH1 u₁ ρsq₁)
    have := congrArg Neg.neg hneg
    simpa only [neg_neg, neg_sub] using this
  have hterm2 : TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0
      (TauCeti.Wkp.lowerOrder 0 (wkpMulH1 ux₁ ρsq₁)) =
      TauCeti.Wkp.lowerOrder 1
        (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpMulH1 ux₁ ρsq₁)) := by
    rw [TauCeti.helmholtzDerivResolvent1D_apply, TauCeti.helmholtzDerivResolvent1D_apply,
      TauCeti.lowerOrder_wkpDeriv1D, TauCeti.lowerOrder_helmholtzResolvent1D]
  rw [hterm1, hterm2]
  have hdE : TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ t))) =
      (1 / 2 : ℝ) • (ρsq₁ - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 1 ρsq₁) := by
    rw [← TauCeti.lowerOrder_wkpDeriv1D, wkpDeriv1D_dpNonlinE, ← TauCeti.Wkp.lowerOrderL_apply,
      map_smul, map_sub, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      lowerOrder_wkpSqH2, TauCeti.lowerOrder_helmholtzResolvent1DMap, lowerOrder_wkpSqH2]
  have hG1 : TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u t) (ρ t)) =
      -(1 / 2 : ℝ) • wkpMulH1 u₁ (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 1 ρsq₁) +
        (1 / 2 : ℝ) • TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 1 (wkpMulH1 u₁ ρsq₁) +
        (3 / 2 : ℝ) • TauCeti.Wkp.lowerOrder 1
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpMulH1 ux₁ ρsq₁)) := by
    rw [dpNonlinG_def, ← TauCeti.Wkp.lowerOrderL_apply, map_add, map_add, map_smul, map_smul,
      map_smul, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply, lowerOrder_wkpMulH2,
      TauCeti.lowerOrder_helmholtzResolvent1DMap, lowerOrder_wkpSqH2,
      TauCeti.lowerOrder_helmholtzResolvent1DMap, lowerOrder_wkpMulH2, lowerOrder_wkpSqH2]
  rw [hdE, hG1, wkpMulH1_smul_right, wkpMulH1_sub_right]
  simp only [smul_sub, smul_neg, smul_smul, neg_smul]
  norm_num
  abel

end Papers.arxiv_2204_14151

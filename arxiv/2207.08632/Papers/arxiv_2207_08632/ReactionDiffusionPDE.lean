module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.CutoffMollifier.HeavisidePosPart
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Reaction-Diffusion-Advection PDE, VIM, and BLUES Operators

This module formalizes the nonlinear reaction-diffusion-advection partial differential equation,
the variational iteration method (VIM) and Beyond Linear Use of Equation Superposition (BLUES)
integral operators, the separable spatial-temporal reduction, and the Picard approximants and
their convergence to the exact solution from Jonas Berx, *Convergence acceleration for the BLUES
function method* (`arXiv:2207.08632`).

## Main declarations

* **PDE and linear/residual splitting**: `nonlinearPDEOp`, `linearTimeOp`, `residualPDEOp`, and
  `linearTimeOp_sub_nonlinearPDEOp`.
* **Heaviside and BLUES Green function**: `heaviside`, `bluesGreen`, `bluesGreen_of_nonneg`,
  `bluesGreen_of_neg`, `bluesGreen_zero`, `bluesGreen_nonneg`, `hasDerivAt_bluesGreen_of_pos`,
  `linearTimeOp_bluesGreen_of_pos`, `causalConv_bluesGreen_zero`,
  `hasDerivAt_causalConv_bluesGreen`, `linearTimeOp_causalConv_bluesGreen`,
  `linearTimeOp_homog_exp`, `linearTimeOp_duhamel`, `distributional_linearTimeOp_bluesGreen`, and
  `distributional_linearTimeOp_bluesGreen_compact`.
* **General and concrete VIM and BLUES operators**: `generalBluesOp`, `generalVimOp`, `bluesOp`,
  `vimOp`, `bluesOp_eq_generalBluesOp`, `vimOp_eq_generalVimOp`, and
  `vimMultiplier_eulerLagrange`.
* **Initial profile and exact solution**: `initialProfile`, `exactSol`, `exactSol_initial`,
  `hasDerivAt_exactSol_t`, `hasDerivAt_exactSol_x`, `iteratedDeriv_two_exactSol_x`,
  `nonlinearPDEOp_exactSol`, and `residualPDEOp_exactSol`.
* **Separable spatial-temporal reduction and fixed points**: `deriv_x_separable`,
  `iteratedDeriv_two_x_separable`, `residualPDEOp_separable`, `nonlinearPDEOp_separable`,
  `exactSol_unique_separable`, `exactSol_unique_separable_on_nonneg`, `vimOp_separable`,
  `bluesOp_separable`, `vimOp_exactSol`, and `bluesOp_exactSol`.
* **Picard VIM and BLUES approximants and convergence**: `vimPicardApprox`,
  `bluesPicardApprox`, `vimPicardApprox_zero`, `vimPicardApprox_succ_op`,
  `bluesPicardApprox_zero`, `bluesPicardApprox_succ_op`, `iterate_vimOp_eq_vimPicardApprox`,
  `iterate_bluesOp_eq_bluesPicardApprox`, `vimPicardApprox_tendsto_exactSol`, and
  `bluesPicardApprox_tendsto_exactSol`.

## Source correspondence

`BLUES_convergence.tex`:
* Section 2: Eqs. (1)--(4b) (`BLUES_convergence.tex:107--130`).
* Section 3: Eqs. (5)--(7) (`BLUES_convergence.tex:139--167`).
* Section 4: Eq. (11) (`BLUES_convergence.tex:208--214`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Reaction-Diffusion-Advection Differential Operators -/

/-- Nonlinear reaction-diffusion-advection differential operator
$\mathcal{N}_{x,t} u = u_t - u_{xx} + u u_x + u(u + a)$ parameterized by $a \in \mathbb{R}$. -/
@[expose] def nonlinearPDEOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x +
    u x t * deriv (fun y ↦ u y t) x + u x t * (u x t + a)

/-- Function-level defining formula for `nonlinearPDEOp`. -/
theorem nonlinearPDEOp_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    nonlinearPDEOp a u = fun x t ↦
      deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x +
        u x t * deriv (fun y ↦ u y t) x + u x t * (u x t + a) := rfl

/-- Pointwise evaluation formula for `nonlinearPDEOp`. -/
@[simp, grind =]
theorem nonlinearPDEOp_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlinearPDEOp a u x t =
      deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x +
        u x t * deriv (fun y ↦ u y t) x + u x t * (u x t + a) := rfl

/-- Associated first-order linear temporal operator $\mathcal{L}_{x,t} u = u_t + a u$
used in the BLUES function decomposition. -/
@[expose] def linearTimeOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + a * u x t

/-- Function-level defining formula for `linearTimeOp`. -/
theorem linearTimeOp_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    linearTimeOp a u = fun x t ↦ deriv (fun s ↦ u x s) t + a * u x t := rfl

/-- Pointwise evaluation formula for `linearTimeOp`. -/
@[simp, grind =]
theorem linearTimeOp_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearTimeOp a u x t = deriv (fun s ↦ u x s) t + a * u x t := rfl

/-- Residual spatial-nonlinear operator $\mathcal{R}_{x,t} u = u_{xx} - u u_x - u^2$. -/
@[expose] def residualPDEOp (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun y ↦ u y t) x - u x t * deriv (fun y ↦ u y t) x - (u x t) ^ 2

/-- Function-level defining formula for `residualPDEOp`. -/
theorem residualPDEOp_def (u : ℝ → ℝ → ℝ) :
    residualPDEOp u = fun x t ↦
      iteratedDeriv 2 (fun y ↦ u y t) x - u x t * deriv (fun y ↦ u y t) x - (u x t) ^ 2 := rfl

/-- Pointwise evaluation formula for `residualPDEOp`. -/
@[simp, grind =]
theorem residualPDEOp_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualPDEOp u x t =
      iteratedDeriv 2 (fun y ↦ u y t) x - u x t * deriv (fun y ↦ u y t) x - (u x t) ^ 2 := rfl

/-- Algebraic splitting identity $\mathcal{L}_{x,t} u - \mathcal{N}_{x,t} u = \mathcal{R}_{x,t} u$
connecting the linear temporal operator, the full nonlinear PDE operator, and the residual. -/
theorem linearTimeOp_sub_nonlinearPDEOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearTimeOp a u x t - nonlinearPDEOp a u x t = residualPDEOp u x t := by
  simp only [linearTimeOp_apply, nonlinearPDEOp_apply, residualPDEOp_apply]
  ring

/-! ### 2. Heaviside Step Function and BLUES Green Function -/

/-- Heaviside step function $\Theta(t)$, taking value $1$ for $t \ge 0$ and $0$ for $t < 0$. -/
abbrev heaviside : ℝ → ℝ := CutoffMollifier.heavisideStep

/-- Pointwise evaluation formula for `heaviside`. -/
theorem heaviside_apply (t : ℝ) : heaviside t = if 0 ≤ t then 1 else 0 :=
  CutoffMollifier.heavisideStep_apply t

/-- Function-level defining formula for `heaviside`. -/
theorem heaviside_def : heaviside = fun t : ℝ ↦ if 0 ≤ t then 1 else 0 :=
  funext heaviside_apply

/-- For $t \ge 0$, `heaviside t` equals $1$. -/
theorem heaviside_of_nonneg {t : ℝ} (ht : 0 ≤ t) : heaviside t = 1 :=
  CutoffMollifier.heavisideStep_of_nonneg ht

/-- For $t < 0$, `heaviside t` equals $0$. -/
theorem heaviside_of_neg {t : ℝ} (ht : t < 0) : heaviside t = 0 :=
  CutoffMollifier.heavisideStep_of_neg ht

/-- At $t = 0$, `heaviside 0` equals $1$. -/
theorem heaviside_zero : heaviside 0 = 1 :=
  CutoffMollifier.heavisideStep_zero

/-- `heaviside t` is everywhere nonnegative. -/
theorem heaviside_nonneg (t : ℝ) : 0 ≤ heaviside t :=
  CutoffMollifier.heavisideStep_nonneg t

/-- `heaviside t` is bounded above by $1$. -/
theorem heaviside_le_one (t : ℝ) : heaviside t ≤ 1 :=
  CutoffMollifier.heavisideStep_le_one t

/-- BLUES Green function $G(t) = \mathrm{e}^{-a t}\Theta(t)$ associated with the linear temporal
operator $\mathcal{L}_{x,t} u = u_t + a u$. -/
@[expose] def bluesGreen (a t : ℝ) : ℝ := Real.exp (-a * t) * heaviside t

/-- Function-level defining formula for `bluesGreen`. -/
theorem bluesGreen_def (a : ℝ) :
    bluesGreen a = fun t : ℝ ↦ Real.exp (-a * t) * heaviside t := rfl

/-- Pointwise evaluation formula for `bluesGreen`. -/
@[simp, grind =]
theorem bluesGreen_apply (a t : ℝ) :
    bluesGreen a t = Real.exp (-a * t) * heaviside t := rfl

/-- On the causal half-line $t \ge 0$, `bluesGreen a t` simplifies to $\mathrm{e}^{-a t}$. -/
theorem bluesGreen_of_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesGreen a t = Real.exp (-a * t) := by
  rw [bluesGreen_apply, heaviside_of_nonneg ht, mul_one]

/-- On the negative half-line $t < 0$, `bluesGreen a t` vanishes identically. -/
theorem bluesGreen_of_neg (a : ℝ) {t : ℝ} (ht : t < 0) :
    bluesGreen a t = 0 := by
  rw [bluesGreen_apply, heaviside_of_neg ht, mul_zero]

/-- Initial jump value $G(0) = 1$ of the BLUES Green function. -/
theorem bluesGreen_zero (a : ℝ) : bluesGreen a 0 = 1 := by
  rw [bluesGreen_of_nonneg a le_rfl, mul_zero, Real.exp_zero]

/-- The BLUES Green function is everywhere nonnegative. -/
theorem bluesGreen_nonneg (a t : ℝ) : 0 ≤ bluesGreen a t := by
  rw [bluesGreen_apply]
  exact mul_nonneg (Real.exp_nonneg _) (heaviside_nonneg t)

/-- For strictly positive time $t > 0$, `bluesGreen a` is differentiable with derivative
$-a G(t)$. -/
theorem hasDerivAt_bluesGreen_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bluesGreen a) (-a * bluesGreen a t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have heq : bluesGreen a =ᶠ[𝓝 t] fun s : ℝ ↦ Real.exp (-a * s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact bluesGreen_of_nonneg a (le_of_lt hs)
  rw [bluesGreen_of_nonneg a ht.le]
  exact hexp.congr_of_eventuallyEq heq

/-- For $t > 0$, the BLUES Green function solves the homogeneous linear equation
$\mathcal{L}_{x,t} G = \partial_t G(t) + a G(t) = 0$. -/
theorem linearTimeOp_bluesGreen_of_pos (a x : ℝ) {t : ℝ} (ht : 0 < t) :
    linearTimeOp a (fun _ s ↦ bluesGreen a s) x t = 0 := by
  rw [linearTimeOp_apply, (hasDerivAt_bluesGreen_of_pos a ht).deriv]
  ring

private theorem hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp

private theorem causalConv_bluesGreen_eq_of_nonneg (a : ℝ) (h : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * h s) =
      Real.exp (-a * r) * ∫ s in (0 : ℝ)..r, Real.exp (a * s) * h s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr] at hs
  rw [bluesGreen_of_nonneg a (sub_nonneg.mpr hs.2),
    show -a * (r - s) = -a * r + a * s by ring, Real.exp_add, mul_assoc]

/-- Causal convolution with the BLUES Green function vanishes at $t = 0$. -/
theorem causalConv_bluesGreen_zero (a : ℝ) (h : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..(0 : ℝ), bluesGreen a (0 - s) * h s) = 0 :=
  intervalIntegral.integral_same

/-- Duhamel's principle for the BLUES Green function: for any continuous source $h$ and $t > 0$,
the causal convolution $v(r) = \int_0^r G(r - s) h(s)\,\mathrm{d}s$ satisfies
$v'(t) = -a v(t) + h(t)$. -/
theorem hasDerivAt_causalConv_bluesGreen (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * h s)
      (-a * (∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * h s) + h t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * s) * h s
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh
  have hF : HasDerivAt F (Real.exp (a * t) * h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hderiv_val :
      (-a * Real.exp (-a * t)) * F t + Real.exp (-a * t) * (Real.exp (a * t) * h t) =
        -a * (∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * h s) + h t := by
    rw [causalConv_bluesGreen_eq_of_nonneg a h ht.le, ← mul_assoc (Real.exp (-a * t)),
      ← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero, one_mul]
    ring
  have heq :
      (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * h s) =ᶠ[𝓝 t]
        fun r : ℝ ↦ Real.exp (-a * r) * F r := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact causalConv_bluesGreen_eq_of_nonneg a h (le_of_lt hr)
  exact (hderiv_val ▸ (hasDerivAt_exp_neg_mul a t).fun_mul hF).congr_of_eventuallyEq heq

/-- Fundamental-solution property on continuous sources: for $t > 0$, applying the linear temporal
operator $\mathcal{L}_{x,t}$ to the causal convolution $(G * h)(t)$ recovers $h(t)$. -/
theorem linearTimeOp_causalConv_bluesGreen (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    linearTimeOp a (fun _ r ↦ ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * h s) x t = h t := by
  rw [linearTimeOp_apply, (hasDerivAt_causalConv_bluesGreen a hh ht).deriv]
  ring

/-- Weak/distributional fundamental-solution identity $\langle (\partial_t + a) G, \varphi \rangle
= \varphi(0)$ tested against $C^1$ functions $\varphi$ vanishing at $R \ge 0$. -/
theorem distributional_linearTimeOp_bluesGreen (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 ≤ R) (hφR : φ R = 0) :
    (∫ t in (0 : ℝ)..R, bluesGreen a t * (-deriv φ t + a * φ t)) = φ 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * (-deriv φ t + a * φ t)
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-a * t) * φ t)
  have hcongr :
      (∫ t in (0 : ℝ)..R, bluesGreen a t * (-deriv φ t + a * φ t)) =
        ∫ t in (0 : ℝ)..R, g t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hR] at ht
    rw [bluesGreen_of_nonneg a ht.1]
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hφ.continuous_deriv_one.neg.add (continuous_const.mul hφ.continuous))
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have hval : -((-a * Real.exp (-a * t)) * φ t + Real.exp (-a * t) * deriv φ t) = g t := by
      dsimp [g]
      ring
    exact hval ▸ ((hasDerivAt_exp_neg_mul a t).fun_mul (hdiff t).hasDerivAt).fun_neg
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
    (hg_cont.intervalIntegrable 0 R)]
  dsimp [F]
  rw [hφR, mul_zero, neg_zero, zero_sub, neg_neg, mul_zero, Real.exp_zero, one_mul]

/-- Homogeneous linear temporal solution: $(y, s) \mapsto \mathrm{e}^{-a s - y}$ lies in the
kernel of $\mathcal{L}_{x,t} u = u_t + a u$. -/
theorem linearTimeOp_homog_exp (a x t : ℝ) :
    linearTimeOp a (fun y s ↦ Real.exp (-a * s - y)) x t = 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * s - x) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul (-a)).sub_const x
  rw [linearTimeOp_apply, hlin.exp.deriv]
  ring

/-- Duhamel's principle for the inhomogeneous linear temporal equation: for $t > 0$ and continuous
$h$, $u(y, r) = \mathrm{e}^{-a r} f(y) + \int_0^r G(r - s) h(s)\,\mathrm{d}s$ satisfies
$\mathcal{L}_{x,t} u = h(t)$. -/
theorem linearTimeOp_duhamel (a : ℝ) (f : ℝ → ℝ) {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    linearTimeOp a
      (fun y r ↦ Real.exp (-a * r) * f y + ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * h s)
      x t = h t := by
  have hu₀ : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r) * f x)
      ((-a * Real.exp (-a * t)) * f x) t :=
    (hasDerivAt_exp_neg_mul a t).mul_const (f x)
  have hv := hasDerivAt_causalConv_bluesGreen a hh ht
  rw [linearTimeOp_apply, (hu₀.fun_add hv).deriv]
  ring

/-- Full-line distributional fundamental-solution identity
$\langle (\partial_t + a) G, \varphi \rangle = \varphi(0)$ tested against compactly supported
$C^1$ test functions $\varphi \colon \mathbb{R} \to \mathbb{R}$. -/
theorem distributional_linearTimeOp_bluesGreen_compact (a : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, bluesGreen a t * (-deriv φ t + a * φ t)) = φ 0 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * φ t
  have hψ : ContDiff ℝ 1 ψ :=
    ((contDiff_const.mul contDiff_id).exp).mul hφ
  have hψc : HasCompactSupport ψ := hc.mul_left
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hderiv : ∀ t : ℝ, deriv ψ t = Real.exp (-a * t) * (deriv φ t - a * φ t) := fun t ↦ by
    have hprod := (hasDerivAt_exp_neg_mul a t).fun_mul (hdiff t).hasDerivAt
    change deriv (fun s ↦ Real.exp (-a * s) * φ s) t = _
    rw [hprod.deriv]
    ring
  have hint :
      (fun t : ℝ ↦ bluesGreen a t * (-deriv φ t + a * φ t)) =
        fun t : ℝ ↦ -(CutoffMollifier.heavisideStep t * deriv ψ t) := by
    ext t
    rw [bluesGreen_apply, hderiv t]
    change (Real.exp (-a * t) * CutoffMollifier.heavisideStep t) * (-deriv φ t + a * φ t) = _
    ring
  rw [hint, integral_neg, CutoffMollifier.integral_heavisideStep_mul_deriv hψ hψc]
  simp [ψ]

/-! ### 3. General and Concrete BLUES and VIM Operators -/

/-- General BLUES integral iteration operator
$\mathcal{T}[u](x, t) = u_0(x, t) + \int_0^t G(t - s) R(u)(x, s)\,\mathrm{d}s$. -/
@[expose] def generalBluesOp (G : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u₀ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₀ x t + ∫ s in (0 : ℝ)..t, G (t - s) * R u x s

/-- Function-level defining formula for `generalBluesOp`. -/
theorem generalBluesOp_def (G : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u₀ u : ℝ → ℝ → ℝ) :
    generalBluesOp G R u₀ u = fun x t ↦
      u₀ x t + ∫ s in (0 : ℝ)..t, G (t - s) * R u x s := rfl

/-- Pointwise evaluation formula for `generalBluesOp`. -/
@[simp, grind =]
theorem generalBluesOp_apply (G : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u₀ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    generalBluesOp G R u₀ u x t =
      u₀ x t + ∫ s in (0 : ℝ)..t, G (t - s) * R u x s := rfl

/-- General variational iteration method (VIM) correction functional
$\mathcal{T}[u](x, t) = u(x, t) + \int_{t_0}^t \lambda(s) (L u + N \tilde{u} - f)(x, s)\,
\mathrm{d}s$. -/
@[expose] def generalVimOp (lam : ℝ → ℝ) (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (u uTilde : ℝ → ℝ → ℝ) (t₀ x t : ℝ) : ℝ :=
  u x t + ∫ s in t₀..t, lam s * (L u x s + N uTilde x s - f x s)

/-- Function-level defining formula for `generalVimOp`. -/
theorem generalVimOp_def (lam : ℝ → ℝ) (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (u uTilde : ℝ → ℝ → ℝ) (t₀ : ℝ) :
    generalVimOp lam L N f u uTilde t₀ = fun x t ↦
      u x t + ∫ s in t₀..t, lam s * (L u x s + N uTilde x s - f x s) := rfl

/-- Pointwise evaluation formula for `generalVimOp`. -/
@[simp, grind =]
theorem generalVimOp_apply (lam : ℝ → ℝ) (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (u uTilde : ℝ → ℝ → ℝ) (t₀ x t : ℝ) :
    generalVimOp lam L N f u uTilde t₀ x t =
      u x t + ∫ s in t₀..t, lam s * (L u x s + N uTilde x s - f x s) := rfl

/-- Concrete BLUES integral operator for the reaction-diffusion-advection PDE, with homogeneous
solution $u^{(0)}(x, t) = \mathrm{e}^{-a t - x}$. -/
@[expose] def bluesOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-a * t - x) + ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp u x s

/-- Function-level defining formula for `bluesOp`. -/
theorem bluesOp_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    bluesOp a u = fun x t ↦
      Real.exp (-a * t - x) + ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp u x s := rfl

/-- Pointwise evaluation formula for `bluesOp`. -/
@[simp, grind =]
theorem bluesOp_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesOp a u x t =
      Real.exp (-a * t - x) + ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp u x s := rfl

/-- Concrete VIM integral operator for the reaction-diffusion-advection PDE with Lagrange
multiplier $\lambda(s) = -1$ and $t_0 = 0$. -/
@[expose] def vimOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a u x s

/-- Function-level defining formula for `vimOp`. -/
theorem vimOp_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    vimOp a u = fun x t ↦ u x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a u x s := rfl

/-- Pointwise evaluation formula for `vimOp`. -/
@[simp, grind =]
theorem vimOp_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    vimOp a u x t = u x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a u x s := rfl

/-- `bluesOp` specializes `generalBluesOp` with Green kernel `bluesGreen a`, residual
`residualPDEOp`, and base profile $(y, s) \mapsto \mathrm{e}^{-a s - y}$. -/
theorem bluesOp_eq_generalBluesOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesOp a u x t =
      generalBluesOp (bluesGreen a) residualPDEOp (fun y s ↦ Real.exp (-a * s - y)) u x t := by
  rw [bluesOp_apply, generalBluesOp_apply]

/-- `vimOp` specializes `generalVimOp` for any linear/nonlinear splitting
$L + N = \mathcal{N}_{x,t}$ with Lagrange multiplier $\lambda = -1$, zero source $f = 0$,
and $t_0 = 0$. -/
theorem vimOp_eq_generalVimOp_of_add (a : ℝ)
    (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hLN : ∀ v y s, L v y s + N v y s = nonlinearPDEOp a v y s)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    vimOp a u x t =
      generalVimOp (fun _ ↦ -1) L N (fun _ _ ↦ 0) u u 0 x t := by
  rw [vimOp_apply, generalVimOp_apply]
  have hint :
      (∫ s in (0 : ℝ)..t, (-1 : ℝ) * (L u x s + N u x s - 0)) =
        -∫ s in (0 : ℝ)..t, nonlinearPDEOp a u x s := by
    simp_rw [sub_zero, hLN, neg_one_mul, intervalIntegral.integral_neg]
  rw [hint, sub_eq_add_neg]

/-- `vimOp` specializes `generalVimOp` with linear part $L u = u_t$, nonlinear-diffusive part
$N u = -u_{xx} + u u_x + u(u + a)$, Lagrange multiplier $\lambda = -1$, and $t_0 = 0$. -/
theorem vimOp_eq_generalVimOp (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    vimOp a u x t =
      generalVimOp (fun _ ↦ -1)
        (fun v y s ↦ deriv (fun r ↦ v y r) s)
        (fun v y s ↦ -iteratedDeriv 2 (fun z ↦ v z s) y +
          v y s * deriv (fun z ↦ v z s) y + v y s * (v y s + a))
        (fun _ _ ↦ 0) u u 0 x t := by
  refine vimOp_eq_generalVimOp_of_add a _ _ (fun v y s ↦ ?_) u x t
  rw [nonlinearPDEOp_apply]
  ring

/-- Euler--Lagrange first-variation stationarity identity for the VIM correction functional on
$[0, t]$: for a variation $\delta \in C^1$ with $\delta(0) = 0$ and Lagrange multiplier
$\lambda \in C^1$ satisfying $\lambda' = 0$ and $\lambda(t) = -1$,
$\delta(t) + \int_0^t \lambda(s)\,\delta'(s)\,\mathrm{d}s = 0$. -/
theorem vimMultiplier_eulerLagrange {δ lam : ℝ → ℝ} {t : ℝ} (hδ : ContDiff ℝ 1 δ)
    (hδ0 : δ 0 = 0) (hlam : ContDiff ℝ 1 lam) (hlam_const : ∀ s, deriv lam s = 0)
    (hlam_end : lam t = -1) :
    δ t + ∫ s in (0 : ℝ)..t, lam s * deriv δ s = 0 := by
  have hδ_diff : Differentiable ℝ δ := hδ.differentiable (by simp)
  have hlam_diff : Differentiable ℝ lam := hlam.differentiable (by simp)
  have hF_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ lam r * δ r) (lam s * deriv δ s) s := by
    intro s
    have hprod := (hlam_diff s).hasDerivAt.fun_mul (hδ_diff s).hasDerivAt
    rw [hlam_const s, zero_mul, zero_add] at hprod
    exact hprod
  have hint_cont : Continuous (fun s : ℝ ↦ lam s * deriv δ s) :=
    hlam.continuous.mul hδ.continuous_deriv_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    (hint_cont.intervalIntegrable 0 t), hlam_end, hδ0]
  ring

/-! ### 4. Initial Condition and Exact Solution -/

/-- Decaying exponential initial profile $f(x) = \mathrm{e}^{-x}$. -/
@[expose] def initialProfile (x : ℝ) : ℝ := Real.exp (-x)

/-- Function-level defining formula for `initialProfile`. -/
theorem initialProfile_def : initialProfile = fun x : ℝ ↦ Real.exp (-x) := rfl

/-- Pointwise evaluation formula for `initialProfile`. -/
@[simp, grind =]
theorem initialProfile_apply (x : ℝ) : initialProfile x = Real.exp (-x) := rfl

/-- Exact traveling-decaying exponential solution
$u_{\mathrm{ex}}(x, t) = \mathrm{e}^{-(x + (a - 1) t)}$ of the reaction-diffusion-advection PDE. -/
@[expose] def exactSol (a x t : ℝ) : ℝ := Real.exp (-(x + (a - 1) * t))

/-- Function-level defining formula for `exactSol`. -/
theorem exactSol_def (a : ℝ) :
    exactSol a = fun x t : ℝ ↦ Real.exp (-(x + (a - 1) * t)) := rfl

/-- Pointwise evaluation formula for `exactSol`. -/
@[simp, grind =]
theorem exactSol_apply (a x t : ℝ) :
    exactSol a x t = Real.exp (-(x + (a - 1) * t)) := rfl

/-- At $t = 0$, `exactSol a x 0` satisfies the initial condition `initialProfile x`. -/
theorem exactSol_initial (a x : ℝ) : exactSol a x 0 = initialProfile x := by
  simp [exactSol_apply, initialProfile_apply]

/-- Time derivative of `exactSol`:
$\partial_t u_{\mathrm{ex}}(x, t) = -(a - 1) u_{\mathrm{ex}}(x, t)$. -/
theorem hasDerivAt_exactSol_t (a x t : ℝ) :
    HasDerivAt (fun s ↦ exactSol a x s) (-(a - 1) * exactSol a x t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(x + (a - 1) * s)) (-(a - 1)) t := by
    simpa using ((hasDerivAt_id t).const_mul (a - 1)).const_add x |>.fun_neg
  simpa [exactSol_apply, mul_comm] using hlin.exp

/-- First spatial derivative of `exactSol`:
$\partial_x u_{\mathrm{ex}}(x, t) = -u_{\mathrm{ex}}(x, t)$. -/
theorem hasDerivAt_exactSol_x (a x t : ℝ) :
    HasDerivAt (fun y ↦ exactSol a y t) (-exactSol a x t) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y + (a - 1) * t)) (-1) x := by
    simpa using ((hasDerivAt_id x).add_const ((a - 1) * t)).fun_neg
  simpa [exactSol_apply] using hlin.exp

/-- Second spatial derivative of `exactSol`:
$\partial_{xx} u_{\mathrm{ex}}(x, t) = u_{\mathrm{ex}}(x, t)$. -/
theorem iteratedDeriv_two_exactSol_x (a x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ exactSol a y t) x = exactSol a x t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun y ↦ exactSol a y t) = fun y ↦ -exactSol a y t := by
    ext y
    exact (hasDerivAt_exactSol_x a y t).deriv
  rw [hderiv]
  simpa using (hasDerivAt_exactSol_x a x t).fun_neg.deriv

/-- `exactSol a` solves the reaction-diffusion-advection equation $\mathcal{N}_{x,t} u = 0$
identically on $\mathbb{R} \times \mathbb{R}$. -/
theorem nonlinearPDEOp_exactSol (a x t : ℝ) :
    nonlinearPDEOp a (exactSol a) x t = 0 := by
  rw [nonlinearPDEOp_apply, (hasDerivAt_exactSol_t a x t).deriv,
    iteratedDeriv_two_exactSol_x a x t, (hasDerivAt_exactSol_x a x t).deriv]
  ring

/-- Action of the residual operator on `exactSol a`:
$\mathcal{R}_{x,t} u_{\mathrm{ex}} = u_{\mathrm{ex}}$. -/
theorem residualPDEOp_exactSol (a x t : ℝ) :
    residualPDEOp (exactSol a) x t = exactSol a x t := by
  rw [residualPDEOp_apply, iteratedDeriv_two_exactSol_x a x t,
    (hasDerivAt_exactSol_x a x t).deriv]
  ring

/-! ### 5. Separable Spatial-Temporal Reduction and Fixed Points -/

private theorem hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_id x).fun_neg.exp

/-- First spatial derivative of a separable profile $(y, s) \mapsto \mathrm{e}^{-y} \varphi(s)$. -/
theorem deriv_x_separable (φ : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ Real.exp (-y) * φ t) x = -Real.exp (-x) * φ t :=
  ((hasDerivAt_exp_neg x).mul_const (φ t)).deriv

/-- Second spatial derivative of a separable profile $(y, s) \mapsto \mathrm{e}^{-y} \varphi(s)$. -/
theorem iteratedDeriv_two_x_separable (φ : ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.exp (-y) * φ t) x = Real.exp (-x) * φ t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun y ↦ Real.exp (-y) * φ t) = fun y ↦ -Real.exp (-y) * φ t := by
    ext y
    exact deriv_x_separable φ y t
  rw [hderiv]
  simpa using ((hasDerivAt_exp_neg x).fun_neg.mul_const (φ t)).deriv

/-- Nonlinear cancellation in the residual operator on separable profiles:
$\mathcal{R}_{x,t}(\mathrm{e}^{-y}\varphi(s)) = \mathrm{e}^{-x}\varphi(t)$. -/
theorem residualPDEOp_separable (φ : ℝ → ℝ) (x t : ℝ) :
    residualPDEOp (fun y s ↦ Real.exp (-y) * φ s) x t = Real.exp (-x) * φ t := by
  rw [residualPDEOp_apply, iteratedDeriv_two_x_separable φ x t, deriv_x_separable φ x t]
  ring

/-- Action of the nonlinear PDE operator on a separable profile
$(y, s) \mapsto \mathrm{e}^{-y}\varphi(s)$ when $\varphi$ has derivative $d$ at $t$. -/
theorem nonlinearPDEOp_separable (a : ℝ) {φ : ℝ → ℝ} {d t : ℝ}
    (hφ : HasDerivAt φ d t) (x : ℝ) :
    nonlinearPDEOp a (fun y s ↦ Real.exp (-y) * φ s) x t =
      Real.exp (-x) * (d + (a - 1) * φ t) := by
  have ht : deriv (fun s ↦ Real.exp (-x) * φ s) t = Real.exp (-x) * d :=
    (hφ.const_mul (Real.exp (-x))).deriv
  rw [nonlinearPDEOp_apply, ht, iteratedDeriv_two_x_separable φ x t, deriv_x_separable φ x t]
  ring

/-- Uniqueness of separable solutions: any differentiable separable profile
$u(y, s) = \mathrm{e}^{-y} \varphi(s)$ with $\varphi(0) = 1$ solving $\mathcal{N}_{x,t} u = 0$
coincides with `exactSol a`. -/
theorem exactSol_unique_separable (a : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ0 : φ 0 = 1)
    (hpde : ∀ x t, nonlinearPDEOp a (fun y s ↦ Real.exp (-y) * φ s) x t = 0)
    (x t : ℝ) :
    Real.exp (-x) * φ t = exactSol a x t := by
  have hode : ∀ s, deriv φ s = -(a - 1) * φ s := by
    intro s
    have h0 := hpde 0 s
    rw [nonlinearPDEOp_separable a (hφ s).hasDerivAt 0, neg_zero, Real.exp_zero, one_mul] at h0
    linarith
  let g : ℝ → ℝ := fun s ↦ φ s * Real.exp ((a - 1) * s)
  have hg_deriv : ∀ s, deriv g s = 0 := by
    intro s
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp ((a - 1) * r))
        ((a - 1) * Real.exp ((a - 1) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (a - 1)).exp
    have hprod := (hφ s).hasDerivAt.fun_mul hexp
    change deriv (fun r : ℝ ↦ φ r * Real.exp ((a - 1) * r)) s = 0
    rw [hprod.deriv, hode s]
    ring
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hφ s).mul ((differentiableAt_id.const_mul (a - 1)).exp))
    hg_deriv t 0
  have hphi_t : φ t = Real.exp (-(a - 1) * t) := by
    have h1 : φ t * Real.exp ((a - 1) * t) = 1 := by
      simpa [g, hφ0] using hg_const
    calc
      φ t = (φ t * Real.exp ((a - 1) * t)) * Real.exp (-(a - 1) * t) := by
        rw [mul_assoc, ← Real.exp_add, show (a - 1) * t + -(a - 1) * t = 0 by ring,
          Real.exp_zero, mul_one]
      _ = Real.exp (-(a - 1) * t) := by rw [h1, one_mul]
  rw [hphi_t, exactSol_apply, ← Real.exp_add]
  ring_nf

/-- Uniqueness of separable solutions on the causal domain $\mathbb{R} \times [0, \infty)$:
any differentiable separable profile $u(y, s) = \mathrm{e}^{-y} \varphi(s)$ with $\varphi(0) = 1$
solving $\mathcal{N}_{x,t} u = 0$ for all $x \in \mathbb{R}$ and $t \ge 0$ coincides with
`exactSol a` on $\mathbb{R} \times [0, \infty)$. -/
theorem exactSol_unique_separable_on_nonneg (a : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ0 : φ 0 = 1)
    (hpde : ∀ x, ∀ t ≥ (0 : ℝ), nonlinearPDEOp a (fun y s ↦ Real.exp (-y) * φ s) x t = 0)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-x) * φ t = exactSol a x t := by
  have hode : ∀ s ≥ (0 : ℝ), deriv φ s = -(a - 1) * φ s := by
    intro s hs
    have h0 := hpde 0 s hs
    rw [nonlinearPDEOp_separable a (hφ s).hasDerivAt 0, neg_zero, Real.exp_zero, one_mul] at h0
    linarith
  let g : ℝ → ℝ := fun s ↦ φ s * Real.exp ((a - 1) * s)
  have hg_deriv : ∀ s ≥ (0 : ℝ), deriv g s = 0 := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp ((a - 1) * r))
        ((a - 1) * Real.exp ((a - 1) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (a - 1)).exp
    have hprod := (hφ s).hasDerivAt.fun_mul hexp
    change deriv (fun r : ℝ ↦ φ r * Real.exp ((a - 1) * r)) s = 0
    rw [hprod.deriv, hode s hs]
    ring
  have hg_norm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hφ s).mul ((differentiableAt_id.const_mul (a - 1)).exp))
      (fun s hs ↦ by rw [hg_deriv s hs.1, norm_zero])
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hg_const : g t = g 0 := by
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hg_norm
    exact hg_norm
  have hphi_t : φ t = Real.exp (-(a - 1) * t) := by
    have h1 : φ t * Real.exp ((a - 1) * t) = 1 := by
      simpa [g, hφ0] using hg_const
    calc
      φ t = (φ t * Real.exp ((a - 1) * t)) * Real.exp (-(a - 1) * t) := by
        rw [mul_assoc, ← Real.exp_add, show (a - 1) * t + -(a - 1) * t = 0 by ring,
          Real.exp_zero, mul_one]
      _ = Real.exp (-(a - 1) * t) := by rw [h1, one_mul]
  rw [hphi_t, exactSol_apply, ← Real.exp_add]
  ring_nf

/-- Separable reduction of the VIM operator on $C^1$ temporal profiles:
$\mathcal{T}_{\mathrm{VIM}}[\mathrm{e}^{-y}\varphi(s)](x, t)
= \mathrm{e}^{-x}\left(\varphi(0) - (a - 1)\int_0^t \varphi(s)\,\mathrm{d}s\right)$. -/
theorem vimOp_separable (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x t : ℝ) :
    vimOp a (fun y s ↦ Real.exp (-y) * φ s) x t =
      Real.exp (-x) * (φ 0 - (a - 1) * ∫ s in (0 : ℝ)..t, φ s) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hint_deriv : IntervalIntegrable (deriv φ) volume 0 t :=
    hφ.continuous_deriv_one.intervalIntegrable 0 t
  have hint_phi : IntervalIntegrable (fun s ↦ (a - 1) * φ s) volume 0 t :=
    (continuous_const.mul hφ.continuous).intervalIntegrable 0 t
  rw [vimOp_apply]
  have hcongr :
      (∫ s in (0 : ℝ)..t, nonlinearPDEOp a (fun y r ↦ Real.exp (-y) * φ r) x s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-x) * (deriv φ s + (a - 1) * φ s) :=
    intervalIntegral.integral_congr fun s _ ↦ nonlinearPDEOp_separable a (hdiff s).hasDerivAt x
  have hftc : (∫ s in (0 : ℝ)..t, deriv φ s) = φ t - φ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hdiff s) hint_deriv
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint_deriv hint_phi, hftc,
    intervalIntegral.integral_const_mul]
  ring

/-- Separable reduction of the BLUES operator on continuous modulated profiles for $t \ge 0$:
$\mathcal{T}_{\mathrm{BLUES}}[\mathrm{e}^{-a s - y}\psi(s)](x, t)
= \mathrm{e}^{-a t - x}\left(1 + \int_0^t \psi(s)\,\mathrm{d}s\right)$. -/
theorem bluesOp_separable (a : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a (fun y s ↦ Real.exp (-a * s - y) * ψ s) x t =
      Real.exp (-a * t - x) * (1 + ∫ s in (0 : ℝ)..t, ψ s) := by
  rw [bluesOp_apply]
  have hsep : (fun y s ↦ Real.exp (-a * s - y) * ψ s) =
      fun y s ↦ Real.exp (-y) * (Real.exp (-a * s) * ψ s) := by
    ext y s
    rw [show -a * s - y = -y + -a * s by ring, Real.exp_add, mul_assoc]
  rw [hsep]
  have hcongr :
      (∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) *
            residualPDEOp (fun y r ↦ Real.exp (-y) * (Real.exp (-a * r) * ψ r)) x s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-a * t - x) • ψ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [residualPDEOp_separable, bluesGreen_of_nonneg a (sub_nonneg.mpr hs.2), smul_eq_mul]
    calc
      Real.exp (-a * (t - s)) * (Real.exp (-x) * (Real.exp (-a * s) * ψ s))
        = (Real.exp (-a * (t - s)) * Real.exp (-a * s) * Real.exp (-x)) * ψ s := by ring
      _ = Real.exp (-a * (t - s) + -a * s + -x) * ψ s := by rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (-a * t - x) * ψ s := by ring_nf
  rw [hcongr, (hψ.intervalIntegrable 0 t).integral_smul, smul_eq_mul]
  ring

/-- The exact solution `exactSol a` is a fixed point of the VIM operator `vimOp a`. -/
theorem vimOp_exactSol (a x t : ℝ) :
    vimOp a (exactSol a) x t = exactSol a x t := by
  have hexact : exactSol a = fun y s ↦ Real.exp (-y) * Real.exp (-(a - 1) * s) := by
    ext y s
    rw [exactSol_apply, ← Real.exp_add]
    ring_nf
  conv_lhs => rw [hexact]
  have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-(a - 1) * s)) := by fun_prop
  rw [vimOp_separable a hsmooth x t]
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-(a - 1) * r))
        (-(a - 1) * Real.exp (-(a - 1) * s)) s := fun s ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(a - 1))).exp
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(a - 1) * s)) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(a - 1) * s)).intervalIntegrable 0 t
  have hcalc : (a - 1) * ∫ s in (0 : ℝ)..t, Real.exp (-(a - 1) * s) =
      1 - Real.exp (-(a - 1) * t) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hint.const_mul (-(a - 1)))
    rw [intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero] at hftc
    linarith
  simp only [mul_zero, Real.exp_zero]
  rw [hcalc, sub_sub_cancel, exactSol_apply, ← Real.exp_add]
  ring_nf

/-- For $t \ge 0$, the exact solution `exactSol a` is a fixed point of the BLUES operator
`bluesOp a`. -/
theorem bluesOp_exactSol (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a (exactSol a) x t = exactSol a x t := by
  have hexact : exactSol a = fun y s ↦ Real.exp (-a * s - y) * Real.exp s := by
    ext y s
    rw [exactSol_apply, ← Real.exp_add]
    ring_nf
  conv_lhs => rw [hexact]
  rw [bluesOp_separable a Real.continuous_exp x ht, integral_exp, Real.exp_zero]
  rw [show 1 + (Real.exp t - 1) = Real.exp t by ring, ← Real.exp_add, exactSol_apply]
  ring_nf

/-! ### 6. Picard VIM and BLUES Approximants and Convergence -/

/-- $n$-th order Picard VIM approximant
$u^{(n)}_{\mathrm{VIM}}(x, t) = \mathrm{e}^{-x} \sum_{i=0}^n \frac{(-(a - 1) t)^i}{i!}$. -/
@[expose] def vimPicardApprox (a : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-(a - 1) * t) ^ i / (i.factorial : ℝ)

/-- Function-level defining formula for `vimPicardApprox`. -/
theorem vimPicardApprox_def (a : ℝ) (n : ℕ) :
    vimPicardApprox a n = fun x t : ℝ ↦
      Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-(a - 1) * t) ^ i / (i.factorial : ℝ) := rfl

/-- Pointwise evaluation formula for `vimPicardApprox`. -/
@[simp, grind =]
theorem vimPicardApprox_apply (a : ℝ) (n : ℕ) (x t : ℝ) :
    vimPicardApprox a n x t =
      Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-(a - 1) * t) ^ i / (i.factorial : ℝ) := rfl

/-- $n$-th order Picard BLUES approximant
$u^{(n)}_{\mathrm{BLUES}}(x, t) = \mathrm{e}^{-a t - x} \sum_{i=0}^n \frac{t^i}{i!}$. -/
@[expose] def bluesPicardApprox (a : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-a * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ)

/-- Function-level defining formula for `bluesPicardApprox`. -/
theorem bluesPicardApprox_def (a : ℝ) (n : ℕ) :
    bluesPicardApprox a n = fun x t : ℝ ↦
      Real.exp (-a * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := rfl

/-- Pointwise evaluation formula for `bluesPicardApprox`. -/
@[simp, grind =]
theorem bluesPicardApprox_apply (a : ℝ) (n : ℕ) (x t : ℝ) :
    bluesPicardApprox a n x t =
      Real.exp (-a * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := rfl

private theorem integral_pow_div_factorial (c t : ℝ) (i : ℕ) :
    (∫ s in (0 : ℝ)..t, (c * s) ^ i / (i.factorial : ℝ)) =
      c ^ i * t ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) := by
  have hpow : (fun s : ℝ ↦ (c * s) ^ i / (i.factorial : ℝ)) =
      fun s : ℝ ↦ (c ^ i / (i.factorial : ℝ)) * s ^ i := by
    ext s
    rw [mul_pow]
    ring
  rw [hpow, intervalIntegral.integral_const_mul, integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero]
  have hcast : ((i : ℝ) + 1) * (i.factorial : ℝ) = (((i + 1).factorial : ℕ) : ℝ) := by
    push_cast [Nat.factorial_succ]
    ring
  rw [div_mul_div_comm, mul_comm (i.factorial : ℝ), hcast]

private theorem one_add_sum_range_succ (z : ℝ) (n : ℕ) :
    (1 : ℝ) + ∑ i ∈ Finset.range (n + 1), z ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) =
      ∑ i ∈ Finset.range (n + 2), z ^ i / (i.factorial : ℝ) := by
  rw [Finset.sum_range_succ' (fun i ↦ z ^ i / (i.factorial : ℝ)) (n + 1)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [add_comm (1 : ℝ)]

/-- Zeroth-order Picard VIM approximant equals the initial profile $\mathrm{e}^{-x}$. -/
theorem vimPicardApprox_zero (a x t : ℝ) :
    vimPicardApprox a 0 x t = Real.exp (-x) := by
  simp [vimPicardApprox_apply]

/-- Picard recurrence step for VIM:
$\mathcal{T}_{\mathrm{VIM}}[u^{(n)}_{\mathrm{VIM}}] = u^{(n+1)}_{\mathrm{VIM}}$. -/
theorem vimPicardApprox_succ_op (a : ℝ) (n : ℕ) (x t : ℝ) :
    vimOp a (vimPicardApprox a n) x t = vimPicardApprox a (n + 1) x t := by
  let φ : ℝ → ℝ := fun s ↦
    ∑ i ∈ Finset.range (n + 1), (-(a - 1) * s) ^ i / (i.factorial : ℝ)
  have hsmooth : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  change vimOp a (fun y s ↦ Real.exp (-y) * φ s) x t = vimPicardApprox a (n + 1) x t
  rw [vimOp_separable a hsmooth x t]
  have hφ0 : φ 0 = 1 := by
    dsimp [φ]
    rw [Finset.sum_range_succ']
    simp
  have hint_term : ∀ i ∈ Finset.range (n + 1),
      IntervalIntegrable (fun s : ℝ ↦ (-(a - 1) * s) ^ i / (i.factorial : ℝ)) volume 0 t :=
    fun i _ ↦ (by fun_prop :
      Continuous fun s : ℝ ↦ (-(a - 1) * s) ^ i / (i.factorial : ℝ)).intervalIntegrable 0 t
  have hint_sum : (∫ s in (0 : ℝ)..t, φ s) = ∑ i ∈ Finset.range (n + 1),
      (-(a - 1)) ^ i * t ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) := by
    dsimp [φ]
    rw [intervalIntegral.integral_finsetSum hint_term]
    exact Finset.sum_congr rfl fun i _ ↦ integral_pow_div_factorial (-(a - 1)) t i
  rw [hφ0, hint_sum, Finset.mul_sum]
  have hterm :
      (∑ i ∈ Finset.range (n + 1),
          (a - 1) * ((-(a - 1)) ^ i * t ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ))) =
        -∑ i ∈ Finset.range (n + 1), (-(a - 1) * t) ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, pow_succ']
    ring
  rw [hterm, sub_neg_eq_add, one_add_sum_range_succ, vimPicardApprox_apply]

/-- Zeroth-order Picard BLUES approximant equals the homogeneous solution
$\mathrm{e}^{-a t - x}$. -/
theorem bluesPicardApprox_zero (a x t : ℝ) :
    bluesPicardApprox a 0 x t = Real.exp (-a * t - x) := by
  simp [bluesPicardApprox_apply]

/-- Picard recurrence step for BLUES: for $t \ge 0$,
$\mathcal{T}_{\mathrm{BLUES}}[u^{(n)}_{\mathrm{BLUES}}] = u^{(n+1)}_{\mathrm{BLUES}}$. -/
theorem bluesPicardApprox_succ_op (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a (bluesPicardApprox a n) x t = bluesPicardApprox a (n + 1) x t := by
  let ψ : ℝ → ℝ := fun s ↦ ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ)
  have hcont : Continuous ψ := by dsimp [ψ]; fun_prop
  change bluesOp a (fun y s ↦ Real.exp (-a * s - y) * ψ s) x t = bluesPicardApprox a (n + 1) x t
  rw [bluesOp_separable a hcont x ht]
  have hint_term : ∀ i ∈ Finset.range (n + 1),
      IntervalIntegrable (fun s : ℝ ↦ s ^ i / (i.factorial : ℝ)) volume 0 t :=
    fun i _ ↦ (by fun_prop :
      Continuous fun s : ℝ ↦ s ^ i / (i.factorial : ℝ)).intervalIntegrable 0 t
  have hint_sum : (∫ s in (0 : ℝ)..t, ψ s) =
      ∑ i ∈ Finset.range (n + 1), t ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) := by
    dsimp [ψ]
    rw [intervalIntegral.integral_finsetSum hint_term]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using integral_pow_div_factorial 1 t i
  rw [hint_sum, one_add_sum_range_succ, bluesPicardApprox_apply]

/-- Iterating `vimOp a` from the initial profile $(y, s) \mapsto f(y) = \mathrm{e}^{-y}$ produces
`vimPicardApprox a n`. -/
theorem iterate_vimOp_eq_vimPicardApprox (a : ℝ) (n : ℕ) (x t : ℝ) :
    (vimOp a)^[n] (fun y _ ↦ initialProfile y) x t = vimPicardApprox a n x t := by
  induction n generalizing x t with
  | zero => simp [initialProfile_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have heq : (vimOp a)^[n] (fun y _ ↦ initialProfile y) = vimPicardApprox a n := by
      ext y s
      exact ih y s
    rw [heq, vimPicardApprox_succ_op]

/-- Iterating `bluesOp a` from $(y, s) \mapsto \mathrm{e}^{-a s - y}$ produces
`bluesPicardApprox a n` on $t \ge 0$. -/
theorem iterate_bluesOp_eq_bluesPicardApprox (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (bluesOp a)^[n] (fun y s ↦ Real.exp (-a * s - y)) x t = bluesPicardApprox a n x t := by
  induction n generalizing x t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hcongr :
        bluesOp a ((bluesOp a)^[n] (fun y s ↦ Real.exp (-a * s - y))) x t =
          bluesOp a (bluesPicardApprox a n) x t := by
      simp only [bluesOp_apply]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hslice : (fun y ↦ (bluesOp a)^[n] (fun z r ↦ Real.exp (-a * r - z)) y s) =
          fun y ↦ bluesPicardApprox a n y s := by
        ext y
        exact ih y hs.1
      simp only [residualPDEOp_apply, hslice]
      rw [ih x hs.1]
    rw [hcongr, bluesPicardApprox_succ_op a n x ht]

private theorem tendsto_sum_range_succ_div_factorial (z : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), z ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp z)) := by
  have hbase : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, z ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp z)) := by
    have hsum := (NormedSpace.expSeries_div_summable z).hasSum.tendsto_sum_nat
    rw [← congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) z, ← congr_fun Real.exp_eq_exp_ℝ z]
      at hsum
    exact hsum
  exact (tendsto_add_atTop_iff_nat 1).mpr hbase

/-- Convergence of the Picard VIM approximants to the exact solution as $n \to \infty$ for all
$a, x, t \in \mathbb{R}$. -/
theorem vimPicardApprox_tendsto_exactSol (a x t : ℝ) :
    Tendsto (fun n : ℕ ↦ vimPicardApprox a n x t) atTop (𝓝 (exactSol a x t)) := by
  have hlim := (tendsto_sum_range_succ_div_factorial (-(a - 1) * t)).const_mul (Real.exp (-x))
  have hexp : Real.exp (-x) * Real.exp (-(a - 1) * t) = exactSol a x t := by
    rw [← Real.exp_add, exactSol_apply]
    ring_nf
  rw [← hexp]
  exact hlim

/-- Convergence of the Picard BLUES approximants to the exact solution as $n \to \infty$ for all
$a, x, t \in \mathbb{R}$. -/
theorem bluesPicardApprox_tendsto_exactSol (a x t : ℝ) :
    Tendsto (fun n : ℕ ↦ bluesPicardApprox a n x t) atTop (𝓝 (exactSol a x t)) := by
  have hlim := (tendsto_sum_range_succ_div_factorial t).const_mul (Real.exp (-a * t - x))
  have hexp : Real.exp (-a * t - x) * Real.exp t = exactSol a x t := by
    rw [← Real.exp_add, exactSol_apply]
    ring_nf
  rw [← hexp]
  exact hlim

end Papers.arxiv_2207_08632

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

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Constants of Motion for 1D Euler–Lagrange Equations

Formalizes the Gorni–Zampieri nonlocal constant theorem (Section 1 of `arXiv:2203.12219`) for
one-dimensional second-order Lagrangian ODEs `TauCeti.eulerLagrange1D L x t = 0`, together with
constancy criteria on open preconnected intervals and a harmonic oscillator benchmark.

## Main declarations

* `Papers.arxiv_2203_12219.isConstOn`, `Papers.arxiv_2203_12219.isConstOn_of_hasDerivAt_zero`,
  `Papers.arxiv_2203_12219.isConstOn_sub_intervalIntegral`: constancy along open preconnected
  real intervals and fundamental theorem of calculus integration.
* `Papers.arxiv_2203_12219.isEulerLagrangeSol`,
  `Papers.arxiv_2203_12219.isEulerLagrangeSol_of_hasDerivAt`: Euler–Lagrange solution predicate
  built directly on `TauCeti.eulerLagrange1D` (with Lagrangian argument order `(v, x, t)`).
* `Papers.arxiv_2203_12219.perturbationDisp`, `Papers.arxiv_2203_12219.perturbationVelDisp`,
  `Papers.arxiv_2203_12219.perturbationLagrangianDeriv`,
  `Papers.arxiv_2203_12219.nonlocalConstant`,
  `Papers.arxiv_2203_12219.nonlocalConstantOfVar`: infinitesimal perturbation variations and
  the nonlocal constant functional.
* `Papers.arxiv_2203_12219.nonlocalConstantOfVar_const_of_eulerLagrange`,
  `Papers.arxiv_2203_12219.nonlocalConstant_const_of_eulerLagrange`: invariance of the nonlocal
  constant along Euler–Lagrange solutions.
* `Papers.arxiv_2203_12219.harmonicOscillator_nonlocalConstant_witness`: concrete verification
  for the 1D harmonic oscillator.

## Source correspondence

* `Scomparin_Nonlocal_constants_Painleve.tex` (`arXiv:2203.12219`):
  * : `isEulerLagrangeSol`, `isEulerLagrangeSol_of_hasDerivAt`.
  * , : `nonlocalConstant`,
    `nonlocalConstant_const_of_eulerLagrange`, `nonlocalConstantOfVar_const_of_eulerLagrange`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2203_12219

/-! ### 1. Constancy on Open Preconnected Intervals -/

/-- A function `f : ℝ → ℝ` is constant on `s : Set ℝ`. -/
def isConstOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t₁ ∈ s, ∀ t₂ ∈ s, f t₁ = f t₂

/-- Definitional unfolding of `isConstOn`. -/
theorem isConstOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    isConstOn f s ↔ ∀ t₁ ∈ s, ∀ t₂ ∈ s, f t₁ = f t₂ := Iff.rfl

@[simp]
theorem isConstOn_const (c : ℝ) (s : Set ℝ) : isConstOn (fun _ ↦ c) s :=
  fun _ _ _ _ ↦ rfl

/-- If `f` has zero derivative at every point of an open preconnected set `s`, then `f` is
constant on `s`. -/
theorem isConstOn_of_hasDerivAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) : isConstOn f s := by
  intro t₁ ht₁ t₂ ht₂
  refine (Convex.is_const_of_fderivWithin_eq_zero hpre.convex
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ht₁ ht₂)
  rw [(hf t ht).differentiableAt.fderivWithin (hs.uniqueDiffWithinAt ht),
    (hf t ht).hasFDerivAt.fderiv]
  ext
  simp

/-- Fundamental theorem of calculus constancy: if `F' = g` on an open preconnected set `s` and
`g` is continuous on `s`, then `t ↦ F t - ∫ τ in t₀..t, g τ` is constant on `s`. -/
theorem isConstOn_sub_intervalIntegral {F g : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hF : ∀ t ∈ s, HasDerivAt F (g t) t) (hg : ContinuousOn g s) :
    isConstOn (fun t ↦ F t - ∫ τ in t₀..t, g τ) s := by
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hint : ∀ u ∈ s, IntervalIntegrable g volume t₀ u := by
    intro u hu
    have hseg : uIcc t₀ u ⊆ s := hpre.convex.ordConnected.uIcc_subset ht₀ hu
    exact (hg.mono hseg).intervalIntegrable
  have hderivInt : HasDerivAt (fun u ↦ ∫ τ in t₀..u, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint t ht)
      ⟨s, hs.mem_nhds ht, hg.aestronglyMeasurable hs.measurableSet⟩
      (hg.continuousAt (hs.mem_nhds ht))
  have hsub : HasDerivAt (fun u ↦ F u - ∫ τ in t₀..u, g τ) (g t - g t) t :=
    (hF t ht).sub hderivInt
  simpa [sub_self] using hsub

/-! ### 2. Euler–Lagrange Equation and Nonlocal Constant Functional -/

/-- A trajectory `x : ℝ → ℝ` solves the Euler–Lagrange equation for a
Lagrangian `L : ℝ × ℝ × ℝ → ℝ` (ordered `(v, x, t)`) on `s : Set ℝ`. -/
def isEulerLagrangeSol (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, TauCeti.eulerLagrange1D L x t = 0

/-- Definitional unfolding of `isEulerLagrangeSol`. -/
theorem isEulerLagrangeSol_def (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isEulerLagrangeSol L x s ↔ ∀ t ∈ s, TauCeti.eulerLagrange1D L x t = 0 := Iff.rfl

/-- Sufficient derivative condition for `isEulerLagrangeSol`. -/
theorem isEulerLagrangeSol_of_hasDerivAt {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {s : Set ℝ}
    (hEL : ∀ t ∈ s, HasDerivAt (TauCeti.lagrangianMomentum L x)
      (TauCeti.lagrangianPosDeriv L (deriv x t) (x t) t) t) :
    isEulerLagrangeSol L x s := by
  intro t ht
  rw [TauCeti.eulerLagrange1D_def, (hEL t ht).deriv, sub_self]

/-- Infinitesimal position displacement `∂_ε x_ε(t)|_{ε=0}` of a 1-parameter family of
perturbed motions `xPert : ℝ → ℝ → ℝ`. -/
noncomputable def perturbationDisp (xPert : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun ε ↦ xPert ε t) 0

/-- Definitional unfolding of `perturbationDisp`. -/
theorem perturbationDisp_def (xPert : ℝ → ℝ → ℝ) (t : ℝ) :
    perturbationDisp xPert t = deriv (fun ε ↦ xPert ε t) 0 := rfl

/-- Infinitesimal velocity displacement `∂_ε \dot{x}_ε(t)|_{ε=0}` of a 1-parameter family of
perturbed motions `xPert : ℝ → ℝ → ℝ`. -/
noncomputable def perturbationVelDisp (xPert : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun ε ↦ deriv (xPert ε) t) 0

/-- Definitional unfolding of `perturbationVelDisp`. -/
theorem perturbationVelDisp_def (xPert : ℝ → ℝ → ℝ) (t : ℝ) :
    perturbationVelDisp xPert t = deriv (fun ε ↦ deriv (xPert ε) t) 0 := rfl

/-- Infinitesimal Lagrangian variation `∂_ε L(\dot{x}_ε(t), x_ε(t), t)|_{ε=0}`. -/
noncomputable def perturbationLagrangianDeriv
    (L : ℝ × ℝ × ℝ → ℝ) (xPert : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun ε ↦ L (deriv (xPert ε) t, xPert ε t, t)) 0

/-- Definitional unfolding of `perturbationLagrangianDeriv`. -/
theorem perturbationLagrangianDeriv_def
    (L : ℝ × ℝ × ℝ → ℝ) (xPert : ℝ → ℝ → ℝ) (t : ℝ) :
    perturbationLagrangianDeriv L xPert t =
      deriv (fun ε ↦ L (deriv (xPert ε) t, xPert ε t, t)) 0 := rfl

/-- The Gorni–Zampieri nonlocal constant functional:
`∂_v L(\dot{x}(t), x(t), t) · ∂_ε x_ε(t)|_{ε=0} -
∫_{t₀}^t ∂_ε L(\dot{x}_ε(τ), x_ε(τ), τ)|_{ε=0} dτ`. -/
noncomputable def nonlocalConstant
    (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (xPert : ℝ → ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  TauCeti.lagrangianVelDeriv L (deriv x t) (x t) t * perturbationDisp xPert t -
    ∫ τ in t₀..t, perturbationLagrangianDeriv L xPert τ

/-- Definitional unfolding of `nonlocalConstant`. -/
theorem nonlocalConstant_def
    (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (xPert : ℝ → ℝ → ℝ) (t₀ t : ℝ) :
    nonlocalConstant L x xPert t₀ t =
      TauCeti.lagrangianVelDeriv L (deriv x t) (x t) t * perturbationDisp xPert t -
        ∫ τ in t₀..t, perturbationLagrangianDeriv L xPert τ := rfl

/-- Variational form of the nonlocal constant in terms of an
infinitesimal generator `η : ℝ → ℝ`:
`∂_v L(\dot{x}(t), x(t), t) η(t) - ∫_{t₀}^t (∂_x L η(τ) + ∂_v L \dot{η}(τ)) dτ`. -/
noncomputable def nonlocalConstantOfVar
    (L : ℝ × ℝ × ℝ → ℝ) (x η : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  TauCeti.lagrangianVelDeriv L (deriv x t) (x t) t * η t -
    ∫ τ in t₀..t,
      (TauCeti.lagrangianPosDeriv L (deriv x τ) (x τ) τ * η τ +
        TauCeti.lagrangianVelDeriv L (deriv x τ) (x τ) τ * deriv η τ)

/-- Definitional unfolding of `nonlocalConstantOfVar`. -/
theorem nonlocalConstantOfVar_def
    (L : ℝ × ℝ × ℝ → ℝ) (x η : ℝ → ℝ) (t₀ t : ℝ) :
    nonlocalConstantOfVar L x η t₀ t =
      TauCeti.lagrangianVelDeriv L (deriv x t) (x t) t * η t -
        ∫ τ in t₀..t,
          (TauCeti.lagrangianPosDeriv L (deriv x τ) (x τ) τ * η τ +
            TauCeti.lagrangianVelDeriv L (deriv x τ) (x τ) τ * deriv η τ) := rfl

/-! ### 3. Chain Rule for Perturbed Lagrangians and Theorem 1 -/

/-- Chain rule expanding `∂_ε L(\dot{x}_ε(t), x_ε(t), t)|_{ε=0}` when `x_0 = x`. -/
theorem perturbationLagrangianDeriv_eq
    {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {xPert : ℝ → ℝ → ℝ} {t : ℝ}
    (hx₀ : xPert 0 = x)
    (hL : DifferentiableAt ℝ L (deriv x t, x t, t))
    (hx_eps : DifferentiableAt ℝ (fun ε ↦ xPert ε t) 0)
    (hv_eps : DifferentiableAt ℝ (fun ε ↦ deriv (xPert ε) t) 0) :
    perturbationLagrangianDeriv L xPert t =
      TauCeti.lagrangianPosDeriv L (deriv x t) (x t) t * perturbationDisp xPert t +
        TauCeti.lagrangianVelDeriv L (deriv x t) (x t) t * perturbationVelDisp xPert t := by
  have hcurve : HasDerivAt (fun ε ↦ (deriv (xPert ε) t, xPert ε t, t))
      (perturbationVelDisp xPert t, perturbationDisp xPert t, 0) 0 :=
    (hv_eps.hasDerivAt).prodMk ((hx_eps.hasDerivAt).prodMk (hasDerivAt_const 0 t))
  have hL0 : DifferentiableAt ℝ L (deriv (xPert 0) t, xPert 0 t, t) := by
    simpa [hx₀] using hL
  have hcomp : HasDerivAt (fun ε ↦ L (deriv (xPert ε) t, xPert ε t, t))
      (fderiv ℝ L (deriv (xPert 0) t, xPert 0 t, t)
        (perturbationVelDisp xPert t, perturbationDisp xPert t, 0)) 0 :=
    hL0.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hv_slice : HasDerivAt (fun w ↦ L (w, x t, t))
      (fderiv ℝ L (deriv x t, x t, t) (1, 0, 0)) (deriv x t) := by
    have h1 : HasDerivAt (fun w : ℝ ↦ (w, x t, t)) (1, 0, 0) (deriv x t) :=
      (hasDerivAt_id (deriv x t)).prodMk (hasDerivAt_const _ (x t, t))
    exact hL.hasFDerivAt.comp_hasDerivAt (deriv x t) h1
  have hq_slice : HasDerivAt (fun q ↦ L (deriv x t, q, t))
      (fderiv ℝ L (deriv x t, x t, t) (0, 1, 0)) (x t) := by
    have h2 : HasDerivAt (fun q : ℝ ↦ (deriv x t, q, t)) (0, 1, 0) (x t) :=
      (hasDerivAt_const (x t) (deriv x t)).prodMk
        ((hasDerivAt_id (x t)).prodMk (hasDerivAt_const (x t) t))
    exact hL.hasFDerivAt.comp_hasDerivAt (x t) h2
  have hvec : (perturbationVelDisp xPert t, perturbationDisp xPert t, (0 : ℝ)) =
      perturbationVelDisp xPert t • (1, 0, 0) + perturbationDisp xPert t • (0, 1, 0) := by
    ext <;> simp
  rw [perturbationLagrangianDeriv_def, hcomp.deriv, hx₀, hvec, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, TauCeti.lagrangianPosDeriv_def, TauCeti.lagrangianVelDeriv_def,
    hv_slice.deriv, hq_slice.deriv]
  ring

/-- Variational form of Theorem 1:
along any Euler–Lagrange solution `x` on an open preconnected interval `s` (`t₀ ∈ s`),
`nonlocalConstantOfVar L x η t₀` is constant on `s` for any `C²` generator `η`. -/
theorem nonlocalConstantOfVar_const_of_eulerLagrange
    {L : ℝ × ℝ × ℝ → ℝ} {x η : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hEL : isEulerLagrangeSol L x s)
    (hmom : ∀ t ∈ s, DifferentiableAt ℝ (TauCeti.lagrangianMomentum L x) t)
    (hpos_cont : ContinuousOn (fun t ↦ TauCeti.lagrangianPosDeriv L (deriv x t) (x t) t) s)
    (hmom_cont : ContinuousOn (TauCeti.lagrangianMomentum L x) s)
    (hη : ContDiffOn ℝ 2 η s) :
    isConstOn (nonlocalConstantOfVar L x η t₀) s := by
  let p : ℝ → ℝ := TauCeti.lagrangianMomentum L x
  let qDeriv : ℝ → ℝ := fun t ↦ TauCeti.lagrangianPosDeriv L (deriv x t) (x t) t
  let g : ℝ → ℝ := fun t ↦ qDeriv t * η t + p t * deriv η t
  have hdη : ContDiffOn ℝ 1 (deriv η) s :=
    hη.deriv_of_isOpen hs le_rfl
  have hF : ∀ t ∈ s, HasDerivAt (fun τ ↦ p τ * η τ) (g t) t := by
    intro t ht
    have hη_diff : DifferentiableAt ℝ η t :=
      (hη.contDiffAt (hs.mem_nhds ht)).differentiableAt (by decide)
    have hdη_diff : DifferentiableAt ℝ (deriv η) t :=
      (hdη.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero
    have hprod : HasDerivAt (fun τ ↦ p τ * η τ) (deriv p t * η t + p t * deriv η t) t :=
      (hmom t ht).hasDerivAt.mul hη_diff.hasDerivAt
    have hel_t : deriv p t = qDeriv t := by
      have h0 := hEL t ht
      rw [TauCeti.eulerLagrange1D_def] at h0
      exact sub_eq_zero.mp h0
    simpa [g, hel_t] using hprod
  have hg_cont : ContinuousOn g s :=
    (hpos_cont.mul hη.continuousOn).add (hmom_cont.mul hdη.continuousOn)
  exact isConstOn_sub_intervalIntegral hs hpre ht₀ hF hg_cont

/-- **Theorem 1**:
Let `x` solve the Euler–Lagrange equation on an open preconnected set `s`
(`t₀ ∈ s`), and let `xPert : ℝ → ℝ → ℝ` be a smooth 1-parameter family of perturbed motions
with `xPert 0 = x`. Then the Gorni–Zampieri nonlocal constant `nonlocalConstant L x xPert t₀`
is constant on `s`. -/
theorem nonlocalConstant_const_of_eulerLagrange
    {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {xPert : ℝ → ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hx₀ : xPert 0 = x)
    (hEL : isEulerLagrangeSol L x s)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ L (deriv x t, x t, t))
    (hx_eps : ∀ t ∈ s, DifferentiableAt ℝ (fun ε ↦ xPert ε t) 0)
    (hv_eps : ∀ t ∈ s, DifferentiableAt ℝ (fun ε ↦ deriv (xPert ε) t) 0)
    (hmix : ∀ t ∈ s, perturbationVelDisp xPert t = deriv (perturbationDisp xPert) t)
    (hmom : ∀ t ∈ s, DifferentiableAt ℝ (TauCeti.lagrangianMomentum L x) t)
    (hpos_cont : ContinuousOn (fun t ↦ TauCeti.lagrangianPosDeriv L (deriv x t) (x t) t) s)
    (hmom_cont : ContinuousOn (TauCeti.lagrangianMomentum L x) s)
    (hdisp : ContDiffOn ℝ 2 (perturbationDisp xPert) s) :
    isConstOn (nonlocalConstant L x xPert t₀) s := by
  have hvar := nonlocalConstantOfVar_const_of_eulerLagrange hs hpre ht₀ hEL hmom
    hpos_cont hmom_cont hdisp
  intro t₁ ht₁ t₂ ht₂
  have hcongr : ∀ t ∈ s, nonlocalConstant L x xPert t₀ t =
      nonlocalConstantOfVar L x (perturbationDisp xPert) t₀ t := by
    intro t ht
    rw [nonlocalConstant_def, nonlocalConstantOfVar_def]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτs : τ ∈ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht hτ
    rw [perturbationLagrangianDeriv_eq hx₀ (hL τ hτs) (hx_eps τ hτs) (hv_eps τ hτs), hmix τ hτs]
  rw [hcongr t₁ ht₁, hcongr t₂ ht₂]
  exact hvar t₁ ht₁ t₂ ht₂

/-! ### 4. Harmonic Oscillator Benchmark -/

/-- Non-vacuity benchmark: for the 1D harmonic oscillator `L(v, x, t) = v^2 / 2 - x^2 / 2`,
solution `x(t) = cos t`, and perturbed family `x_ε(t) = cos t + ε sin t`, `x` solves the
Euler–Lagrange equation and `nonlocalConstant` is constant on `ℝ` (identically `0`). -/
theorem harmonicOscillator_nonlocalConstant_witness (t₁ t₂ : ℝ) :
    let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ v ^ 2 / 2 - q ^ 2 / 2
    let x : ℝ → ℝ := Real.cos
    let xPert : ℝ → ℝ → ℝ := fun ε t ↦ Real.cos t + ε * Real.sin t
    isEulerLagrangeSol L x Set.univ ∧
      nonlocalConstant L x xPert 0 t₁ = nonlocalConstant L x xPert 0 t₂ := by
  intro L x xPert
  have hvel : ∀ v q s : ℝ, TauCeti.lagrangianVelDeriv L v q s = v := by
    intro v q s
    rw [TauCeti.lagrangianVelDeriv_def]
    have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v) v := by
      convert (hasDerivAt_id v).pow 2 using 1
      · ext w; simp
      · simp [mul_comm]
    have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2 - q ^ 2 / 2) v v := by
      convert (hsq.div_const 2).sub_const (q ^ 2 / 2) using 1
      ring
    exact hd.deriv
  have hpos : ∀ v q s : ℝ, TauCeti.lagrangianPosDeriv L v q s = -q := by
    intro v q s
    rw [TauCeti.lagrangianPosDeriv_def]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * q) q := by
      convert (hasDerivAt_id q).pow 2 using 1
      · ext y; simp
      · simp [mul_comm]
    have hd : HasDerivAt (fun y : ℝ ↦ v ^ 2 / 2 - y ^ 2 / 2) (-q) q := by
      convert ((hsq.div_const 2).const_sub (v ^ 2 / 2)) using 1
      ring
    exact hd.deriv
  have hdx : ∀ t : ℝ, deriv x t = -Real.sin t := fun t ↦ (Real.hasDerivAt_cos t).deriv
  have hmom_eq : TauCeti.lagrangianMomentum L x = fun t ↦ -Real.sin t := by
    ext t
    rw [TauCeti.lagrangianMomentum_def, hvel, hdx]
  have hEL : isEulerLagrangeSol L x Set.univ := by
    intro t _
    rw [TauCeti.eulerLagrange1D_def, hmom_eq, hpos]
    have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos t) t :=
      (Real.hasDerivAt_sin t).neg
    rw [hd2.deriv]
    change -Real.cos t - -Real.cos t = 0
    ring
  refine ⟨hEL, ?_⟩
  have hdisp : ∀ t : ℝ, perturbationDisp xPert t = Real.sin t := by
    intro t
    rw [perturbationDisp_def]
    have hd : HasDerivAt (fun ε : ℝ ↦ Real.cos t + ε * Real.sin t) (Real.sin t) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin t)).const_add (Real.cos t) using 1
      · ext ε; simp
      · ring
    exact hd.deriv
  have hdx_eps : ∀ ε t : ℝ, deriv (xPert ε) t = -Real.sin t + ε * Real.cos t := by
    intro ε t
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s + ε * Real.sin s)
        (-Real.sin t + ε * Real.cos t) t :=
      (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul ε)
    exact hd.deriv
  have hL_eps : ∀ t : ℝ, perturbationLagrangianDeriv L xPert t = -Real.sin (2 * t) := by
    intro t
    rw [perturbationLagrangianDeriv_def]
    have hfn : (fun ε : ℝ ↦ L (deriv (xPert ε) t, xPert ε t, t)) =
        fun ε : ℝ ↦ (-Real.sin t + ε * Real.cos t) ^ 2 / 2 -
          (Real.cos t + ε * Real.sin t) ^ 2 / 2 := by
      ext ε
      simp [L, hdx_eps, xPert]
    rw [hfn]
    have hd1 : HasDerivAt (fun ε : ℝ ↦ -Real.sin t + ε * Real.cos t) (Real.cos t) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos t)).const_add (-Real.sin t) using 1
      · ext ε; simp
      · ring
    have hd2 : HasDerivAt (fun ε : ℝ ↦ Real.cos t + ε * Real.sin t) (Real.sin t) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin t)).const_add (Real.cos t) using 1
      · ext ε; simp
      · ring
    have hsq1 : HasDerivAt (fun ε : ℝ ↦ (-Real.sin t + ε * Real.cos t) ^ 2)
        (2 * (-Real.sin t + 0 * Real.cos t) ^ 1 * Real.cos t) 0 := hd1.pow 2
    have hsq2 : HasDerivAt (fun ε : ℝ ↦ (Real.cos t + ε * Real.sin t) ^ 2)
        (2 * (Real.cos t + 0 * Real.sin t) ^ 1 * Real.sin t) 0 := hd2.pow 2
    have hd : HasDerivAt
        (fun ε : ℝ ↦ (-Real.sin t + ε * Real.cos t) ^ 2 / 2 -
          (Real.cos t + ε * Real.sin t) ^ 2 / 2)
        ((2 * (-Real.sin t + 0 * Real.cos t) ^ 1 * Real.cos t) / 2 -
          (2 * (Real.cos t + 0 * Real.sin t) ^ 1 * Real.sin t) / 2) 0 :=
      (hsq1.div_const 2).sub (hsq2.div_const 2)
    rw [hd.deriv, Real.sin_two_mul]
    ring
  have hval : ∀ t : ℝ, nonlocalConstant L x xPert 0 t = 0 := by
    intro t
    rw [nonlocalConstant_def, hvel, hdx, hdisp]
    have hint_eq : (∫ τ in (0 : ℝ)..t, perturbationLagrangianDeriv L xPert τ) =
        ∫ τ in (0 : ℝ)..t, (-Real.sin (2 * τ)) :=
      intervalIntegral.integral_congr fun τ _ ↦ hL_eps τ
    rw [hint_eq]
    have hprim : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.cos (2 * u) / 2) (-Real.sin (2 * τ)) τ := by
      intro τ _
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 τ := by
        convert (hasDerivAt_id τ).const_mul 2 using 1
        · ext u; simp
        · ring
      have hd := (Real.hasDerivAt_cos (2 * τ)).comp τ hlin
      convert hd.div_const 2 using 1
      · ext u; simp
      · ring
    have hint_val := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.intervalIntegrable 0 t)
    rw [hint_val]
    have hcos2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
      rw [Real.cos_two_mul]
      have hpyth := Real.cos_sq_add_sin_sq t
      linarith
    simp only [mul_zero, Real.cos_zero]
    rw [hcos2]
    ring
  rw [hval t₁, hval t₂]

end Papers.arxiv_2203_12219

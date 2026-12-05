module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Julian Adamek, Martin Kunz,
   Pan Shi, Peter Wittwer, "A new instability in clustering dark energy?", arXiv:2204.13098
   (v1), https://arxiv.org/abs/2204.13098v1, DOI: https://doi.org/10.1088/1361-6382/ace148.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Field Equations for Non-Linear Clustering Dark Energy ($k$-Essence)

This module formalizes Section 2 and the opening of Section 4 of Hassani, Adamek, Kunz, Shi,
and Wittwer, *"A new instability in clustering dark energy?"* (`arXiv:2204.13098v1`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `dt`, `spaceGrad`, `spaceLapl`, `spaceDiv`: conformal-time derivative $\partial_\tau$,
  spatial gradient $\vec{\nabla}$, spatial Laplacian $\nabla^2$, and spatial divergence
  $\vec{\nabla} \cdot$ on `ℝ → EuclideanSpace ℝ (Fin 3) → ℝ` (and vector fields).
* `firstOrderEq1`, `firstOrderRHS`, `solvesFirstOrderKessence`: the first-order weak-field
  $k$-essence system Eqs. (2.2)–(2.3) in conformal Poisson gauge.
* `fluidDeltaRho`, `fluidDeltaP`, `fluidVelocity`, `fluidAnisotropicStress`, `fluidDelta`,
  `fluidTheta`, `matrixSpaceDiv`, `isAnisotropicStressPotential`, `continuityEq`, `eulerLHS`,
  `eulerEq`: the effective fluid dictionary Eqs. (2.6)–(2.7), continuity and Euler equations
  Eqs. (2.4)–(2.5), tracelessness/symmetry of $\Sigma^{ij}$, leading-order velocity asymptotics
  (`fluidVelocity_leading_order`), and non-adiabatic pressure cancellation
  (`fluidDeltaP_sub_w_fluidDeltaRho`).
* `secondOrderLHS`, `secondOrderNonlinearRHS`, `solvesSecondOrderKessence`: the equivalent
  second-order non-linear damped wave PDE Eq. (4.1)–(4.2).
* `solvesFirstOrderKessence_iff_solvesSecondOrderKessence`: equivalence of the first-order
  system and the second-order PDE on any open spacetime domain.
* `solvesSecondOrderKessence_zeroCs_scaleInvariant`, `zeroCs_scaleInvariant_blowupTime`,
  `linear_matterDom_solution`, `errata_scaleInvariance_negExponent_counterexample`: exact
  $c_s^2 = 0$ power-law scale invariance $\Psi \mapsto \lambda^2 \Psi$, $\pi \mapsto \lambda \pi$,
  $\tau \mapsto \lambda^{-1}\tau$, blow-up time scaling $(\tau_b')^{-2} = \lambda^2 \tau_b^{-2}$,
  the linear matter-domination solution $\pi = \frac{1}{3}\Psi_0 \tau$, and a counterexample
  demonstrating the sign-of-exponent slip $\lambda^{-1}\pi(\lambda\tau)$ in Section 4.
* `matterDom_balance_iff`: the matter-domination balance relation
  $c_s^2 \approx (\frac{2}{3} - w - \frac{5}{3} c_s^2)\Psi$ of Section 3.
-/

namespace Papers.arxiv_2204_13098

open InnerProductSpace Topology Filter
open scoped Gradient Laplacian

public section

/-! ### Canonical Differential Operators -/

/-- Conformal-time partial derivative $\partial_\tau f(\tau, x)$. -/
noncomputable def dt (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun t ↦ f t x) τ

/-- Unapplied definitional equality for `dt`. -/
theorem dt_def :
    dt = fun f τ x ↦ deriv (fun t ↦ f t x) τ := by
  rfl

/-- Pointwise evaluation of `dt`. -/
@[simp]
theorem dt_apply (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dt f τ x = deriv (fun t ↦ f t x) τ := by
  rfl

/-- Spatial gradient $\vec{\nabla} f(\tau, x)$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spaceGrad (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∇ (f τ) x

/-- Unapplied definitional equality for `spaceGrad`. -/
theorem spaceGrad_def :
    spaceGrad = fun f τ x ↦ ∇ (f τ) x := by
  rfl

/-- Pointwise evaluation of `spaceGrad`. -/
@[simp]
theorem spaceGrad_apply (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceGrad f τ x = ∇ (f τ) x := by
  rfl

/-- Spatial Laplacian $\nabla^2 f(\tau, x)$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spaceLapl (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Δ (f τ)) x

/-- Unapplied definitional equality for `spaceLapl`. -/
theorem spaceLapl_def :
    spaceLapl = fun f τ x ↦ (Δ (f τ)) x := by
  rfl

/-- Pointwise evaluation of `spaceLapl`. -/
@[simp]
theorem spaceLapl_apply (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceLapl f τ x = (Δ (f τ)) x := by
  rfl

/-- Spatial divergence $\vec{\nabla} \cdot F(\tau, x)$ as the trace of the spatial Fréchet
derivative. -/
noncomputable def spaceDiv (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    (fderiv ℝ (F τ) x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

/-- Unapplied definitional equality for `spaceDiv`. -/
theorem spaceDiv_def :
    spaceDiv = fun F τ x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (fderiv ℝ (F τ) x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rfl

/-- Pointwise evaluation of `spaceDiv`. -/
@[simp]
theorem spaceDiv_apply (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceDiv F τ x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ (F τ) x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rfl

/-- `spaceGrad` depends only on the spatial germ around `x`. -/
theorem spaceGrad_congr_nhds {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (fun y ↦ f τ y) =ᶠ[𝓝 x] (fun y ↦ g τ y)) :
    spaceGrad f τ x = spaceGrad g τ x := by
  simp only [spaceGrad_apply, gradient, Filter.EventuallyEq.fderiv_eq h]

/-- `dt` depends only on the temporal germ around `τ`. -/
theorem dt_congr_nhds {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (fun t ↦ f t x) =ᶠ[𝓝 τ] (fun t ↦ g t x)) :
    dt f τ x = dt g τ x := by
  simp only [dt_apply, Filter.EventuallyEq.deriv_eq h]

/-- `spaceDiv` depends only on the spatial germ around `x`. -/
theorem spaceDiv_congr_nhds
    {F G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (fun y ↦ F τ y) =ᶠ[𝓝 x] (fun y ↦ G τ y)) :
    spaceDiv F τ x = spaceDiv G τ x := by
  simp only [spaceDiv_apply, Filter.EventuallyEq.fderiv_eq h]

/-- Additivity of `spaceGrad`. -/
theorem spaceGrad_add {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (f τ) x) (hg : DifferentiableAt ℝ (g τ) x) :
    spaceGrad (fun t y ↦ f t y + g t y) τ x = spaceGrad f τ x + spaceGrad g τ x := by
  rw [spaceGrad_apply, spaceGrad_apply, spaceGrad_apply]
  exact TauCeti.gradient_add hf hg

/-- Subtractivity of `spaceGrad`. -/
theorem spaceGrad_sub {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (f τ) x) (hg : DifferentiableAt ℝ (g τ) x) :
    spaceGrad (fun t y ↦ f t y - g t y) τ x = spaceGrad f τ x - spaceGrad g τ x := by
  rw [spaceGrad_apply, spaceGrad_apply, spaceGrad_apply]
  exact TauCeti.gradient_sub hf hg

/-- Scalar multiplication commutes with `spaceGrad`. -/
theorem spaceGrad_const_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceGrad (fun t y ↦ c * f t y) τ x = c • spaceGrad f τ x := by
  have hfun : (fun y ↦ c * f τ y) = c • f τ := rfl
  simp only [spaceGrad_apply, hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

/-- A purely time-dependent function has vanishing spatial gradient. -/
theorem spaceGrad_const_t (c : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceGrad (fun t _ ↦ c t) τ x = 0 := by
  simp [spaceGrad_apply, gradient]

/-- Multiplying by a purely time-dependent factor scales `spaceGrad`. -/
theorem spaceGrad_mul_const_t (c : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceGrad (fun t y ↦ c t * f t y) τ x = c τ • spaceGrad f τ x :=
  spaceGrad_const_smul (c τ) f τ x

/-- Additivity of `dt`. -/
theorem dt_add {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun t ↦ f t x) τ)
    (hg : DifferentiableAt ℝ (fun t ↦ g t x) τ) :
    dt (fun t y ↦ f t y + g t y) τ x = dt f τ x + dt g τ x := by
  rw [dt_apply, dt_apply, dt_apply]
  exact deriv_add hf hg

/-- Subtractivity of `dt`. -/
theorem dt_sub {f g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun t ↦ f t x) τ)
    (hg : DifferentiableAt ℝ (fun t ↦ g t x) τ) :
    dt (fun t y ↦ f t y - g t y) τ x = dt f τ x - dt g τ x := by
  rw [dt_apply, dt_apply, dt_apply]
  exact deriv_sub hf hg

/-- Constant scalar multiplication commutes with `dt`. -/
theorem dt_const_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dt (fun t y ↦ c * f t y) τ x = c * dt f τ x := by
  rw [dt_apply, dt_apply]
  exact deriv_const_mul_field c

/-- Product rule for `dt` with a time-dependent scalar function. -/
theorem dt_mul {a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : DifferentiableAt ℝ a τ) (hf : DifferentiableAt ℝ (fun t ↦ f t x) τ) :
    dt (fun t y ↦ a t * f t y) τ x = deriv a τ * f τ x + a τ * dt f τ x := by
  rw [dt_apply, dt_apply]
  exact deriv_mul ha hf

/-- A purely space-dependent function has vanishing `dt`. -/
theorem dt_const_x (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dt (fun _ y ↦ c y) τ x = 0 := by
  simp only [dt_apply, deriv_const]

/-- Chain rule for `dt` under linear time rescaling `t ↦ lam * t`. -/
theorem dt_comp_mul (lam : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) (lam * τ)) :
    dt (fun t y ↦ f (lam * t) y) τ x = lam * dt f (lam * τ) x := by
  simp only [dt_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * t) lam τ := by
    simpa using (hasDerivAt_id τ).const_mul lam
  have h2 : HasDerivAt (fun t ↦ f (lam * t) x) (deriv (fun s ↦ f s x) (lam * τ) * lam) τ :=
    hf.hasDerivAt.comp τ h1
  rw [h2.deriv, mul_comm]

/-- Second-order chain rule for `dt (dt ...)` under linear time rescaling `t ↦ lam * t`. -/
theorem dt_dt_comp_mul (lam : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf₁ : ∀ᶠ s in 𝓝 (lam * τ), DifferentiableAt ℝ (fun u ↦ f u x) s)
    (hf₂ : DifferentiableAt ℝ (fun s ↦ dt f s x) (lam * τ)) :
    dt (dt (fun t y ↦ f (lam * t) y)) τ x = lam ^ 2 * dt (dt f) (lam * τ) x := by
  have htend : Tendsto (fun t : ℝ ↦ lam * t) (𝓝 τ) (𝓝 (lam * τ)) :=
    (continuous_const.mul continuous_id).tendsto τ
  have heq : (fun t ↦ dt (fun s y ↦ f (lam * s) y) t x) =ᶠ[𝓝 τ]
      (fun t ↦ lam * dt f (lam * t) x) := by
    filter_upwards [htend hf₁] with t ht
    exact dt_comp_mul lam ht
  rw [dt_apply, Filter.EventuallyEq.deriv_eq heq, deriv_const_mul_field lam]
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * t) lam τ := by
    simpa using (hasDerivAt_id τ).const_mul lam
  have h2 : HasDerivAt (fun t ↦ dt f (lam * t) x)
      (deriv (fun s ↦ dt f s x) (lam * τ) * lam) τ :=
    hf₂.hasDerivAt.comp τ h1
  rw [h2.deriv]
  simp only [dt_apply]
  ring

/-- Constant scalar multiplication commutes with `spaceLapl` at $C^2$ points. -/
theorem spaceLapl_const_smul (c : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 (f τ) x) :
    spaceLapl (fun t y ↦ c * f t y) τ x = c * spaceLapl f τ x := by
  have hfun : (fun y ↦ c * f τ y) = c • f τ := rfl
  simp only [spaceLapl_apply, hfun, laplacian_smul c hf, smul_eq_mul]

/-- A purely time-dependent function has vanishing spatial Laplacian. -/
theorem spaceLapl_const_t (c : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceLapl (fun t _ ↦ c t) τ x = 0 := by
  simp [spaceLapl_apply]

/-- Constant scalar multiplication commutes with `spaceDiv` at differentiable points. -/
theorem spaceDiv_const_smul (c : ℝ)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ (F τ) x) :
    spaceDiv (fun t y ↦ c • F t y) τ x = c * spaceDiv F τ x := by
  have hfun : (fun y ↦ c • F τ y) = c • F τ := rfl
  simp only [spaceDiv_apply, hfun, fderiv_const_smul hF, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, smul_eq_mul]

/-- Coordinate expansion of `spaceDiv` in the standard basis of `EuclideanSpace ℝ (Fin 3)`. -/
theorem spaceDiv_eq_sum_inner
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ (F τ) x) :
    spaceDiv F τ x = ∑ i : Fin 3,
      fderiv ℝ (fun y ↦ ⟪F τ y, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [spaceDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hcomp : (fun y ↦ ⟪F τ y, e⟫_ℝ) = (toDual ℝ (EuclideanSpace ℝ (Fin 3)) e) ∘ F τ := by
    ext y
    change ⟪F τ y, e⟫_ℝ = ⟪e, F τ y⟫_ℝ
    exact real_inner_comm e (F τ y)
  have hfd : HasFDerivAt (fun y ↦ ⟪F τ y, e⟫_ℝ)
      ((toDual ℝ (EuclideanSpace ℝ (Fin 3)) e).toContinuousLinearMap.comp
        (fderiv ℝ (F τ) x)) x := by
    rw [hcomp]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 3)) e).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hfd.fderiv]
  rfl

/-- Schwarz commutativity of spatial gradient and conformal-time derivative at $C^2$ points. -/
theorem spaceGrad_dt_comm {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (τ, x)) :
    spaceGrad (dt f) τ x = deriv (fun t ↦ spaceGrad f t x) τ := by
  let u := Function.uncurry f
  let E := EuclideanSpace ℝ (Fin 3)
  have hu : ContDiffAt ℝ 2 u (τ, x) := hf
  have hu_nhds : ∀ᶠ p in 𝓝 (τ, x), DifferentiableAt ℝ u p :=
    hu.eventually_differentiableAt (by norm_num)
  have hdt_eq : ∀ p : ℝ × E, DifferentiableAt ℝ u p → dt f p.1 p.2 = fderiv ℝ u p (1, 0) := by
    intro p hp
    rw [dt_apply]
    have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  have hD₂ : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (τ, x)) (τ, x) :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let L : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hslice_x : HasFDerivAt (fun y : E ↦ (τ, y)) L x :=
    (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  have h_ev_y : (fun y : E ↦ dt f τ y) =ᶠ[𝓝 x] (fun y : E ↦ fderiv ℝ u (τ, y) (1, 0)) := by
    have htend : Tendsto (fun y : E ↦ (τ, y)) (𝓝 x) (𝓝 (τ, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [htend hu_nhds] with y hy
    exact hdt_eq (τ, y) hy
  have hfd_dt : HasFDerivAt (fun y : E ↦ dt f τ y)
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp ((fderiv ℝ (fderiv ℝ u) (τ, x)).comp L)) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h_ev_y
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp x (hD₂.comp x hslice_x)
  have h_ev_t : (fun t : ℝ ↦ fderiv ℝ (f t) x) =ᶠ[𝓝 τ]
      (fun t : ℝ ↦ (fderiv ℝ u (t, x)).comp L) := by
    have htend : Tendsto (fun t : ℝ ↦ (t, x)) (𝓝 τ) (𝓝 (τ, x)) :=
      (continuous_id.prodMk continuous_const).tendsto τ
    filter_upwards [htend hu_nhds] with t ht
    exact (ht.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  have hline_t : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  have hfd_t : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (t, x))
      (fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0)) τ :=
    hD₂.comp_hasDerivAt τ hline_t
  have hderiv_fd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (f t) x)
      ((fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0)).comp L) τ := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev_t
    simpa using hfd_t.clm_comp (hasDerivAt_const τ L)
  let T : StrongDual ℝ E →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv_grad : HasDerivAt (fun t : ℝ ↦ spaceGrad f t x)
      ((toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0)).comp L)) τ :=
    T.hasFDerivAt.comp_hasDerivAt τ hderiv_fd
  rw [hderiv_grad.deriv]
  simp only [spaceGrad_apply, gradient, hfd_dt.fderiv]
  congr 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, L]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (0, v) (1, 0)

/-! ### First-Order $k$-Essence Field Equations (Section 2) -/

/-- First-order kinematic relation $\partial_\tau \pi = \zeta - \mathcal{H}\pi + \Psi$,
Eq. (2.2) of `arXiv:2204.13098v1`. -/
def firstOrderEq1 (H : ℝ → ℝ) (Ψ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dt π τ x = ζ τ x - H τ * π τ x + Ψ τ x

/-- Unapplied definitional equality for `firstOrderEq1`. -/
theorem firstOrderEq1_def :
    firstOrderEq1 = fun H Ψ π ζ τ x ↦ dt π τ x = ζ τ x - H τ * π τ x + Ψ τ x := by rfl

/-- Unfolding lemma for `firstOrderEq1`. -/
theorem firstOrderEq1_iff (H : ℝ → ℝ) (Ψ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    firstOrderEq1 H Ψ π ζ τ x ↔ dt π τ x = ζ τ x - H τ * π τ x + Ψ τ x := by rfl

/-- Right-hand side of the first-order dynamical evolution equation for $\partial_\tau \zeta$,
Eq. (2.3) of `arXiv:2204.13098v1`. -/
noncomputable def firstOrderRHS (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 * w * H τ * ζ τ x
    - 3 * c_s2 * (H τ ^ 2 * π τ x - H τ * Ψ τ x - deriv H τ * π τ x - dt Φ τ x)
    + c_s2 * spaceLapl π τ x
    - ⟪spaceGrad (fun t y ↦ 2 * (c_s2 - 1) * ζ t y + c_s2 * Φ t y - Ψ t y) τ x,
        spaceGrad π τ x⟫_ℝ
    - ((c_s2 - 1) * ζ τ x + c_s2 * Φ τ x - c_s2 * Ψ τ x) * spaceLapl π τ x
    - (H τ / 2) * ((2 + 3 * w + c_s2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
        + 6 * c_s2 * (1 + w) * π τ x * spaceLapl π τ x)
    + ((c_s2 - 1) / 2) * spaceDiv
        (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x

/-- Unapplied definitional equality for `firstOrderRHS`. -/
theorem firstOrderRHS_def :
    firstOrderRHS = fun w c_s2 H Ψ Φ π ζ τ x ↦
      3 * w * H τ * ζ τ x
        - 3 * c_s2 * (H τ ^ 2 * π τ x - H τ * Ψ τ x - deriv H τ * π τ x - dt Φ τ x)
        + c_s2 * spaceLapl π τ x
        - ⟪spaceGrad (fun t y ↦ 2 * (c_s2 - 1) * ζ t y + c_s2 * Φ t y - Ψ t y) τ x,
            spaceGrad π τ x⟫_ℝ
        - ((c_s2 - 1) * ζ τ x + c_s2 * Φ τ x - c_s2 * Ψ τ x) * spaceLapl π τ x
        - (H τ / 2) * ((2 + 3 * w + c_s2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
            + 6 * c_s2 * (1 + w) * π τ x * spaceLapl π τ x)
        + ((c_s2 - 1) / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Pointwise evaluation of `firstOrderRHS`. -/
theorem firstOrderRHS_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    firstOrderRHS w c_s2 H Ψ Φ π ζ τ x =
      3 * w * H τ * ζ τ x
        - 3 * c_s2 * (H τ ^ 2 * π τ x - H τ * Ψ τ x - deriv H τ * π τ x - dt Φ τ x)
        + c_s2 * spaceLapl π τ x
        - ⟪spaceGrad (fun t y ↦ 2 * (c_s2 - 1) * ζ t y + c_s2 * Φ t y - Ψ t y) τ x,
            spaceGrad π τ x⟫_ℝ
        - ((c_s2 - 1) * ζ τ x + c_s2 * Φ τ x - c_s2 * Ψ τ x) * spaceLapl π τ x
        - (H τ / 2) * ((2 + 3 * w + c_s2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
            + 6 * c_s2 * (1 + w) * π τ x * spaceLapl π τ x)
        + ((c_s2 - 1) / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Predicate stating that `(π, ζ)` solves the first-order $k$-essence PDE system
Eqs. (2.2)–(2.3) on the spacetime set `S`. -/
def solvesFirstOrderKessence (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ x, (τ, x) ∈ S →
    firstOrderEq1 H Ψ π ζ τ x ∧ dt ζ τ x = firstOrderRHS w c_s2 H Ψ Φ π ζ τ x

/-- Unapplied definitional equality for `solvesFirstOrderKessence`. -/
theorem solvesFirstOrderKessence_def :
    solvesFirstOrderKessence = fun w c_s2 H Ψ Φ π ζ S ↦
      ∀ τ x, (τ, x) ∈ S →
        firstOrderEq1 H Ψ π ζ τ x ∧ dt ζ τ x = firstOrderRHS w c_s2 H Ψ Φ π ζ τ x := by rfl

/-- Unfolding lemma for `solvesFirstOrderKessence`. -/
theorem solvesFirstOrderKessence_iff (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :
    solvesFirstOrderKessence w c_s2 H Ψ Φ π ζ S ↔
      ∀ τ x, (τ, x) ∈ S →
        firstOrderEq1 H Ψ π ζ τ x ∧ dt ζ τ x = firstOrderRHS w c_s2 H Ψ Φ π ζ τ x := by rfl

/-! ### Effective Fluid Dictionary (Section 2, Eqs. (2.6)–(2.7)) -/

/-- Effective energy density perturbation $\delta\rho$ in terms of $(\pi, \zeta)$,
Eq. (2.7a) of `arXiv:2204.13098v1`. -/
noncomputable def fluidDeltaRho (rho p c_s2 : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -((rho + p) / c_s2) * (3 * c_s2 * H τ * π τ x - ζ τ x
    - ((2 * c_s2 - 1) / 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ)

/-- Unapplied definitional equality for `fluidDeltaRho`. -/
theorem fluidDeltaRho_def :
    fluidDeltaRho = fun rho p c_s2 H π ζ τ x ↦
      -((rho + p) / c_s2) * (3 * c_s2 * H τ * π τ x - ζ τ x
        - ((2 * c_s2 - 1) / 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ) := by rfl

/-- Pointwise evaluation of `fluidDeltaRho`. -/
theorem fluidDeltaRho_apply (rho p c_s2 : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidDeltaRho rho p c_s2 H π ζ τ x =
      -((rho + p) / c_s2) * (3 * c_s2 * H τ * π τ x - ζ τ x
        - ((2 * c_s2 - 1) / 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ) := by rfl

/-- Effective density contrast $\delta \doteq \delta\rho / \rho$, Eq. (2.6). -/
noncomputable def fluidDelta (rho p c_s2 : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fluidDeltaRho rho p c_s2 H π ζ τ x / rho

/-- Unapplied definitional equality for `fluidDelta`. -/
theorem fluidDelta_def :
    fluidDelta = fun rho p c_s2 H π ζ τ x ↦ fluidDeltaRho rho p c_s2 H π ζ τ x / rho := by rfl

/-- Pointwise evaluation of `fluidDelta`. -/
theorem fluidDelta_apply (rho p c_s2 : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidDelta rho p c_s2 H π ζ τ x = fluidDeltaRho rho p c_s2 H π ζ τ x / rho := by rfl

/-- Effective pressure perturbation $\delta p$ in terms of $(\pi, \zeta)$,
Eq. (2.7b) of `arXiv:2204.13098v1`. -/
noncomputable def fluidDeltaP (rho p w : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(rho + p) * (3 * w * H τ * π τ x - ζ τ x
    + (1 / 6) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ)

/-- Unapplied definitional equality for `fluidDeltaP`. -/
theorem fluidDeltaP_def :
    fluidDeltaP = fun rho p w H π ζ τ x ↦
      -(rho + p) * (3 * w * H τ * π τ x - ζ τ x
        + (1 / 6) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ) := by rfl

/-- Pointwise evaluation of `fluidDeltaP`. -/
theorem fluidDeltaP_apply (rho p w : ℝ) (H : ℝ → ℝ)
    (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidDeltaP rho p w H π ζ τ x =
      -(rho + p) * (3 * w * H τ * π τ x - ζ τ x
        + (1 / 6) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ) := by rfl

/-- Effective fluid 3-velocity $v^i$ in terms of $(\pi, \zeta, \Psi, \Phi)$,
Eq. (2.7c) of `arXiv:2204.13098v1`. -/
noncomputable def fluidVelocity (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.exp (2 * (Φ τ x + Ψ τ x))
    * (1 - (1 / c_s2) * (3 * c_s2 * (1 + w) * H τ * π τ x - ζ τ x + c_s2 * Ψ τ x)
      + ((c_s2 - 1) / (2 * c_s2)) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ))
    • spaceGrad π τ x

/-- Unapplied definitional equality for `fluidVelocity`. -/
theorem fluidVelocity_def :
    fluidVelocity = fun w c_s2 H Ψ Φ π ζ τ x ↦
      (-Real.exp (2 * (Φ τ x + Ψ τ x))
        * (1 - (1 / c_s2) * (3 * c_s2 * (1 + w) * H τ * π τ x - ζ τ x + c_s2 * Ψ τ x)
          + ((c_s2 - 1) / (2 * c_s2)) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ))
        • spaceGrad π τ x := by rfl

/-- Pointwise evaluation of `fluidVelocity`. -/
theorem fluidVelocity_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidVelocity w c_s2 H Ψ Φ π ζ τ x =
      (-Real.exp (2 * (Φ τ x + Ψ τ x))
        * (1 - (1 / c_s2) * (3 * c_s2 * (1 + w) * H τ * π τ x - ζ τ x + c_s2 * Ψ τ x)
          + ((c_s2 - 1) / (2 * c_s2)) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ))
        • spaceGrad π τ x := by rfl

/-- Effective velocity divergence $\theta \doteq e^{-2(\Phi + \Psi)} \nabla_i v^i$,
Eq. (2.6). -/
noncomputable def fluidTheta (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-2 * (Φ τ x + Ψ τ x)) * spaceDiv (fluidVelocity w c_s2 H Ψ Φ π ζ) τ x

/-- Unapplied definitional equality for `fluidTheta`. -/
theorem fluidTheta_def :
    fluidTheta = fun w c_s2 H Ψ Φ π ζ τ x ↦
      Real.exp (-2 * (Φ τ x + Ψ τ x)) * spaceDiv (fluidVelocity w c_s2 H Ψ Φ π ζ) τ x := by rfl

/-- Pointwise evaluation of `fluidTheta`. -/
theorem fluidTheta_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidTheta w c_s2 H Ψ Φ π ζ τ x =
      Real.exp (-2 * (Φ τ x + Ψ τ x)) * spaceDiv (fluidVelocity w c_s2 H Ψ Φ π ζ) τ x := by rfl

/-- Effective anisotropic stress tensor $\Sigma^{ij} = (\rho + p)[\nabla_i \pi \nabla_j \pi -
\frac{1}{3}(\vec{\nabla}\pi)^2 \delta_{ij}]$, Eq. (2.7d) of `arXiv:2204.13098v1`. -/
noncomputable def fluidAnisotropicStress (rho p : ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (rho + p) * (spaceGrad π τ x i * spaceGrad π τ x j
      - (1 / 3) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ * if i = j then 1 else 0)

/-- Unapplied definitional equality for `fluidAnisotropicStress`. -/
theorem fluidAnisotropicStress_def :
    fluidAnisotropicStress = fun rho p π τ x ↦
      Matrix.of fun i j ↦
        (rho + p) * (spaceGrad π τ x i * spaceGrad π τ x j
          - (1 / 3) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ * if i = j then 1 else 0) := by rfl

/-- Entrywise evaluation of `fluidAnisotropicStress`. -/
theorem fluidAnisotropicStress_apply (rho p : ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    fluidAnisotropicStress rho p π τ x i j =
      (rho + p) * (spaceGrad π τ x i * spaceGrad π τ x j
        - (1 / 3) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ * if i = j then 1 else 0) := by rfl

/-- The anisotropic stress tensor $\Sigma^{ij}$ is traceless. -/
@[simp]
theorem fluidAnisotropicStress_trace_eq_zero (rho p : ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (fluidAnisotropicStress rho p π τ x) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, fluidAnisotropicStress_apply, ↓reduceIte, mul_one]
  set g := spaceGrad π τ x
  have hinner : ⟪g, g⟫_ℝ = ∑ i : Fin 3, g i * g i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp; ring
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, ← hinner]
  ring

/-- The anisotropic stress tensor $\Sigma^{ij}$ is symmetric. -/
theorem fluidAnisotropicStress_isSymm (rho p : ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (fluidAnisotropicStress rho p π τ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fluidAnisotropicStress_apply]
  by_cases hij : i = j
  · subst hij
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- Spatial divergence $(\nabla_i M^{ij})_{j=0,1,2}$ of a $3 \times 3$ matrix field. -/
noncomputable def matrixSpaceDiv
    (M : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦ spaceDiv (fun t y ↦ WithLp.toLp 2 fun i ↦ M t y i j) τ x

/-- Unapplied definitional equality for `matrixSpaceDiv`. -/
theorem matrixSpaceDiv_def :
    matrixSpaceDiv = fun M τ x ↦
      WithLp.toLp 2 fun j ↦ spaceDiv (fun t y ↦ WithLp.toLp 2 fun i ↦ M t y i j) τ x := by
  rfl

/-- Componentwise evaluation of `matrixSpaceDiv`. -/
theorem matrixSpaceDiv_apply (M : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    matrixSpaceDiv M τ x j = spaceDiv (fun t y ↦ WithLp.toLp 2 fun i ↦ M t y i j) τ x := by
  rfl

/-- Anisotropic stress potential relation $(\rho + p) \nabla^2 \sigma =
\nabla_i \nabla_j \Sigma^{ij}$ on `S`, Eq. (2.6) of `arXiv:2204.13098v1`. -/
def isAnisotropicStressPotential (rho p : ℝ)
    (π σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ x, (τ, x) ∈ S →
    (rho + p) * spaceLapl σ τ x =
      spaceDiv (matrixSpaceDiv (fluidAnisotropicStress rho p π)) τ x

/-- Unapplied definitional equality for `isAnisotropicStressPotential`. -/
theorem isAnisotropicStressPotential_def :
    isAnisotropicStressPotential = fun rho p π σ S ↦ ∀ τ x, (τ, x) ∈ S →
      (rho + p) * spaceLapl σ τ x =
        spaceDiv (matrixSpaceDiv (fluidAnisotropicStress rho p π)) τ x := by rfl

/-- Unfolding lemma for `isAnisotropicStressPotential`. -/
theorem isAnisotropicStressPotential_iff (rho p : ℝ)
    (π σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :
    isAnisotropicStressPotential rho p π σ S ↔ ∀ τ x, (τ, x) ∈ S →
      (rho + p) * spaceLapl σ τ x =
        spaceDiv (matrixSpaceDiv (fluidAnisotropicStress rho p π)) τ x := by rfl

/-- Rewriting $\nabla^2(\Psi + \sigma)$ via the anisotropic stress potential when
$\rho + p \neq 0$. -/
theorem spaceLapl_add_anisotropicStressPotential
    {rho p : ℝ} {π Ψ σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hρp : rho + p ≠ 0) (htx : (τ, x) ∈ S)
    (hΨ : ContDiffAt ℝ 2 (Ψ τ) x) (hσ : ContDiffAt ℝ 2 (σ τ) x)
    (hpot : isAnisotropicStressPotential rho p π σ S) :
    spaceLapl (fun t y ↦ Ψ t y + σ t y) τ x =
      spaceLapl Ψ τ x +
        spaceDiv (matrixSpaceDiv (fluidAnisotropicStress rho p π)) τ x / (rho + p) := by
  have hfun : (fun y ↦ Ψ τ y + σ τ y) = Ψ τ + σ τ := rfl
  rw [spaceLapl_apply, hfun, hΨ.laplacian_add hσ, ← spaceLapl_apply, ← spaceLapl_apply]
  have hσ_eq : spaceLapl σ τ x =
      spaceDiv (matrixSpaceDiv (fluidAnisotropicStress rho p π)) τ x / (rho + p) := by
    rw [← hpot τ x htx]; field_simp
  rw [hσ_eq]

/-- Continuity equation in conformal Poisson gauge, Eq. (2.4) of `arXiv:2204.13098v1`. -/
def continuityEq (w : ℝ) (rho : ℝ) (H : ℝ → ℝ)
    (delta dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dt delta τ x = -(1 + w) * (theta τ x - 3 * dt Φ τ x)
    - 3 * H τ * (dp_drho τ x - w) * delta τ x + 3 * dt Φ τ x * (1 + dp_drho τ x) * delta τ x
    + ((1 + w) / rho) * ⟪v τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ

/-- Unapplied definitional equality for `continuityEq`. -/
theorem continuityEq_def :
    continuityEq = fun w rho H delta dp_drho theta v Φ Ψ τ x ↦
      dt delta τ x = -(1 + w) * (theta τ x - 3 * dt Φ τ x)
        - 3 * H τ * (dp_drho τ x - w) * delta τ x + 3 * dt Φ τ x * (1 + dp_drho τ x) * delta τ x
        + ((1 + w) / rho) * ⟪v τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ := by rfl

/-- Unfolding lemma for `continuityEq`. -/
theorem continuityEq_iff (w rho : ℝ) (H : ℝ → ℝ)
    (delta dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    continuityEq w rho H delta dp_drho theta v Φ Ψ τ x ↔
      dt delta τ x = -(1 + w) * (theta τ x - 3 * dt Φ τ x)
        - 3 * H τ * (dp_drho τ x - w) * delta τ x + 3 * dt Φ τ x * (1 + dp_drho τ x) * delta τ x
        + ((1 + w) / rho) * ⟪v τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ := by rfl

/-- Left-hand side of the Euler equation in conformal Poisson gauge, Eq. (2.5) of
`arXiv:2204.13098v1`. -/
noncomputable def eulerLHS (w rho : ℝ) (H : ℝ → ℝ)
    (delta deltaP dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sigma : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ Ψ σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dt theta τ x + (3 * w - 1) * H τ * theta τ x + spaceLapl (fun t y ↦ Ψ t y + σ t y) τ x
    + spaceLapl deltaP τ x / (rho * (1 + w)) - (5 * dt Φ τ x + dt Ψ τ x) * theta τ x
    + (spaceLapl Ψ τ x / (1 + w)) * (1 + dp_drho τ x) * delta τ x
    - ⟪matrixSpaceDiv Sigma τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ /
        (rho * (1 + w))

/-- Unapplied definitional equality for `eulerLHS`. -/
theorem eulerLHS_def :
    eulerLHS = fun w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x ↦
      dt theta τ x + (3 * w - 1) * H τ * theta τ x + spaceLapl (fun t y ↦ Ψ t y + σ t y) τ x
        + spaceLapl deltaP τ x / (rho * (1 + w)) - (5 * dt Φ τ x + dt Ψ τ x) * theta τ x
        + (spaceLapl Ψ τ x / (1 + w)) * (1 + dp_drho τ x) * delta τ x
        - ⟪matrixSpaceDiv Sigma τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ /
            (rho * (1 + w)) := by rfl

/-- Pointwise evaluation of `eulerLHS`. -/
theorem eulerLHS_apply (w rho : ℝ) (H : ℝ → ℝ)
    (delta deltaP dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sigma : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ Ψ σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    eulerLHS w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x =
      dt theta τ x + (3 * w - 1) * H τ * theta τ x + spaceLapl (fun t y ↦ Ψ t y + σ t y) τ x
        + spaceLapl deltaP τ x / (rho * (1 + w)) - (5 * dt Φ τ x + dt Ψ τ x) * theta τ x
        + (spaceLapl Ψ τ x / (1 + w)) * (1 + dp_drho τ x) * delta τ x
        - ⟪matrixSpaceDiv Sigma τ x, spaceGrad (fun t y ↦ 3 * Φ t y - Ψ t y) τ x⟫_ℝ /
            (rho * (1 + w)) := by rfl

/-- Euler equation in conformal Poisson gauge, Eq. (2.5) of `arXiv:2204.13098v1`. -/
def eulerEq (w rho : ℝ) (H : ℝ → ℝ)
    (delta deltaP dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sigma : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ Ψ σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  eulerLHS w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x = 0

/-- Unapplied definitional equality for `eulerEq`. -/
theorem eulerEq_def :
    eulerEq = fun w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x ↦
      eulerLHS w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x = 0 := by rfl

/-- Unfolding lemma for `eulerEq`. -/
theorem eulerEq_iff (w rho : ℝ) (H : ℝ → ℝ)
    (delta deltaP dp_drho theta : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sigma : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ Ψ σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    eulerEq w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x ↔
      eulerLHS w rho H delta deltaP dp_drho theta Sigma Φ Ψ σ τ x = 0 := by rfl

/-- Exact decomposition of `fluidVelocity` into $-e^{2(\Phi+\Psi)} \vec{\nabla}\pi$ and the
higher-order scalar-bracket correction, Eq. (2.7c) of `arXiv:2204.13098v1`. -/
theorem fluidVelocity_eq_leading_add (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidVelocity w c_s2 H Ψ Φ π ζ τ x =
      (-Real.exp (2 * (Φ τ x + Ψ τ x))) • spaceGrad π τ x +
        (Real.exp (2 * (Φ τ x + Ψ τ x)) *
          ((1 / c_s2) * (3 * c_s2 * (1 + w) * H τ * π τ x - ζ τ x + c_s2 * Ψ τ x)
            - ((c_s2 - 1) / (2 * c_s2)) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ)) •
          spaceGrad π τ x := by
  rw [fluidVelocity_apply, ← add_smul]; congr 1; ring

/-- Leading-order asymptotics of `fluidVelocity`: rescaling $(\Psi, \Phi, \pi, \zeta)$ by
$\varepsilon$ yields $\varepsilon^{-1} v^i \to -\nabla_i \pi$ as $\varepsilon \to 0$
($\varepsilon \neq 0$) for $c_s^2 \neq 0$, Section 2 and Eq. (2.7c) of `arXiv:2204.13098v1`. -/
theorem fluidVelocity_leading_order {w c_s2 : ℝ} (hc : c_s2 ≠ 0) (H : ℝ → ℝ)
    (Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun ε : ℝ ↦
      ε⁻¹ • fluidVelocity w c_s2 H (fun t y ↦ ε * Ψ t y) (fun t y ↦ ε * Φ t y)
        (fun t y ↦ ε * π t y) (fun t y ↦ ε * ζ t y) τ x) (𝓝[≠] 0) (𝓝 (-spaceGrad π τ x)) := by
  let c : ℝ → ℝ := fun ε ↦ -Real.exp (2 * (ε * Φ τ x + ε * Ψ τ x)) *
    (1 - (1 / c_s2) * (3 * c_s2 * (1 + w) * H τ * (ε * π τ x) - ε * ζ τ x + c_s2 * (ε * Ψ τ x))
      + ((c_s2 - 1) / (2 * c_s2)) * (ε * (ε * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ)))
  have heq : (fun ε : ℝ ↦ ε⁻¹ • fluidVelocity w c_s2 H (fun t y ↦ ε * Ψ t y)
      (fun t y ↦ ε * Φ t y) (fun t y ↦ ε * π t y) (fun t y ↦ ε * ζ t y) τ x) =ᶠ[𝓝[≠] 0]
      (fun ε : ℝ ↦ c ε • spaceGrad π τ x) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [fluidVelocity_apply, spaceGrad_const_smul, real_inner_smul_left, real_inner_smul_right,
      smul_smul, smul_smul]
    congr 1; dsimp only [c]; field_simp
  have hc_cont : Continuous c := by dsimp only [c]; continuity
  have htend : Tendsto (fun ε : ℝ ↦ c ε • spaceGrad π τ x) (𝓝[≠] 0) (𝓝 (-spaceGrad π τ x)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ c ε • spaceGrad π τ x) (𝓝 0) (𝓝 (c 0 • spaceGrad π τ x)) :=
      ((hc_cont.continuousAt (x := 0)).smul continuousAt_const).tendsto
    have hc0 : c 0 = -1 := by simp [c]
    rw [hc0, neg_one_smul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

/-- Non-adiabatic pressure difference $\delta p - w \delta\rho$ cancels the
$3 w \mathcal{H} \pi$ term when $c_s^2 \neq 0$, Eq. (2.7a)–(2.7b) of
`arXiv:2204.13098v1`. -/
theorem fluidDeltaP_sub_w_fluidDeltaRho {rho p w c_s2 : ℝ} (hc : c_s2 ≠ 0)
    (H : ℝ → ℝ) (π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fluidDeltaP rho p w H π ζ τ x - w * fluidDeltaRho rho p c_s2 H π ζ τ x =
      -(rho + p) * ((w / c_s2 - 1) * ζ τ x
        + (1 / 6 + w * (2 * c_s2 - 1) / (2 * c_s2)) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ) := by
  rw [fluidDeltaP_apply, fluidDeltaRho_apply]; field_simp; ring

/-! ### Second-Order Non-Linear PDE and Equivalence (Section 4, Eqs. (4.1)–(4.2)) -/

/-- Linear left-hand side of the second-order $k$-essence PDE Eq. (4.1) of
`arXiv:2204.13098v1`. -/
noncomputable def secondOrderLHS (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dt (dt π) τ x
    + H τ * (1 - 3 * w) * dt π τ x
    + (deriv H τ - 3 * w * H τ ^ 2 + 3 * c_s2 * (H τ ^ 2 - deriv H τ)) * π τ x
    - dt Ψ τ x
    + 3 * H τ * (w - c_s2) * Ψ τ x
    - 3 * c_s2 * dt Φ τ x
    - c_s2 * spaceLapl π τ x

/-- Unapplied definitional equality for `secondOrderLHS`. -/
theorem secondOrderLHS_def :
    secondOrderLHS = fun w c_s2 H Ψ Φ π τ x ↦
      dt (dt π) τ x
        + H τ * (1 - 3 * w) * dt π τ x
        + (deriv H τ - 3 * w * H τ ^ 2 + 3 * c_s2 * (H τ ^ 2 - deriv H τ)) * π τ x
        - dt Ψ τ x
        + 3 * H τ * (w - c_s2) * Ψ τ x
        - 3 * c_s2 * dt Φ τ x
        - c_s2 * spaceLapl π τ x := by rfl

/-- Pointwise evaluation of `secondOrderLHS`. -/
theorem secondOrderLHS_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondOrderLHS w c_s2 H Ψ Φ π τ x =
      dt (dt π) τ x
        + H τ * (1 - 3 * w) * dt π τ x
        + (deriv H τ - 3 * w * H τ ^ 2 + 3 * c_s2 * (H τ ^ 2 - deriv H τ)) * π τ x
        - dt Ψ τ x
        + 3 * H τ * (w - c_s2) * Ψ τ x
        - 3 * c_s2 * dt Φ τ x
        - c_s2 * spaceLapl π τ x := by rfl

/-- Non-linear right-hand side $\mathcal{N}(\pi, \partial_\tau \pi, \vec{\nabla}\pi,
\partial_\tau \vec{\nabla}\pi, \nabla_i \nabla_j \pi)$ of Eq. (4.2) of
`arXiv:2204.13098v1`. -/
noncomputable def secondOrderNonlinearRHS (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(H τ / 2) * (5 * c_s2 + 3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
    + 2 * (1 - c_s2) * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
    - ((c_s2 - 1) * (dt π τ x + H τ * π τ x - Ψ τ x)
        + c_s2 * (Φ τ x - Ψ τ x)
        + 3 * H τ * c_s2 * (1 + w) * π τ x) * spaceLapl π τ x
    + (2 * c_s2 - 1) * ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
    - c_s2 * ⟪spaceGrad Φ τ x, spaceGrad π τ x⟫_ℝ
    + ((c_s2 - 1) / 2) * spaceDiv
        (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x

/-- Unapplied definitional equality for `secondOrderNonlinearRHS`. -/
theorem secondOrderNonlinearRHS_def :
    secondOrderNonlinearRHS = fun w c_s2 H Ψ Φ π τ x ↦
      -(H τ / 2) * (5 * c_s2 + 3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
        + 2 * (1 - c_s2) * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
        - ((c_s2 - 1) * (dt π τ x + H τ * π τ x - Ψ τ x)
            + c_s2 * (Φ τ x - Ψ τ x)
            + 3 * H τ * c_s2 * (1 + w) * π τ x) * spaceLapl π τ x
        + (2 * c_s2 - 1) * ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
        - c_s2 * ⟪spaceGrad Φ τ x, spaceGrad π τ x⟫_ℝ
        + ((c_s2 - 1) / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Pointwise evaluation of `secondOrderNonlinearRHS`. -/
theorem secondOrderNonlinearRHS_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondOrderNonlinearRHS w c_s2 H Ψ Φ π τ x =
      -(H τ / 2) * (5 * c_s2 + 3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
        + 2 * (1 - c_s2) * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
        - ((c_s2 - 1) * (dt π τ x + H τ * π τ x - Ψ τ x)
            + c_s2 * (Φ τ x - Ψ τ x)
            + 3 * H τ * c_s2 * (1 + w) * π τ x) * spaceLapl π τ x
        + (2 * c_s2 - 1) * ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
        - c_s2 * ⟪spaceGrad Φ τ x, spaceGrad π τ x⟫_ℝ
        + ((c_s2 - 1) / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Predicate stating that `π` solves the second-order $k$-essence PDE Eq. (4.1)–(4.2) on `S`. -/
def solvesSecondOrderKessence (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ x, (τ, x) ∈ S →
    secondOrderLHS w c_s2 H Ψ Φ π τ x = secondOrderNonlinearRHS w c_s2 H Ψ Φ π τ x

/-- Unapplied definitional equality for `solvesSecondOrderKessence`. -/
theorem solvesSecondOrderKessence_def :
    solvesSecondOrderKessence = fun w c_s2 H Ψ Φ π S ↦
      ∀ τ x, (τ, x) ∈ S →
        secondOrderLHS w c_s2 H Ψ Φ π τ x = secondOrderNonlinearRHS w c_s2 H Ψ Φ π τ x := by rfl

/-- Unfolding lemma for `solvesSecondOrderKessence`. -/
theorem solvesSecondOrderKessence_iff (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ Φ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :
    solvesSecondOrderKessence w c_s2 H Ψ Φ π S ↔
      ∀ τ x, (τ, x) ∈ S →
        secondOrderLHS w c_s2 H Ψ Φ π τ x = secondOrderNonlinearRHS w c_s2 H Ψ Φ π τ x := by rfl

private lemma contDiffAt_time_slice {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {n : WithTop ℕ∞} {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (τ, x)) :
    ContDiffAt ℝ n (fun t ↦ f t x) τ :=
  hf.comp τ (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma contDiffAt_space_slice {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {n : WithTop ℕ∞} {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (τ, x)) :
    ContDiffAt ℝ n (f τ) x :=
  hf.comp x (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma differentiableAt_dt_space {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (τ, x)) :
    DifferentiableAt ℝ (fun y ↦ dt f τ y) x := by
  let u := Function.uncurry f
  have hu : ContDiffAt ℝ 2 u (τ, x) := hf
  have hu_nhds : ∀ᶠ p in 𝓝 (τ, x), DifferentiableAt ℝ u p :=
    hu.eventually_differentiableAt (by norm_num)
  have h_ev : (fun y ↦ dt f τ y) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ u (τ, y) (1, 0)) := by
    have htend : Tendsto (fun y ↦ (τ, y)) (𝓝 x) (𝓝 (τ, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [htend hu_nhds] with y hy
    rw [dt_apply]
    have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
    exact (hy.hasFDerivAt.comp_hasDerivAt τ hline).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h_ev
  have hD₂ : DifferentiableAt ℝ (fderiv ℝ u) (τ, x) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hslice : DifferentiableAt ℝ (fun y ↦ (τ, y)) x :=
    (differentiableAt_const τ).prodMk differentiableAt_id
  exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).differentiableAt).comp x (hD₂.comp x hslice)

private lemma differentiableAt_dt_time {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (τ, x)) :
    DifferentiableAt ℝ (fun t ↦ dt f t x) τ := by
  have hg : ContDiffAt ℝ 2 (fun t ↦ f t x) τ := contDiffAt_time_slice hf
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun t ↦ f t x)) τ :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heq : (fun t ↦ dt f t x) = fun t ↦ fderiv ℝ (fun s ↦ f s x) t 1 := by
    ext t
    rw [dt_apply, fderiv_apply_one_eq_deriv]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt).comp τ hfd

/-- On an open set `S`, the first-order $k$-essence system Eqs. (2.2)–(2.3) is equivalent to
$\zeta = \partial_\tau \pi + \mathcal{H}\pi - \Psi$ together with the second-order PDE
Eqs. (4.1)–(4.2). -/
theorem solvesFirstOrderKessence_iff_solvesSecondOrderKessence
    {w c_s2 : ℝ} {H : ℝ → ℝ} {Ψ Φ π ζ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hS : IsOpen S)
    (hπ : ContDiffOn ℝ 2 (Function.uncurry π) S)
    (hΨ : ContDiffOn ℝ 1 (Function.uncurry Ψ) S)
    (hΦ : ∀ τ x, (τ, x) ∈ S → DifferentiableAt ℝ (Φ τ) x)
    (hH : ∀ τ x, (τ, x) ∈ S → DifferentiableAt ℝ H τ) :
    solvesFirstOrderKessence w c_s2 H Ψ Φ π ζ S ↔
      (∀ τ x, (τ, x) ∈ S → ζ τ x = dt π τ x + H τ * π τ x - Ψ τ x) ∧
        solvesSecondOrderKessence w c_s2 H Ψ Φ π S := by
  have h_ident : ∀ τ x, (τ, x) ∈ S →
      (∀ t y, (t, y) ∈ S → ζ t y = dt π t y + H t * π t y - Ψ t y) →
        (dt ζ τ x = firstOrderRHS w c_s2 H Ψ Φ π ζ τ x ↔
          secondOrderLHS w c_s2 H Ψ Φ π τ x = secondOrderNonlinearRHS w c_s2 H Ψ Φ π τ x) := by
    intro τ x htx hζ_all
    have hπ_cd : ContDiffAt ℝ 2 (Function.uncurry π) (τ, x) := hπ.contDiffAt (hS.mem_nhds htx)
    have hΨ_cd : ContDiffAt ℝ 1 (Function.uncurry Ψ) (τ, x) := hΨ.contDiffAt (hS.mem_nhds htx)
    have hπ_t : DifferentiableAt ℝ (fun t ↦ π t x) τ :=
      (contDiffAt_time_slice hπ_cd).differentiableAt two_ne_zero
    have hdtπ_t : DifferentiableAt ℝ (fun t ↦ dt π t x) τ := differentiableAt_dt_time hπ_cd
    have hΨ_t : DifferentiableAt ℝ (fun t ↦ Ψ t x) τ :=
      (contDiffAt_time_slice hΨ_cd).differentiableAt one_ne_zero
    have hH_t : DifferentiableAt ℝ H τ := hH τ x htx
    have hdtπ_x : DifferentiableAt ℝ (fun y ↦ dt π τ y) x := differentiableAt_dt_space hπ_cd
    have hπ_x : DifferentiableAt ℝ (π τ) x :=
      (contDiffAt_space_slice hπ_cd).differentiableAt two_ne_zero
    have hΨ_x : DifferentiableAt ℝ (Ψ τ) x :=
      (contDiffAt_space_slice hΨ_cd).differentiableAt one_ne_zero
    have hΦ_x : DifferentiableAt ℝ (Φ τ) x := hΦ τ x htx
    have hζ_ev_t : (fun t ↦ ζ t x) =ᶠ[𝓝 τ] (fun t ↦ dt π t x + H t * π t x - Ψ t x) := by
      have htend : Tendsto (fun t ↦ (t, x)) (𝓝 τ) (𝓝 (τ, x)) :=
        (continuous_id.prodMk continuous_const).tendsto τ
      filter_upwards [htend (hS.mem_nhds htx)] with t ht
      exact hζ_all t x ht
    have hζ_ev_x : (fun y ↦ ζ τ y) =ᶠ[𝓝 x] (fun y ↦ dt π τ y + H τ * π τ y - Ψ τ y) := by
      have htend : Tendsto (fun y ↦ (τ, y)) (𝓝 x) (𝓝 (τ, x)) :=
        (continuous_const.prodMk continuous_id).tendsto x
      filter_upwards [htend (hS.mem_nhds htx)] with y hy
      exact hζ_all τ y hy
    have hdt_ζ : dt ζ τ x =
        dt (dt π) τ x + (deriv H τ * π τ x + H τ * dt π τ x) - dt Ψ τ x := by
      rw [dt_congr_nhds (g := fun t y ↦ dt π t y + H t * π t y - Ψ t y) hζ_ev_t]
      rw [dt_sub (hdtπ_t.add (hH_t.mul hπ_t)) hΨ_t, dt_add hdtπ_t (hH_t.mul hπ_t),
        dt_mul hH_t hπ_t]
    have hgrad_ζ : spaceGrad ζ τ x =
        spaceGrad (dt π) τ x + H τ • spaceGrad π τ x - spaceGrad Ψ τ x := by
      rw [spaceGrad_congr_nhds (g := fun t y ↦ dt π t y + H t * π t y - Ψ t y) hζ_ev_x]
      rw [spaceGrad_sub (hdtπ_x.add (hπ_x.const_mul (H τ))) hΨ_x,
        spaceGrad_add hdtπ_x (hπ_x.const_mul (H τ)), spaceGrad_mul_const_t]
    have hζ_x : DifferentiableAt ℝ (ζ τ) x :=
      DifferentiableAt.congr_of_eventuallyEq
        (hdtπ_x.add (hπ_x.const_mul (H τ)) |>.sub hΨ_x) hζ_ev_x
    have hgrad_comb :
        spaceGrad (fun t y ↦ 2 * (c_s2 - 1) * ζ t y + c_s2 * Φ t y - Ψ t y) τ x =
          (2 * (c_s2 - 1)) • spaceGrad ζ τ x + c_s2 • spaceGrad Φ τ x - spaceGrad Ψ τ x := by
      rw [spaceGrad_sub ((hζ_x.const_mul _).add (hΦ_x.const_mul _)) hΨ_x,
        spaceGrad_add (hζ_x.const_mul _) (hΦ_x.const_mul _),
        spaceGrad_const_smul, spaceGrad_const_smul]
    have hζ_pt : ζ τ x = dt π τ x + H τ * π τ x - Ψ τ x := hζ_all τ x htx
    rw [firstOrderRHS_apply, secondOrderLHS_apply, secondOrderNonlinearRHS_apply,
      hdt_ζ, hgrad_comb, hgrad_ζ, hζ_pt]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (spaceGrad π τ x) (spaceGrad (dt π) τ x)]
    constructor <;> intro h <;> linarith
  constructor
  · intro h1
    have hζ_all : ∀ t y, (t, y) ∈ S → ζ t y = dt π t y + H t * π t y - Ψ t y := by
      intro t y hty
      have heq1 := (h1 t y hty).1
      rw [firstOrderEq1_iff] at heq1
      linarith
    refine ⟨hζ_all, ?_⟩
    intro τ x htx
    exact (h_ident τ x htx hζ_all).mp (h1 τ x htx).2
  · rintro ⟨hζ_all, h2⟩ τ x htx
    refine ⟨?_, (h_ident τ x htx hζ_all).mpr (h2 τ x htx)⟩
    rw [firstOrderEq1_iff]
    linarith [hζ_all τ x htx]

/-! ### $c_s^2 = 0$ Power-Law Scale Invariance and Matter-Domination Solutions -/

private lemma deriv_div_const_num (p τ : ℝ) (hτ : τ ≠ 0) :
    deriv (fun t : ℝ ↦ p / t) τ = -p / τ ^ 2 := by
  have hd : HasDerivAt (fun t : ℝ ↦ p * t⁻¹) (p * (-(τ ^ 2)⁻¹)) τ :=
    (hasDerivAt_inv hτ).const_mul p
  have hfun : (fun t : ℝ ↦ p / t) = (fun t : ℝ ↦ p * t⁻¹) := by
    ext t
    exact div_eq_mul_inv p t
  rw [hfun, hd.deriv]
  ring

/-- Power-law scale invariance of the second-order $k$-essence PDE in the $c_s^2 = 0$ limit:
for $\mathcal{H}(\tau) = p / \tau$ and any $\lambda \neq 0$, rescaling
$\Psi(\tau, x) \mapsto \lambda^2 \Psi(\lambda\tau, x)$,
$\Phi(\tau, x) \mapsto \Phi(\lambda\tau, x)$, and
$\pi(\tau, x) \mapsto \lambda \pi(\lambda\tau, x)$ preserves solutions of Eq. (4.1)–(4.2)
at $c_s^2 = 0$. -/
theorem solvesSecondOrderKessence_zeroCs_scaleInvariant
    {w p lam : ℝ} (hlam : lam ≠ 0)
    {π Ψ Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hS : IsOpen S)
    (hS_tau : ∀ τ x, (τ, x) ∈ S → τ ≠ 0)
    (hπ : ContDiffOn ℝ 2 (Function.uncurry π) S)
    (hΨ : ContDiffOn ℝ 1 (Function.uncurry Ψ) S)
    (hsol : solvesSecondOrderKessence w 0 (fun τ ↦ p / τ) Ψ Φ π S) :
    solvesSecondOrderKessence w 0 (fun τ ↦ p / τ)
      (fun τ x ↦ lam ^ 2 * Ψ (lam * τ) x)
      (fun τ x ↦ Φ (lam * τ) x)
      (fun τ x ↦ lam * π (lam * τ) x)
      {q | (lam * q.1, q.2) ∈ S} := by
  intro τ x hq
  change (lam * τ, x) ∈ S at hq
  have hlamτ : lam * τ ≠ 0 := hS_tau (lam * τ) x hq
  have hτ : τ ≠ 0 := right_ne_zero_of_mul hlamτ
  have hπ_cd : ContDiffAt ℝ 2 (Function.uncurry π) (lam * τ, x) :=
    hπ.contDiffAt (hS.mem_nhds hq)
  have hΨ_cd : ContDiffAt ℝ 1 (Function.uncurry Ψ) (lam * τ, x) :=
    hΨ.contDiffAt (hS.mem_nhds hq)
  have hπ_t : DifferentiableAt ℝ (fun s ↦ π s x) (lam * τ) :=
    (contDiffAt_time_slice hπ_cd).differentiableAt two_ne_zero
  have hπ_t_nhds : ∀ᶠ s in 𝓝 (lam * τ), DifferentiableAt ℝ (fun u ↦ π u x) s :=
    (contDiffAt_time_slice hπ_cd).eventually_differentiableAt (by norm_num)
  have hdtπ_t : DifferentiableAt ℝ (fun s ↦ dt π s x) (lam * τ) :=
    differentiableAt_dt_time hπ_cd
  have hΨ_t : DifferentiableAt ℝ (fun s ↦ Ψ s x) (lam * τ) :=
    (contDiffAt_time_slice hΨ_cd).differentiableAt one_ne_zero
  have hπ_x : ContDiffAt ℝ 2 (π (lam * τ)) x := contDiffAt_space_slice hπ_cd
  have hdt_pi : dt (fun t y ↦ lam * π (lam * t) y) τ x = lam ^ 2 * dt π (lam * τ) x := by
    rw [dt_const_smul, dt_comp_mul lam hπ_t]
    ring
  have hdtdt_pi :
      dt (dt (fun t y ↦ lam * π (lam * t) y)) τ x = lam ^ 3 * dt (dt π) (lam * τ) x := by
    have heq : (fun t ↦ dt (fun s y ↦ lam * π (lam * s) y) t x) =ᶠ[𝓝 τ]
        (fun t ↦ lam * dt (fun s y ↦ π (lam * s) y) t x) := by
      filter_upwards with t
      exact dt_const_smul lam (fun s y ↦ π (lam * s) y) t x
    rw [dt_apply, Filter.EventuallyEq.deriv_eq heq, deriv_const_mul_field lam,
      ← dt_apply (dt (fun s y ↦ π (lam * s) y)) τ x, dt_dt_comp_mul lam hπ_t_nhds hdtπ_t]
    ring
  have hdt_Psi : dt (fun t y ↦ lam ^ 2 * Ψ (lam * t) y) τ x = lam ^ 3 * dt Ψ (lam * τ) x := by
    rw [dt_const_smul, dt_comp_mul lam hΨ_t]
    ring
  have hgrad_pi : ∀ y, spaceGrad (fun t z ↦ lam * π (lam * t) z) τ y =
      lam • spaceGrad π (lam * τ) y :=
    fun y ↦ spaceGrad_const_smul lam (fun t z ↦ π (lam * t) z) τ y
  have hgrad_Psi : spaceGrad (fun t y ↦ lam ^ 2 * Ψ (lam * t) y) τ x =
      lam ^ 2 • spaceGrad Ψ (lam * τ) x :=
    spaceGrad_const_smul (lam ^ 2) (fun t y ↦ Ψ (lam * t) y) τ x
  have hgrad_dtpi : spaceGrad (dt (fun t y ↦ lam * π (lam * t) y)) τ x =
      lam ^ 2 • spaceGrad (dt π) (lam * τ) x := by
    have heq : (fun y ↦ dt (fun t z ↦ lam * π (lam * t) z) τ y) =ᶠ[𝓝 x]
        (fun y ↦ lam ^ 2 * dt π (lam * τ) y) := by
      have htend : Tendsto (fun y ↦ (lam * τ, y)) (𝓝 x) (𝓝 (lam * τ, x)) :=
        (continuous_const.prodMk continuous_id).tendsto x
      filter_upwards [htend (hS.mem_nhds hq)] with y hy
      have hy_t : DifferentiableAt ℝ (fun s ↦ π s y) (lam * τ) :=
        (contDiffAt_time_slice (hπ.contDiffAt (hS.mem_nhds hy))).differentiableAt two_ne_zero
      rw [dt_const_smul, dt_comp_mul lam hy_t]
      ring
    rw [spaceGrad_congr_nhds (g := fun _ y ↦ lam ^ 2 * dt π (lam * τ) y) heq,
      spaceGrad_const_smul]
    rfl
  have hlapl_pi : spaceLapl (fun t y ↦ lam * π (lam * t) y) τ x =
      lam * spaceLapl π (lam * τ) x :=
    spaceLapl_const_smul lam hπ_x
  have hdiv_pi :
      spaceDiv (fun t y ↦
        ⟪spaceGrad (fun s z ↦ lam * π (lam * s) z) t y,
          spaceGrad (fun s z ↦ lam * π (lam * s) z) t y⟫_ℝ •
        spaceGrad (fun s z ↦ lam * π (lam * s) z) t y) τ x =
      lam ^ 3 * spaceDiv
        (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) (lam * τ) x := by
    have heq :
        (fun y ↦ ⟪spaceGrad (fun s z ↦ lam * π (lam * s) z) τ y,
          spaceGrad (fun s z ↦ lam * π (lam * s) z) τ y⟫_ℝ •
          spaceGrad (fun s z ↦ lam * π (lam * s) z) τ y) =ᶠ[𝓝 x]
        (fun y ↦ lam ^ 3 •
          (⟪spaceGrad π (lam * τ) y, spaceGrad π (lam * τ) y⟫_ℝ •
            spaceGrad π (lam * τ) y)) := by
      filter_upwards with y
      rw [hgrad_pi y]
      simp only [real_inner_smul_left, real_inner_smul_right, smul_smul]
      congr 1
      ring
    have hgrad_diff : DifferentiableAt ℝ (spaceGrad π (lam * τ)) x :=
      (hπ_x.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hfield_diff : DifferentiableAt ℝ
        (fun y ↦ ⟪spaceGrad π (lam * τ) y, spaceGrad π (lam * τ) y⟫_ℝ •
          spaceGrad π (lam * τ) y) x :=
      (DifferentiableAt.inner ℝ hgrad_diff hgrad_diff).smul hgrad_diff
    rw [spaceDiv_congr_nhds
        (G := fun _ y ↦ lam ^ 3 •
          (⟪spaceGrad π (lam * τ) y, spaceGrad π (lam * τ) y⟫_ℝ •
            spaceGrad π (lam * τ) y)) heq,
      spaceDiv_const_smul (lam ^ 3)
        (F := fun _ y ↦ ⟪spaceGrad π (lam * τ) y, spaceGrad π (lam * τ) y⟫_ℝ •
          spaceGrad π (lam * τ) y) hfield_diff]
    rfl
  have hdH_τ : deriv (fun t : ℝ ↦ p / t) τ = -p / τ ^ 2 := deriv_div_const_num p τ hτ
  have hdH_lamτ : deriv (fun t : ℝ ↦ p / t) (lam * τ) = -p / (lam * τ) ^ 2 :=
    deriv_div_const_num p (lam * τ) hlamτ
  have hH_rel : p / τ = lam * (p / (lam * τ)) := by
    field_simp
  have hdH_rel : -p / τ ^ 2 = lam ^ 2 * (-p / (lam * τ) ^ 2) := by
    field_simp
  have hbase := hsol (lam * τ) x hq
  rw [secondOrderLHS_apply, secondOrderNonlinearRHS_apply] at hbase ⊢
  rw [hdH_lamτ] at hbase
  rw [hdtdt_pi, hdt_pi, hdt_Psi, hgrad_pi x, hgrad_dtpi, hgrad_Psi, hlapl_pi, hdiv_pi,
    hdH_τ, hH_rel, hdH_rel]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_sub, zero_add, mul_one,
    real_inner_smul_left, real_inner_smul_right] at hbase ⊢
  have hlin :
      lam ^ 3 * dt (dt π) (lam * τ) x + lam * (p / (lam * τ)) * (1 - 3 * w) *
            (lam ^ 2 * dt π (lam * τ) x)
        + (lam ^ 2 * (-p / (lam * τ) ^ 2) - 3 * w * (lam * (p / (lam * τ))) ^ 2) *
            (lam * π (lam * τ) x)
        - lam ^ 3 * dt Ψ (lam * τ) x + 3 * (lam * (p / (lam * τ))) * w * (lam ^ 2 * Ψ (lam * τ) x) =
      lam ^ 3 * (dt (dt π) (lam * τ) x + p / (lam * τ) * (1 - 3 * w) * dt π (lam * τ) x
        + (-p / (lam * τ) ^ 2 - 3 * w * (p / (lam * τ)) ^ 2) * π (lam * τ) x
        - dt Ψ (lam * τ) x + 3 * (p / (lam * τ)) * w * Ψ (lam * τ) x) := by
    ring
  rw [hlin, hbase]
  ring

/-- Time-independent gravitational potential specialization of
`solvesSecondOrderKessence_zeroCs_scaleInvariant`: if $\Psi(\tau, x) = \Psi_0(x)$ is
independent of $\tau$, then $\tilde{\pi}(\tau, x) = \lambda \pi(\lambda\tau, x)$ solves the
$c_s^2 = 0$ PDE sourced by $\lambda^2 \Psi_0(x)$. -/
theorem solvesSecondOrderKessence_zeroCs_scaleInvariant_timeIndep
    {w p lam : ℝ} (hlam : lam ≠ 0)
    {π Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ψ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hS : IsOpen S)
    (hS_tau : ∀ τ x, (τ, x) ∈ S → τ ≠ 0)
    (hπ : ContDiffOn ℝ 2 (Function.uncurry π) S)
    (hΨ₀ : ContDiff ℝ 1 Ψ₀)
    (hsol : solvesSecondOrderKessence w 0 (fun τ ↦ p / τ) (fun _ x ↦ Ψ₀ x) Φ π S) :
    solvesSecondOrderKessence w 0 (fun τ ↦ p / τ)
      (fun _ x ↦ lam ^ 2 * Ψ₀ x)
      (fun τ x ↦ Φ (lam * τ) x)
      (fun τ x ↦ lam * π (lam * τ) x)
      {q | (lam * q.1, q.2) ∈ S} := by
  have hΨ_cd : ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) x ↦ Ψ₀ x) S :=
    (hΨ₀.comp contDiff_snd).contDiffOn
  exact solvesSecondOrderKessence_zeroCs_scaleInvariant hlam hS hS_tau hπ hΨ_cd hsol

/-- Blow-up time scaling corollary (`main.tex` line 406): if `π` solves the $c_s^2 = 0$ PDE
for $\mathcal{H}(\tau) = p / \tau$ and time-independent $\Psi_0(x)$ on `S` and blows up at
$\tau_b > 0$ at $x_0$, then for $\lambda > 0$ the rescaled field
$\tilde{\pi}(\tau, x) = \lambda \pi(\lambda \tau, x)$ solves the $c_s^2 = 0$ PDE for
$\lambda^2 \Psi_0$ and blows up at $\tau_b' = \tau_b / \lambda$, so
$(\tau_b')^{-2} = \lambda^2 \tau_b^{-2}$. -/
theorem zeroCs_scaleInvariant_blowupTime
    {w p lam τ_b : ℝ} (hlam : 0 < lam) (hτ_b : 0 < τ_b)
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    {π Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {Ψ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hS : IsOpen S)
    (hS_tau : ∀ τ x, (τ, x) ∈ S → τ ≠ 0)
    (hπ : ContDiffOn ℝ 2 (Function.uncurry π) S) (hΨ₀ : ContDiff ℝ 1 Ψ₀)
    (hsol : solvesSecondOrderKessence w 0 (fun τ ↦ p / τ) (fun _ x ↦ Ψ₀ x) Φ π S)
    (hblowup : Tendsto (fun τ ↦ |π τ x₀|) (𝓝[<] τ_b) atTop) :
    solvesSecondOrderKessence w 0 (fun τ ↦ p / τ)
        (fun _ x ↦ lam ^ 2 * Ψ₀ x) (fun τ x ↦ Φ (lam * τ) x)
        (fun τ x ↦ lam * π (lam * τ) x) {q | (lam * q.1, q.2) ∈ S} ∧
      Tendsto (fun τ ↦ |lam * π (lam * τ) x₀|) (𝓝[<] (τ_b / lam)) atTop ∧
      (τ_b / lam) ^ (-2 : ℤ) = lam ^ 2 * τ_b ^ (-2 : ℤ) := by
  refine ⟨solvesSecondOrderKessence_zeroCs_scaleInvariant_timeIndep
    hlam.ne' hS hS_tau hπ hΨ₀ hsol, ?_, ?_⟩
  · have htend_nhds : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[<] (τ_b / lam)) (𝓝 τ_b) := by
      have hten : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝 (τ_b / lam)) (𝓝 (lam * (τ_b / lam))) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_div_cancel₀ τ_b hlam.ne'] at hten
      exact hten.mono_left nhdsWithin_le_nhds
    have hev_lt : ∀ᶠ τ in 𝓝[<] (τ_b / lam), lam * τ ∈ Set.Iio τ_b := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < τ_b / lam)
      calc lam * τ < lam * (τ_b / lam) := mul_lt_mul_of_pos_left hτ hlam
        _ = τ_b := mul_div_cancel₀ τ_b hlam.ne'
    have htend_left : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[<] (τ_b / lam)) (𝓝[<] τ_b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_nhds hev_lt
    have habs : (fun τ : ℝ ↦ |lam * π (lam * τ) x₀|) = fun τ ↦ lam * |π (lam * τ) x₀| := by
      ext τ; rw [abs_mul, abs_of_pos hlam]
    rw [habs]
    exact (hblowup.comp htend_left).const_mul_atTop hlam
  · have hτb_ne : τ_b ≠ 0 := hτ_b.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg, zpow_two, zpow_neg, zpow_two]
    field_simp

/-- Exact linear matter-domination solution: for $\mathcal{H}(\tau) = 2 / \tau$, spatially
and temporally constant gravitational potential $\Psi(\tau, x) = \Psi_0$, and $c_s^2 = 0$,
the linear profile $\pi(\tau, x) = \frac{1}{3} \Psi_0 \tau$ solves the full non-linear PDE
Eqs. (4.1)–(4.2) on $\{\tau \neq 0\}$ for any $w$ and $\Phi$. -/
theorem linear_matterDom_solution (w Ψ₀ : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    solvesSecondOrderKessence w 0 (fun τ ↦ 2 / τ)
      (fun _ _ ↦ Ψ₀) Φ (fun τ _ ↦ (1 / 3) * Ψ₀ * τ) {q | q.1 ≠ 0} := by
  intro τ x hτ
  change τ ≠ 0 at hτ
  have hdt_pi : ∀ t, dt (fun s _ ↦ (1 / 3) * Ψ₀ * s) t x = (1 / 3) * Ψ₀ := by
    intro t; rw [dt_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3) * Ψ₀ * s) ((1 / 3) * Ψ₀ * 1) t :=
      (hasDerivAt_id t).const_mul ((1 / 3) * Ψ₀)
    rw [hd.deriv, mul_one]
  have hdtdt_pi : dt (dt (fun s _ ↦ (1 / 3) * Ψ₀ * s)) τ x = 0 := by
    rw [dt_apply]
    have hfun : (fun t ↦ dt (fun s _ ↦ (1 / 3) * Ψ₀ * s) t x) = fun _ ↦ (1 / 3) * Ψ₀ :=
      funext hdt_pi
    rw [hfun, deriv_const]
  have hdt_Psi : dt (fun _ _ ↦ Ψ₀) τ x = 0 := dt_const_x (fun _ ↦ Ψ₀) τ x
  have hgrad_pi : ∀ t y, spaceGrad (fun s _ ↦ (1 / 3) * Ψ₀ * s) t y = 0 :=
    fun t y ↦ spaceGrad_const_t (fun s ↦ (1 / 3) * Ψ₀ * s) t y
  have hgrad_dtpi : spaceGrad (dt (fun s _ ↦ (1 / 3) * Ψ₀ * s)) τ x = 0 := by
    have hfun : dt (fun s _ ↦ (1 / 3) * Ψ₀ * s) τ = fun _ ↦ (1 / 3) * Ψ₀ := by
      ext y; rw [dt_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3) * Ψ₀ * s) ((1 / 3) * Ψ₀ * 1) τ :=
        (hasDerivAt_id τ).const_mul ((1 / 3) * Ψ₀)
      rw [hd.deriv, mul_one]
    rw [spaceGrad_apply, hfun]; simp [gradient]
  have hgrad_Psi : spaceGrad (fun _ _ ↦ Ψ₀) τ x = 0 := spaceGrad_const_t (fun _ ↦ Ψ₀) τ x
  have hlapl_pi : spaceLapl (fun s _ ↦ (1 / 3) * Ψ₀ * s) τ x = 0 :=
    spaceLapl_const_t (fun s ↦ (1 / 3) * Ψ₀ * s) τ x
  have hdiv_pi :
      spaceDiv (fun t y ↦
        ⟪spaceGrad (fun s _ ↦ (1 / 3) * Ψ₀ * s) t y,
          spaceGrad (fun s _ ↦ (1 / 3) * Ψ₀ * s) t y⟫_ℝ •
        spaceGrad (fun s _ ↦ (1 / 3) * Ψ₀ * s) t y) τ x = 0 := by
    simp [spaceDiv_apply]
  have hdH : deriv (fun t : ℝ ↦ 2 / t) τ = -2 / τ ^ 2 := deriv_div_const_num 2 τ hτ
  rw [secondOrderLHS_apply, secondOrderNonlinearRHS_apply,
    hdtdt_pi, hdt_pi τ, hdt_Psi, hgrad_pi τ x, hgrad_dtpi, hgrad_Psi, hlapl_pi, hdiv_pi, hdH]
  simp only [inner_zero_left, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  field_simp; ring

/-- Counterexample to the negative-exponent formula $\pi(\tau; \lambda^2 \Psi) =
\lambda^{-1} \pi(\lambda\tau; \Psi)$ written in Section 4 (`main.tex` line 406):
for $w = -0.9$, $p = 2$, $\Psi_0 = 1$, $\lambda = 2$, and the linear matter-domination
solution $\pi(\tau, x) = \frac{1}{3} \Psi_0 \tau$, the candidate
$\tau \mapsto \lambda^{-1}\pi(\lambda\tau, x)$ fails the $c_s^2 = 0$ PDE sourced by
$\lambda^2 \Psi_0$ at $(\tau, x) = (1, 0)$, whereas the positive-exponent rescaling
$\tau \mapsto \lambda \pi(\lambda\tau, x)$ satisfies it. -/
theorem errata_scaleInvariance_negExponent_counterexample
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    let w : ℝ := -9 / 10
    let p : ℝ := 2
    let Ψ₀ : ℝ := 1
    let lam : ℝ := 2
    let H : ℝ → ℝ := fun τ ↦ p / τ
    let π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun τ _ ↦ (1 / 3) * Ψ₀ * τ
    let Ψ_scaled : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ lam ^ 2 * Ψ₀
    secondOrderLHS w 0 H Ψ_scaled Φ (fun τ x ↦ lam⁻¹ * π (lam * τ) x) 1 0 ≠
      secondOrderNonlinearRHS w 0 H Ψ_scaled Φ (fun τ x ↦ lam⁻¹ * π (lam * τ) x) 1 0 ∧
    secondOrderLHS w 0 H Ψ_scaled Φ (fun τ x ↦ lam * π (lam * τ) x) 1 0 =
      secondOrderNonlinearRHS w 0 H Ψ_scaled Φ (fun τ x ↦ lam * π (lam * τ) x) 1 0 := by
  dsimp only
  have hneg_eq : (fun τ (_ : EuclideanSpace ℝ (Fin 3)) ↦ (2 : ℝ)⁻¹ * ((1 / 3) * 1 * (2 * τ))) =
      fun τ _ ↦ (1 / 3 : ℝ) * τ := by ext τ _; ring
  have hpos_eq : (fun τ (_ : EuclideanSpace ℝ (Fin 3)) ↦ (2 : ℝ) * ((1 / 3) * 1 * (2 * τ))) =
      fun τ _ ↦ (1 / 3 : ℝ) * (4 : ℝ) * τ := by ext τ _; ring
  have hPsi_eq : (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) ↦ (2 : ℝ) ^ 2 * (1 : ℝ)) =
      fun _ _ ↦ (4 : ℝ) := by ext _ _; norm_num
  have hpos_sol :
      secondOrderLHS (-9 / 10) 0 (fun τ ↦ (2 : ℝ) / τ)
        (fun _ _ ↦ (4 : ℝ)) Φ (fun τ _ ↦ (1 / 3 : ℝ) * (4 : ℝ) * τ) 1 0 =
      secondOrderNonlinearRHS (-9 / 10) 0 (fun τ ↦ (2 : ℝ) / τ)
        (fun _ _ ↦ (4 : ℝ)) Φ (fun τ _ ↦ (1 / 3 : ℝ) * (4 : ℝ) * τ) 1 0 :=
    linear_matterDom_solution (-9 / 10) 4 Φ 1 0 one_ne_zero
  constructor
  · rw [hneg_eq, hPsi_eq]
    have hdt1 : ∀ t, dt (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t 0 = 1 / 3 := by
      intro t; rw [dt_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s) ((1 / 3 : ℝ) * 1) t :=
        (hasDerivAt_id t).const_mul (1 / 3 : ℝ)
      rw [hd.deriv, mul_one]
    have hdt2 : dt (dt (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s)) 1 0 = 0 := by
      rw [dt_apply]
      have hfun : (fun t ↦ dt (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t 0) =
          fun _ ↦ (1 / 3 : ℝ) := funext hdt1
      rw [hfun, deriv_const]
    have hgrad : ∀ t y,
        spaceGrad (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t y = 0 :=
      fun t y ↦ spaceGrad_const_t (fun s ↦ (1 / 3 : ℝ) * s) t y
    have hgrad_dt :
        spaceGrad (dt (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s)) 1 0 = 0 := by
      have hfun : dt (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) 1 =
          fun _ ↦ (1 / 3 : ℝ) := by
        ext y; rw [dt_apply]
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s) ((1 / 3 : ℝ) * 1) 1 :=
          (hasDerivAt_id (1 : ℝ)).const_mul (1 / 3 : ℝ)
        rw [hd.deriv, mul_one]
      rw [spaceGrad_apply, hfun]; simp [gradient]
    have hlapl : spaceLapl (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) 1 0 = 0 :=
      spaceLapl_const_t (fun s ↦ (1 / 3 : ℝ) * s) 1 0
    have hdiv :
        spaceDiv (fun t y ↦
          ⟪spaceGrad (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t y,
            spaceGrad (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t y⟫_ℝ •
          spaceGrad (fun s (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 / 3 : ℝ) * s) t y) 1 0 = 0 := by
      simp [spaceDiv_apply]
    have hdH : deriv (fun t : ℝ ↦ (2 : ℝ) / t) 1 = -2 := by
      rw [deriv_div_const_num 2 1 one_ne_zero]; norm_num
    rw [secondOrderLHS_apply, secondOrderNonlinearRHS_apply,
      hdt2, hdt1 1, dt_const_x, hgrad 1 0, hgrad_dt, spaceGrad_const_t, hlapl, hdiv, hdH]
    simp only [inner_zero_left]; norm_num
  · rw [hpos_eq, hPsi_eq]; exact hpos_sol

/-! ### Matter-Domination Balance Identity (Section 3, Eqs. (3.1)–(3.2)) -/

/-- Algebraic matter-domination balance relation of Section 3: when $\mathcal{H} = 2 / \tau$,
$\pi = \frac{1}{3} \Psi \tau$, $\nabla^2 \pi = -\pi / L^2$, and $(\vec{\nabla}\pi)^2 =
\pi^2 / L^2$ with $L \neq 0$, $\Psi \neq 0$, $\tau \neq 0$, the linear restoring term
$c_s^2 \nabla^2 \pi$ matches the non-linear term
$-\frac{\mathcal{H}}{2}(5 c_s^2 + 3w - 2)(\vec{\nabla}\pi)^2$ in magnitude if and only if
$|c_s^2| = |(\frac{2}{3} - w - \frac{5}{3} c_s^2)\Psi|$. -/
theorem matterDom_balance_iff
    {c_s2 w H π Ψ laplPi gradPiSq L τ : ℝ}
    (hL : L ≠ 0) (hΨ : Ψ ≠ 0) (hτ : τ ≠ 0)
    (hH : H = 2 / τ)
    (hπ : π = (1 / 3) * Ψ * τ)
    (hlapl : laplPi = -π / L ^ 2)
    (hgrad : gradPiSq = π ^ 2 / L ^ 2) :
    |c_s2 * laplPi| = |-(H / 2) * (5 * c_s2 + 3 * w - 2) * gradPiSq| ↔
      |c_s2| = |(2 / 3 - w - (5 / 3) * c_s2) * Ψ| := by
  have hπ_ne : π ≠ 0 := by rw [hπ]; exact mul_ne_zero (mul_ne_zero (by norm_num) hΨ) hτ
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hfac_ne : |π / L ^ 2| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hπ_ne hL2)
  have hlhs : c_s2 * laplPi = -(π / L ^ 2) * c_s2 := by rw [hlapl]; ring
  have hrhs : -(H / 2) * (5 * c_s2 + 3 * w - 2) * gradPiSq =
      (π / L ^ 2) * ((2 / 3 - w - (5 / 3) * c_s2) * Ψ) := by
    rw [hH, hgrad]
    calc -((2 / τ) / 2) * (5 * c_s2 + 3 * w - 2) * (π ^ 2 / L ^ 2)
        = -(π / L ^ 2) * (5 * c_s2 + 3 * w - 2) * (π / τ) := by field_simp
      _ = -(π / L ^ 2) * (5 * c_s2 + 3 * w - 2) * (((1 / 3) * Ψ * τ) / τ) := by nth_rw 2 [hπ]
      _ = (π / L ^ 2) * ((2 / 3 - w - (5 / 3) * c_s2) * Ψ) := by field_simp; ring
  rw [hlhs, hrhs, abs_mul, abs_neg, abs_mul]
  exact mul_right_inj' hfac_ne

/-- Field-level specialization of `matterDom_balance_iff` in terms of `spaceLapl` and
`spaceGrad`. -/
theorem matterDom_balance_field_iff
    {c_s2 w L τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {H : ℝ → ℝ} {π Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hL : L ≠ 0) (hΨ : Ψ τ x ≠ 0) (hτ : τ ≠ 0)
    (hH : H τ = 2 / τ)
    (hπ : π τ x = (1 / 3) * Ψ τ x * τ)
    (hlapl : spaceLapl π τ x = -π τ x / L ^ 2)
    (hgrad : ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ = π τ x ^ 2 / L ^ 2) :
    |c_s2 * spaceLapl π τ x| =
        |-(H τ / 2) * (5 * c_s2 + 3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ| ↔
      |c_s2| = |(2 / 3 - w - (5 / 3) * c_s2) * Ψ τ x| :=
  matterDom_balance_iff hL hΨ hτ hH hπ hlapl hgrad

end

end Papers.arxiv_2204_13098

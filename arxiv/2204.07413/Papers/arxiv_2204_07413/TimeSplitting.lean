module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, "Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks", arXiv:2204.07413 (v1),
https://arxiv.org/abs/2204.07413. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Chorin Time Splitting, Pressure Poisson Equation, and Spatial Discretizations

This module formalizes the temporal splitting and uniform-mesh spatial discretizations of the
Navier–Stokes Luenberger observer in Section IV.2 (*Discretize*) of Zayats, Zimoń, Yeo, and Zhuk
(`arXiv:2204.07413v1`, `network_design.tex`): Chorin time-splitting and its pressure Poisson and
Leray–Helmholtz $L^2(\Omega)$ stability theory, second-order central finite-difference divergence
and Laplacian operators with polynomial exactness and $O((\delta x)^2)$ Taylor error bounds, and
first-order upwind nonlinear advection with numerical-viscosity decomposition, $O(\delta x)$
consistency, combined tentative-velocity truncation error, and 2D Taylor–Green benchmarks.

## Main declarations

* `Papers.arxiv_2204_07413.tentativeVelocity`, `Papers.arxiv_2204_07413.splitCorrectionStep`,
  `Papers.arxiv_2204_07413.splitCorrectionStep_tentativeVelocity_apply`: continuous-space Chorin
  splitting steps and combined Luenberger-observer forward-Euler identity.
* `Papers.arxiv_2204_07413.pointwiseDiv_gradient_eq_laplacian`,
  `Papers.arxiv_2204_07413.pointwiseDiv_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.pointwiseDiv_splitCorrectionStep_eq_zero_iff_poisson`,
  `Papers.arxiv_2204_07413.isClassicalDivergenceFreeOn_splitCorrectionStep_iff_poisson`: pressure
  Poisson characterization of incompressibility for the split step.
* `Papers.arxiv_2204_07413.IsHomogeneousNeumannPressure`,
  `Papers.arxiv_2204_07413.setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.setIntegral_norm_splitCorrectionStep_sq_le`,
  `Papers.arxiv_2204_07413.setIntegral_norm_add_forcing_sq_of_isWeakDivergenceFreeOn`,
  `Papers.arxiv_2204_07413.setIntegral_norm_splitCorrectionStep_sq_le_of_isWeakDivergenceFreeOn`:
  homogeneous Neumann pressure boundary condition and Leray–Helmholtz $L^2(\Omega)$ Pythagorean
  stability.
* `Papers.arxiv_2204_07413.centralPartialDeriv`, `Papers.arxiv_2204_07413.centralDiv`,
  `Papers.arxiv_2204_07413.centralSecondDeriv`, `Papers.arxiv_2204_07413.centralLaplacian`,
  `Papers.arxiv_2204_07413.centralVecLaplacian`,
  `Papers.arxiv_2204_07413.abs_centralDiv_sub_pointwiseDiv_le`,
  `Papers.arxiv_2204_07413.abs_centralLaplacian_sub_laplacian_le`,
  `Papers.arxiv_2204_07413.norm_centralVecLaplacian_sub_laplacian_le`: uniform-mesh second-order
  central differences, polynomial exactness, and $O((\delta x)^2)$ truncation error bounds.
* `Papers.arxiv_2204_07413.paperUpwindTerm`,
  `Papers.arxiv_2204_07413.paperUpwindTerm_eq_upwindDeriv1D`,
  `Papers.arxiv_2204_07413.paperUpwindTerm_eq_central_sub_viscosity`,
  `Papers.arxiv_2204_07413.upwindConvection`,
  `Papers.arxiv_2204_07413.norm_upwindConvection_sub_directionalConvection_le`,
  `Papers.arxiv_2204_07413.discreteTentativeVelocity`,
  `Papers.arxiv_2204_07413.norm_discreteTentativeVelocity_sub_tentativeVelocity_le`: first-order
  upwind self-convection, artificial numerical viscosity, and combined spatial consistency of the
  fully discrete tentative-velocity update.
* `Papers.arxiv_2204_07413.paperUpwindTerm_quadratic_fin2_ne_central`,
  `Papers.arxiv_2204_07413.taylorGreenVelocity`, `Papers.arxiv_2204_07413.taylorGreenPressure`,
  `Papers.arxiv_2204_07413.taylorGreen_poisson_neumann_benchmark`: 2D non-vacuity and
  numerical-viscosity sharpness benchmarks.

## Source correspondence

* `network_design.tex`, Eq. (12): `Papers.arxiv_2204_07413.tentativeVelocity`,
  `Papers.arxiv_2204_07413.discreteTentativeVelocity`,
  `Papers.arxiv_2204_07413.norm_discreteTentativeVelocity_sub_tentativeVelocity_le`.
* `network_design.tex`, Eq. (13): `Papers.arxiv_2204_07413.splitCorrectionStep`,
  `Papers.arxiv_2204_07413.splitCorrectionStep_tentativeVelocity_apply`,
  `Papers.arxiv_2204_07413.setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.setIntegral_norm_splitCorrectionStep_sq_le`.
* `network_design.tex`, Eq. (14):
  `Papers.arxiv_2204_07413.pointwiseDiv_gradient_eq_laplacian`,
  `Papers.arxiv_2204_07413.pointwiseDiv_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.pointwiseDiv_splitCorrectionStep_eq_zero_iff_poisson`,
  `Papers.arxiv_2204_07413.isClassicalDivergenceFreeOn_splitCorrectionStep_iff_poisson`.
* `network_design.tex`, Eq. (15) ($\vec n \cdot \nabla p^{t+1} = 0$ on $\partial\Omega$):
  `Papers.arxiv_2204_07413.IsHomogeneousNeumannPressure`.
* `network_design.tex`, Eq. (16): `Papers.arxiv_2204_07413.centralPartialDeriv`,
  `Papers.arxiv_2204_07413.centralDiv`,
  `Papers.arxiv_2204_07413.abs_centralDiv_sub_pointwiseDiv_le`.
* `network_design.tex`, Eq. (17): `Papers.arxiv_2204_07413.centralSecondDeriv`,
  `Papers.arxiv_2204_07413.centralLaplacian`, `Papers.arxiv_2204_07413.centralVecLaplacian`,
  `Papers.arxiv_2204_07413.norm_centralVecLaplacian_sub_laplacian_le`.
* `network_design.tex`, Eq. (18): `Papers.arxiv_2204_07413.paperUpwindTerm`,
  `Papers.arxiv_2204_07413.paperUpwindTerm_eq_upwindDeriv1D`,
  `Papers.arxiv_2204_07413.paperUpwindTerm_eq_central_sub_viscosity`,
  `Papers.arxiv_2204_07413.upwindConvection`,
  `Papers.arxiv_2204_07413.norm_upwindConvection_sub_directionalConvection_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_07413

open InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### 1. Continuous-Space Chorin Time-Splitting and Pressure Poisson Characterization -/

section ContinuousSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section TentativeAndCorrection

variable [FiniteDimensional ℝ E]

/-- Tentative velocity $\vec z^{\,*} = \vec z + \delta t \{\nu \Delta \vec z -
(\vec z \cdot \nabla) \vec z + \vec F\}$ in the Chorin time-splitting discretization of the
Navier–Stokes Luenberger observer. -/
def tentativeVelocity (ν dt : ℝ) (z F : E → E) (x : E) : E :=
  z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x + F x)
theorem tentativeVelocity_def (ν dt : ℝ) (z F : E → E) :
    tentativeVelocity ν dt z F =
      fun x ↦ z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x + F x) := rfl
@[simp, grind =] theorem tentativeVelocity_apply (ν dt : ℝ) (z F : E → E) (x : E) :
    tentativeVelocity ν dt z F x =
      z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x + F x) := rfl

/-- At zero time step $\delta t = 0$, the tentative velocity equals $\vec z$. -/
theorem tentativeVelocity_zero_dt (ν : ℝ) (z F : E → E) (x : E) :
    tentativeVelocity ν 0 z F x = z x := by simp [tentativeVelocity_apply]

/-- Tentative velocity with zero innovation forcing $\vec F = 0$. -/
theorem tentativeVelocity_zero_forcing (ν dt : ℝ) (z : E → E) (x : E) :
    tentativeVelocity ν dt z 0 x =
      z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x) := by
  simp [tentativeVelocity_apply]

/-- Tentative velocity from rest $\vec z = 0$ reduces to $\delta t \, \vec F(x)$. -/
theorem tentativeVelocity_zero_velocity (ν dt : ℝ) (F : E → E) (x : E) :
    tentativeVelocity ν dt 0 F x = dt • F x := by
  have h0 : (0 : E → E) = fun _ ↦ (0 : E) := rfl
  simp [tentativeVelocity_apply, h0]

/-- Tentative velocity on a spatially constant velocity field $\vec z \equiv c$ reduces to
$c + \delta t \, \vec F(x)$. -/
theorem tentativeVelocity_const_velocity (ν dt : ℝ) (c : E) (F : E → E) (x : E) :
    tentativeVelocity ν dt (fun _ ↦ c) F x = c + dt • F x := by simp [tentativeVelocity_apply]

/-- Pressure-forcing projection step $\vec z^{\,t+1} = \vec z^{\,*} - \delta t \nabla p^{t+1} +
\delta t \vec g^{\,t}$ in the Chorin time-splitting scheme. -/
def splitCorrectionStep (dt : ℝ) (zStar : E → E) (pNext : E → ℝ) (g : E → E) (x : E) : E :=
  zStar x - dt • ∇ pNext x + dt • g x
theorem splitCorrectionStep_def (dt : ℝ) (zStar : E → E) (pNext : E → ℝ) (g : E → E) :
    splitCorrectionStep dt zStar pNext g =
      fun x ↦ zStar x - dt • ∇ pNext x + dt • g x := rfl
@[simp, grind =] theorem splitCorrectionStep_apply (dt : ℝ) (zStar : E → E) (pNext : E → ℝ)
    (g : E → E) (x : E) :
    splitCorrectionStep dt zStar pNext g x = zStar x - dt • ∇ pNext x + dt • g x := rfl

/-- At zero time step $\delta t = 0$, the projection step leaves $\vec z^{\,*}$ unchanged. -/
theorem splitCorrectionStep_zero_dt (zStar : E → E) (pNext : E → ℝ) (g : E → E) (x : E) :
    splitCorrectionStep 0 zStar pNext g x = zStar x := by simp [splitCorrectionStep_apply]

/-- Rearrangement of `splitCorrectionStep` isolating $(\vec z^{\,*} + \delta t \vec g) -
\delta t \nabla p^{t+1}$. -/
theorem splitCorrectionStep_eq_add_sub_gradient
    (dt : ℝ) (zStar : E → E) (pNext : E → ℝ) (g : E → E) (x : E) :
    splitCorrectionStep dt zStar pNext g x = (zStar x + dt • g x) - dt • ∇ pNext x := by
  simp only [splitCorrectionStep_apply]; abel

/-- Combining `tentativeVelocity` and `splitCorrectionStep` recovers the full forward-Euler update
of the Navier–Stokes Luenberger observer. -/
theorem splitCorrectionStep_tentativeVelocity_apply
    (ν dt : ℝ) (z F : E → E) (pNext : E → ℝ) (g : E → E) (x : E) :
    splitCorrectionStep dt (tentativeVelocity ν dt z F) pNext g x =
      z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x + F x - ∇ pNext x + g x) := by
  simp only [splitCorrectionStep_apply, tentativeVelocity_apply]; module

end TentativeAndCorrection

/-- Pointwise additivity of `TauCeti.PDE.pointwiseDiv` for vector fields differentiable at $x$. -/
theorem pointwiseDiv_add {u v : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (u + v) x =
      TauCeti.PDE.pointwiseDiv u x + TauCeti.PDE.pointwiseDiv v x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, fderiv_add hu hv, ContinuousLinearMap.toLinearMap_add, map_add]

/-- Pointwise negation invariance of `TauCeti.PDE.pointwiseDiv`. -/
theorem pointwiseDiv_neg (u : E → E) (x : E) :
    TauCeti.PDE.pointwiseDiv (-u) x = -TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- Pointwise subtractiveness of `TauCeti.PDE.pointwiseDiv` for vector fields differentiable at
$x$. -/
theorem pointwiseDiv_sub {u v : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (u - v) x =
      TauCeti.PDE.pointwiseDiv u x - TauCeti.PDE.pointwiseDiv v x := by
  rw [sub_eq_add_neg, pointwiseDiv_add hu hv.neg, pointwiseDiv_neg, sub_eq_add_neg]

/-- Pointwise scalar homogeneity of `TauCeti.PDE.pointwiseDiv`. -/
theorem pointwiseDiv_const_smul (c : ℝ) (u : E → E) (x : E) :
    TauCeti.PDE.pointwiseDiv (c • u) x = c * TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul_field,
    Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

section PressurePoisson

variable [FiniteDimensional ℝ E]

/-- **Divergence of the gradient equals the Laplacian.** For every scalar field
$p : E \to \mathbb{R}$ on a finite-dimensional real inner product space,
$\mathrm{div}(\nabla p)(x) = \Delta p(x)$. -/
theorem pointwiseDiv_gradient_eq_laplacian (p : E → ℝ) (x : E) :
    TauCeti.PDE.pointwiseDiv (∇ p) x = Δ p x := by
  let L : StrongDual ℝ E ≃L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hgrad : ∇ p = ⇑L ∘ fderiv ℝ p := rfl
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b,
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, hgrad, L.comp_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ p) x (b i))⟫_ℝ =
    fderiv ℝ (fderiv ℝ p) x (b i) (b i)
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Pointwise divergence of the Chorin projection step: when $\vec z^{\,*}$ and $\vec g$ are
differentiable at $x$ and $p^{t+1}$ is $C^2$ at $x$,
$\mathrm{div}(\vec z^{\,t+1})(x) = \mathrm{div}(\vec z^{\,*} + \delta t \vec g)(x) -
\delta t \, \Delta p^{t+1}(x)$. -/
theorem pointwiseDiv_splitCorrectionStep {dt : ℝ} {zStar g : E → E} {pNext : E → ℝ} {x : E}
    (hz : DifferentiableAt ℝ zStar x) (hg : DifferentiableAt ℝ g x)
    (hp : ContDiffAt ℝ 2 pNext x) :
    TauCeti.PDE.pointwiseDiv (splitCorrectionStep dt zStar pNext g) x =
      TauCeti.PDE.pointwiseDiv (zStar + dt • g) x - dt * Δ pNext x := by
  have hgrad : DifferentiableAt ℝ (∇ pNext) x :=
    (hp.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfn : splitCorrectionStep dt zStar pNext g = (zStar + dt • g) - dt • ∇ pNext :=
    funext (splitCorrectionStep_eq_add_sub_gradient dt zStar pNext g)
  rw [hfn, pointwiseDiv_sub (hz.add (hg.const_smul dt)) (hgrad.const_smul dt),
    pointwiseDiv_const_smul, pointwiseDiv_gradient_eq_laplacian]

/-- **Pointwise Pressure Poisson Characterization.** For $\delta t \ne 0$, $\vec z^{\,*}$ and
$\vec g$ differentiable at $x$, and $p^{t+1}$ of class $C^2$ at $x$, the projected velocity
$\vec z^{\,t+1}$ has vanishing pointwise divergence at $x$ if and only if $p^{t+1}$ satisfies
$\Delta p^{t+1}(x) = (\delta t)^{-1} \mathrm{div}(\vec z^{\,*} + \delta t \vec g)(x)$. -/
theorem pointwiseDiv_splitCorrectionStep_eq_zero_iff_poisson
    {dt : ℝ} {zStar g : E → E} {pNext : E → ℝ} {x : E}
    (hz : DifferentiableAt ℝ zStar x) (hg : DifferentiableAt ℝ g x)
    (hp : ContDiffAt ℝ 2 pNext x) (hdt : dt ≠ 0) :
    TauCeti.PDE.pointwiseDiv (splitCorrectionStep dt zStar pNext g) x = 0 ↔
      Δ pNext x = dt⁻¹ * TauCeti.PDE.pointwiseDiv (zStar + dt • g) x := by
  rw [pointwiseDiv_splitCorrectionStep hz hg hp, sub_eq_zero]
  exact ⟨fun h ↦ by rw [h, inv_mul_cancel_left₀ hdt], fun h ↦ by rw [h, mul_inv_cancel_left₀ hdt]⟩

/-- **Global Domain Pressure Poisson Equivalence.** On an open domain $\Omega \subseteq E$ with
$\delta t \ne 0$, $\vec z^{\,*}$ and $\vec g$ differentiable on $\Omega$, and $p^{t+1} \in
C^2(\Omega)$, the projected velocity is classically divergence-free on $\Omega$ if and only if
$p^{t+1}$ solves the pressure Poisson equation everywhere on $\Omega$. -/
theorem isClassicalDivergenceFreeOn_splitCorrectionStep_iff_poisson
    {Ω : Set E} {dt : ℝ} {zStar g : E → E} {pNext : E → ℝ} (hΩ : IsOpen Ω)
    (hz : DifferentiableOn ℝ zStar Ω) (hg : DifferentiableOn ℝ g Ω)
    (hp : ContDiffOn ℝ 2 pNext Ω) (hdt : dt ≠ 0) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (splitCorrectionStep dt zStar pNext g) ↔
      ∀ x ∈ Ω, Δ pNext x = dt⁻¹ * TauCeti.PDE.pointwiseDiv (zStar + dt • g) x := by
  have hdiff : DifferentiableOn ℝ (splitCorrectionStep dt zStar pNext g) Ω := fun x hx ↦ by
    have hzx := hz.differentiableAt (hΩ.mem_nhds hx)
    have hgx := hg.differentiableAt (hΩ.mem_nhds hx)
    have hpx : DifferentiableAt ℝ (∇ pNext) x :=
      ((hp.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((hzx.sub (hpx.const_smul dt)).add (hgx.const_smul dt)).differentiableWithinAt
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hdiff, fun x hx ↦ ?_⟩⟩
  · exact (pointwiseDiv_splitCorrectionStep_eq_zero_iff_poisson
      (hz.differentiableAt (hΩ.mem_nhds hx)) (hg.differentiableAt (hΩ.mem_nhds hx))
      (hp.contDiffAt (hΩ.mem_nhds hx)) hdt).mp (h.2 x hx)
  · exact (pointwiseDiv_splitCorrectionStep_eq_zero_iff_poisson
      (hz.differentiableAt (hΩ.mem_nhds hx)) (hg.differentiableAt (hΩ.mem_nhds hx))
      (hp.contDiffAt (hΩ.mem_nhds hx)) hdt).mpr (h x hx)

end PressurePoisson

section NeumannAndHelmholtz

/-- Homogeneous Neumann boundary condition $\langle \vec n(x), \nabla p(x) \rangle = 0$ for all
$x \in \partial\Omega$ (`frontier Ω`) on the pressure field $p : E \to \mathbb{R}$. -/
def IsHomogeneousNeumannPressure [CompleteSpace E]
    (Ω : Set E) (nVec : E → E) (p : E → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ⟪nVec x, ∇ p x⟫_ℝ = 0

theorem isHomogeneousNeumannPressure_def [CompleteSpace E]
    (Ω : Set E) (nVec : E → E) (p : E → ℝ) :
    IsHomogeneousNeumannPressure Ω nVec p = (∀ x ∈ frontier Ω, ⟪nVec x, ∇ p x⟫_ℝ = 0) := rfl

@[simp, grind =]
theorem isHomogeneousNeumannPressure_iff [CompleteSpace E]
    {Ω : Set E} {nVec : E → E} {p : E → ℝ} :
    IsHomogeneousNeumannPressure Ω nVec p ↔ ∀ x ∈ frontier Ω, ⟪nVec x, ∇ p x⟫_ℝ = 0 := Iff.rfl

/-- Constant pressure fields satisfy `IsHomogeneousNeumannPressure` on every domain. -/
theorem isHomogeneousNeumannPressure_const [CompleteSpace E]
    (Ω : Set E) (nVec : E → E) (c : ℝ) :
    IsHomogeneousNeumannPressure Ω nVec (fun _ ↦ c) := fun _ _ ↦ by simp [gradient]

/-- Scaling a pressure field by a real constant preserves `IsHomogeneousNeumannPressure`. -/
theorem IsHomogeneousNeumannPressure.smul [CompleteSpace E]
    {Ω : Set E} {nVec : E → E} {p : E → ℝ} (hp : IsHomogeneousNeumannPressure Ω nVec p) (c : ℝ) :
    IsHomogeneousNeumannPressure Ω nVec (c • p) := fun x hx ↦ by
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, real_inner_smul_right,
    hp x hx, mul_zero]

/-- Adding two pressure fields differentiable on $\partial\Omega$ preserves
`IsHomogeneousNeumannPressure`. -/
theorem IsHomogeneousNeumannPressure.add [CompleteSpace E]
    {Ω : Set E} {nVec : E → E} {p q : E → ℝ}
    (hp : IsHomogeneousNeumannPressure Ω nVec p) (hq : IsHomogeneousNeumannPressure Ω nVec q)
    (hdp : ∀ x ∈ frontier Ω, DifferentiableAt ℝ p x)
    (hdq : ∀ x ∈ frontier Ω, DifferentiableAt ℝ q x) :
    IsHomogeneousNeumannPressure Ω nVec (p + q) := fun x hx ↦ by
  rw [TauCeti.gradient_add (hdp x hx) (hdq x hx), inner_add_right, hp x hx, hq x hx, add_zero]

/-- Characterization of `IsHomogeneousNeumannPressure` via vanishing directional Fréchet derivative
$D p(x)(\vec n(x)) = 0$ along $\partial\Omega$. -/
theorem isHomogeneousNeumannPressure_iff_fderiv [CompleteSpace E]
    {Ω : Set E} {nVec : E → E} {p : E → ℝ} :
    IsHomogeneousNeumannPressure Ω nVec p ↔ ∀ x ∈ frontier Ω, fderiv ℝ p x (nVec x) = 0 := by
  simp only [isHomogeneousNeumannPressure_iff, inner_gradient_right, conj_trivial]

/-- **Leray–Helmholtz $L^2(\Omega)$ Pythagorean Identity for `splitCorrectionStep`.** When the
projected velocity $\vec z^{\,t+1}$ and pressure gradient $\nabla p^{t+1}$ belong to
$L^2(\Omega, \mu)$ and are $L^2(\Omega, \mu)$-orthogonal,
$\int_\Omega \|\vec z^{\,*} + \delta t \vec g\|^2 \, d\mu =
\int_\Omega \|\vec z^{\,t+1}\|^2 \, d\mu +
(\delta t)^2 \int_\Omega \|\nabla p^{t+1}\|^2 \, d\mu$. -/
theorem setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} {dt : ℝ} {zStar g : E → E} {pNext : E → ℝ}
    (hu : MemLp (splitCorrectionStep dt zStar pNext g) 2 (μ.restrict Ω))
    (hp : MemLp (∇ pNext) 2 (μ.restrict Ω))
    (horth : ∫ x in Ω, ⟪splitCorrectionStep dt zStar pNext g x, ∇ pNext x⟫_ℝ ∂μ = 0) :
    ∫ x in Ω, ‖zStar x + dt • g x‖ ^ 2 ∂μ =
      (∫ x in Ω, ‖splitCorrectionStep dt zStar pNext g x‖ ^ 2 ∂μ) +
        dt ^ 2 * ∫ x in Ω, ‖∇ pNext x‖ ^ 2 ∂μ := by
  set u := splitCorrectionStep dt zStar pNext g
  have hu_sq : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω μ := hu.integrable_norm_pow (by norm_num)
  have hp_sq : IntegrableOn (fun x ↦ ‖∇ pNext x‖ ^ 2) Ω μ := hp.integrable_norm_pow (by norm_num)
  have hinner : IntegrableOn (fun x ↦ ⟪u x, ∇ pNext x⟫_ℝ) Ω μ := hu.integrable_inner hp
  have h1 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2 + 2 * dt * ⟪u x, ∇ pNext x⟫_ℝ) Ω μ :=
    hu_sq.add (hinner.const_mul (2 * dt))
  have hdecomp : ∀ x, ‖zStar x + dt • g x‖ ^ 2 =
      (‖u x‖ ^ 2 + 2 * dt * ⟪u x, ∇ pNext x⟫_ℝ) + dt ^ 2 * ‖∇ pNext x‖ ^ 2 := fun x ↦ by
    have hx : zStar x + dt • g x = u x + dt • ∇ pNext x := by
      simp only [u, splitCorrectionStep_apply]; abel
    rw [hx, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  calc ∫ x in Ω, ‖zStar x + dt • g x‖ ^ 2 ∂μ
      = ∫ x in Ω, ((‖u x‖ ^ 2 + 2 * dt * ⟪u x, ∇ pNext x⟫_ℝ) + dt ^ 2 * ‖∇ pNext x‖ ^ 2) ∂μ := by
        simp_rw [hdecomp]
    _ = (∫ x in Ω, (‖u x‖ ^ 2 + 2 * dt * ⟪u x, ∇ pNext x⟫_ℝ) ∂μ) +
          ∫ x in Ω, dt ^ 2 * ‖∇ pNext x‖ ^ 2 ∂μ := integral_add h1 (hp_sq.const_mul (dt ^ 2))
    _ = (∫ x in Ω, ‖u x‖ ^ 2 ∂μ) + 2 * dt * (∫ x in Ω, ⟪u x, ∇ pNext x⟫_ℝ ∂μ) +
          dt ^ 2 * ∫ x in Ω, ‖∇ pNext x‖ ^ 2 ∂μ := by
        rw [integral_add hu_sq (hinner.const_mul (2 * dt)), integral_const_mul, integral_const_mul]
    _ = (∫ x in Ω, ‖u x‖ ^ 2 ∂μ) + dt ^ 2 * ∫ x in Ω, ‖∇ pNext x‖ ^ 2 ∂μ := by
        rw [horth, mul_zero, add_zero]

/-- **Leray–Helmholtz $L^2(\Omega)$ Stability Bound for `splitCorrectionStep`.** Under the
hypotheses of `setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep`, the pressure projection step
is non-expansive in $L^2(\Omega, \mu)$:
$\int_\Omega \|\vec z^{\,t+1}\|^2 \, d\mu \le
\int_\Omega \|\vec z^{\,*} + \delta t \vec g\|^2 \, d\mu$. -/
theorem setIntegral_norm_splitCorrectionStep_sq_le
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} {dt : ℝ} {zStar g : E → E} {pNext : E → ℝ}
    (hu : MemLp (splitCorrectionStep dt zStar pNext g) 2 (μ.restrict Ω))
    (hp : MemLp (∇ pNext) 2 (μ.restrict Ω))
    (horth : ∫ x in Ω, ⟪splitCorrectionStep dt zStar pNext g x, ∇ pNext x⟫_ℝ ∂μ = 0) :
    ∫ x in Ω, ‖splitCorrectionStep dt zStar pNext g x‖ ^ 2 ∂μ ≤
      ∫ x in Ω, ‖zStar x + dt • g x‖ ^ 2 ∂μ := by
  rw [setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep hu hp horth]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg dt) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Weakly Divergence-Free Leray–Helmholtz Pythagorean Decomposition.** When the projected
velocity `splitCorrectionStep dt zStar φ g` is weakly divergence-free and square-integrable on an
open set $\Omega \subseteq E$ for $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$,
$L^2(\Omega)$-orthogonality holds automatically and yields the Pythagorean energy identity. -/
theorem setIntegral_norm_add_forcing_sq_of_isWeakDivergenceFreeOn
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {Ω : Opens E} {dt : ℝ} {zStar g : E → E} (φ : 𝓓(Ω, ℝ))
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn μ Ω (splitCorrectionStep dt zStar (φ : E → ℝ) g))
    (hu : MemLp (splitCorrectionStep dt zStar (φ : E → ℝ) g) 2 (μ.restrict Ω)) :
    ∫ x in (Ω : Set E), ‖zStar x + dt • g x‖ ^ 2 ∂μ =
      (∫ x in (Ω : Set E), ‖splitCorrectionStep dt zStar (φ : E → ℝ) g x‖ ^ 2 ∂μ) +
        dt ^ 2 * ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ :=
  setIntegral_norm_add_forcing_sq_eq_splitCorrectionStep hu
    ((φ.hasCompactSupport.memLp_gradient (φ.contDiff.of_le (by simp))).restrict Ω)
    (hdiv.setIntegral_inner_gradient_eq_zero φ)

/-- **Weakly Divergence-Free Leray–Helmholtz $L^2(\Omega)$ Stability.** When
`splitCorrectionStep dt zStar φ g` is weakly divergence-free and square-integrable on an open set
$\Omega \subseteq E$ for $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$, the projection step does not
increase kinetic energy:
$\int_\Omega \|\vec z^{\,t+1}\|^2 \, d\mu \le
\int_\Omega \|\vec z^{\,*} + \delta t \vec g\|^2 \, d\mu$. -/
theorem setIntegral_norm_splitCorrectionStep_sq_le_of_isWeakDivergenceFreeOn
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {Ω : Opens E} {dt : ℝ} {zStar g : E → E} (φ : 𝓓(Ω, ℝ))
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn μ Ω (splitCorrectionStep dt zStar (φ : E → ℝ) g))
    (hu : MemLp (splitCorrectionStep dt zStar (φ : E → ℝ) g) 2 (μ.restrict Ω)) :
    ∫ x in (Ω : Set E), ‖splitCorrectionStep dt zStar (φ : E → ℝ) g x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set E), ‖zStar x + dt • g x‖ ^ 2 ∂μ :=
  setIntegral_norm_splitCorrectionStep_sq_le hu
    ((φ.hasCompactSupport.memLp_gradient (φ.contDiff.of_le (by simp))).restrict Ω)
    (hdiv.setIntegral_inner_gradient_eq_zero φ)

end NeumannAndHelmholtz

end ContinuousSplitting

/-! ### 2. Uniform-Mesh Second-Order Central Finite-Difference Operators -/

section CentralFiniteDifferences

variable {d : ℕ}

private lemma contDiff_coord {n : WithTop ℕ∞}
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : ContDiff ℝ n z) (i : Fin d) :
    ContDiff ℝ n (fun y ↦ z y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hz

private lemma contDiff_toLp {n : WithTop ℕ∞}
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ WithLp.toLp 2 fun i ↦ f i y) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr hf)

private lemma hasFDerivAt_comp_coord {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hg : HasDerivAt g g' (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma norm_iteratedFDeriv_coord_le {m : ℕ}
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hz : ContDiff ℝ m z) (hbd : ∀ y, ‖iteratedFDeriv ℝ m z y‖ ≤ B)
    (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (fun w ↦ z w i) y‖ ≤ B := by
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hfn : (fun w ↦ z w i) = ⇑p ∘ z := rfl
  rw [hfn, p.iteratedFDeriv_comp_left hz.contDiffAt le_rfl]
  refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_).trans (hbd y)
  calc ‖(p.compContinuousMultilinearMap (iteratedFDeriv ℝ m z y)) v‖
      = ‖(iteratedFDeriv ℝ m z y v) i‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ m z y v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖iteratedFDeriv ℝ m z y‖ * ∏ j, ‖v j‖ := (iteratedFDeriv ℝ m z y).le_opNorm v

private lemma gradient_coord_eq_fderiv_single (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∇ f x k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial]

private lemma euclidean_norm_le_of_coord_abs_le
    {v : EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i : Fin d, |v i| ≤ C) :
    ‖v‖ ≤ Real.sqrt d * C := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin d, ‖v i‖ ^ 2) ≤ (d : ℝ) * C ^ 2 := by
    calc (∑ i : Fin d, ‖v i‖ ^ 2)
        ≤ ∑ _i : Fin d, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (d : ℝ) * C ^ 2 := by simp
  calc √(∑ i : Fin d, ‖v i‖ ^ 2)
      ≤ √((d : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * C := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC]

/-- Coordinate representation of `TauCeti.PDE.pointwiseDiv` on `EuclideanSpace ℝ (Fin d)` as the sum
of diagonal partial derivatives $\sum_{k=0}^{d-1} \partial_{x_k} z_k(x)$. -/
theorem pointwiseDiv_euclideanSpace_eq_sum
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ z x) :
    TauCeti.PDE.pointwiseDiv z x = ∑ k : Fin d, ∇ (fun y ↦ z y k) x k := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hpz : fderiv ℝ (fun y ↦ z y k) x = p.comp (fderiv ℝ z x) :=
    (p.hasFDerivAt.comp x hz.hasFDerivAt).fderiv
  rw [gradient_coord_eq_fderiv_single, hpz, ContinuousLinearMap.comp_apply,
    EuclideanSpace.basisFun_apply, real_inner_comm, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]
  rfl

/-- Second-order central finite-difference approximation
$(u(x + \delta x \, e_k) - u(x - \delta x \, e_k)) / (2 \delta x)$ of $\partial_{x_k} u(x)$ on a
uniform Cartesian mesh. -/
def centralPartialDeriv (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (u (NumericalAnalysis.gridShift dx k 1 x) -
    u (NumericalAnalysis.gridShift dx k (-1) x)) / (2 * dx)
theorem centralPartialDeriv_def (dx : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    centralPartialDeriv dx k u = fun x ↦
      (u (NumericalAnalysis.gridShift dx k 1 x) -
        u (NumericalAnalysis.gridShift dx k (-1) x)) / (2 * dx) := rfl
@[simp, grind =] theorem centralPartialDeriv_apply (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralPartialDeriv dx k u x =
      (u (NumericalAnalysis.gridShift dx k 1 x) -
        u (NumericalAnalysis.gridShift dx k (-1) x)) / (2 * dx) := rfl

/-- Bridge identifying `centralPartialDeriv` with the $k$-th coordinate of
`NumericalAnalysis.centralDiffGrad`. -/
theorem centralPartialDeriv_eq_centralDiffGrad_apply (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralPartialDeriv dx k u x = NumericalAnalysis.centralDiffGrad u dx x k := by
  rw [centralPartialDeriv_apply, NumericalAnalysis.centralDiffGrad_apply]

/-- `centralPartialDeriv` vanishes on constant scalar fields. -/
theorem centralPartialDeriv_const (dx : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralPartialDeriv dx k (fun _ ↦ c) x = 0 := by simp [centralPartialDeriv_apply]

/-- Additivity of `centralPartialDeriv`. -/
theorem centralPartialDeriv_add (dx : ℝ) (k : Fin d)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralPartialDeriv dx k (fun y ↦ u y + v y) x =
      centralPartialDeriv dx k u x + centralPartialDeriv dx k v x := by
  simp only [centralPartialDeriv_apply]; ring

/-- Scalar homogeneity of `centralPartialDeriv`. -/
theorem centralPartialDeriv_smul (dx c : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralPartialDeriv dx k (fun y ↦ c * u y) x = c * centralPartialDeriv dx k u x := by
  simp only [centralPartialDeriv_apply]; ring

/-- Second-order central finite-difference divergence $\sum_{k=0}^{d-1} \delta_{0, k} z_k(x)$ on a
uniform Cartesian mesh. -/
def centralDiv (dx : ℝ) (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, centralPartialDeriv dx k (fun y ↦ z y k) x
theorem centralDiv_def (dx : ℝ) (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    centralDiv dx z = fun x ↦ ∑ k : Fin d, centralPartialDeriv dx k (fun y ↦ z y k) x := rfl
@[simp, grind =] theorem centralDiv_apply (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiv dx z x = ∑ k : Fin d, centralPartialDeriv dx k (fun y ↦ z y k) x := rfl

/-- Explicit planar (`Fin 2`) expansion of the central finite-difference divergence. -/
theorem centralDiv_fin2 (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    centralDiv dx z x =
      centralPartialDeriv dx 0 (fun y ↦ z y 0) x +
        centralPartialDeriv dx 1 (fun y ↦ z y 1) x := by rw [centralDiv_apply, Fin.sum_univ_two]

/-- `centralDiv` vanishes on spatially constant vector fields. -/
theorem centralDiv_const (dx : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    centralDiv dx (fun _ ↦ c) x = 0 := by simp [centralDiv_apply]

/-- Additivity of `centralDiv`. -/
theorem centralDiv_add (dx : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiv dx (fun y ↦ z₁ y + z₂ y) x = centralDiv dx z₁ x + centralDiv dx z₂ x := by
  simp only [centralDiv_apply, PiLp.add_apply, centralPartialDeriv_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `centralDiv`. -/
theorem centralDiv_smul (dx c : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiv dx (fun y ↦ c • z y) x = c * centralDiv dx z x := by
  simp only [centralDiv_apply, PiLp.smul_apply, smul_eq_mul, centralPartialDeriv_smul,
    Finset.mul_sum]

private lemma gradient_affine_coord (c : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ c + ⟪a, y⟫_ℝ) x = a :=
  (((innerSL ℝ a).hasFDerivAt.const_add c).congr_fderiv (by ext v; simp) |>
    hasGradientAt_iff_hasFDerivAt.mpr).gradient

private lemma gradient_quadratic_coord (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
        c + ⟪a, y⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, Q i j * y i * y j) x k =
      a k + ∑ j : Fin d, Q k j * x j := by
  let p : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hquad : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, ∑ j : Fin d, Q i j * y i * y j)
      (∑ i : Fin d, ∑ j : Fin d, Q i j • (x i • p j + x j • p i)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ p i y * p j y)
        (p i x • p j + p j x • p i) x := (p i).hasFDerivAt.mul (p j).hasFDerivAt
    have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ Q i j * y i * y j) =
        fun y ↦ Q i j * (p i y * p j y) := funext fun y ↦ by dsimp [p]; ring
    rw [hfn]; exact hmul.const_mul (Q i j)
  have hall : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        c + ⟪a, y⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, Q i j * y i * y j)
      ((innerSL ℝ a) + (1 / 2 : ℝ) •
        ∑ i : Fin d, ∑ j : Fin d, Q i j • (x i • p j + x j • p i)) x :=
    ((innerSL ℝ a).hasFDerivAt.const_add c).fun_add (hquad.const_mul (1 / 2 : ℝ))
  rw [gradient_coord_eq_fderiv_single, hall.fderiv]
  simp only [add_apply, smul_apply, _root_.sum_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul]
  have hp_eval : ∀ i : Fin d, p i (EuclideanSpace.single k 1) = if i = k then 1 else 0 :=
    fun i ↦ by simp [p, eq_comm]
  simp_rw [hp_eval]
  have hs1 : (∑ i : Fin d, ∑ j : Fin d,
      Q i j * (x i * (if j = k then 1 else 0) + x j * (if i = k then 1 else 0))) =
      (∑ i : Fin d, Q i k * x i) + ∑ j : Fin d, Q k j * x j := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq']
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite_eq']
  have hs2 : (∑ i : Fin d, Q i k * x i) = ∑ j : Fin d, Q k j * x j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hQ.apply i k]
  rw [hs1, hs2]; ring

/-- **Exactness of `centralDiv` on affine vector fields.** For any affine vector field
$z_k(y) = c_k + \langle a_k, y \rangle$ and mesh spacing $\delta x \ne 0$, the central-difference
divergence equals both $\sum_k (a_k)_k$ and `TauCeti.PDE.pointwiseDiv z x`. -/
theorem centralDiv_affine_eq_pointwiseDiv (c : Fin d → ℝ)
    (a : Fin d → EuclideanSpace ℝ (Fin d)) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    let z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ WithLp.toLp 2 fun k ↦ c k + ⟪a k, y⟫_ℝ
    centralDiv dx z x = (∑ k : Fin d, a k k) ∧
      centralDiv dx z x = TauCeti.PDE.pointwiseDiv z x := by
  intro z
  have hcd : ContDiff ℝ 1 z :=
    contDiff_toLp fun k ↦ contDiff_const.add (contDiff_const.inner ℝ contDiff_id)
  have h1 : centralDiv dx z x = ∑ k : Fin d, a k k := by
    rw [centralDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [centralPartialDeriv_eq_centralDiffGrad_apply]
    simpa [z] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
      (NumericalAnalysis.centralDiffGrad_affine (c k) (a k) hdx x)
  refine ⟨h1, ?_⟩
  rw [h1, pointwiseDiv_euclideanSpace_eq_sum (hcd.differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [z]

/-- **Exactness of `centralDiv` on componentwise quadratic vector fields.** When each component
$z_k(y) = c_k + \langle a_k, y \rangle + \frac{1}{2} \sum_{i,j} Q_{k,ij} y_i y_j$ has a symmetric
matrix $Q_k$ and $\delta x \ne 0$, `centralDiv dx z x` recovers `TauCeti.PDE.pointwiseDiv z x`. -/
theorem centralDiv_quadratic_eq_pointwiseDiv (c : Fin d → ℝ)
    (a : Fin d → EuclideanSpace ℝ (Fin d))
    {Q : Fin d → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm)
    {dx : ℝ} (hdx : dx ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    let z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ WithLp.toLp 2 fun k ↦
        c k + ⟪a k, y⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, Q k i j * y i * y j
    centralDiv dx z x = (∑ k : Fin d, (a k k + ∑ j : Fin d, Q k k j * x j)) ∧
      centralDiv dx z x = TauCeti.PDE.pointwiseDiv z x := by
  intro z
  have hcd : ContDiff ℝ 1 z := contDiff_toLp fun k ↦
    (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).add <|
      contDiff_const.mul <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have h1 : centralDiv dx z x = ∑ k : Fin d, (a k k + ∑ j : Fin d, Q k k j * x j) := by
    rw [centralDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [centralPartialDeriv_eq_centralDiffGrad_apply]
    exact NumericalAnalysis.centralDiffGrad_quadratic (c k) (a k) (hQ k) hdx x k
  refine ⟨h1, ?_⟩
  rw [h1, pointwiseDiv_euclideanSpace_eq_sum (hcd.differentiable one_ne_zero x)]
  exact Finset.sum_congr rfl fun k _ ↦ (gradient_quadratic_coord (c k) (a k) (hQ k) x k).symm

/-- **Second-Order Consistency Bound for `centralDiv`.** For any $C^3$ vector field
$z : \mathbb{R}^d \to \mathbb{R}^d$ with $\|D^3 z(y)\| \le B$ everywhere and $\delta x \ne 0$,
$|\mathrm{centralDiv}\,\delta x\,z(x) - \mathrm{div}\,z(x)| \le d B (\delta x)^2$. -/
theorem abs_centralDiv_sub_pointwiseDiv_le
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx B : ℝ} (hdx : dx ≠ 0) (hB : 0 ≤ B) (hz : ContDiff ℝ 3 z)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 3 z y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |centralDiv dx z x - TauCeti.PDE.pointwiseDiv z x| ≤ (d : ℝ) * B * dx ^ 2 := by
  have hz_diff : DifferentiableAt ℝ z x := (hz.of_le (by norm_num)).differentiable one_ne_zero x
  rw [centralDiv_apply, pointwiseDiv_euclideanSpace_eq_sum hz_diff, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin d, (centralPartialDeriv dx k (fun y ↦ z y k) x - ∇ (fun y ↦ z y k) x k)|
      ≤ ∑ k : Fin d, |centralPartialDeriv dx k (fun y ↦ z y k) x - ∇ (fun y ↦ z y k) x k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, B * dx ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [centralPartialDeriv_eq_centralDiffGrad_apply]
        exact NumericalAnalysis.abs_centralDiffGrad_sub_gradient_le hdx hB (contDiff_coord hz k)
          (norm_iteratedFDeriv_coord_le hz hbd k) x k
    _ = (d : ℝ) * B * dx ^ 2 := by simp [mul_assoc]

/-- Second-order central finite-difference approximation
$(u(x + \delta x \, e_k) - 2 u(x) + u(x - \delta x \, e_k)) / (\delta x)^2$ of
$\partial_{x_k}^2 u(x)$ on a uniform Cartesian mesh. -/
def centralSecondDeriv (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (u (NumericalAnalysis.gridShift dx k 1 x) - 2 * u x +
    u (NumericalAnalysis.gridShift dx k (-1) x)) / dx ^ 2
theorem centralSecondDeriv_def (dx : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    centralSecondDeriv dx k u = fun x ↦
      (u (NumericalAnalysis.gridShift dx k 1 x) - 2 * u x +
        u (NumericalAnalysis.gridShift dx k (-1) x)) / dx ^ 2 := rfl
@[simp, grind =] theorem centralSecondDeriv_apply (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k u x =
      (u (NumericalAnalysis.gridShift dx k 1 x) - 2 * u x +
        u (NumericalAnalysis.gridShift dx k (-1) x)) / dx ^ 2 := rfl

/-- Bridge identifying `centralSecondDeriv` with the $(k, k)$ diagonal entry of
`NumericalAnalysis.centralDiffHessian`. -/
theorem centralSecondDeriv_eq_centralDiffHessian_diag (dx : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k u x = NumericalAnalysis.centralDiffHessian u dx x k k := by
  rw [centralSecondDeriv_apply, NumericalAnalysis.centralDiffHessian_apply_diag]

/-- `centralSecondDeriv` vanishes on constant scalar fields. -/
theorem centralSecondDeriv_const (dx : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k (fun _ ↦ c) x = 0 := by simp only [centralSecondDeriv_apply]; ring

/-- Additivity of `centralSecondDeriv`. -/
theorem centralSecondDeriv_add (dx : ℝ) (k : Fin d)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k (fun y ↦ u y + v y) x =
      centralSecondDeriv dx k u x + centralSecondDeriv dx k v x := by
  simp only [centralSecondDeriv_apply]; ring

/-- Scalar homogeneity of `centralSecondDeriv`. -/
theorem centralSecondDeriv_smul (dx c : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k (fun y ↦ c * u y) x = c * centralSecondDeriv dx k u x := by
  simp only [centralSecondDeriv_apply]; ring

/-- `centralSecondDeriv` vanishes identically on affine functions
$y \mapsto c + \langle a, y \rangle$. -/
theorem centralSecondDeriv_affine (dx : ℝ) (k : Fin d) (c : ℝ)
    (a x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k (fun y ↦ c + ⟪a, y⟫_ℝ) x = 0 := by
  rw [centralSecondDeriv_eq_centralDiffHessian_diag, NumericalAnalysis.centralDiffHessian_affine,
    Matrix.zero_apply]

/-- `centralSecondDeriv` recovers $Q_{kk}$ on symmetric quadratic forms when $\delta x \ne 0$. -/
theorem centralSecondDeriv_quadratic (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) {dx : ℝ} (hdx : dx ≠ 0)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k
        (fun y ↦ c + ⟪a, y⟫_ℝ + (1 / 2 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q) x =
      Q k k := by
  rw [centralSecondDeriv_eq_centralDiffHessian_diag,
    NumericalAnalysis.centralDiffHessian_quadratic c a hQ hdx x]

/-- Exactness of `centralSecondDeriv` on coordinate cubes $y \mapsto (y_i)^3$ when
$\delta x \ne 0$. -/
theorem centralSecondDeriv_coord_pow_three {dx : ℝ} (hdx : dx ≠ 0) (k i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralSecondDeriv dx k (fun y ↦ (y i) ^ 3) x = if i = k then 6 * x k else 0 := by
  rw [centralSecondDeriv_apply]
  by_cases hik : i = k
  · subst hik
    simp only [NumericalAnalysis.gridShift_coord_same, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, ↓reduceIte]
    field_simp [hdx]; ring
  · simp only [NumericalAnalysis.gridShift_coord_ne dx hik, hik, ↓reduceIte]; ring

/-- Discrete scalar Laplacian $\sum_{k=0}^{d-1} \delta_k^2 u(x)$ on a uniform Cartesian mesh
(the 5-point discrete Laplacian when $d = 2$). -/
def centralLaplacian (dx : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, centralSecondDeriv dx k u x
theorem centralLaplacian_def (dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    centralLaplacian dx u = fun x ↦ ∑ k : Fin d, centralSecondDeriv dx k u x := rfl
@[simp, grind =] theorem centralLaplacian_apply (dx : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralLaplacian dx u x = ∑ k : Fin d, centralSecondDeriv dx k u x := rfl

/-- Explicit 5-point stencil formula for the planar (`Fin 2`) discrete Laplacian. -/
theorem centralLaplacian_fin2_five_point (dx : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    centralLaplacian dx u x =
      (u (NumericalAnalysis.gridShift dx 0 1 x) +
        u (NumericalAnalysis.gridShift dx 0 (-1) x) +
        u (NumericalAnalysis.gridShift dx 1 1 x) +
        u (NumericalAnalysis.gridShift dx 1 (-1) x) - 4 * u x) / dx ^ 2 := by
  rw [centralLaplacian_apply, Fin.sum_univ_two, centralSecondDeriv_apply, centralSecondDeriv_apply]
  ring

/-- Additivity of `centralLaplacian`. -/
theorem centralLaplacian_add (dx : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralLaplacian dx (fun y ↦ u y + v y) x =
      centralLaplacian dx u x + centralLaplacian dx v x := by
  simp only [centralLaplacian_apply, centralSecondDeriv_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `centralLaplacian`. -/
theorem centralLaplacian_smul (dx c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralLaplacian dx (fun y ↦ c * u y) x = c * centralLaplacian dx u x := by
  simp only [centralLaplacian_apply, centralSecondDeriv_smul, Finset.mul_sum]

/-- Coordinate sum representation of $\Delta u(x)$ on `EuclideanSpace ℝ (Fin d)` for $u$ of class
$C^2$ at $x$. -/
theorem laplacian_euclideanSpace_eq_sum {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ k : Fin d, fderiv ℝ (fun y ↦ ∇ u y k) x (EuclideanSpace.single k 1) := by
  have hgrad : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [← pointwiseDiv_gradient_eq_laplacian, pointwiseDiv_euclideanSpace_eq_sum hgrad]
  exact Finset.sum_congr rfl fun k _ ↦ gradient_coord_eq_fderiv_single (fun y ↦ ∇ u y k) x k

/-- **Second-Order Consistency Bound for `centralLaplacian`.** For any $C^4$ scalar field
$u : \mathbb{R}^d \to \mathbb{R}$ with $\|D^4 u(y)\| \le B$ everywhere and $\delta x \ne 0$,
$|\mathrm{centralLaplacian}\,\delta x\,u(x) - \Delta u(x)| \le 2 d B (\delta x)^2$. -/
theorem abs_centralLaplacian_sub_laplacian_le
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {dx B : ℝ}
    (hdx : dx ≠ 0) (hB : 0 ≤ B) (hu : ContDiff ℝ 4 u)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 4 u y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |centralLaplacian dx u x - Δ u x| ≤ 2 * (d : ℝ) * B * dx ^ 2 := by
  have hu2 : ContDiffAt ℝ 2 u x := (hu.of_le (by norm_num)).contDiffAt
  rw [centralLaplacian_apply, laplacian_euclideanSpace_eq_sum hu2, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin d,
          (centralSecondDeriv dx k u x -
            fderiv ℝ (fun y ↦ ∇ u y k) x (EuclideanSpace.single k 1))|
      ≤ ∑ k : Fin d,
          |centralSecondDeriv dx k u x -
            fderiv ℝ (fun y ↦ ∇ u y k) x (EuclideanSpace.single k 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, 2 * B * dx ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [centralSecondDeriv_eq_centralDiffHessian_diag]
        exact NumericalAnalysis.norm_centralDiffHessian_sub_le hdx hB hu hbd x k k
    _ = 2 * (d : ℝ) * B * dx ^ 2 := by simp; ring

/-- Exactness of `centralLaplacian` on every $C^4$ scalar field with vanishing fourth Fréchet
derivative when $\delta x \ne 0$. -/
theorem centralLaplacian_eq_laplacian_of_iteratedFDeriv_four_zero
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {dx : ℝ} (hdx : dx ≠ 0) (hu : ContDiff ℝ 4 u)
    (hzero : ∀ y, iteratedFDeriv ℝ 4 u y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    centralLaplacian dx u x = Δ u x := by
  have hle := abs_centralLaplacian_sub_laplacian_le hdx le_rfl hu (fun y ↦ by simp [hzero y]) x
  simpa only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] using hle

/-- **Exactness of `centralLaplacian` on quadratic forms.** When $Q$ is symmetric and
$\delta x \ne 0$, `centralLaplacian` recovers $\mathrm{tr}(Q) = \Delta u(x)$ identically. -/
theorem centralLaplacian_quadratic (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ c + ⟪a, y⟫_ℝ + (1 / 2 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q
    centralLaplacian dx u x = Q.trace ∧ centralLaplacian dx u x = Δ u x := by
  intro u
  have htr : centralLaplacian dx u x = Q.trace := by
    rw [centralLaplacian_apply, Matrix.trace]
    exact Finset.sum_congr rfl fun k _ ↦ centralSecondDeriv_quadratic c a hQ hdx k x
  refine ⟨htr, ?_⟩
  have hcd : ContDiff ℝ 2 u :=
    (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).add <|
      contDiff_const.mul <| ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff).mul
          (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff
  rw [htr, laplacian_euclideanSpace_eq_sum hcd.contDiffAt, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk : (fun y ↦ ∇ u y k) = fun y ↦ a k + ∑ j : Fin d, Q k j * y j :=
    funext fun y ↦ gradient_quadratic_coord c a hQ y k
  have hdf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ a k + ∑ j : Fin d, Q k j * y j)
      (∑ j : Fin d, Q k j • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (HasFDerivAt.fun_sum fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul (Q k j)).const_add (a k)
  rw [hgk, hdf.fderiv]
  simp [_root_.sum_apply]

/-- **Exactness of `centralLaplacian` on separable-plus-quadratic cubic polynomials.** When $Q$ is
symmetric and $\delta x \ne 0$, `centralLaplacian` recovers both $\mathrm{tr}(Q) + \sum_k \alpha_k
x_k$ and the exact continuous Laplacian $\Delta u(x)$. -/
theorem centralLaplacian_cubic (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (α : Fin d → ℝ)
    {dx : ℝ} (hdx : dx ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ c + ⟪a, y⟫_ℝ +
        (1 / 2 : ℝ) * (∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q) +
        (1 / 6 : ℝ) * ∑ i : Fin d, α i * (y i) ^ 3
    centralLaplacian dx u x = Q.trace + (∑ k : Fin d, α k * x k) ∧
      centralLaplacian dx u x = Δ u x := by
  intro u
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ c + ⟪a, y⟫_ℝ + (1 / 2 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 6 : ℝ) * ∑ i : Fin d, α i * (y i) ^ 3
  have hr_disc : centralLaplacian dx r x = ∑ k : Fin d, α k * x k := by
    rw [centralLaplacian_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : centralSecondDeriv dx k r x =
        (1 / 6 : ℝ) * ∑ i : Fin d, α i * centralSecondDeriv dx k (fun y ↦ (y i) ^ 3) x := by
      simp only [r, centralSecondDeriv_smul]
      congr 1
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih => simp only [Finset.sum_cons, centralSecondDeriv_add,
          centralSecondDeriv_smul, ih]
    rw [hexp]
    simp_rw [centralSecondDeriv_coord_pow_three hdx k]
    have hite : (∑ i : Fin d, α i * (if i = k then 6 * x k else 0)) = 6 * (α k * x k) := by
      calc (∑ i : Fin d, α i * (if i = k then 6 * x k else 0))
          = ∑ i : Fin d, if i = k then 6 * (α k * x k) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> subst_vars <;> ring
        _ = 6 * (α k * x k) := by simp
    rw [hite]; ring
  have h1 : centralLaplacian dx u x = Q.trace + ∑ k : Fin d, α k * x k := by
    rw [show centralLaplacian dx u x = centralLaplacian dx q x + centralLaplacian dx r x from
      centralLaplacian_add dx q r x, (centralLaplacian_quadratic c a hQ hdx x).1, hr_disc]
  refine ⟨h1, ?_⟩
  have hq_cd : ContDiff ℝ 2 q :=
    (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).add <|
      contDiff_const.mul <| ContDiff.sum fun p _ ↦ ContDiff.sum fun s _ ↦
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff).mul
          (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff
  have hr_cd : ContDiff ℝ 2 r :=
    contDiff_const.mul <| ContDiff.sum fun i _ ↦
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 3)
  have hr_lap : Δ r x = ∑ k : Fin d, α k * x k := by
    rw [laplacian_euclideanSpace_eq_sum hr_cd.contDiffAt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgrad_r : ∀ y : EuclideanSpace ℝ (Fin d), ∇ r y k = (1 / 2 : ℝ) * (α k * (y k) ^ 2) := by
      intro y
      rw [gradient_coord_eq_fderiv_single]
      have hdf : HasFDerivAt r
          ((1 / 6 : ℝ) • ∑ i : Fin d,
            (α i * (3 * (y i) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
        refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul (1 / 6 : ℝ)
        have hp3 := hasFDerivAt_comp_coord i (hasDerivAt_pow 3 (y i))
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, smul_smul, mul_assoc] using
          hp3.const_mul (α i)
      rw [hdf.fderiv]
      simp only [smul_apply, _root_.sum_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hgrad_r]
    have hdf2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (α k * (y k) ^ 2))
        (((1 / 2 : ℝ) * (α k * (2 * x k))) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      have hp2 := hasFDerivAt_comp_coord k (hasDerivAt_pow 2 (x k))
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_smul, mul_assoc] using
        (hp2.const_mul (α k)).const_mul (1 / 2 : ℝ)
    rw [hdf2.fderiv]
    simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
    ring
  have hu_eq : u = q + r := rfl
  rw [h1, hu_eq, hq_cd.contDiffAt.laplacian_add hr_cd.contDiffAt,
    ← (centralLaplacian_quadratic c a hQ hdx x).2, (centralLaplacian_quadratic c a hQ hdx x).1,
    hr_lap]

/-- Discrete vector Laplacian applying `centralLaplacian` componentwise on
`EuclideanSpace ℝ (Fin d)`. -/
def centralVecLaplacian (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ centralLaplacian dx (fun y ↦ z y i) x
theorem centralVecLaplacian_def (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    centralVecLaplacian dx z = fun x ↦
      WithLp.toLp 2 fun i : Fin d ↦ centralLaplacian dx (fun y ↦ z y i) x := rfl
@[simp, grind =] theorem centralVecLaplacian_apply (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    centralVecLaplacian dx z x i = centralLaplacian dx (fun y ↦ z y i) x := rfl

/-- Componentwise evaluation of the continuous vector Laplacian $(\Delta z(x))_i = \Delta z_i(x)$
for $z$ of class $C^2$ at $x$. -/
theorem laplacian_euclideanSpace_coord
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hz : ContDiffAt ℝ 2 z x) (i : Fin d) :
    Δ z x i = Δ (fun y ↦ z y i) x :=
  (hz.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm

/-- **Second-Order Consistency Bound for `centralVecLaplacian`.** For any $C^4$ vector field
$z : \mathbb{R}^d \to \mathbb{R}^d$ with $\|D^4 z(y)\| \le B$ everywhere and $\delta x \ne 0$,
$\|\mathrm{centralVecLaplacian}\,\delta x\,z(x) - \Delta z(x)\| \le
2 d \sqrt{d} B (\delta x)^2$. -/
theorem norm_centralVecLaplacian_sub_laplacian_le
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx B : ℝ} (hdx : dx ≠ 0) (hB : 0 ≤ B) (hz : ContDiff ℝ 4 z)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 4 z y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralVecLaplacian dx z x - Δ z x‖ ≤ 2 * (d : ℝ) * Real.sqrt d * B * dx ^ 2 := by
  have hz2 : ContDiffAt ℝ 2 z x := (hz.of_le (by norm_num)).contDiffAt
  have hcoord : ∀ i : Fin d,
      |(centralVecLaplacian dx z x - Δ z x) i| ≤ 2 * (d : ℝ) * B * dx ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, centralVecLaplacian_apply, laplacian_euclideanSpace_coord hz2 i]
    exact abs_centralLaplacian_sub_laplacian_le hdx hB (contDiff_coord hz i)
      (norm_iteratedFDeriv_coord_le hz hbd i) x
  calc ‖centralVecLaplacian dx z x - Δ z x‖
      ≤ Real.sqrt d * (2 * (d : ℝ) * B * dx ^ 2) :=
        euclidean_norm_le_of_coord_abs_le (by positivity) hcoord
    _ = 2 * (d : ℝ) * Real.sqrt d * B * dx ^ 2 := by ring

end CentralFiniteDifferences

/-! ### 3. First-Order Upwind Nonlinear Advection and Fully Discrete Tentative Velocity -/

section UpwindAndDiscreteStep

variable {d : ℕ}

/-- Central-difference minus numerical-viscosity form of the one-dimensional first-order upwind
advection stencil:
$v \frac{u_R - u_L}{2 \delta x} - |v| \frac{u_R - 2 u_C + u_L}{2 \delta x}$. -/
def paperUpwindTerm (v uL uC uR dx : ℝ) : ℝ :=
  v * ((uR - uL) / (2 * dx)) - |v| * ((uR - 2 * uC + uL) / (2 * dx))
theorem paperUpwindTerm_def :
    paperUpwindTerm = fun v uL uC uR dx ↦
      v * ((uR - uL) / (2 * dx)) - |v| * ((uR - 2 * uC + uL) / (2 * dx)) := rfl
@[simp, grind =] theorem paperUpwindTerm_apply (v uL uC uR dx : ℝ) :
    paperUpwindTerm v uL uC uR dx =
      v * ((uR - uL) / (2 * dx)) - |v| * ((uR - 2 * uC + uL) / (2 * dx)) := rfl

/-- **Exact Bridge Identity.** `paperUpwindTerm` coincides identically with
`NumericalAnalysis.upwindDeriv1D` for all real arguments (including $\delta x = 0$). -/
theorem paperUpwindTerm_eq_upwindDeriv1D (v uL uC uR dx : ℝ) :
    paperUpwindTerm v uL uC uR dx = NumericalAnalysis.upwindDeriv1D v uL uC uR dx := by
  rw [paperUpwindTerm_apply, NumericalAnalysis.upwindDeriv1D_apply]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, max_eq_left hv, min_eq_right hv, zero_mul, add_zero]
    calc v * ((uR - uL) / (2 * dx)) - v * ((uR - 2 * uC + uL) / (2 * dx))
        = v * ((2 * (uC - uL)) / (2 * dx)) := by ring
      _ = v * ((uC - uL) / dx) := by rw [mul_div_mul_left (uC - uL) dx two_ne_zero]
  · rw [abs_of_nonpos hv, max_eq_right hv, min_eq_left hv, zero_mul, zero_add]
    calc v * ((uR - uL) / (2 * dx)) - -v * ((uR - 2 * uC + uL) / (2 * dx))
        = v * ((2 * (uR - uC)) / (2 * dx)) := by ring
      _ = v * ((uR - uC) / dx) := by rw [mul_div_mul_left (uR - uC) dx two_ne_zero]

/-- Backward-difference reduction of `paperUpwindTerm` for $v \ge 0$. -/
theorem paperUpwindTerm_of_nonneg {v : ℝ} (hv : 0 ≤ v) (uL uC uR dx : ℝ) :
    paperUpwindTerm v uL uC uR dx = v * ((uC - uL) / dx) := by
  rw [paperUpwindTerm_eq_upwindDeriv1D, NumericalAnalysis.upwindDeriv1D_of_nonneg hv]

/-- Forward-difference reduction of `paperUpwindTerm` for $v \le 0$. -/
theorem paperUpwindTerm_of_nonpos {v : ℝ} (hv : v ≤ 0) (uL uC uR dx : ℝ) :
    paperUpwindTerm v uL uC uR dx = v * ((uR - uC) / dx) := by
  rw [paperUpwindTerm_eq_upwindDeriv1D, NumericalAnalysis.upwindDeriv1D_of_nonpos hv]

/-- **Artificial Numerical Viscosity Decomposition.** For $\delta x \ne 0$, the upwind derivative
equals the second-order central difference minus $(|v| \delta x / 2) \, \delta_k^2 u(x)$. -/
theorem paperUpwindTerm_eq_central_sub_viscosity {dx : ℝ} (hdx : dx ≠ 0)
    (v : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperUpwindTerm v (u (NumericalAnalysis.gridShift dx k (-1) x)) (u x)
        (u (NumericalAnalysis.gridShift dx k 1 x)) dx =
      v * centralPartialDeriv dx k u x - (|v| * dx / 2) * centralSecondDeriv dx k u x := by
  rw [paperUpwindTerm_apply, centralPartialDeriv_apply, centralSecondDeriv_apply]; field_simp [hdx]

/-- Vector first-order upwind self-convection discretizing $(\vec z \cdot \nabla) \vec z(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def upwindConvection (dx : ℝ) (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ k : Fin d, paperUpwindTerm (z x k)
    (z (NumericalAnalysis.gridShift dx k (-1) x) i) (z x i)
    (z (NumericalAnalysis.gridShift dx k 1 x) i) dx
theorem upwindConvection_def (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    upwindConvection dx z = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ ∑ k : Fin d,
      paperUpwindTerm (z x k) (z (NumericalAnalysis.gridShift dx k (-1) x) i) (z x i)
        (z (NumericalAnalysis.gridShift dx k 1 x) i) dx := rfl
@[simp, grind =] theorem upwindConvection_apply (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    upwindConvection dx z x i = ∑ k : Fin d, paperUpwindTerm (z x k)
      (z (NumericalAnalysis.gridShift dx k (-1) x) i) (z x i)
      (z (NumericalAnalysis.gridShift dx k 1 x) i) dx := rfl

/-- Bridge identifying the $i$-th coordinate of `upwindConvection` with
`NumericalAnalysis.upwindAdvectionOp z dx (fun y ↦ z y i) x`. -/
theorem upwindConvection_apply_eq_upwindAdvectionOp (dx : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    upwindConvection dx z x i = NumericalAnalysis.upwindAdvectionOp z dx (fun y ↦ z y i) x := by
  simp only [upwindConvection_apply, NumericalAnalysis.upwindAdvectionOp_apply,
    paperUpwindTerm_eq_upwindDeriv1D]

/-- Coordinate evaluation of continuous `TauCeti.PDE.directionalConvection` on
`EuclideanSpace ℝ (Fin d)` as $\langle v(x), \nabla z_i(x) \rangle$. -/
theorem directionalConvection_euclideanSpace_apply
    {v z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ z x) (i : Fin d) :
    TauCeti.PDE.directionalConvection v z x i = ⟪v x, ∇ (fun y ↦ z y i) x⟫_ℝ := by
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hpz : fderiv ℝ (fun y ↦ z y i) x = p.comp (fderiv ℝ z x) :=
    (p.hasFDerivAt.comp x hz.hasFDerivAt).fderiv
  rw [real_inner_comm, inner_gradient_left, hpz, ContinuousLinearMap.comp_apply,
    TauCeti.PDE.directionalConvection_apply]; rfl

/-- **Exactness of `upwindConvection` on affine vector fields.** When $\delta x \ne 0$,
`upwindConvection` agrees identically with `TauCeti.PDE.directionalConvection z z` on affine
fields. -/
theorem upwindConvection_affine_eq_directionalConvection (c : Fin d → ℝ)
    (a : Fin d → EuclideanSpace ℝ (Fin d)) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    let z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ WithLp.toLp 2 fun i ↦ c i + ⟪a i, y⟫_ℝ
    upwindConvection dx z x = TauCeti.PDE.directionalConvection z z x := by
  intro z
  have hcd : ContDiff ℝ 1 z :=
    contDiff_toLp fun i ↦ contDiff_const.add (contDiff_const.inner ℝ contDiff_id)
  ext i
  rw [upwindConvection_apply,
    directionalConvection_euclideanSpace_apply (hcd.differentiable one_ne_zero x) i,
    show ∇ (fun y ↦ z y i) x = a i from gradient_affine_coord (c i) (a i) x, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [paperUpwindTerm_eq_central_sub_viscosity hdx (z x k) k (fun y ↦ z y i) x,
    show centralSecondDeriv dx k (fun y ↦ z y i) x = 0 from
      centralSecondDeriv_affine dx k (c i) (a i) x,
    mul_zero, sub_zero, centralPartialDeriv_eq_centralDiffGrad_apply,
    show NumericalAnalysis.centralDiffGrad (fun y ↦ z y i) dx x k = a i k from
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
        (NumericalAnalysis.centralDiffGrad_affine (c i) (a i) hdx x)]
  simp [mul_comm]

/-- Coordinatewise first-order $O(\delta x)$ consistency bound for `upwindConvection` on $C^2$
vector fields. -/
theorem abs_upwindConvection_sub_directionalConvection_apply_le
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx B : ℝ} (hdx : 0 < dx) (hB : 0 ≤ B) (hz : ContDiff ℝ 2 z)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 2 z y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x) i| ≤
      (∑ k : Fin d, |z x k|) * B * dx := by
  have hz_diff : DifferentiableAt ℝ z x := (hz.of_le (by norm_num)).differentiable one_ne_zero x
  rw [PiLp.sub_apply, upwindConvection_apply_eq_upwindAdvectionOp,
    directionalConvection_euclideanSpace_apply hz_diff i]
  exact NumericalAnalysis.abs_upwindAdvectionOp_sub_inner_gradient_le hdx hB
    (contDiff_coord hz i) (norm_iteratedFDeriv_coord_le hz hbd i) x

/-- **First-Order Consistency Bound for `upwindConvection`.** For any $C^2$ vector field
$z : \mathbb{R}^d \to \mathbb{R}^d$ with $\|D^2 z(y)\| \le B$ everywhere and $\delta x > 0$,
$\|\mathrm{upwindConvection}\,\delta x\,z(x) - (z \cdot \nabla) z(x)\| \le
\sqrt{d} \left(\sum_k |z_k(x)|\right) B \, \delta x$. -/
theorem norm_upwindConvection_sub_directionalConvection_le
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx B : ℝ} (hdx : 0 < dx) (hB : 0 ≤ B) (hz : ContDiff ℝ 2 z)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 2 z y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x‖ ≤
      Real.sqrt d * (∑ k : Fin d, |z x k|) * B * dx := by
  have hC : 0 ≤ (∑ k : Fin d, |z x k|) * B * dx :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hB) hdx.le
  calc ‖upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x‖
      ≤ Real.sqrt d * ((∑ k : Fin d, |z x k|) * B * dx) :=
        euclidean_norm_le_of_coord_abs_le hC
          (abs_upwindConvection_sub_directionalConvection_apply_le hdx hB hz hbd x)
    _ = Real.sqrt d * (∑ k : Fin d, |z x k|) * B * dx := by ring

/-- Fully discrete tentative-velocity operator replacing $\Delta \vec z$ by
`centralVecLaplacian` and $(\vec z \cdot \nabla) \vec z$ by `upwindConvection`. -/
def discreteTentativeVelocity (ν dx dt : ℝ)
    (z F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z x + dt • (ν • centralVecLaplacian dx z x - upwindConvection dx z x + F x)
theorem discreteTentativeVelocity_def (ν dx dt : ℝ)
    (z F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    discreteTentativeVelocity ν dx dt z F = fun x ↦
      z x + dt • (ν • centralVecLaplacian dx z x - upwindConvection dx z x + F x) := rfl
@[simp, grind =] theorem discreteTentativeVelocity_apply (ν dx dt : ℝ)
    (z F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteTentativeVelocity ν dx dt z F x =
      z x + dt • (ν • centralVecLaplacian dx z x - upwindConvection dx z x + F x) := rfl

/-- At zero time step $\delta t = 0$, `discreteTentativeVelocity` leaves $\vec z$ unchanged. -/
theorem discreteTentativeVelocity_zero_dt (ν dx : ℝ)
    (z F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteTentativeVelocity ν dx 0 z F x = z x := by simp [discreteTentativeVelocity_apply]

/-- **Combined Spatial Truncation Error Bound for `discreteTentativeVelocity`.** For a smooth $C^4$
velocity field $z$ with $\|D^2 z\| \le B_2$ and $\|D^4 z\| \le B_4$, mesh spacing $\delta x > 0$,
time step $\delta t \ge 0$, viscosity $\nu \ge 0$, and arbitrary innovation forcing $F$,
$\|\vec z_{\delta x}^{\,*} - \vec z^{\,*}\| \le \delta t \left(2 \nu d \sqrt{d} B_4 (\delta x)^2 +
\sqrt{d} \left(\sum_k |z_k(x)|\right) B_2 \delta x\right)$. -/
theorem norm_discreteTentativeVelocity_sub_tentativeVelocity_le
    {z F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν dx dt B₂ B₄ : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt) (hν : 0 ≤ ν)
    (hB₂ : 0 ≤ B₂) (hB₄ : 0 ≤ B₄) (hz : ContDiff ℝ 4 z)
    (hbd₂ : ∀ y, ‖iteratedFDeriv ℝ 2 z y‖ ≤ B₂)
    (hbd₄ : ∀ y, ‖iteratedFDeriv ℝ 4 z y‖ ≤ B₄)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖discreteTentativeVelocity ν dx dt z F x - tentativeVelocity ν dt z F x‖ ≤
      dt * (ν * (2 * (d : ℝ) * Real.sqrt d * B₄ * dx ^ 2) +
        Real.sqrt d * (∑ k : Fin d, |z x k|) * B₂ * dx) := by
  have hdiff : discreteTentativeVelocity ν dx dt z F x - tentativeVelocity ν dt z F x =
      dt • (ν • (centralVecLaplacian dx z x - Δ z x) -
        (upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x)) := by
    simp only [discreteTentativeVelocity_apply, tentativeVelocity_apply]; module
  have hlap := norm_centralVecLaplacian_sub_laplacian_le hdx.ne' hB₄ hz hbd₄ x
  have hupw := norm_upwindConvection_sub_directionalConvection_le hdx hB₂
    (hz.of_le (by norm_num)) hbd₂ x
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt]
  refine mul_le_mul_of_nonneg_left ?_ hdt
  calc ‖ν • (centralVecLaplacian dx z x - Δ z x) -
          (upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x)‖
      ≤ ‖ν • (centralVecLaplacian dx z x - Δ z x)‖ +
          ‖upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x‖ := norm_sub_le _ _
    _ = ν * ‖centralVecLaplacian dx z x - Δ z x‖ +
          ‖upwindConvection dx z x - TauCeti.PDE.directionalConvection z z x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
    _ ≤ ν * (2 * (d : ℝ) * Real.sqrt d * B₄ * dx ^ 2) +
          Real.sqrt d * (∑ k : Fin d, |z x k|) * B₂ * dx :=
        add_le_add (mul_le_mul_of_nonneg_left hlap hν) hupw

end UpwindAndDiscreteStep

/-! ### 4. Planar (`EuclideanSpace ℝ (Fin 2)`) Polynomial and Taylor–Green Benchmarks -/

section PlanarBenchmarks

/-- Exact artificial numerical viscosity discrepancy on the planar quadratic profile
$u(y) = (y_0)^2$ when $\delta x \ne 0$. -/
theorem paperUpwindTerm_quadratic_fin2_sub_central {dx : ℝ} (hdx : dx ≠ 0)
    (v : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2
    paperUpwindTerm v
        (u (NumericalAnalysis.gridShift dx 0 (-1) x))
        (u x)
        (u (NumericalAnalysis.gridShift dx 0 1 x)) dx -
      v * centralPartialDeriv dx 0 u x = -(|v| * dx) := by
  intro u
  rw [paperUpwindTerm_eq_central_sub_viscosity hdx v 0 u x]
  have hsec : centralSecondDeriv dx 0 u x = 2 := by
    rw [centralSecondDeriv_apply]
    simp only [u, NumericalAnalysis.gridShift_coord_same, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul]
    field_simp [hdx]; ring
  rw [hsec]; ring

/-- **Sharpness Witness for First-Order Artificial Numerical Viscosity in 2D.** On the quadratic
profile $u(y) = (y_0)^2$, whenever $v \ne 0$ and $\delta x > 0$, `paperUpwindTerm` strictly differs
from $v \cdot \mathrm{centralPartialDeriv}\,\delta x\,0\,u(x) = 2 v x_0$, witnessing nonzero
$O(\delta x)$ artificial viscosity. -/
theorem paperUpwindTerm_quadratic_fin2_ne_central {v dx : ℝ} (hv : v ≠ 0) (hdx : 0 < dx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2
    centralPartialDeriv dx 0 u x = 2 * x 0 ∧
      paperUpwindTerm v
          (u (NumericalAnalysis.gridShift dx 0 (-1) x))
          (u x)
          (u (NumericalAnalysis.gridShift dx 0 1 x)) dx ≠
        v * centralPartialDeriv dx 0 u x := by
  intro u
  have hpart : centralPartialDeriv dx 0 u x = 2 * x 0 := by
    rw [centralPartialDeriv_apply]
    simp only [u, NumericalAnalysis.gridShift_coord_same, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul]
    field_simp [hdx.ne']; ring
  refine ⟨hpart, fun heq ↦ ?_⟩
  have hsub := paperUpwindTerm_quadratic_fin2_sub_central hdx.ne' v x
  dsimp only at hsub
  rw [heq, sub_self] at hsub
  linarith [mul_pos (abs_pos.mpr hv) hdx]

/-- Smooth 2D Taylor–Green solenoidal vortex velocity field
$u_{\mathrm{TG}}(x) = (\sin x_0 \cos x_1, -\cos x_0 \sin x_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def taylorGreenVelocity (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin (x 0) * Real.cos (x 1)) • EuclideanSpace.single 0 1 -
    (Real.cos (x 0) * Real.sin (x 1)) • EuclideanSpace.single 1 1
theorem taylorGreenVelocity_def (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x =
      (Real.sin (x 0) * Real.cos (x 1)) • EuclideanSpace.single 0 1 -
        (Real.cos (x 0) * Real.sin (x 1)) • EuclideanSpace.single 1 1 := rfl
@[simp, grind =] theorem taylorGreenVelocity_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x 0 = Real.sin (x 0) * Real.cos (x 1) := by simp [taylorGreenVelocity_def]
@[simp, grind =] theorem taylorGreenVelocity_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x 1 = -(Real.cos (x 0) * Real.sin (x 1)) := by
  simp [taylorGreenVelocity_def]

/-- Smoothness ($C^\infty$) of `taylorGreenVelocity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_taylorGreenVelocity {n : WithTop ℕ∞} : ContDiff ℝ n taylorGreenVelocity := by
  have hx0 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (((Real.contDiff_sin.comp hx0).mul (Real.contDiff_cos.comp hx1)).smul contDiff_const).sub
    (((Real.contDiff_cos.comp hx0).mul (Real.contDiff_sin.comp hx1)).smul contDiff_const)

/-- `taylorGreenVelocity` is classically divergence-free on every subset
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_taylorGreenVelocity
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω taylorGreenVelocity := by
  have hdiff : Differentiable ℝ taylorGreenVelocity :=
    (contDiff_taylorGreenVelocity (n := 1)).differentiable one_ne_zero
  refine ⟨hdiff.differentiableOn, fun x _ ↦ ?_⟩
  rw [pointwiseDiv_euclideanSpace_eq_sum (hdiff x), Fin.sum_univ_two,
    gradient_coord_eq_fderiv_single, gradient_coord_eq_fderiv_single,
    show (fun y ↦ taylorGreenVelocity y 0) = fun y ↦ Real.sin (y 0) * Real.cos (y 1) from
      funext taylorGreenVelocity_apply_zero,
    show (fun y ↦ taylorGreenVelocity y 1) = fun y ↦ -(Real.cos (y 0) * Real.sin (y 1)) from
      funext taylorGreenVelocity_apply_one]
  have hd0 := (hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_sin (x 0))).mul
    (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1)))
  have hd1 := ((hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_cos (x 0))).mul
    (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_sin (x 1)))).neg
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0) * Real.cos (y 1)) x
      (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.cos (y 0) * Real.sin (y 1))) x
      (EuclideanSpace.single 1 1) = 0
  have h0f : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0) * Real.cos (y 1)) x =
      _ := hd0.fderiv
  have h1f : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.cos (y 0) * Real.sin (y 1))) x =
      _ := hd1.fderiv
  rw [h0f, h1f]
  simp only [add_apply, neg_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul]
  ring

/-- Discrete divergence exactness on the 2D Taylor–Green vortex: `centralDiv dx taylorGreenVelocity`
vanishes identically for all $\delta x \in \mathbb{R}$ and $x \in \mathbb{R}^2$. -/
theorem centralDiv_taylorGreenVelocity (dx : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    centralDiv dx taylorGreenVelocity x = 0 := by
  rw [centralDiv_fin2, centralPartialDeriv_apply, centralPartialDeriv_apply]
  have h01 := NumericalAnalysis.gridShift_coord_ne dx (by decide : (1 : Fin 2) ≠ 0) 1 x
  have h0m := NumericalAnalysis.gridShift_coord_ne dx (by decide : (1 : Fin 2) ≠ 0) (-1) x
  have h10 := NumericalAnalysis.gridShift_coord_ne dx (by decide : (0 : Fin 2) ≠ 1) 1 x
  have h1m := NumericalAnalysis.gridShift_coord_ne dx (by decide : (0 : Fin 2) ≠ 1) (-1) x
  simp only [taylorGreenVelocity_apply_zero, taylorGreenVelocity_apply_one, h01, h0m, h10, h1m,
    NumericalAnalysis.gridShift_coord_same, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  have htrig :
      (Real.sin (x 0 + dx) * Real.cos (x 1) - Real.sin (x 0 + -dx) * Real.cos (x 1)) +
        (-(Real.cos (x 0) * Real.sin (x 1 + dx)) -
          -(Real.cos (x 0) * Real.sin (x 1 + -dx))) = 0 := by
    simp only [← sub_eq_add_neg, Real.sin_add, Real.sin_sub]; ring
  rw [← add_div, htrig, zero_div]

/-- Smooth 2D pressure mode $p_{\mathrm{TG}}(x) = \cos x_0 \cos x_1$ on `EuclideanSpace ℝ (Fin 2)`
satisfying homogeneous Neumann boundary conditions on $(0, \pi)^2$. -/
def taylorGreenPressure (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.cos (x 0) * Real.cos (x 1)
theorem taylorGreenPressure_def (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure x = Real.cos (x 0) * Real.cos (x 1) := rfl
@[simp, grind =] theorem taylorGreenPressure_apply (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure x = Real.cos (x 0) * Real.cos (x 1) := rfl

/-- Smoothness ($C^\infty$) of `taylorGreenPressure` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_taylorGreenPressure {n : WithTop ℕ∞} : ContDiff ℝ n taylorGreenPressure :=
  (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- Explicit gradient formula $\nabla p_{\mathrm{TG}}(x) = (-\sin x_0 \cos x_1,
-\cos x_0 \sin x_1)$. -/
theorem gradient_taylorGreenPressure (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ taylorGreenPressure x =
      (-Real.sin (x 0) * Real.cos (x 1)) • EuclideanSpace.single 0 1 -
        (Real.cos (x 0) * Real.sin (x 1)) • EuclideanSpace.single 1 1 := by
  have hc := (hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_cos (x 0))).mul
    (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1)))
  have hg : HasGradientAt taylorGreenPressure
      ((-Real.sin (x 0) * Real.cos (x 1)) • EuclideanSpace.single 0 1 -
        (Real.cos (x 0) * Real.sin (x 1)) • EuclideanSpace.single 1 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hc.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply, toDual_apply_apply, inner_sub_left,
      real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
      one_mul, smul_eq_mul]
    ring
  exact hg.gradient

/-- Eigenfunction identity $\Delta p_{\mathrm{TG}}(x) = -2 p_{\mathrm{TG}}(x)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_taylorGreenPressure (x : EuclideanSpace ℝ (Fin 2)) :
    Δ taylorGreenPressure x = -2 * taylorGreenPressure x := by
  rw [← pointwiseDiv_gradient_eq_laplacian]
  have hcd : ContDiff ℝ 1 (∇ taylorGreenPressure) :=
    (contDiff_taylorGreenPressure (n := 2)).gradient_right (m := 1) le_rfl
  rw [pointwiseDiv_euclideanSpace_eq_sum (hcd.differentiable one_ne_zero x), Fin.sum_univ_two,
    gradient_coord_eq_fderiv_single, gradient_coord_eq_fderiv_single,
    show (fun y ↦ ∇ taylorGreenPressure y 0) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.sin (y 0) * Real.cos (y 1)) from
      funext fun y ↦ by simp [gradient_taylorGreenPressure],
    show (fun y ↦ ∇ taylorGreenPressure y 1) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.cos (y 0) * Real.sin (y 1)) from
      funext fun y ↦ by simp [gradient_taylorGreenPressure]]
  have hd0 := ((hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_sin (x 0))).mul
    (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_cos (x 1)))).neg
  have hd1 := ((hasFDerivAt_comp_coord (0 : Fin 2) (Real.hasDerivAt_cos (x 0))).mul
    (hasFDerivAt_comp_coord (1 : Fin 2) (Real.hasDerivAt_sin (x 1)))).neg
  have h0f : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.sin (y 0) * Real.cos (y 1))) x =
      _ := hd0.fderiv
  have h1f : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(Real.cos (y 0) * Real.sin (y 1))) x =
      _ := hd1.fderiv
  rw [h0f, h1f]
  simp only [neg_apply, add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, taylorGreenPressure_apply]
  ring

/-- Unit-norm outward normal vector assignment on the faces of $(0, \pi)^2 \subseteq
\mathbb{R}^2$. -/
def squarePiNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 ≤ 0 then -EuclideanSpace.single 0 1
  else if Real.pi ≤ x 0 then EuclideanSpace.single 0 1
  else if x 1 ≤ 0 then -EuclideanSpace.single 1 1
  else EuclideanSpace.single 1 1
theorem squarePiNormal_def (x : EuclideanSpace ℝ (Fin 2)) :
    squarePiNormal x =
      if x 0 ≤ 0 then -EuclideanSpace.single 0 1
      else if Real.pi ≤ x 0 then EuclideanSpace.single 0 1
      else if x 1 ≤ 0 then -EuclideanSpace.single 1 1
      else EuclideanSpace.single 1 1 := rfl
/-- `squarePiNormal` is a unit vector at every point $x \in \mathbb{R}^2$. -/
@[simp] theorem norm_squarePiNormal (x : EuclideanSpace ℝ (Fin 2)) : ‖squarePiNormal x‖ = 1 := by
  rw [squarePiNormal_def]; split_ifs <;> simp

/-- **Joint 2D Pressure Poisson and Homogeneous Neumann Benchmark on $(0, \pi)^2$.** On the
nonempty bounded open square $\Omega = (0, \pi)^2 \subseteq \mathbb{R}^2$ with $\delta t \ne 0$
and tentative velocity $\vec z^{\,*} = u_{\mathrm{TG}} + \delta t \nabla p_{\mathrm{TG}}$,
`taylorGreenPressure` satisfies `IsHomogeneousNeumannPressure Ω squarePiNormal`, has non-vanishing
Laplacian $\Delta p_{\mathrm{TG}}(\pi/4, \pi/4) = -1$ on $\Omega$, solves the pressure Poisson
equation on $\Omega$, and yields a classically divergence-free projected velocity. -/
theorem taylorGreen_poisson_neumann_benchmark {dt : ℝ} (hdt : dt ≠ 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 Real.pi ∧ x 1 ∈ Ioo 0 Real.pi}
    let zStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      taylorGreenVelocity + dt • ∇ taylorGreenPressure
    IsOpen Ω ∧ Ω.Nonempty ∧
      IsHomogeneousNeumannPressure Ω squarePiNormal taylorGreenPressure ∧
      Δ taylorGreenPressure
        ((Real.pi / 4) • EuclideanSpace.single 0 1 +
          (Real.pi / 4) • EuclideanSpace.single 1 1) = -1 ∧
      (∀ x ∈ Ω,
        Δ taylorGreenPressure x = dt⁻¹ * TauCeti.PDE.pointwiseDiv (zStar + dt • 0) x) ∧
      TauCeti.PDE.IsClassicalDivergenceFreeOn Ω
        (splitCorrectionStep dt zStar taylorGreenPressure 0) := by
  intro Ω zStar
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  let xQuarter : EuclideanSpace ℝ (Fin 2) :=
    (Real.pi / 4) • EuclideanSpace.single 0 1 + (Real.pi / 4) • EuclideanSpace.single 1 1
  have hxQuarter_mem : xQuarter ∈ Ω := by
    have hpi := Real.pi_pos
    exact ⟨⟨by simp [xQuarter]; linarith, by simp [xQuarter]; linarith⟩,
      ⟨by simp [xQuarter]; linarith, by simp [xQuarter]; linarith⟩⟩
  have hneumann : IsHomogeneousNeumannPressure Ω squarePiNormal taylorGreenPressure := by
    intro x hx
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
        y 0 ∈ Icc 0 Real.pi ∧ y 1 ∈ Icc 0 Real.pi} :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hsub : Ω ⊆ {y : EuclideanSpace ℝ (Fin 2) |
        y 0 ∈ Icc 0 Real.pi ∧ y 1 ∈ Icc 0 Real.pi} :=
      fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
    have hx_icc := closure_minimal hsub hclosed hx.1
    have hx_not_in : x ∉ Ω := hΩ_open.interior_eq ▸ hx.2
    rw [gradient_taylorGreenPressure, squarePiNormal_def]
    split_ifs with h1 h2 h3
    · simp [le_antisymm h1 hx_icc.1.1, EuclideanSpace.inner_single_left]
    · simp [le_antisymm hx_icc.1.2 h2, EuclideanSpace.inner_single_left]
    · simp [le_antisymm h3 hx_icc.2.1, EuclideanSpace.inner_single_left]
    · push Not at h1 h2 h3
      have hx1 : x 1 = Real.pi := by
        by_contra hne
        exact hx_not_in ⟨⟨h1, h2⟩, ⟨h3, lt_of_le_of_ne hx_icc.2.2 hne⟩⟩
      simp [hx1, EuclideanSpace.inner_single_left]
  have hlap_quarter : Δ taylorGreenPressure xQuarter = -1 := by
    rw [laplacian_taylorGreenPressure, taylorGreenPressure_apply]
    have hc0 : xQuarter 0 = Real.pi / 4 := by simp [xQuarter]
    have hc1 : xQuarter 1 = Real.pi / 4 := by simp [xQuarter]
    rw [hc0, hc1, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hproj_eq : splitCorrectionStep dt zStar taylorGreenPressure 0 = taylorGreenVelocity := by
    ext y i; simp [splitCorrectionStep_apply, zStar]
  have hdiv_free :
      TauCeti.PDE.IsClassicalDivergenceFreeOn Ω
        (splitCorrectionStep dt zStar taylorGreenPressure 0) :=
    hproj_eq ▸ isClassicalDivergenceFreeOn_taylorGreenVelocity Ω
  have hzStar_diff : DifferentiableOn ℝ zStar Ω := by
    have htg := (contDiff_taylorGreenVelocity (n := 1)).differentiable one_ne_zero
    have hgp := ((contDiff_taylorGreenPressure (n := 2)).gradient_right (m := 1)
      le_rfl).differentiable one_ne_zero
    exact (htg.add (hgp.const_smul dt)).differentiableOn
  have hpoisson :=
    (isClassicalDivergenceFreeOn_splitCorrectionStep_iff_poisson hΩ_open hzStar_diff
      (differentiableOn_const 0) (contDiff_taylorGreenPressure (n := 2)).contDiffOn hdt).mp
      hdiv_free
  exact ⟨hΩ_open, ⟨xQuarter, hxQuarter_mem⟩, hneumann, hlap_quarter, hpoisson, hdiv_free⟩

end PlanarBenchmarks

end Papers.arxiv_2204_07413

module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Foundations for the Hierarchy of Heat Conduction Laws

This module supplies the spatial differential calculus, space-time Schwarz commutation,
memory-kernel theory, physical balance predicates, and concrete Fourier-mode witnesses
underlying the formalization of Dell'Oro and Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428`, Sections 1, 2, 4, and 6).

## Main declarations

* Spatial divergence and linearity: `HeatConduction.spatialDiv`, `HeatConduction.spatialDiv_def`,
  `HeatConduction.spatialDiv_apply`, `HeatConduction.spatialDiv_zero`,
  `HeatConduction.spatialDiv_const`, `HeatConduction.spatialDiv_add`,
  `HeatConduction.spatialDiv_sub`, `HeatConduction.spatialDiv_neg`,
  `HeatConduction.spatialDiv_const_smul`, `HeatConduction.spatialDiv_sum`,
  `HeatConduction.spatialDiv_congr_nhds`, `HeatConduction.spatialDiv_gradient`,
  `HeatConduction.gradient_add`, `HeatConduction.gradient_fun_add`,
  `HeatConduction.gradient_sub`, `HeatConduction.gradient_fun_sub`,
  `HeatConduction.gradient_neg`, `HeatConduction.gradient_fun_neg`,
  `HeatConduction.gradient_const_smul_real`, `HeatConduction.gradient_sum`,
  `HeatConduction.gradient_fun_sum`, `HeatConduction.laplacian_add`,
  `HeatConduction.laplacian_fun_add`, `HeatConduction.laplacian_sub`,
  `HeatConduction.laplacian_fun_sub`, `HeatConduction.laplacian_neg`,
  `HeatConduction.laplacian_fun_neg`, `HeatConduction.laplacian_const_smul`,
  `HeatConduction.laplacian_sum`, `HeatConduction.laplacian_fun_sum`.
* Space-time slice regularity and Schwarz commutation:
  `HeatConduction.differentiableAt_time_of_contDiffOn`,
  `HeatConduction.contDiffOn_time_slice`, `HeatConduction.contDiffOn_space_slice`,
  `HeatConduction.contDiffOn_space_iteratedDeriv`,
  `HeatConduction.contDiffOn_time_iteratedDeriv`,
  `HeatConduction.fderiv_deriv_time_comm`, `HeatConduction.fderiv_iteratedDeriv_time_comm`,
  `HeatConduction.gradient_iteratedDeriv_time_comm`,
  `HeatConduction.spatialDiv_iteratedDeriv_time_comm`,
  `HeatConduction.laplacian_iteratedDeriv_time_comm`.
* Memory kernels and integral differentiation:
  `HeatConduction.IsUnnormalizedMemoryKernel`, `HeatConduction.IsMemoryKernel`,
  `HeatConduction.IsUnnormalizedMemoryKernel.antitoneOn`,
  `HeatConduction.IsUnnormalizedMemoryKernel.tendsto_atTop_nhds_zero`,
  `HeatConduction.IsUnnormalizedMemoryKernel.smul_inv_integral`,
  `HeatConduction.expMemoryKernel`, `HeatConduction.isMemoryKernel_expMemoryKernel`,
  `HeatConduction.spatialDiv_integral_Ioi_gradient`,
  `HeatConduction.hasDerivAt_integral_Ioi_expMemoryKernel`.
* Physical balance and thermal-chain predicates:
  `HeatConduction.EnergyBalanceOn`, `HeatConduction.iteratedDeriv_energyBalanceOn`,
  `HeatConduction.IsThermalChainOn`, `HeatConduction.iteratedDeriv_thermalChain_step`,
  `HeatConduction.iteratedDeriv_thermalChain_order`,
  `HeatConduction.iteratedDeriv_thermalChain_add`.
* Non-degenerate Fourier witness:
  `HeatConduction.witnessThermalChain`, `HeatConduction.witnessHeatFlux`,
  `HeatConduction.contDiff_witnessThermalChain`, `HeatConduction.contDiff_witnessHeatFlux`,
  `HeatConduction.isThermalChainOn_witnessThermalChain`,
  `HeatConduction.energyBalanceOn_witnessThermalChain`,
  `HeatConduction.laplacian_witnessThermalChain_zero_ne_zero`.

## Source correspondence

* `main.tex`, Section 1: energy balance
  `\partial_t u + \mathrm{div}\, q = 0` (`HeatConduction.EnergyBalanceOn`) and thermal
  displacement / antiderivative chain `\partial_t u_n = u_{n-1}`
  (`HeatConduction.IsThermalChainOn`).
* Section 2.3 and Section 6: bounded convex summable memory kernels (`IsUnnormalizedMemoryKernel`)
  and normalized kernels of unitary total mass (`IsMemoryKernel`).
* Section 2.4: exponential memory kernel
  `HeatConduction.expMemoryKernel` and its time-derivative identity
  `HeatConduction.hasDerivAt_integral_Ioi_expMemoryKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Euclidean spatial divergence, gradient, and Laplacian linearity -/

section SpatialDiv

variable {N : ℕ}

/-- The spatial divergence of a vector field `q` on `ℝ^N` at `x`, defined as the trace of its
Fréchet derivative `fderiv ℝ q x`. -/
def spatialDiv (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ q x)

/-- Function-level unfolding of `spatialDiv`. -/
theorem spatialDiv_def (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    spatialDiv q = fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ q x) := by
  rfl

/-- Pointwise evaluation formula for `spatialDiv`. -/
theorem spatialDiv_apply (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv q x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ q x) := by
  rfl

/-- The divergence of the zero vector field vanishes identically. -/
@[simp]
theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x = 0 := by
  simp [spatialDiv_apply]

/-- The divergence of a constant vector field is zero. -/
@[simp]
theorem spatialDiv_const (c x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  simp [spatialDiv_apply]

/-- Additivity of `spatialDiv` at a point where both vector fields are differentiable. -/
theorem spatialDiv_add {q₁ q₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    spatialDiv (q₁ + q₂) x = spatialDiv q₁ x + spatialDiv q₂ x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, fderiv_add hq₁ hq₂,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Lambda-form additivity of `spatialDiv`. -/
theorem spatialDiv_fun_add {q₁ q₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    spatialDiv (fun y ↦ q₁ y + q₂ y) x = spatialDiv q₁ x + spatialDiv q₂ x :=
  spatialDiv_add hq₁ hq₂

/-- Subtractivity of `spatialDiv` at a point where both vector fields are differentiable. -/
theorem spatialDiv_sub {q₁ q₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    spatialDiv (q₁ - q₂) x = spatialDiv q₁ x - spatialDiv q₂ x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, fderiv_sub hq₁ hq₂,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Lambda-form subtractivity of `spatialDiv`. -/
theorem spatialDiv_fun_sub {q₁ q₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    spatialDiv (fun y ↦ q₁ y - q₂ y) x = spatialDiv q₁ x - spatialDiv q₂ x :=
  spatialDiv_sub hq₁ hq₂

/-- The divergence of a negated vector field is the negated divergence. -/
@[simp]
theorem spatialDiv_neg (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (-q) x = -spatialDiv q x := by
  rw [spatialDiv_apply, spatialDiv_apply, fderiv_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg]

/-- Lambda-form negation of `spatialDiv`. -/
@[simp]
theorem spatialDiv_fun_neg (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (fun y ↦ -q y) x = -spatialDiv q x :=
  spatialDiv_neg q x

/-- Homogeneity of `spatialDiv` under scalar multiplication by a real constant. -/
theorem spatialDiv_const_smul (c : ℝ)
    (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (c • q) x = c * spatialDiv q x := by
  rw [spatialDiv_apply, spatialDiv_apply, fderiv_const_smul_field, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Lambda-form homogeneity of `spatialDiv` under scalar multiplication by a real constant. -/
theorem spatialDiv_fun_const_smul (c : ℝ)
    (q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (fun y ↦ c • q y) x = c * spatialDiv q x :=
  spatialDiv_const_smul c q x

/-- Finite-sum linearity of `spatialDiv`. -/
theorem spatialDiv_sum {ι : Type*} (s : Finset ι)
    (q : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hq : ∀ i ∈ s, DifferentiableAt ℝ (q i) x) :
    spatialDiv (∑ i ∈ s, q i) x = ∑ i ∈ s, spatialDiv (q i) x := by
  simp_rw [spatialDiv_apply]
  rw [fderiv_sum hq, ContinuousLinearMap.toLinearMap_sum, map_sum]

/-- Lambda-form finite-sum linearity of `spatialDiv`. -/
theorem spatialDiv_fun_sum {ι : Type*} (s : Finset ι)
    (q : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hq : ∀ i ∈ s, DifferentiableAt ℝ (q i) x) :
    spatialDiv (fun y ↦ ∑ i ∈ s, q i y) x = ∑ i ∈ s, spatialDiv (q i) x := by
  rw [← Finset.sum_fn]
  exact spatialDiv_sum s q hq

/-- Local congruence of `spatialDiv` under equality on a neighborhood. -/
theorem spatialDiv_congr_nhds {q₁ q₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (h : q₁ =ᶠ[𝓝 x] q₂) :
    spatialDiv q₁ x = spatialDiv q₂ x := by
  rw [spatialDiv_apply, spatialDiv_apply, h.fderiv_eq]

/-- The divergence of the gradient equals the Laplacian on `EuclideanSpace ℝ (Fin N)`. -/
theorem spatialDiv_gradient (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialDiv (gradient f) x = Laplacian.laplacian f x := by
  rw [spatialDiv_apply, ← TauCeti.iteratedGradientChain_zero f,
    ← TauCeti.iteratedGradientChain_succ f 0,
    ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one]

end SpatialDiv

section GradientLaplacianLinearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Additivity of `gradient` at a point of differentiability. -/
theorem gradient_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f + g) x = gradient f x + gradient g x :=
  TauCeti.gradient_add hf hg

/-- Lambda-form additivity of `gradient`. -/
theorem gradient_fun_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x :=
  TauCeti.gradient_add hf hg

/-- Subtractivity of `gradient` at a point of differentiability. -/
theorem gradient_sub {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f - g) x = gradient f x - gradient g x :=
  TauCeti.gradient_sub hf hg

/-- Lambda-form subtractivity of `gradient`. -/
theorem gradient_fun_sub {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x :=
  TauCeti.gradient_sub hf hg

/-- Negation commutes with `gradient` unconditionally. -/
theorem gradient_neg (f : E → ℝ) (x : E) :
    gradient (-f) x = -gradient f x :=
  TauCeti.gradient_neg

/-- Lambda-form negation of `gradient`. -/
theorem gradient_fun_neg (f : E → ℝ) (x : E) :
    gradient (fun y ↦ -f y) x = -gradient f x :=
  TauCeti.gradient_neg

/-- Real scalar multiplication commutes with `gradient` for pointwise products `c * f y`. -/
theorem gradient_const_smul_real (c : ℝ) (f : E → ℝ) (x : E) :
    gradient (fun y ↦ c * f y) x = c • gradient f x := by
  have h : (fun y ↦ c * f y) = c • f := rfl
  rw [h, TauCeti.gradient_const_smul]
  simp

/-- Finite-sum linearity of `gradient`. -/
theorem gradient_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (∑ i ∈ s, f i) x = ∑ i ∈ s, gradient (f i) x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_sum, fderiv_sum hf]

/-- Lambda-form finite-sum linearity of `gradient`. -/
theorem gradient_fun_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  rw [← Finset.sum_fn]
  exact gradient_sum s f hf

end GradientLaplacianLinearity

section LaplacianLinearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Additivity of the Laplacian at a `C²` point. -/
theorem laplacian_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (f + g) x = Laplacian.laplacian f x + Laplacian.laplacian g x :=
  hf.laplacian_add hg

/-- Lambda-form additivity of the Laplacian. -/
theorem laplacian_fun_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y ↦ f y + g y) x =
      Laplacian.laplacian f x + Laplacian.laplacian g x :=
  hf.laplacian_add hg

/-- Subtractivity of the Laplacian at a `C²` point. -/
theorem laplacian_sub {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (f - g) x = Laplacian.laplacian f x - Laplacian.laplacian g x :=
  hf.laplacian_sub hg

/-- Lambda-form subtractivity of the Laplacian. -/
theorem laplacian_fun_sub {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y ↦ f y - g y) x =
      Laplacian.laplacian f x - Laplacian.laplacian g x :=
  hf.laplacian_sub hg

/-- Negation commutes with the Laplacian unconditionally. -/
theorem laplacian_neg (f : E → ℝ) (x : E) :
    Laplacian.laplacian (-f) x = -Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_neg, Pi.neg_apply]

/-- Lambda-form negation of the Laplacian. -/
theorem laplacian_fun_neg (f : E → ℝ) (x : E) :
    Laplacian.laplacian (fun y ↦ -f y) x = -Laplacian.laplacian f x :=
  laplacian_neg f x

/-- Scalar multiplication by a real constant commutes with the Laplacian unconditionally. -/
theorem laplacian_const_smul (c : ℝ) (f : E → ℝ) (x : E) :
    Laplacian.laplacian (fun y ↦ c * f y) x = c * Laplacian.laplacian f x := by
  have h0 : (fun y ↦ c * f y) = c • f := rfl
  have h1 : fderiv ℝ (c • f) = c • fderiv ℝ f := fderiv_const_smul_field c
  have h2 : fderiv ℝ (c • fderiv ℝ f) = c • fderiv ℝ (fderiv ℝ f) :=
    fderiv_const_smul_field (𝕜 := ℝ) (F := E →L[ℝ] ℝ) (f := fderiv ℝ f) c
  rw [h0, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h1, h2,
    Pi.smul_apply, map_smul, smul_eq_mul]

/-- Finite-sum linearity of the Laplacian at a `C²` point. -/
theorem laplacian_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (∑ i ∈ s, f i) x = ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (0 : E → ℝ) = fun _ ↦ 0 := rfl
    rw [hz, InnerProductSpace.laplacian_const, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    have hsum : ContDiffAt ℝ 2 (∑ i ∈ s, f i) x := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum hf.2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laplacian_add hf.1 hsum, ih hf.2]

/-- Lambda-form finite-sum linearity of the Laplacian at a `C²` point. -/
theorem laplacian_fun_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  rw [← Finset.sum_fn]
  exact laplacian_sum s f hf

end LaplacianLinearity

/-! ### 2. Space-time slice regularity and Schwarz commutation -/

section SpaceTimeCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every fixed-space slice of a `C^m` function (`1 ≤ m`) on an open product `Ω ×ˢ I` is
time-differentiable at each `(x, t) ∈ Ω ×ˢ I`. -/
theorem differentiableAt_time_of_contDiffOn {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {m : WithTop ℕ∞} (hm : 1 ≤ m)
    {f : E → ℝ → F} (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I))
    {x : E} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    DifferentiableAt ℝ (f x) t := by
  have hAt : ContDiffAt ℝ 1 (Function.uncurry f) (x, t) :=
    (hf.contDiffAt ((hΩ.prod hI).mem_nhds ⟨hx, ht⟩)).of_le hm
  exact (hAt.differentiableAt one_ne_zero).comp t
    ((differentiableAt_const x).prodMk differentiableAt_id)

/-- Each fixed-space slice `f x` of a `C^m` function on `Ω ×ˢ I` is `C^m` on `I`. -/
theorem contDiffOn_time_slice {Ω : Set E} {I : Set ℝ} {m : WithTop ℕ∞}
    {f : E → ℝ → F} (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I))
    {x : E} (hx : x ∈ Ω) :
    ContDiffOn ℝ m (f x) I :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦ ⟨hx, ht⟩

/-- Each fixed-time slice `fun y ↦ f y t` of a `C^m` function on `Ω ×ˢ I` is `C^m` on `Ω`. -/
theorem contDiffOn_space_slice {Ω : Set E} {I : Set ℝ} {m : WithTop ℕ∞}
    {f : E → ℝ → F} (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ m (fun y ↦ f y t) Ω :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ ⟨hy, ht⟩

/-- Joint space-time regularity of the `k`-th time derivative `fun (x, t) ↦ ∂_t^k f x t` on an
open product `Ω ×ˢ I`. -/
theorem contDiffOn_uncurry_iteratedDeriv {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {m n : WithTop ℕ∞} {k : ℕ}
    (hmn : n + k ≤ m) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I)) :
    ContDiffOn ℝ n (fun p : E × ℝ ↦ iteratedDeriv k (f p.1) p.2) (Ω ×ˢ I) := by
  induction k generalizing n with
  | zero =>
    simpa only [iteratedDeriv_zero, Function.uncurry_def] using
      hf.of_le ((le_self_add : n ≤ n + (0 : ℕ)).trans hmn)
  | succ k ih =>
    have hmn' : (n + 1) + k ≤ m := by
      calc (n + 1) + k = n + ((k + 1 : ℕ) : WithTop ℕ∞) := by
            push_cast
            ring
        _ ≤ m := hmn
    have hg : ContDiffOn ℝ (n + 1)
        (fun p : E × ℝ ↦ iteratedDeriv k (f p.1) p.2) (Ω ×ˢ I) := ih hmn'
    have hD : ContDiffOn ℝ n
        (fun p : E × ℝ ↦ fderiv ℝ (fun q : E × ℝ ↦ iteratedDeriv k (f q.1) q.2) p (0, 1))
        (Ω ×ˢ I) :=
      (hg.fderiv_of_isOpen (hΩ.prod hI) le_rfl).clm_apply contDiffOn_const
    refine hD.congr fun p hp ↦ ?_
    rcases p with ⟨y, s⟩
    have hpDiff : DifferentiableAt ℝ (fun q : E × ℝ ↦ iteratedDeriv k (f q.1) q.2) (y, s) :=
      ((hg.contDiffAt ((hΩ.prod hI).mem_nhds hp)).of_le
        (le_add_self : (1 : WithTop ℕ∞) ≤ n + 1)).differentiableAt one_ne_zero
    have hder : HasDerivAt (iteratedDeriv k (f y))
        (fderiv ℝ (fun q : E × ℝ ↦ iteratedDeriv k (f q.1) q.2) (y, s) (0, 1)) s := by
      simpa [Function.comp_def] using (hpDiff.hasFDerivAt.comp s
        ((hasFDerivAt_const y s).prodMk (hasFDerivAt_id s))).hasDerivAt
    rw [iteratedDeriv_succ, hder.deriv]

/-- For a `C^m` space-time function on open `Ω ×ˢ I`, each fixed-time slice of `∂_t^k f` is
`C^n` on `Ω` whenever `n + k ≤ m`. -/
theorem contDiffOn_space_iteratedDeriv {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {m n : WithTop ℕ∞} {k : ℕ}
    (hmn : n + k ≤ m) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ n (fun y ↦ iteratedDeriv k (f y) t) Ω :=
  contDiffOn_space_slice
    (f := fun y s ↦ iteratedDeriv k (f y) s) (contDiffOn_uncurry_iteratedDeriv hΩ hI hmn hf) ht

/-- For a `C^m` space-time function on open `Ω ×ˢ I`, each fixed-space slice of `∂_t^k f` is
`C^n` on `I` whenever `n + k ≤ m`. -/
theorem contDiffOn_time_iteratedDeriv {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {m n : WithTop ℕ∞} {k : ℕ}
    (hmn : n + k ≤ m) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ m (Function.uncurry f) (Ω ×ˢ I))
    {x : E} (hx : x ∈ Ω) :
    ContDiffOn ℝ n (iteratedDeriv k (f x)) I :=
  contDiffOn_time_slice
    (f := fun y s ↦ iteratedDeriv k (f y) s) (contDiffOn_uncurry_iteratedDeriv hΩ hI hmn hf) hx

private lemma contDiffOn_uncurry_fderiv_space {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ} {f : E → ℝ → F}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry f) (Ω ×ˢ I)) :
    ContDiffOn ℝ k (Function.uncurry fun y s ↦ fderiv ℝ (fun z ↦ f z s) y) (Ω ×ˢ I) := by
  let pre : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.inl ℝ E ℝ).precomp F
  have hcd : ContDiffOn ℝ k (pre ∘ fderiv ℝ (Function.uncurry f)) (Ω ×ˢ I) :=
    pre.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen (hΩ.prod hI) (by norm_cast))
  refine hcd.congr fun p hp ↦ ?_
  rcases p with ⟨y, s⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (y, s) :=
    ((hf.contDiffAt ((hΩ.prod hI).mem_nhds hp)).of_le
      (by exact_mod_cast Nat.succ_pos k)).differentiableAt one_ne_zero
  ext v
  have h1 := (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)).fderiv
  simpa [pre, Function.comp_def] using congrArg (fun T : E →L[ℝ] F ↦ T v) h1

/-- Spatial Fréchet differentiation commutes with the first time derivative on an open product
`Ω ×ˢ I` for `C²` maps. -/
theorem fderiv_deriv_time_comm {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ω ×ˢ I))
    {x : E} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    fderiv ℝ (fun y ↦ deriv (f y) t) x = deriv (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) t := by
  let G : ℝ × E → F := fun p ↦ f p.2 p.1
  have hG : ContDiffOn ℝ 2 G (I ×ˢ Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hGAt : ContDiffAt ℝ (minSmoothness ℝ 2) G (t, x) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact hG.contDiffAt ((hI.prod hΩ).mem_nhds ⟨ht, hx⟩)
  have hhas : HasDerivAt (spatialFDeriv (𝕜 := ℝ) G x) (fderiv ℝ (timeFDeriv G t) x) t :=
    hasDerivAt_spatialFDeriv hGAt
  have hG2 : ContDiffAt ℝ 2 G (t, x) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using hGAt
  have htime : (fun y ↦ deriv (f y) t) =ᶠ[𝓝 x] timeFDeriv G t :=
    (hG2.of_le (by norm_num)).deriv_parameterCurve_eventuallyEq_timeFDeriv
  have hnear : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ G (s, x) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      (((hG2.of_le (by norm_num)).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero)
  have hspace : (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) =ᶠ[𝓝 t] spatialFDeriv (𝕜 := ℝ) G x := by
    filter_upwards [hnear] with s hs
    exact fderiv_timeSlice hs
  rw [htime.fderiv_eq, hspace.deriv_eq, hhas.deriv]

/-- Spatial Fréchet differentiation commutes with the `k`-th time derivative on an open product
`Ω ×ˢ I` for `C^(k+1)` maps. -/
theorem fderiv_iteratedDeriv_time_comm {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ} {f : E → ℝ → F}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry f) (Ω ×ˢ I))
    {x : E} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    fderiv ℝ (fun y ↦ iteratedDeriv k (f y) t) x =
      iteratedDeriv k (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) t := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let g : E → ℝ → F := fun y s ↦ deriv (f y) s
    have hg : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry g) (Ω ×ˢ I) := by
      have hcd := contDiffOn_uncurry_iteratedDeriv hΩ hI (m := ((k + 2 : ℕ) : WithTop ℕ∞))
        (n := ((k + 1 : ℕ) : WithTop ℕ∞)) (k := 1) (by norm_cast)
        (hf.of_le (by norm_cast))
      simpa only [g, Function.uncurry_def, iteratedDeriv_one] using hcd
    have hcomm := ih hg
    have h2 : ContDiffOn ℝ 2 (Function.uncurry f) (Ω ×ˢ I) :=
      hf.of_le (by norm_cast; omega)
    have hslice : (fun s ↦ fderiv ℝ (fun y ↦ g y s) x) =ᶠ[𝓝 t]
        (fun s ↦ deriv (fun r ↦ fderiv ℝ (fun y ↦ f y r) x) s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact fderiv_deriv_time_comm hΩ hI h2 hx hs
    calc
      fderiv ℝ (fun y ↦ iteratedDeriv (k + 1) (f y) t) x
          = fderiv ℝ (fun y ↦ iteratedDeriv k (g y) t) x := by
            simp only [iteratedDeriv_succ', g]
      _ = iteratedDeriv k (fun s ↦ fderiv ℝ (fun y ↦ g y s) x) t := hcomm
      _ = iteratedDeriv k (fun s ↦ deriv (fun r ↦ fderiv ℝ (fun y ↦ f y r) x) s) t :=
            hslice.iteratedDeriv_eq k
      _ = iteratedDeriv (k + 1) (fun r ↦ fderiv ℝ (fun y ↦ f y r) x) t := by
            rw [← iteratedDeriv_succ']

end SpaceTimeCalculus

section SpaceTimeOperators

/-- The spatial gradient commutes with the `k`-th time derivative on an open product `Ω ×ˢ I`
for `C^(k+1)` scalar maps. -/
theorem gradient_iteratedDeriv_time_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ} {f : E → ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry f) (Ω ×ˢ I))
    {x : E} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    gradient (fun y ↦ iteratedDeriv k (f y) t) x =
      iteratedDeriv k (fun s ↦ gradient (fun y ↦ f y s) x) t := by
  let e : StrongDual ℝ E ≃L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hfun : (fun s ↦ gradient (fun y ↦ f y s) x) =
      e ∘ (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) := by
    ext s
    rfl
  rw [gradient, fderiv_iteratedDeriv_time_comm hΩ hI hf hx ht, hfun]
  conv_rhs => rw [iteratedDeriv, e.iteratedFDeriv_comp_left]
  rw [iteratedDeriv]
  rfl

/-- The spatial divergence commutes with the `k`-th time derivative on an open product `Ω ×ˢ I`
for `C^(k+1)` vector fields. -/
theorem spatialDiv_iteratedDeriv_time_comm {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {I : Set ℝ} (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hq : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    spatialDiv (fun y ↦ iteratedDeriv k (q y) t) x =
      iteratedDeriv k (fun s ↦ spatialDiv (fun y ↦ q y s) x) t := by
  let L := TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))
  have hφ : ContDiffOn ℝ k (fun s ↦ fderiv ℝ (fun y ↦ q y s) x) I :=
    contDiffOn_time_slice (contDiffOn_uncurry_fderiv_space hΩ hI hq) hx
  have hcomp : L ∘ (fun s ↦ fderiv ℝ (fun y ↦ q y s) x) =
      fun s ↦ spatialDiv (fun y ↦ q y s) x := by
    ext s
    simp [L, spatialDiv_apply]
  rw [spatialDiv_apply, fderiv_iteratedDeriv_time_comm hΩ hI hq hx ht, ← TauCeti.traceCLM_apply,
    ← hcomp, iteratedDeriv, iteratedDeriv,
    L.iteratedFDeriv_comp_left (hφ.contDiffAt (hI.mem_nhds ht)) le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe]
  rfl

/-- The spatial Laplacian commutes with the `k`-th time derivative on an open product `Ω ×ˢ I`
for `C^(k+2)` scalar maps. -/
theorem laplacian_iteratedDeriv_time_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ} {u : E → ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 2 : ℕ) (Function.uncurry u) (Ω ×ˢ I))
    {x : E} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    Laplacian.laplacian (fun y ↦ iteratedDeriv k (u y) t) x =
      iteratedDeriv k (fun s ↦ Laplacian.laplacian (fun y ↦ u y s) x) t := by
  have hu1 : ContDiffOn ℝ (k + 1 : ℕ)
      (Function.uncurry fun y s ↦ fderiv ℝ (fun z ↦ u z s) y) (Ω ×ˢ I) :=
    contDiffOn_uncurry_fderiv_space hΩ hI (hu.of_le (by norm_cast))
  have hu2 : ContDiffOn ℝ k
      (fun s ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z s) y) x) I :=
    contDiffOn_time_slice (contDiffOn_uncurry_fderiv_space hΩ hI hu1) hx
  have hslice : (fun y ↦ fderiv ℝ (fun z ↦ iteratedDeriv k (u z) t) y) =ᶠ[𝓝 x]
      (fun y ↦ iteratedDeriv k (fun s ↦ fderiv ℝ (fun z ↦ u z s) y) t) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact fderiv_iteratedDeriv_time_comm hΩ hI (hu.of_le (by norm_cast; omega)) hy ht
  have hcomm2 :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ iteratedDeriv k (u z) t) y) x =
        iteratedDeriv k (fun s ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z s) y) x) t := by
    rw [hslice.fderiv_eq, fderiv_iteratedDeriv_time_comm hΩ hI hu1 hx ht]
  have hcomp : (TauCeti.traceL (E := E) (F := ℝ)) ∘
      (fun s ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z s) y) x) =
      fun s ↦ Laplacian.laplacian (fun y ↦ u y s) x := by
    ext s
    exact (TauCeti.laplacian_eq_traceL (fun y ↦ u y s) x).symm
  rw [TauCeti.laplacian_eq_traceL, hcomm2, ← hcomp, iteratedDeriv, iteratedDeriv,
    (TauCeti.traceL (E := E) (F := ℝ)).iteratedFDeriv_comp_left
      (hu2.contDiffAt (hI.mem_nhds ht)) le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe]
  rfl

end SpaceTimeOperators

/-! ### 3. Memory kernels and differentiation under memory integrals -/

section MemoryKernel

/-- An unnormalized memory kernel is a nonnegative, bounded-above, convex, `L¹(0, ∞)` function
on `[0, ∞)` (Section 2.3 and Section 6). -/
def IsUnnormalizedMemoryKernel (g : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) ∧
    BddAbove (g '' Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) g ∧
    MeasureTheory.IntegrableOn g (Set.Ioi 0)

/-- Characterization of `IsUnnormalizedMemoryKernel`. -/
@[simp, grind =]
theorem isUnnormalizedMemoryKernel_iff {g : ℝ → ℝ} :
    IsUnnormalizedMemoryKernel g ↔
      (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) ∧
        BddAbove (g '' Set.Ici 0) ∧
        ConvexOn ℝ (Set.Ici 0) g ∧
        MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
  Iff.rfl

/-- A normalized memory kernel is an unnormalized memory kernel with total mass `1` on `(0, ∞)`
(Section 2.3). -/
def IsMemoryKernel (g : ℝ → ℝ) : Prop :=
  IsUnnormalizedMemoryKernel g ∧ ∫ s in Set.Ioi 0, g s = 1

/-- Characterization of `IsMemoryKernel`. -/
@[simp, grind =]
theorem isMemoryKernel_iff {g : ℝ → ℝ} :
    IsMemoryKernel g ↔ IsUnnormalizedMemoryKernel g ∧ ∫ s in Set.Ioi 0, g s = 1 :=
  Iff.rfl

namespace IsUnnormalizedMemoryKernel

variable {g : ℝ → ℝ}

/-- Nonnegativity on `[0, ∞)` of an unnormalized memory kernel. -/
theorem nonneg (hg : IsUnnormalizedMemoryKernel g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s :=
  hg.1 s hs

/-- Upper boundedness on `[0, ∞)` of an unnormalized memory kernel. -/
theorem bddAbove (hg : IsUnnormalizedMemoryKernel g) : BddAbove (g '' Set.Ici 0) :=
  hg.2.1

/-- Convexity on `[0, ∞)` of an unnormalized memory kernel. -/
theorem convexOn (hg : IsUnnormalizedMemoryKernel g) : ConvexOn ℝ (Set.Ici 0) g :=
  hg.2.2.1

/-- Integrability on `(0, ∞)` of an unnormalized memory kernel. -/
theorem integrableOn (hg : IsUnnormalizedMemoryKernel g) :
    MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
  hg.2.2.2

/-- Every bounded convex function on `[0, ∞)` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn (hg : IsUnnormalizedMemoryKernel g) : AntitoneOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_contra hnot
  have hgt : g x < g y := lt_of_not_ge hnot
  obtain ⟨M, hM⟩ := hg.bddAbove
  set m : ℝ := (g y - g x) / (y - x)
  have hm : 0 < m := div_pos (sub_pos.2 hgt) (sub_pos.2 hlt)
  set z : ℝ := y + (|M - g y| + 1) / m
  have hyz : y < z := lt_add_of_pos_right y (by positivity)
  have hz : z ∈ Set.Ici (0 : ℝ) := le_trans hy hyz.le
  have hslope := hg.convexOn.slope_mono_adjacent hx hz hlt hyz
  have hgz : g y + m * (z - y) ≤ g z := by
    have := (le_div_iff₀ (sub_pos.2 hyz)).1 hslope
    linarith
  have hval : m * (z - y) = |M - g y| + 1 := by
    simp only [z, add_sub_cancel_left]
    field_simp
  have hgtM : M < g z := by
    have h1 := le_abs_self (M - g y)
    linarith
  exact (not_le_of_gt hgtM) (hM ⟨z, hz, rfl⟩)

/-- Every unnormalized memory kernel tends to `0` at `+∞`. -/
theorem tendsto_atTop_nhds_zero (hg : IsUnnormalizedMemoryKernel g) :
    Tendsto g atTop (𝓝 0) := by
  have hbdd : BddBelow (g '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hg.nonneg hs⟩
  have hne : (g '' Set.Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
  set L : ℝ := sInf (g '' Set.Ici 0)
  have hL0 : 0 ≤ L := le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact hg.nonneg hs)
  have hL_le : ∀ s ∈ Set.Ici (0 : ℝ), L ≤ g s := fun s hs ↦ csInf_le hbdd ⟨s, hs, rfl⟩
  have hL_eq : L = 0 := by
    by_contra hLne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
    set R : ℝ := ((∫ s in Set.Ioi 0, g s) + 1) / L
    have hint_nonneg : 0 ≤ ∫ s in Set.Ioi 0, g s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hg.nonneg hs.le
    have hR : 0 < R := div_pos (by linarith) hLpos
    have hRL : R * L ≤ ∫ s in Set.Ioi 0, g s := by
      have h1 : ∫ _ in Set.Ioc 0 R, L = R * L := by
        simp [Real.volume_real_Ioc_of_le hR.le]
      have h2 : ∫ _ in Set.Ioc 0 R, L ≤ ∫ s in Set.Ioc 0 R, g s :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hg.integrableOn.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
          fun s hs ↦ hL_le s hs.1.le
      have h3 : ∫ s in Set.Ioc 0 R, g s ≤ ∫ s in Set.Ioi 0, g s :=
        setIntegral_mono_set hg.integrableOn
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hg.nonneg hs.le)
          Set.Ioc_subset_Ioi_self.eventuallySubset
      linarith
    have hRL_eq : R * L = (∫ s in Set.Ioi 0, g s) + 1 := by
      simp only [R]
      field_simp
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinf : sInf (g '' Set.Ici 0) < ε := by
    change L < ε
    rwa [hL_eq]
  obtain ⟨y, ⟨s₀, hs₀, rfl⟩, hy⟩ := (csInf_lt_iff hbdd hne).1 hinf
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hs_nonneg : 0 ≤ s := le_trans hs₀ hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg hs_nonneg)]
  exact (hg.antitoneOn hs₀ hs_nonneg hs).trans_lt hy

/-- Rescaling an unnormalized memory kernel with strictly positive total mass by the inverse of
its integral produces a normalized memory kernel. -/
theorem smul_inv_integral (hg : IsUnnormalizedMemoryKernel g)
    (hpos : 0 < ∫ s in Set.Ioi 0, g s) :
    IsMemoryKernel ((∫ s in Set.Ioi 0, g s)⁻¹ • g) := by
  set c : ℝ := (∫ s in Set.Ioi 0, g s)⁻¹
  have hc0 : 0 ≤ c := inv_nonneg.2 hpos.le
  refine ⟨⟨fun s hs ↦ mul_nonneg hc0 (hg.nonneg hs), ?_, ?_, hg.integrableOn.smul c⟩, ?_⟩
  · obtain ⟨M, hM⟩ := hg.bddAbove
    refine ⟨c * M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨s, hs, rfl⟩) hc0
  · exact hg.convexOn.smul hc0
  · change ∫ s in Set.Ioi 0, c * g s = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

end IsUnnormalizedMemoryKernel

namespace IsMemoryKernel

variable {g : ℝ → ℝ}

/-- Every normalized memory kernel is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn (hg : IsMemoryKernel g) : AntitoneOn g (Set.Ici 0) :=
  hg.1.antitoneOn

/-- Every normalized memory kernel tends to `0` at `+∞`. -/
theorem tendsto_atTop_nhds_zero (hg : IsMemoryKernel g) : Tendsto g atTop (𝓝 0) :=
  hg.1.tendsto_atTop_nhds_zero

end IsMemoryKernel

/-- The exponential memory kernel `g(s) = ε⁻¹ exp (-s / ε)` for `ε > 0` (`\eqref{gexp}`). -/
def expMemoryKernel (ε s : ℝ) : ℝ :=
  ε⁻¹ * Real.exp (-s / ε)

/-- Function-level unfolding of `expMemoryKernel`. -/
theorem expMemoryKernel_def (ε : ℝ) :
    expMemoryKernel ε = fun s ↦ ε⁻¹ * Real.exp (-s / ε) := by
  rfl

/-- Pointwise evaluation formula for `expMemoryKernel`. -/
@[simp]
theorem expMemoryKernel_apply (ε s : ℝ) :
    expMemoryKernel ε s = ε⁻¹ * Real.exp (-s / ε) := by
  rfl

/-- For every `ε > 0`, `expMemoryKernel ε` is a normalized memory kernel. -/
theorem isMemoryKernel_expMemoryKernel {ε : ℝ} (hε : 0 < ε) :
    IsMemoryKernel (expMemoryKernel ε) := by
  have hexp_eq : ∀ s, expMemoryKernel ε s = ε⁻¹ * Real.exp ((-ε⁻¹) * s) := fun s ↦ by
    rw [expMemoryKernel_apply, neg_div, div_eq_inv_mul, neg_mul]
  have hint_exp : IntegrableOn (fun s ↦ Real.exp ((-ε⁻¹) * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hε)) 0
  have hint : IntegrableOn (expMemoryKernel ε) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun s ↦ ε⁻¹ * Real.exp ((-ε⁻¹) * s)) (Set.Ioi 0) :=
      hint_exp.const_mul ε⁻¹
    exact h1.congr_fun (fun s _ ↦ (hexp_eq s).symm) measurableSet_Ioi
  have hmass : ∫ s in Set.Ioi 0, expMemoryKernel ε s = 1 := by
    have hm : ∫ s in Set.Ioi 0, Real.exp ((-ε⁻¹) * s) = ε := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hε)) 0]
      simp
    calc
      ∫ s in Set.Ioi 0, expMemoryKernel ε s
          = ε⁻¹ * ∫ s in Set.Ioi 0, Real.exp ((-ε⁻¹) * s) := by
            simp_rw [hexp_eq]
            exact integral_const_mul _ _
      _ = ε⁻¹ * ε := by rw [hm]
      _ = 1 := inv_mul_cancel₀ hε.ne'
  refine ⟨⟨fun s _ ↦ ?_, ?_, ?_, hint⟩, hmass⟩
  · rw [expMemoryKernel_apply]
    exact mul_nonneg (inv_nonneg.2 hε.le) (Real.exp_pos _).le
  · refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [expMemoryKernel_apply]
    have hlexp : Real.exp (-s / ε) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs) hε.le
    exact mul_le_of_le_one_right (inv_pos.2 hε).le hlexp
  · have hlin : ConvexOn ℝ Set.univ (fun s : ℝ ↦ Real.exp (-s / ε)) := by
      let L : ℝ →ₗ[ℝ] ℝ := (-ε⁻¹) • LinearMap.id
      have hconv := convexOn_exp.comp_linearMap L
      rw [Set.preimage_univ] at hconv
      refine hconv.congr fun s _ ↦ ?_
      simp [L, div_eq_inv_mul]
    have hconv_exp : ConvexOn ℝ (Set.Ici 0) (expMemoryKernel ε) := by
      refine ((hlin.smul (inv_pos.2 hε).le).subset (Set.subset_univ _) (convex_Ici 0)).congr
        fun s _ ↦ ?_
      simp [expMemoryKernel_apply]
    exact hconv_exp

/-- Spatial divergence commutes with the memory integral of spatial gradients under dominated
bounds on the Hessian. -/
theorem spatialDiv_integral_Ioi_gradient {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ u z (t - s)) U)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) y) (volume.restrict (Set.Ioi 0)))
    (hint : IntegrableOn (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) x) (Set.Ioi 0))
    (hmeas' : AEStronglyMeasurable
      (fun s ↦ g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ U,
      ‖g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) y‖ ≤ bound s) :
    spatialDiv (fun y ↦ ∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y) x =
      ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun z ↦ u z (t - s)) x := by
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ U,
      HasFDerivAt (fun z ↦ g s • gradient (fun w ↦ u w (t - s)) z)
        (g s • fderiv ℝ (gradient (fun w ↦ u w (t - s))) y) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
    have hgrad : DifferentiableAt ℝ (gradient (fun w ↦ u w (t - s))) y :=
      (((hu s hs).contDiffAt (hU.mem_nhds hy)).gradient_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
    exact hgrad.hasFDerivAt.const_smul (g s)
  have hFDeriv : HasFDerivAt
      (fun y ↦ ∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y)
      (∫ s in Set.Ioi 0, g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx) hmeas hint hmeas' hbound
      hbound_int hdiff
  have hint' : IntegrableOn (fun s ↦ g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x)
      (Set.Ioi 0) :=
    hbound_int.mono' hmeas' (hbound.mono fun _ hs ↦ hs x hx)
  let trCLM := TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))
  rw [spatialDiv_apply, hFDeriv.fderiv, ← TauCeti.traceCLM_apply]
  change trCLM (∫ s in Set.Ioi 0, g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x) = _
  rw [← trCLM.integral_comp_comm hint']
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [trCLM, TauCeti.traceCLM_apply, map_smul, smul_eq_mul, ← spatialDiv_apply,
    spatialDiv_gradient]

/-- Time-differentiation identity for exponential-memory convolution integrals (`\eqref{dercon}`):
`d/dt ∫₀^∞ (1/ε) e^{-s/ε} φ(t - s) ds = (1/ε) φ(t) - (1/ε) ∫₀^∞ (1/ε) e^{-s/ε} φ(t - s) ds`. -/
theorem hasDerivAt_integral_Ioi_expMemoryKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {φ : ℝ → E} {t₀ : ℝ}
    (hcont : ContinuousAt φ t₀)
    (hint : ∀ᶠ t in 𝓝 t₀,
      IntegrableOn (fun s ↦ expMemoryKernel ε s • φ (t - s)) (Set.Ioi 0)) :
    HasDerivAt (fun τ ↦ ∫ s in Set.Ioi 0, expMemoryKernel ε s • φ (τ - s))
      (ε⁻¹ • φ t₀ - ε⁻¹ • ∫ s in Set.Ioi 0, expMemoryKernel ε s • φ (t₀ - s)) t₀ := by
  let ψ : ℝ → E := fun r ↦ Real.exp (r / ε) • φ r
  have hsub_meas (τ : ℝ) : MeasurableEmbedding (fun s : ℝ ↦ τ - s) := by
    have he : ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft τ) : ℝ → ℝ) = fun s ↦ τ - s := by
      ext s
      simp [sub_eq_add_neg]
    rw [← he]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft τ)).measurableEmbedding
  have hsub_pre (τ : ℝ) : (fun s : ℝ ↦ τ - s) ⁻¹' Set.Iio τ = Set.Ioi 0 := by
    ext s
    simp
  have hrewrite (τ : ℝ) :
      (fun s ↦ expMemoryKernel ε s • φ (τ - s)) =
        (ε⁻¹ * Real.exp (-τ / ε)) • fun s ↦ ψ (τ - s) := by
    ext s
    simp only [expMemoryKernel_apply, ψ, Pi.smul_apply, smul_smul]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_iff (τ : ℝ) :
      IntegrableOn (fun s ↦ expMemoryKernel ε s • φ (τ - s)) (Set.Ioi 0) ↔
        IntegrableOn ψ (Set.Iic τ) := by
    have hcoeff : ε⁻¹ * Real.exp (-τ / ε) ≠ 0 := by positivity
    rw [IntegrableOn, hrewrite τ, integrable_smul_iff (f := fun s ↦ ψ (τ - s)) hcoeff,
      integrableOn_Iic_iff_integrableOn_Iio]
    change IntegrableOn (fun s ↦ ψ (τ - s)) (Set.Ioi 0) ↔ IntegrableOn ψ (Set.Iio τ)
    rw [← hsub_pre τ]
    exact (volume.measurePreserving_sub_left τ).integrableOn_comp_preimage
      (hsub_meas τ) (f := ψ) (s := Set.Iio τ)
  have hint_eq (τ : ℝ) :
      (∫ s in Set.Ioi 0, expMemoryKernel ε s • φ (τ - s)) =
        (ε⁻¹ * Real.exp (-τ / ε)) • ∫ r in Set.Iic τ, ψ r := by
    rw [hrewrite τ, Pi.smul_def, integral_smul, ← hsub_pre τ,
      (volume.measurePreserving_sub_left τ).setIntegral_preimage_emb (hsub_meas τ) ψ (Set.Iio τ),
      ← integral_Iic_eq_integral_Iio]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hint
  set T : ℝ := t₀ + δ / 2
  have ht₀T : t₀ < T := lt_add_of_pos_right t₀ (half_pos hδ)
  have hT_mem : dist T t₀ < δ := by
    rw [Real.dist_eq]
    simp only [T, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hintT : IntegrableOn ψ (Set.Iic T) := (hint_iff T).mp (hball hT_mem)
  have hint_t₀ : IntegrableOn ψ (Set.Iic t₀) :=
    hintT.mono_set (Set.Iic_subset_Iic.2 ht₀T.le)
  have hc_deriv : HasDerivAt (fun τ : ℝ ↦ ε⁻¹ * Real.exp (-τ / ε))
      (-(ε⁻¹ * (ε⁻¹ * Real.exp (-t₀ / ε)))) t₀ := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -τ / ε) (-ε⁻¹) t₀ := by
      simpa [neg_div, div_eq_inv_mul] using (hasDerivAt_id t₀).neg.div_const ε
    convert hlin.exp.const_mul ε⁻¹ using 1
    ring
  have hψ_cont : ContinuousAt ψ t₀ :=
    (Real.continuous_exp.comp (continuous_id.div_const ε)).continuousAt.smul hcont
  have hψ_meas : StronglyMeasurableAtFilter ψ (𝓝 t₀) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hintT.mono_set Set.Iio_subset_Iic_self).aestronglyMeasurable (Iio_mem_nhds ht₀T)
  have hFTC : HasDerivAt (fun τ ↦ (∫ r in Set.Iic t₀, ψ r) + ∫ r in t₀..τ, ψ r) (ψ t₀) t₀ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hψ_meas
      hψ_cont).const_add (∫ r in Set.Iic t₀, ψ r)
  have hprod := hc_deriv.smul hFTC
  have hev : (fun τ ↦ ∫ s in Set.Ioi 0, expMemoryKernel ε s • φ (τ - s)) =ᶠ[𝓝 t₀]
      fun τ ↦ (ε⁻¹ * Real.exp (-τ / ε)) • ((∫ r in Set.Iic t₀, ψ r) + ∫ r in t₀..τ, ψ r) := by
    filter_upwards [Iio_mem_nhds ht₀T] with τ hτ
    have hint_τ : IntegrableOn ψ (Set.Iic τ) := hintT.mono_set (Set.Iic_subset_Iic.2 hτ.le)
    rw [hint_eq τ, ← intervalIntegral.integral_Iic_sub_Iic hint_t₀ hint_τ, add_sub_cancel]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [intervalIntegral.integral_same, add_zero, hint_eq t₀]
  have h1 : (-(ε⁻¹ * (ε⁻¹ * Real.exp (-t₀ / ε)))) • ∫ r in Set.Iic t₀, ψ r =
      -(ε⁻¹ • ((ε⁻¹ * Real.exp (-t₀ / ε)) • ∫ r in Set.Iic t₀, ψ r)) := by
    rw [neg_smul, smul_smul]
  have h2 : (ε⁻¹ * Real.exp (-t₀ / ε)) • ψ t₀ = ε⁻¹ • φ t₀ := by
    simp only [ψ, smul_smul]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have harg : -t₀ / ε + t₀ / ε = 0 := by ring
    rw [harg, Real.exp_zero, mul_one]
  rw [h1, h2, sub_eq_add_neg]

end MemoryKernel

/-! ### 4. Physical evolution predicates -/

section PhysicalPredicates

/-- The energy balance equation `\partial_t u + \mathrm{div}\, q = 0` (`\eqref{BASE}`) holding
on `Ω ×ˢ I`. -/
def EnergyBalanceOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t + spatialDiv (fun y ↦ q y t) x = 0

/-- Characterization of `EnergyBalanceOn`. -/
@[simp, grind =]
theorem energyBalanceOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    EnergyBalanceOn Ω I u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t + spatialDiv (fun y ↦ q y t) x = 0 :=
  Iff.rfl

/-- Applying `k` time derivatives to the energy balance equation `\eqref{BASE}` yields
`\partial_t^{k+1} u + \mathrm{div}(\partial_t^k q) = 0` on open `Ω ×ˢ I`. -/
theorem iteratedDeriv_energyBalanceOn {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I u q)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    iteratedDeriv (k + 1) (u x) t + spatialDiv (fun y ↦ iteratedDeriv k (q y) t) x = 0 := by
  have hu_t : ContDiffAt ℝ k (deriv (u x)) t := by
    have hcd : ContDiffOn ℝ k (deriv (u x)) I := by
      simpa only [iteratedDeriv_one] using
        contDiffOn_time_iteratedDeriv hΩ hI (m := ((k + 1 : ℕ) : WithTop ℕ∞))
          (n := (k : WithTop ℕ∞)) (k := 1) (by norm_cast) hu hx
    exact hcd.contDiffAt (hI.mem_nhds ht)
  have hq_t : ContDiffAt ℝ k (fun s ↦ spatialDiv (fun y ↦ q y s) x) t := by
    let trCLM := TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))
    have hcd : ContDiffOn ℝ k (fun s ↦ fderiv ℝ (fun y ↦ q y s) x) I :=
      contDiffOn_time_slice (contDiffOn_uncurry_fderiv_space hΩ hI hq) hx
    have hcomp : trCLM ∘ (fun s ↦ fderiv ℝ (fun y ↦ q y s) x) =
        fun s ↦ spatialDiv (fun y ↦ q y s) x := by
      ext s
      simp [trCLM, spatialDiv_apply]
    rw [← hcomp]
    exact (trCLM.contDiff.comp_contDiffOn hcd).contDiffAt (hI.mem_nhds ht)
  have hzero : (fun s ↦ deriv (u x) s + spatialDiv (fun y ↦ q y s) x) =ᶠ[𝓝 t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hbal x hx s hs
  have hiter := hzero.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_add hu_t hq_t, iteratedDeriv_const, ite_self] at hiter
  rw [iteratedDeriv_succ', spatialDiv_iteratedDeriv_time_comm hΩ hI hq hx ht]
  exact hiter

/-- The thermal-displacement antiderivative chain `\partial_t u_{k+1} = u_k` on `Ω ×ˢ J`. -/
def IsThermalChainOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : Set ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ Ω, ∀ t ∈ J, deriv (uSeq (k + 1) x) t = uSeq k x t

/-- Characterization of `IsThermalChainOn`. -/
@[simp, grind =]
theorem isThermalChainOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {J : Set ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsThermalChainOn Ω J uSeq ↔
      ∀ k : ℕ, ∀ x ∈ Ω, ∀ t ∈ J, deriv (uSeq (k + 1) x) t = uSeq k x t :=
  Iff.rfl

/-- One-step derivative shift along a thermal chain on an open time set `J`. -/
theorem iteratedDeriv_thermalChain_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {J : Set ℝ}
    (hJ : IsOpen J) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hchain : IsThermalChainOn Ω J uSeq) (m k : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ J) :
    iteratedDeriv (m + 1) (uSeq (k + 1) x) t = iteratedDeriv m (uSeq k x) t := by
  have hev : deriv (uSeq (k + 1) x) =ᶠ[𝓝 t] uSeq k x := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact hchain k x hx s hs
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]

/-- Multi-step additive shift along a thermal chain on an open time set `J`. -/
theorem iteratedDeriv_thermalChain_add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {J : Set ℝ}
    (hJ : IsOpen J) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hchain : IsThermalChainOn Ω J uSeq) (m k d : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ J) :
    iteratedDeriv (m + d) (uSeq (k + d) x) t = iteratedDeriv m (uSeq k x) t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, ← add_assoc, iteratedDeriv_thermalChain_step hJ hchain (m + d) (k + d) hx ht,
      ih]

/-- Recovering `u_0` as the `k`-th time derivative of `u_k` along a thermal chain. -/
theorem iteratedDeriv_thermalChain_order {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {J : Set ℝ}
    (hJ : IsOpen J) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hchain : IsThermalChainOn Ω J uSeq) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ J) :
    iteratedDeriv k (uSeq k x) t = uSeq 0 x t := by
  simpa using iteratedDeriv_thermalChain_add hJ hchain 0 0 k hx ht

end PhysicalPredicates

/-! ### 5. Concrete non-degenerate Fourier / thermal-chain witness -/

section Witness

/-- Concrete Fourier-mode thermal chain `u_k(x, t) = (-1)^k e^{-t} \cos(x_0)` on `ℝ^N` for
`0 < N`. -/
def witnessThermalChain {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * Real.exp (-t) * Real.cos (x ⟨0, hN⟩)

/-- Function-level unfolding of `witnessThermalChain`. -/
theorem witnessThermalChain_def {N : ℕ} (hN : 0 < N) (k : ℕ) :
    witnessThermalChain hN k =
      fun x t ↦ (-1 : ℝ) ^ k * Real.exp (-t) * Real.cos (x ⟨0, hN⟩) := by
  rfl

/-- Pointwise evaluation formula for `witnessThermalChain`. -/
@[simp]
theorem witnessThermalChain_apply {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    witnessThermalChain hN k x t = (-1 : ℝ) ^ k * Real.exp (-t) * Real.cos (x ⟨0, hN⟩) := by
  rfl

/-- Fourier heat flux `q = -\nabla u_0` associated to `witnessThermalChain`. -/
def witnessHeatFlux {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  -gradient (fun y ↦ witnessThermalChain hN 0 y t) x

/-- Function-level unfolding of `witnessHeatFlux`. -/
theorem witnessHeatFlux_def {N : ℕ} (hN : 0 < N) :
    witnessHeatFlux hN =
      fun x t ↦ -gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  rfl

/-- Pointwise evaluation formula for `witnessHeatFlux`. -/
@[simp]
theorem witnessHeatFlux_apply {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    witnessHeatFlux hN x t = -gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  rfl

/-- Every level of `witnessThermalChain` is jointly `C^∞` on space-time. -/
theorem contDiff_witnessThermalChain {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (witnessThermalChain hN k)) := by
  let e₀ := EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)
  have hproj : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ p.1 ⟨0, hN⟩ := by
    have hL : ContDiff ℝ ∞ ((innerSL ℝ e₀) ∘
        (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))) :=
      (innerSL ℝ e₀).contDiff.comp (contDiff_fst (E := EuclideanSpace ℝ (Fin N)) (F := ℝ))
    have heq : (innerSL ℝ e₀) ∘
        (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) =
        fun p ↦ p.1 ⟨0, hN⟩ := by
      ext p
      simp [e₀, EuclideanSpace.inner_single_left]
    rwa [← heq]
  have hexp : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.exp (-p.2) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  have hcos : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.cos (p.1 ⟨0, hN⟩) :=
    Real.contDiff_cos.comp hproj
  have hfun : Function.uncurry (witnessThermalChain hN k) =
      fun p ↦ (-1 : ℝ) ^ k * Real.exp (-p.2) * Real.cos (p.1 ⟨0, hN⟩) := by
    ext p
    rw [Function.uncurry_apply_pair, witnessThermalChain_apply]
  rw [hfun]
  exact ((contDiff_const (c := (-1 : ℝ) ^ k)).mul hexp).mul hcos

/-- `witnessHeatFlux` is jointly `C^∞` on space-time. -/
theorem contDiff_witnessHeatFlux {N : ℕ} (hN : 0 < N) :
    ContDiff ℝ ∞ (Function.uncurry (witnessHeatFlux hN)) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
  have hgrad (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
      witnessHeatFlux hN x t = (Real.exp (-t) * Real.sin (x i₀)) • e₀ := by
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i₀) (innerSL ℝ e₀) x := by
      have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) x := (innerSL ℝ e₀).hasFDerivAt
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [e₀, EuclideanSpace.inner_single_left]
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-t) * Real.cos (y i₀))
        ((Real.exp (-t) * (-Real.sin (x i₀))) • innerSL ℝ e₀) x := by
      have h0 := ((Real.hasDerivAt_cos (x i₀)).comp_hasFDerivAt x hcoord).const_mul
        (Real.exp (-t))
      exact h0.congr_fderiv (by rw [smul_smul])
    have hdual : (Real.exp (-t) * (-Real.sin (x i₀))) • innerSL ℝ e₀ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          ((Real.exp (-t) * (-Real.sin (x i₀))) • e₀) := by
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hdual] at hcos
    have hg : gradient (fun y ↦ witnessThermalChain hN 0 y t) x =
        (Real.exp (-t) * (-Real.sin (x i₀))) • e₀ := by
      have hfun : (fun y ↦ witnessThermalChain hN 0 y t) =
          fun y ↦ Real.exp (-t) * Real.cos (y i₀) := by
        ext y
        simp [witnessThermalChain_apply, i₀]
      rw [hfun]
      simpa using hcos.hasGradientAt.gradient
    rw [witnessHeatFlux_apply, hg, ← neg_smul, mul_neg, neg_neg]
  have hproj : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ p.1 i₀ := by
    have hL : ContDiff ℝ ∞ ((innerSL ℝ e₀) ∘
        (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))) :=
      (innerSL ℝ e₀).contDiff.comp (contDiff_fst (E := EuclideanSpace ℝ (Fin N)) (F := ℝ))
    have heq : (innerSL ℝ e₀) ∘
        (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) =
        fun p ↦ p.1 i₀ := by
      ext p
      simp [e₀, EuclideanSpace.inner_single_left]
    rwa [← heq]
  have hexp : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.exp (-p.2) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  have hsin : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.sin (p.1 i₀) :=
    Real.contDiff_sin.comp hproj
  have hfun : Function.uncurry (witnessHeatFlux hN) =
      fun p ↦ (Real.exp (-p.2) * Real.sin (p.1 i₀)) • e₀ :=
    funext fun p ↦ hgrad p.1 p.2
  rw [hfun]
  exact (hexp.mul hsin).smul (contDiff_const (c := e₀))

/-- `witnessThermalChain` satisfies `IsThermalChainOn Set.univ Set.univ`. -/
theorem isThermalChainOn_witnessThermalChain {N : ℕ} (hN : 0 < N) :
    IsThermalChainOn Set.univ Set.univ (witnessThermalChain hN) := by
  intro k x _ t _
  have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-s) * Real.cos (x ⟨0, hN⟩))
      ((-1 : ℝ) ^ (k + 1) * (-Real.exp (-t)) * Real.cos (x ⟨0, hN⟩)) t := by
    have h1 := (((hasDerivAt_neg t).exp.const_mul ((-1 : ℝ) ^ (k + 1))).mul_const
      (Real.cos (x ⟨0, hN⟩)))
    exact h1.congr_deriv (by ring)
  rw [witnessThermalChain_def, hd.deriv]
  simp only [witnessThermalChain_apply, pow_succ]
  ring

/-- The Laplacian of `witnessThermalChain` at level `k` equals `-witnessThermalChain`. -/
theorem laplacian_witnessThermalChain_eq {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    Laplacian.laplacian (fun y ↦ witnessThermalChain hN k y t) x =
      -witnessThermalChain hN k x t := by
  classical
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hslice : ContDiff ℝ 2 (fun y ↦ witnessThermalChain hN k y t) := by
    have hcomp : ContDiff ℝ ∞ (fun y ↦ witnessThermalChain hN k y t) :=
      (contDiff_witnessThermalChain hN k).comp (contDiff_id.prodMk contDiff_const)
    exact hcomp.of_le (by simp)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ witnessThermalChain hN k y t)) x :=
    (hslice.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_diff]
  have hcoord (y : EuclideanSpace ℝ (Fin N)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ z i₀) (innerSL ℝ e₀) y := by
    have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) y := (innerSL ℝ e₀).hasFDerivAt
    refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [e₀, EuclideanSpace.inner_single_left]
  have hdir1 (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ (fun z ↦ witnessThermalChain hN k z t) y (b i) =
        if i = i₀ then (-1 : ℝ) ^ k * Real.exp (-t) * (-Real.sin (y i₀)) else 0 := by
    have hcos : HasFDerivAt (fun z ↦ witnessThermalChain hN k z t)
        (((-1 : ℝ) ^ k * Real.exp (-t) * (-Real.sin (y i₀))) • innerSL ℝ e₀) y := by
      have hfun : (fun z ↦ witnessThermalChain hN k z t) =
          fun z ↦ ((-1 : ℝ) ^ k * Real.exp (-t)) * Real.cos (z i₀) := by
        ext z
        simp [witnessThermalChain_apply, i₀]
      rw [hfun]
      have h0 := ((Real.hasDerivAt_cos (y i₀)).comp_hasFDerivAt y (hcoord y)).const_mul
        ((-1 : ℝ) ^ k * Real.exp (-t))
      exact h0.congr_fderiv (by rw [smul_smul, mul_assoc])
    rw [hcos.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      e₀, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_one, one_mul, PiLp.single_apply, eq_comm]
    split_ifs <;> ring
  have hdir2 (i : Fin N) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ witnessThermalChain hN k z t) y (b i)) x (b i) =
        if i = i₀ then -witnessThermalChain hN k x t else 0 := by
    simp_rw [hdir1 i]
    split_ifs with hi
    · have hsin : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin N) ↦ (-1 : ℝ) ^ k * Real.exp (-t) * (-Real.sin (y i₀)))
          (((-1 : ℝ) ^ k * Real.exp (-t) * (-Real.cos (x i₀))) • innerSL ℝ e₀) x := by
        have h0 := (((Real.hasDerivAt_sin (x i₀)).comp_hasFDerivAt x (hcoord x)).neg).const_mul
          ((-1 : ℝ) ^ k * Real.exp (-t))
        exact h0.congr_fderiv (by rw [smul_neg, smul_smul, ← neg_smul, mul_neg])
      rw [hsin.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        e₀, b, hi, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_one, one_mul, PiLp.single_apply, ite_true,
        witnessThermalChain_apply, i₀]
      ring
    · simp
  simp_rw [hdir2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Fourier-mode witness satisfies the global energy balance equation `\eqref{BASE}`. -/
theorem energyBalanceOn_witnessThermalChain {N : ℕ} (hN : 0 < N) :
    EnergyBalanceOn Set.univ Set.univ (witnessThermalChain hN 0) (witnessHeatFlux hN) := by
  intro x _ t _
  have hu : HasDerivAt (witnessThermalChain hN 0 x) (-witnessThermalChain hN 0 x t) t := by
    have hfun : witnessThermalChain hN 0 x =
        fun s ↦ (-1 : ℝ) ^ 0 * Real.exp (-s) * Real.cos (x ⟨0, hN⟩) := by
      ext s
      simp [witnessThermalChain_apply]
    rw [hfun]
    have h1 := (((hasDerivAt_neg t).exp.const_mul ((-1 : ℝ) ^ 0)).mul_const
      (Real.cos (x ⟨0, hN⟩)))
    exact h1.congr_deriv (by simp)
  have hdiv : spatialDiv (fun y ↦ witnessHeatFlux hN y t) x = witnessThermalChain hN 0 x t := by
    calc
      spatialDiv (fun y ↦ witnessHeatFlux hN y t) x
          = spatialDiv (fun y ↦ -gradient (fun z ↦ witnessThermalChain hN 0 z t) y) x := by
            simp only [witnessHeatFlux_apply]
      _ = -spatialDiv (gradient (fun z ↦ witnessThermalChain hN 0 z t)) x :=
            spatialDiv_fun_neg _ x
      _ = -Laplacian.laplacian (fun z ↦ witnessThermalChain hN 0 z t) x := by
            rw [spatialDiv_gradient]
      _ = witnessThermalChain hN 0 x t := by
            rw [laplacian_witnessThermalChain_eq hN 0 x t, neg_neg]
  rw [hu.deriv, hdiv, neg_add_cancel]

/-- The Fourier-mode witness has a non-vanishing Laplacian at `(0, 0)`. -/
theorem laplacian_witnessThermalChain_zero_ne_zero {N : ℕ} (hN : 0 < N) :
    Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y 0) 0 ≠ 0 := by
  rw [laplacian_witnessThermalChain_eq hN 0 0 0]
  simp [witnessThermalChain_apply]

end Witness

end HeatConduction

end Papers.arxiv_2207_01428

end
